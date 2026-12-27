module
public import Eye.Core.Encoding

@[expose] public section

/-!
A syntax codec for the Lean 4.37 kernel expression datatype.
The proof uses propositional equality on the original expression,
including source metadata and binder annotations.
-/
open Lean

namespace Eye
namespace WireCode
open Tree (leaf)
local infixr:58 " ⋈ " => Tree.pair

/-- The inner reader can use arbitrary defaults off its image. The top
level accepts only codes that serialize back to the input number. -/
class Codec (α : Type) where
  put : α → Tree
  get : Tree → α
  correct (x : α) : get (put x) = x

open Codec (put get)

@[simp] theorem get_put {α : Type} [Codec α] (x : α) : get (put x) = x :=
  Codec.correct x

instance : Codec Nat where
  put := leaf
  get
    | .leaf n => n
    | _ => 0
  correct := fun _ => rfl

instance : Codec Bool where
  put
    | true => leaf 1
    | false => leaf 0
  get
    | .leaf 1 => true
    | _ => false
  correct := by intro b; cases b <;> rfl

instance : Codec Int where
  put
    | .ofNat n => leaf n
    | .negSucc n => leaf 0 ⋈ leaf n
  get
    | .leaf n => .ofNat n
    | .pair _ (.leaf n) => .negSucc n
    | _ => 0
  correct := by intro n; cases n <;> rfl

instance : Codec Char where
  put c := leaf c.toNat
  get
    | .leaf n => Char.ofNat n
    | _ => ' '
  correct := Char.ofNat_toNat

instance {α β : Type} [Codec α] [Codec β] : Codec (α × β) where
  put x := put x.1 ⋈ put x.2
  get
    | .pair x y => (get x, get y)
    | _ => (get (leaf 0), get (leaf 0))
  correct := by intro ⟨x, y⟩; simp

section Lists
variable {α : Type} [Codec α]

def listPut : List α → Tree
  | [] => leaf 0
  | x :: xs => put x ⋈ listPut xs

def listGet : Tree → List α
  | .leaf _ => []
  | .pair x xs => get x :: listGet xs

instance : Codec (List α) where
  put := listPut
  get := listGet
  correct := by
    intro xs
    change listGet (listPut xs) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [listPut, listGet, get_put, ih]
end Lists

instance : Codec String where
  put s := put s.toList
  get x := String.ofList (get x)
  correct := by intro s; simp

def namePut : Name → Tree
  | .anonymous => leaf 0
  | .str p s => leaf 0 ⋈ namePut p ⋈ put s
  | .num p n => leaf 1 ⋈ namePut p ⋈ put n

def nameGet : Tree → Name
  | .pair (.leaf 0) (.pair p s) => .str (nameGet p) (get s)
  | .pair (.leaf 1) (.pair p n) => .num (nameGet p) (get n)
  | _ => .anonymous

instance : Codec Name where
  put := namePut
  get := nameGet
  correct := by
    intro x
    change nameGet (namePut x) = x
    induction x <;> simp_all only [namePut, nameGet, get_put]

instance : Codec String.Pos.Raw where
  put p := put p.byteIdx
  get t := ⟨get t⟩
  correct := by intro ⟨n⟩; simp

instance : Codec Substring.Raw where
  put s := put (s.str, s.startPos, s.stopPos)
  get t :=
    let p : String × String.Pos.Raw × String.Pos.Raw := get t
    ⟨p.1, p.2.1, p.2.2⟩
  correct := by intro ⟨s, a, b⟩; simp

def infoPut : SourceInfo → Tree
  | .none => leaf 0
  | .original a b c d => leaf 0 ⋈ put a ⋈ put b ⋈ put c ⋈ put d
  | .synthetic a b c => leaf 1 ⋈ put a ⋈ put b ⋈ put c

def infoGet : Tree → SourceInfo
  | .pair (.leaf 0) (.pair a (.pair b (.pair c d))) => .original (get a) (get b) (get c) (get d)
  | .pair (.leaf 1) (.pair a (.pair b c)) => .synthetic (get a) (get b) (get c)
  | _ => .none

instance : Codec SourceInfo where
  put := infoPut
  get := infoGet
  correct := by
    intro x
    change infoGet (infoPut x) = x
    cases x <;> simp only [infoPut, infoGet, get_put]

def prePut : Syntax.Preresolved → Tree
  | .namespace n => leaf 0 ⋈ put n
  | .decl n fs => leaf 1 ⋈ put n ⋈ put fs

def preGet : Tree → Syntax.Preresolved
  | .pair (.leaf 1) (.pair n fs) => .decl (get n) (get fs)
  | .pair _ n => .namespace (get n)
  | _ => .namespace .anonymous

instance : Codec Syntax.Preresolved where
  put := prePut
  get := preGet
  correct := by
    intro x
    change preGet (prePut x) = x
    cases x <;> simp only [prePut, preGet, get_put]

mutual
  def synPut : Syntax → Tree
    | .missing => leaf 0
    | .atom i s => leaf 0 ⋈ put i ⋈ put s
    | .ident i s n ps => leaf 1 ⋈ put i ⋈ put s ⋈ put n ⋈ put ps
    | .node i k xs => leaf 2 ⋈ put i ⋈ put k ⋈ synListPut xs.toList

  def synListPut : List Syntax → Tree
    | [] => leaf 0
    | x :: xs => synPut x ⋈ synListPut xs
end

mutual
  def synGet : Tree → Syntax
    | .pair (.leaf 0) (.pair i s) => .atom (get i) (get s)
    | .pair (.leaf 1) (.pair i (.pair s (.pair n ps))) => .ident (get i) (get s) (get n) (get ps)
    | .pair (.leaf 2) (.pair i (.pair k xs)) => .node (get i) (get k) (synListGet xs).toArray
    | _ => .missing

  def synListGet : Tree → List Syntax
    | .leaf _ => []
    | .pair x xs => synGet x :: synListGet xs
end

instance : Codec Syntax where
  put := synPut
  get := synGet
  correct := by
    intro x
    change synGet (synPut x) = x
    induction x using Syntax.rec
      (motive_2 := fun a => (synListGet (synListPut a.toList)).toArray = a)
      (motive_3 := fun l => synListGet (synListPut l) = l) with
    | node i k a ha => simp only [synPut, synGet, get_put, ha]
    | mk xs ih => simp [ih]
    | cons x xs hx hxs => simp only [synListPut, synListGet, hx, hxs]
    | nil => simp only [synListPut, synListGet]
    | _ => simp only [synPut, synGet, get_put]


def valuePut : DataValue → Tree
  | .ofString s => leaf 0 ⋈ put s
  | .ofBool b => leaf 1 ⋈ put b
  | .ofName n => leaf 2 ⋈ put n
  | .ofNat n => leaf 3 ⋈ put n
  | .ofInt i => leaf 4 ⋈ put i
  | .ofSyntax s => leaf 5 ⋈ put s

def valueGet : Tree → DataValue
  | .pair (.leaf 0) s => .ofString (get s)
  | .pair (.leaf 1) b => .ofBool (get b)
  | .pair (.leaf 2) n => .ofName (get n)
  | .pair (.leaf 3) n => .ofNat (get n)
  | .pair (.leaf 4) i => .ofInt (get i)
  | .pair (.leaf 5) s => .ofSyntax (get s)
  | _ => .ofNat 0

instance : Codec DataValue where
  put := valuePut
  get := valueGet
  correct := by
    intro x
    change valueGet (valuePut x) = x
    cases x <;> simp only [valuePut, valueGet, get_put]

instance : Codec KVMap where
  put x := put x.entries
  get x := ⟨get x⟩
  correct := by intro ⟨xs⟩; simp

def levelPut : Level → Tree
  | .zero => leaf 0
  | .succ a => leaf 0 ⋈ levelPut a
  | .max a b => leaf 1 ⋈ levelPut a ⋈ levelPut b
  | .imax a b => leaf 2 ⋈ levelPut a ⋈ levelPut b
  | .param n => leaf 3 ⋈ put n
  | .mvar m => leaf 4 ⋈ put m.name

def levelGet : Tree → Level
  | .pair (.leaf 0) a => .succ (levelGet a)
  | .pair (.leaf 1) (.pair a b) => .max (levelGet a) (levelGet b)
  | .pair (.leaf 2) (.pair a b) => .imax (levelGet a) (levelGet b)
  | .pair (.leaf 3) n => .param (get n)
  | .pair (.leaf 4) n => .mvar ⟨get n⟩
  | _ => .zero

instance : Codec Level where
  put := levelPut
  get := levelGet
  correct := by
    intro x
    change levelGet (levelPut x) = x
    induction x <;> simp_all only [levelPut, levelGet, get_put]

instance : Codec BinderInfo where
  put
    | .default => leaf 0
    | .implicit => leaf 1
    | .strictImplicit => leaf 2
    | .instImplicit => leaf 3
  get
    | .leaf 0 => .default
    | .leaf 1 => .implicit
    | .leaf 2 => .strictImplicit
    | _ => .instImplicit
  correct := by intro b; cases b <;> rfl

instance : Codec Literal where
  put
    | .natVal n => leaf n
    | .strVal s => leaf 0 ⋈ put s
  get
    | .leaf n => .natVal n
    | .pair _ s => .strVal (get s)
  correct := by
    intro x
    cases x with
    | natVal => rfl
    | strVal s =>
      change Literal.strVal (get (put s)) = Literal.strVal s
      rw [get_put]

def exprPut : Expr → Tree
  | .bvar n => leaf n
  | .fvar v => leaf 0 ⋈ put v.name
  | .mvar v => leaf 1 ⋈ put v.name
  | .sort u => leaf 2 ⋈ put u
  | .const n us => leaf 3 ⋈ put n ⋈ put us
  | .app f a => leaf 4 ⋈ exprPut f ⋈ exprPut a
  | .lam n t b i => leaf 5 ⋈ put n ⋈ exprPut t ⋈ exprPut b ⋈ put i
  | .forallE n t b i => leaf 6 ⋈ put n ⋈ exprPut t ⋈ exprPut b ⋈ put i
  | .letE n t v b d => leaf 7 ⋈ put n ⋈ exprPut t ⋈ exprPut v ⋈ exprPut b ⋈ put d
  | .lit l => leaf 8 ⋈ put l
  | .mdata d e => leaf 9 ⋈ put d ⋈ exprPut e
  | .proj n i e => leaf 10 ⋈ put n ⋈ put i ⋈ exprPut e

def exprGet : Tree → Expr
  | .leaf n => .bvar n
  | .pair (.leaf 0) n => .fvar ⟨get n⟩
  | .pair (.leaf 1) n => .mvar ⟨get n⟩
  | .pair (.leaf 2) u => .sort (get u)
  | .pair (.leaf 3) (.pair n us) => .const (get n) (get us)
  | .pair (.leaf 4) (.pair f a) => .app (exprGet f) (exprGet a)
  | .pair (.leaf 5) (.pair n (.pair t (.pair b i))) => .lam (get n) (exprGet t) (exprGet b) (get i)
  | .pair (.leaf 6) (.pair n (.pair t (.pair b i))) =>
    .forallE (get n) (exprGet t) (exprGet b) (get i)
  | .pair (.leaf 7) (.pair n (.pair t (.pair v (.pair b d)))) =>
    .letE (get n) (exprGet t) (exprGet v) (exprGet b) (get d)
  | .pair (.leaf 8) l => .lit (get l)
  | .pair (.leaf 9) (.pair d e) => .mdata (get d) (exprGet e)
  | .pair (.leaf 10) (.pair n (.pair i e)) => .proj (get n) (get i) (exprGet e)
  | _ => .sort .zero

instance : Codec Expr where
  put := exprPut
  get := exprGet
  correct := by
    intro x
    change exprGet (exprPut x) = x
    induction x with
    | bvar => rfl
    | fvar v =>
      change Expr.fvar ⟨get (put v.name)⟩ = _
      rw [get_put]
    | mvar v =>
      change Expr.mvar ⟨get (put v.name)⟩ = _
      rw [get_put]
    | sort u =>
      change Expr.sort (get (put u)) = _
      rw [get_put]
    | const n us =>
      change Expr.const (get (put n)) (get (put us)) = _
      rw [get_put, get_put]
    | app f a hf ha =>
      change Expr.app (exprGet (exprPut f)) (exprGet (exprPut a)) = _
      rw [hf, ha]
    | lam n t b i ht hb =>
      change Expr.lam (get (put n)) (exprGet (exprPut t)) (exprGet (exprPut b)) (get (put i)) = _
      rw [get_put, ht, hb, get_put]
    | forallE n t b i ht hb =>
      change Expr.forallE (get (put n)) (exprGet (exprPut t)) (exprGet (exprPut b)) (get (put i)) = _
      rw [get_put, ht, hb, get_put]
    | letE n t v b d ht hv hb =>
      change Expr.letE (get (put n)) (exprGet (exprPut t)) (exprGet (exprPut v))
        (exprGet (exprPut b)) (get (put d)) = _
      rw [get_put, ht, hv, hb, get_put]
    | lit l =>
      change Expr.lit (get (put l)) = _
      rw [get_put]
    | mdata d e he =>
      change Expr.mdata (get (put d)) (exprGet (exprPut e)) = _
      rw [get_put, he]
    | proj n i e he =>
      change Expr.proj (get (put n)) (get (put i)) (exprGet (exprPut e)) = _
      rw [get_put, get_put, he]
end WireCode

open WireCode

/-- A canonical finite natural number code for any Lean expression. -/
def encodeExpr (e : Expr) : Nat := pack (Codec.put e)

/-- Accept exactly the canonical image. This function decodes syntax,
and deliberately leaves scoping and typing to a separate checker. -/
def decodeExpr (n : Nat) : Option Expr :=
  match unpack n with
  | none => none
  | some w =>
    let e : Expr := Codec.get w
    if encodeExpr e = n then some e else none

@[simp] theorem decodeExpr_encodeExpr (e : Expr) :
    decodeExpr (encodeExpr e) = some e := by
  simp [decodeExpr, encodeExpr]

theorem decodeExpr_surjective (e : Expr) : ∃ n, decodeExpr n = some e :=
  ⟨encodeExpr e, decodeExpr_encodeExpr e⟩

theorem decodeExpr_eq_some_iff {e : Expr} {n : Nat} :
    decodeExpr n = some e ↔ encodeExpr e = n := by
  constructor
  · intro h
    unfold decodeExpr at h
    split at h
    · contradiction
    · dsimp only at h
      split at h
      · cases h
        assumption
      · contradiction
  · rintro rfl
    exact decodeExpr_encodeExpr e

end Eye
