module
public import Lean.Expr

@[expose] public section

/-!
A finite binary code for trees with natural-number leaves. The use of
self-delimiting fields keeps the bit length linear in the number of tree
nodes plus the bit lengths of the labels, even on deeply skewed trees.
-/
namespace Eye.WireCode

def readBits : List Bool → Nat
  | [] => 0
  | false :: xs => 2 * readBits xs + 1
  | true :: xs => 2 * readBits xs + 2

def bits : Nat → List Bool
  | 0 => []
  | n+1 => decide (n % 2 = 1) :: bits (n / 2)

@[simp] theorem bits_readBits (xs : List Bool) : bits (readBits xs) = xs := by
  induction xs with
  | nil => simp only [readBits, bits]
  | cons b xs ih =>
    cases b
    · rw [readBits, bits, show 2 * readBits xs / 2 = readBits xs by omega,
          show 2 * readBits xs % 2 = 0 by omega, ih]
      rfl
    · rw [readBits, bits, show (2 * readBits xs + 1) / 2 = readBits xs by omega,
          show (2 * readBits xs + 1) % 2 = 1 by omega, ih]
      rfl

/-- Prefix each bit by a one, with an external zero preceding each field. -/
def field : List Bool → List Bool → List Bool
  | [], rest => rest
  | b :: bs, rest => true :: b :: field bs rest

def fields : List Nat → List Bool
  | [] => []
  | n :: ns => false :: field (bits n) (fields ns)

def readFields : List Bool → List Bool × List Nat
  | [] => ([], [])
  | [true] => ([], [])
  | false :: bs =>
    let (x, xs) := readFields bs
    ([], readBits x :: xs)
  | true :: b :: bs =>
    let (x, xs) := readFields bs
    (b :: x, xs)

theorem readBits_bits (n : Nat) : readBits (bits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp only [bits, readBits]
    | succ n =>
      rw [bits, show decide (n % 2 = 1) = (if n % 2 = 1 then true else false) by simp]
      split <;> rw [readBits, ih (n / 2) (by omega)] <;> omega

theorem read_field (b r : List Bool) (ns : List Nat)
    (h : readFields r = ([], ns)) : readFields (field b r) = (b, ns) := by
  induction b with
  | nil => exact h
  | cons b bs ih => simp only [field, readFields, ih]

@[simp] theorem read_fields (ns : List Nat) : readFields (fields ns) = ([], ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [fields, readFields, read_field _ _ _ ih, readBits_bits]

inductive Tree where
  | leaf (n : Nat)
  | pair (x y : Tree)
  deriving Inhabited

/-- Positive words push a leaf, zero combines the last two trees. -/
def emit : Tree → List Nat → List Nat
  | .leaf n, rest => (n+1) :: rest
  | .pair x y, rest => emit x (emit y (0 :: rest))

def parse : List Nat → List Tree → List Tree
  | [], s => s
  | 0 :: rest, y :: x :: s => parse rest (.pair x y :: s)
  | 0 :: _, _ => []
  | (n+1) :: rest, s => parse rest (.leaf n :: s)

@[simp] theorem parse_emit (x : Tree) (rest : List Nat) (s : List Tree) :
    parse (emit x rest) s = parse rest (x :: s) := by
  induction x generalizing rest s with
  | leaf => rfl
  | pair x y hx hy =>
    rw [emit, hx, hy]
    rfl

def pack (t : Tree) : Nat := readBits (fields (emit t []))

def unpack (n : Nat) : Option Tree := (parse (readFields (bits n)).2 []).head?

@[simp] theorem unpack_pack (t : Tree) : unpack (pack t) = some t := by
  simp only [unpack, pack, bits_readBits, read_fields, parse_emit, parse, List.head?_cons]

end Eye.WireCode
