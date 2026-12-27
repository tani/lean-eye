module
public import Eye.Core.Kernel
public import Eye.Core.Grammar

@[expose] public section

/-! Reject loose indices in the wire tree *before* constructing raw Lean
bound variables. Lean caches their range in a limited number of bits.
Malformed or unchecked syntax never has to go through the term printer. -/
namespace Eye
open Lean WireCode

def indicesOK : Nat → Tree → Bool
  | d, .leaf i => i < d
  | d, .pair (.leaf 4) (.pair f x) => indicesOK d f && indicesOK d x
  | d, .pair (.leaf 5) (.pair _ (.pair t (.pair b _)))
  | d, .pair (.leaf 6) (.pair _ (.pair t (.pair b _))) =>
    indicesOK d t && indicesOK (d+1) b
  | d, .pair (.leaf 7) (.pair _ (.pair t (.pair v (.pair b _)))) =>
    indicesOK d t && indicesOK d v && indicesOK (d+1) b
  | d, .pair (.leaf 9) (.pair _ e)
  | d, .pair (.leaf 10) (.pair _ (.pair _ e)) => indicesOK d e
  | _, _ => true

theorem indicesOK_of_inScope {s : Scope} {d : Nat} {e : Expr}
    (h : inScope s d e = true) : indicesOK d (exprPut e) = true := by
  induction e generalizing d <;>
    simp only [inScope, exprPut, indicesOK, Bool.and_eq_true] at * <;>
    simp_all

def decodeCandidate (n : Nat) : Option Expr :=
  match unpack n with
  | none => none
  | some w => if indicesOK 0 w then decodeExpr n else none

theorem decodeCandidate_encodeExpr {s : Scope} {t p : Expr} (h : Proves s t p) :
    decodeCandidate (encodeExpr p) = some p := by
  have ha := h.1
  simp only [admissible, Bool.and_eq_true] at ha
  have ok := indicesOK_of_inScope ha.1.2
  have wire : unpack (encodeExpr p) = some (exprPut p) := unpack_pack _
  simp only [decodeCandidate, wire, ok, ite_true, decodeExpr_encodeExpr]

end Eye
