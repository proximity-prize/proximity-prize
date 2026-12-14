import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6966ProofTerminalProjection

set_option Elab.async false

namespace Research6966.TerminalBanks
open Polynomial
open K1 (I K)
open K1_14 (Shape L Jet liftPoly jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL evaluated evaluated_shape evaluated_mono)
open K1_14_3 (Surface Parent OrderAt RowCaps)
open scoped Polynomial
noncomputable section

/-- All full-cutoff banks inside one paid geometric shape. The multiplier
is allowed to vary because it does not enter the geometric cutter charge. -/
def inside (s E : Shape) : Prop :=
    0<s.m ∧ s.B≤E.B ∧ s.J≤E.J ∧ s.U≤E.U

def Pass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (A : ℕ) (E : Shape) (q : Surface) : Prop :=
    ∀ s : Shape, inside s E → ∀ F∈evaluated Crt word s (s.m*A-1), F∈q.asIdeal






















/-- A retained parent supplies the whole reserved order for every admissible
row. Both seed shifts may be taken before invoking the original parent theorem. -/
theorem retained_order {h A : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {E s : Shape} {q : Surface} (geo : Parent q) (pass : Pass Crt word A E q)
    (fits : inside s E) {W r : ℕ} (small : r+1<K1.p) (cut : W+2*h*r<s.m*A)
    {F : Jet} (mem : F∈evaluated Crt word s W) : OrderAt q F (r+1) := by
  apply K1_14_3R_1.proof q F (r+1) geo small
  intro i j ij
  have limit := Nat.mul_le_mul_left (2*h) (show i+j≤r by omega)
  rw [Nat.mul_add] at limit
  have f := P0_10_1.evaluated_shift Crt word mem 0 i
  have g := P0_10_1.evaluated_shift Crt word f 1 j
  apply pass s fits
  exact evaluated_mono Crt word rfl rfl rfl le_rfl (by omega) g


















end
end Research6966.TerminalBanks
