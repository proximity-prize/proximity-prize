import ProximityPrize.SubmissionLower.AxisSmall89
import ProximityPrize.SubmissionLower.AxisGrades89
import ProximityPrize.SubmissionLower.AxisProjection89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {G:Pade.Row SeedField} {b j x y k:ℕ}
open NativeProjectedWitness (axis_clear)

theorem weighted94 (N:Native G) (gp:G.primitive)
    (h:NativeWitnessBank.witnessed N {q} H)
    (dd:2 * axis N.poly 1 ≤ axisDegree H 1) (nz:P≠0) (o:OrderAt q P k) :
    2 * k * axis N.poly 1 ≤ axis P 1 + P.natDegree * axis N.poly 1 := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    by_cases v:proj N P.natDegree P = 0
    · obtain ⟨R,eq⟩:=proj_zero N gp le_rfl v
      have rn:R≠0:=right_ne_zero_of_mul (eq ▸ nz)
      have eq':P=N.poly^1*R:=by rwa [pow_one]
      have o':OrderAt q R k:=N.remaining_order gp 1 _ eq' o
      have a:=ih rn o'
      rw [eq,axis_mul N.primitive.ne_zero rn,natDegree_mul N.primitive.ne_zero rn,
        NativeGraphMarks.slope_degree N gp]
      rw [add_mul,one_mul,mul_add,mul_one,add_mul]
      omega
    · have vd:H^(k+1)∣proj N P.natDegree P :=
        h.2 P P.natDegree (k+1) le_rfl (by simpa using o)
      obtain ⟨R,r⟩:=vd
      have rn:R≠0:=right_ne_zero_of_mul (r ▸ v)
      have a:axisDegree (proj N P.natDegree P) 1 ≤
          axis P 1 + P.natDegree * axis N.poly 1 :=
        axis_clear N P 1 P.natDegree (axis P 1) (axis N.poly 1) le_rfl
          ((axis_le ..).mp le_rfl) ((axis_le ..).mp le_rfl)
      rw [r,axisDegree_mul (pow_ne_zero _ h.1.primitive.ne_zero) rn,
        axisDegree_pow h.1.primitive.ne_zero] at a
      rw [mul_comm 2, mul_assoc]
      exact (Nat.mul_le_mul_left _ dd).trans ((Nat.le_add_right ..).trans a)
end Research6966.AxisWitness89
end
