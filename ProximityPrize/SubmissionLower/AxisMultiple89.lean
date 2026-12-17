import ProximityPrize.SubmissionLower.AxisGrades89
import ProximityPrize.SubmissionLower.AxisReceipt89
import ProximityPrize.SubmissionLower.AxisTwo89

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

theorem multiple {h : ℕ} (lo : 2401 ≤ h) (hi : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q r : Surface} (geo : Parent q) (geo' : Parent r)
    (pass : TerminalBanks.Pass Crt word 179497 envelope q)
    (pass' : TerminalBanks.Pass Crt word 179497 envelope r)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    (de : 31 ≤ H.natDegree) (hz : 1370 ≤ KoalaRect.axisDegree H 1)
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w) : False := by
  refine charged lo hi Crt word geo pass prod (by omega) area twin ?_
    (Nat.mul_le_mul_left _ twinBound)
  intro W win _
  let k := rectPower 179497 h plan W
  let V := rectEvaluated Crt word plan W box
  have shape (P:Jet) (m:P∈V) := source Crt word m
  refine grade_bound V shape 901 le_rfl (fun i=>if k ≤ i / 2 +35 then 4146-i else 0) ?_
  intro P pv i cap nz
  have pay : H^(k-i/2) ∣ P.coeff i :=
    two_slope prod irr hit bad neq (retained (by omega) Crt word geo pass win pv)
      (retained (by omega) Crt word geo' pass' win pv) i cap
  obtain ⟨R,t⟩:=pay
  have rn : R≠0:=right_ne_zero_of_mul (t ▸ nz)
  have hc : axisDegree (P.coeff i) 1 ≤ 36500 := (shape P pv).axcap i 1
  rw [t,axisDegree_mul (pow_ne_zero _ prod.primitive.ne_zero) rn,axisDegree_pow prod.primitive.ne_zero] at hc
  have est:=Nat.mul_le_mul_left (k-i/2) hz
  have c := (shape P pv).cap i nz
  rw [if_pos (by omega)]
  omega

end Research6966.AxisWitness89
end

