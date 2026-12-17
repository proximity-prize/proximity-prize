import ProximityPrize.SubmissionLower.Solve14Flow
import ProximityPrize.SubmissionLower.Jet91Atoms
import ProximityPrize.SubmissionLower.Proof04Plus91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row Shape extend atJet)
open K1_13_6 (GenericField separant)
open K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
open K1_13_6_2_4 (Exponent)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow partialFlow5 flowNumerator5 separant5)
open Proof04 (up rowMap slope deg idx chart91)
open Jet91 (Build Spec sep second)
open Part23 (five four Caps Jets)
variable [regime87 : ContactRegime87] {p:Shape} {g:Row 4} {P:Row 5} {b j t h k:ℤ}

theorem flow91 (P:Row 5) : partialFlow5 P = fixedFlow P := by
  unfold partialFlow5 fixedFlow
  apply congrArg (fun z => coefficientDerivative5 P + z)
  apply sum_congr rfl
  intro i _
  rw [map_natCast Polynomial.C]
  exact mul_right_comm _ _ _

theorem raw91 (F:Row 4) : totalDeriv F = rawGraph F := by
  have e : Proof04.rest F = K1_13_6.partialFlow F := by
    unfold Proof04.rest K1_13_6.partialFlow
    apply congrArg (fun z => K1_13_6.coefficientDerivative F + z)
    apply sum_congr rfl
    intro i _
    rw [map_natCast Polynomial.C]
    exact mul_right_comm _ _ _
  have h:totalDeriv F = liftRow (Proof04.rest F) +
      liftRow (Proof04.slope F) * MvPolynomial.X (Fin.last 4):=by
    rw [totalDeriv,Fin.sum_univ_castSucc,← add_assoc,Proof04.rest,Proof04.slope,map_add,map_sum]
    simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,rename_C,rename_X] <;> rfl
  refine h.trans ?_
  rw [e]
  apply congrArg (fun z => liftRow (K1_13_6.partialFlow F)+z)
  unfold Proof04.slope
  simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,rename_C]
  rfl

theorem step91 (hp:Build p g P b j t h k) (hs:Spec p g) (n:ℕ) :
    Build p g (flowNumerator5 (totalDeriv g) P -
      C (n:Polynomial Geom) * partialFlow5 (separant5 (totalDeriv g)) * P)
      (b+(p.b:ℤ)-1) (j+(p.j:ℤ)-2) (t+p.t) (h+1) (k+1) := by
  have he : Build p g (separant5 (totalDeriv g)) ((p.b : ℤ)-1)
      ((p.j : ℤ)-3) ((p.t : ℤ)-1) 0 (-2) := by
    rw [last_flow,Proof04.slope]
    simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,rename_C]
    exact Build.small.cmul _
  have hx : Build p g (totalDeriv g) p.b ((p.j:ℤ)+1) ((p.t:ℤ)+1) 1 0 := by
    rw [raw91];exact Build.raw hs
  rw [flowNumerator5,flow91,flow91,flow91]
  apply Build.sub
  · apply Build.sub
    · exact (he.mul (hp.flow hs)).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact ((hp.dir hs).mul (hx.flow hs)).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (((he.flow hs).cmul _).mul hp).weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem num91 (hs:Spec p g) (n:ℕ) :
    Build p g (num (totalDeriv g) n) (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n) := by
  induction n with
  | zero =>
    rw [num]
    apply Build.cmul
    have hv := Build.var (p:=p) (g:=g) 4
    rw [show (4:Fin 5).val = 4 by decide, show topWeight 4 = 2 by decide,
        show fifthWeight 4 = 1 by decide] at hv
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact hv.weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  | succ n ih =>
    rw [num]
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact (step91 ih hs n).weaken (by omega) (by omega) (by omega) (by omega) (by omega)

end
end Koala6979.Solve14

