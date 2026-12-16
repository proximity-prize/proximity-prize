import ProximityPrize.SubmissionBinaryLower.FourthPoleMixed48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
def shiftCol (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ) := (taylor (C y) Q).coeff k

theorem shiftClip (Q:BiPoly (Polynomial K)) (x:K) (y:K[X]) (k h:ℕ)
    (ord:OrdGE Q x y h) :
    ((X-C x)^(h-k)).map C ∣ shiftCol Q y k := by
  have H : X^(h-k)∣ (shiftCol Q y k).comp (X+C (C x)) := by
    refine X_pow_dvd_iff.mpr fun i hi=>?_
    have e:=ord i k (by omega)
    rw [←lineShiftHom_apply] at e
    unfold lineShiftHom at e
    rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map] at e
    exact e
  obtain ⟨R,hr⟩:=H
  refine ⟨R.comp (X-C (C x)),?_⟩
  have e:=congrArg (fun P:K[X][X]=>P.comp (X-C (C x))) hr
  simp only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at e
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,e]

theorem shiftSpec (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ) (z:K) :
    (shiftCol Q y k).map (evalRingHom z) =
      (taylor (C (y.eval z)) (specialize Q z)).coeff k := by
  have e:specialize ((taylor (C y)) Q) z =
      (taylor (C (y.eval z))) (specialize Q z) := by
    rw [taylor_apply,taylor_apply]
    unfold specialize
    rw [Polynomial.map_comp,Polynomial.map_add,map_X,map_C]
    rw [Polynomial.coe_mapRingHom,map_C,Polynomial.coe_evalRingHom]
  rw [shiftCol,←spec_coeff,e]

theorem shiftExpand (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ) :
    shiftCol Q y k = ∑n∈Finset.range (Q.natDegree+1),
      Q.coeff n * C ((n.choose k:K[X])*y^(n-k)) := by
  unfold shiftCol
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  simp only [map_sum,finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro n _
  rw [C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial,
    map_mul,map_pow,map_natCast]
  ring

theorem shiftBounds (Q:BiPoly (Polynomial K)) (y:K[X]) (k m top J q:ℕ)
    (qd:Q.natDegree≤ J) (yd:y.natDegree≤ q)
    (bd:∀i,(Q.coeff i).natDegree≤ m)
    (zz:∀i j,((Q.coeff i).coeff j).natDegree≤ top) :
    (shiftCol Q y k).natDegree≤ m ∧ ∀j,((shiftCol Q y k).coeff j).natDegree≤ top+q*J := by
  rw [shiftExpand]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro n _
    exact (natDegree_mul_C_le _ _).trans (bd n)
  intro j
  rw [finset_sum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro n hn
  replace hn:=Finset.mem_range.mp hn
  rw [coeff_mul_C]
  refine natDegree_mul_le.trans (Nat.add_le_add (zz n j) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast,zero_add,natDegree_pow,mul_comm q]
  exact Nat.mul_le_mul (by omega) yd


end
end ProximityPrize.SubmissionBinaryLower.Pole48
