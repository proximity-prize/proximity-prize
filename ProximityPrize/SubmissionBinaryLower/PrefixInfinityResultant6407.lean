import ProximityPrize.SubmissionBinaryLower.PrefixInfinity6407
import ProximityPrize.SubmissionBinaryLower.PrefixResultantScale6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]

private noncomputable abbrev loc : K[X]→+* RatFunc K := algebraMap _ _
private noncomputable abbrev xrat : RatFunc K := loc (X : K[X])
private theorem xrat_ne : (xrat : RatFunc K)≠0 :=
  fun e => X_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (e.trans (map_zero _).symm))

noncomputable local instance : Invertible (xrat : RatFunc K) := invertibleOfNonzero xrat_ne

private noncomputable def reciprocal : K[X]→+*RatFunc K :=
  eval₂RingHom (loc.comp Polynomial.C) (⅟(xrat : RatFunc K))

private theorem inverse_ne : (⅟(xrat : RatFunc K))≠0 := by
  intro h
  have e := invOf_mul_self (xrat : RatFunc K)
  rw [h,zero_mul] at e
  exact zero_ne_one e

private theorem evaluate_formal_X (p : K[X]) :
    p.eval₂ (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)=loc p := by
  have e : eval₂RingHom (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)=loc := by
    apply ringHom_ext <;> simp [xrat]
  exact DFunLike.congr_fun e p

private theorem loc_reflect (p : K[X]) (d : ℕ) (cap : p.natDegree≤d) :
    loc (p.reflect d)=(xrat : RatFunc K)^d*reciprocal p := by
  have cap' : (p.reflect d).natDegree≤d :=
    natDegree_reflect_le.trans (max_le le_rfl cap)
  have e := eval₂_reflect_mul_pow (loc.comp (Polynomial.C : K→+*K[X])) (xrat : RatFunc K)
    d (p.reflect d) cap'
  rw [reflect_reflect,evaluate_formal_X] at e
  rw [←e,mul_comm]
  rfl

private theorem cancel_pow (n k : ℕ) (h : k≤n) :
    (xrat : RatFunc K)^n*(⅟(xrat : RatFunc K))^k=(xrat : RatFunc K)^(n-k) := by
  conv_lhs => rw [←Nat.sub_add_cancel h,pow_add,mul_assoc,←mul_pow,mul_invOf_self,one_pow,mul_one]

private theorem infinity_mapped (p : BiPoly K) (w W : ℕ) (pW : WeightedCap w W p) :
    (infinityChart w W p).map loc=C ((xrat : RatFunc K)^W)*
      (p.map reciprocal).comp (C ((⅟(xrat : RatFunc K))^w)*X) := by
  apply Polynomial.ext
  intro j
  rw [coeff_map,infinity_coeff,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
  by_cases z : p.coeff j=0
  · simp [z,reflect_zero]
  have bound := pW j z
  rw [loc_reflect _ _ (by omega),←pow_mul]
  calc
    _ = (xrat : RatFunc K)^W*(⅟(xrat : RatFunc K))^(w*j)*reciprocal (p.coeff j) := by
      rw [show w*j=j*w by ring,cancel_pow _ _ (by omega)]
    _ = _ := by ring

/-- Exact padded resultant transformation under the polynomial infinity
charts. Using the declared degree caps accommodates a drop in actual
ordinate degree in either chart. -/
theorem infinity_resultant (f h : BiPoly K) (w W H m n D : ℕ)
    (fW : WeightedCap w W f) (hW : WeightedCap w H h)
    (degree : (resultant f h m n).natDegree≤D)
    (balance : W*n+H*m=D+w*(m*n)) :
    resultant (infinityChart w W f) (infinityChart w H h) m n=
      reflect D (resultant f h m n) := by
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [←resultant_map_map,infinity_mapped f w W fW,infinity_mapped h w H hW,
    resultant_C_mul_left,resultant_C_mul_right,
    resultant_scale_variable _ _ m n _ (pow_ne_zero _ inverse_ne),
    resultant_map_map,loc_reflect _ _ degree]
  simp only [←pow_mul,←mul_assoc,←pow_add]
  rw [show w*m*n=w*(m*n) by ring,balance,cancel_pow _ _ (by omega)]
  simp only [Nat.add_sub_cancel]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
