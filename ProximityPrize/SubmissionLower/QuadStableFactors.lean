import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 14000
set_option linter.all false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular

open Polynomial

variable{K:Type} [Field K]

/-- A rational function integral over its field of constants is constant. -/
theorem ratfunc_integral_constant{z:RatFunc K}(hz:IsIntegral K z):
  ∃c:K,RatFunc.C c=z:=by
 have hz':IsIntegral K[X] z:=hz.tower_top
 obtain⟨q,hq⟩:=IsIntegrallyClosed.isIntegral_iff.mp hz'
 have hqi:IsIntegral K q:=isIntegral_algebraMap_iff.mp (hq.symm ▸ hz)
 have hqd:q.natDegree=0:=by
  by_contra hn
  have hq₀:q≠0:=fun h=>hn (by simp[h])
  exact q.transcendental hn (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hq₀))
   hqi.isAlgebraic
 refine⟨q.coeff 0,?_⟩
 rwa[eq_C_of_natDegree_eq_zero hqd,RatFunc.algebraMap_C] at hq

/-- A normalized factor of a fixed polynomial does not acquire dependence
on an independent rational parameter. -/
theorem ratfunc_monic_factor{P:K[X]}(hP:P≠0){Q:(RatFunc K)[X]}
  (hQ:Q.Monic)(hdiv:Q∣P.map RatFunc.C):
  ∃A:K[X],A.Monic∧A∣P∧A.map RatFunc.C=Q:=by
 let F:=P*C P.leadingCoeff⁻¹
 have hf:F.Monic:=monic_mul_leadingCoeff_inv hP
 have hd:Q∣F.map (algebraMap K (RatFunc K)):=by
  change Q∣(P*C P.leadingCoeff⁻¹).map RatFunc.C
  rw[Polynomial.map_mul]
  exact dvd_mul_of_dvd_left hdiv _
 have hRange (i:ℕ):Q.coeff i∈Set.range (RatFunc.C:K →+* RatFunc K):=by
  have hi:IsIntegral K (Q.coeff i):=isIntegral_coeff_of_dvd F Q hf hQ hd i
  exact ratfunc_integral_constant hi
 have hq:Q∈lifts (RatFunc.C:K →+* RatFunc K):=
  (lifts_iff_coeff_lifts Q).mpr hRange
 obtain⟨A,ha⟩:=(mem_lifts Q).mp hq
 have hC:Function.Injective (RatFunc.C:K →+* RatFunc K):=
  FaithfulSMul.algebraMap_injective K (RatFunc K)
 have hm:A.Monic:=monic_of_injective hC (by rwa[ha])
 have hd':A.map RatFunc.C∣P.map RatFunc.C:=by rwa[ha]
 exact⟨A,hm,(map_dvd_map RatFunc.C hC hm).mp hd',ha⟩

/-- Polynomial factors whose product is independent of a rational parameter
are fixed up to reciprocal scalar factors. -/
theorem ratfunc_fixed_product{P:K[X]}(hP:P≠0){A B:(RatFunc K)[X]}
  (hAB:A*B=P.map RatFunc.C):
  ∃U V:K[X], ∃c:RatFunc K,U.Monic∧c≠0∧U*V=P ∧
   A=U.map RatFunc.C*C c∧B=V.map RatFunc.C*C c⁻¹:=by
 have hn:A*B≠0:=by rw[hAB];exact Polynomial.map_ne_zero hP
 have ha:A≠0:=left_ne_zero_of_mul hn
 let c:=A.leadingCoeff
 have hc:c≠0:=leadingCoeff_ne_zero.mpr ha
 let Q:=A*C c⁻¹
 have hQ:Q.Monic:=monic_mul_leadingCoeff_inv ha
 have hca:Q*C c=A:=by
  dsimp only[Q]
  rw[mul_assoc,←C_mul,inv_mul_cancel₀ hc,C_1,mul_one]
 obtain⟨U,hU,⟨V,hV⟩,he⟩:=ratfunc_monic_factor hP hQ
  ⟨C c*B,by rw[←mul_assoc,hca];exact hAB.symm⟩
 have hA:A=U.map RatFunc.C*C c:=by rwa[he,eq_comm]
 have hB:C c*B=V.map RatFunc.C:=by
  apply mul_left_cancel₀ ((hU.map RatFunc.C).ne_zero)
  calc
   _=A*B:=by rw[hA,mul_assoc]
   _=_:=by rw[hAB,hV,Polynomial.map_mul]
 refine⟨U,V,c,hU,hc,hV.symm,hA,?_⟩
 calc
  B=C c⁻¹*(C c*B):=by rw[←mul_assoc,←C_mul,inv_mul_cancel₀ hc,C_1,one_mul]
  _=V.map RatFunc.C*C c⁻¹:=by rw[hB,mul_comm]

end Aster71.Plane.QuadTaylor.Singular
