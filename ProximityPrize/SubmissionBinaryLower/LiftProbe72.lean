import ProximityPrize.SubmissionBinaryLower.LevelBalance71
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {B:ℕ}
-- A low degree identity on all the joint jets extends coefficient by
-- coefficient to the entire line. Otherwise a single coefficient
-- already gives a witness with multiplicity one.
theorem probe (no:¬Cut S B) (W:F[X][X]) (wd:W.natDegree≤B)
 (zero:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    see σ x y W=0) (i:ℕ):
 (Polynomial.X:F[X])^S.ℓ∣W.coeff i:=by
 apply X_pow_dvd_iff.mpr
 intro k hk
 let T:F[X]:=∑ j∈Finset.range (B+1),C ((W.coeff j).coeff k)*Polynomial.X^j
 have deg:T.natDegree≤B:=by
  unfold T
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))
 have tn:T=0:=by
  by_contra ne
  apply no
  refine ⟨1,by decide,T,ne,by omega,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  let I:=Ideal.span ({((Polynomial.X:R[X])^S.ℓ)}:Set R[X])
  let A:=R[X] ⧸ I
  let q:R[X] →+* A:=Ideal.Quotient.mk I
  let z:R →+* A:=q.comp C
  let τ:F →+* A:=z.comp σ
  let V:R[X]:=∑ j∈Finset.range (B+1), (W.coeff j).map σ*C (x^j)
  have div:(Polynomial.X:R[X])^S.ℓ∣V:=by
   rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
   change q V=0
   rcases subsingleton_or_nontrivial A with hs|ht
   ·exact Subsingleton.elim _ _
   letI:Nontrivial A:=ht
   letI:CharP A 2:=charP_of_injective_ringHom τ.injective 2
   have ny:(q Polynomial.X)^S.ℓ=0:=by
    rw[←map_pow];exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
   have ev (p:F[X]):p.eval₂ τ (z x)=z (p.eval₂ σ x):=by
    have e:eval₂RingHom τ (z x)=z.comp (eval₂RingHom σ x):=by ext <;> simp[τ]
    exact DFunLike.congr_fun e p
   have main:=zero A τ (z x) (q Polynomial.X) ny
     (by rw[ev,hJ,map_zero]) (by rw[ev,hU,map_zero]) (by rw[ev];exact he.map z)
   have inn:eval₂RingHom τ (q Polynomial.X)=q.comp (mapRingHom σ):=by
    ext <;> simp[τ,z]
   have form:W=∑ j∈Finset.range (B+1),C (W.coeff j)*Polynomial.X^j:=
    by simpa only [C_mul_X_pow_eq_monomial] using (as_sum_range' W (B+1) (Nat.lt_succ_of_le wd))
   rw[form] at main
   unfold V
   rw[map_sum] at main ⊢
   apply Eq.trans _ main
   refine Finset.sum_congr rfl fun j _=>?_
   rw[map_mul,map_mul,map_pow (see _ _ _),see_eval,see_X]
   change _=eval₂RingHom τ (q Polynomial.X) _*_
   rw[inn]
   simp [z]
  have co:=X_pow_dvd_iff.mp div k hk
  simp only [V,finsetSum_coeff,coeff_mul_C,coeff_map] at co
  simpa [T] using co
 by_cases e:i≤B
 ·have t:=congrArg (fun p:F[X]=>p.coeff i) tn
  simpa [T,finsetSum_coeff,coeff_C_mul_X_pow,Finset.mem_range,e] using t
 rw[coeff_eq_zero_of_natDegree_lt (show W.natDegree < i by omega),coeff_zero]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
