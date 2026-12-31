import ProximityPrize.SubmissionLower.LegacyPart039
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.DedekindDomain.Factorization
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BezoutianSpan7000
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
section KoszulSyzygy
variable{R:Type*} [CommRing R]
def zeroAtVar(i:Fin 3)(p:MvPolynomial (Fin 3) R):MvPolynomial (Fin 3) R:=
 ∑α∈p.support.filter (fun α=>α i=0),monomial α (p.coeff α)
def divVar(i:Fin 3)(p:MvPolynomial (Fin 3) R):MvPolynomial (Fin 3) R:=
 ∑α∈p.support.filter (fun α=>α i≠0),
  monomial (α-Finsupp.single i 1) (p.coeff α)
lemma coeff_zeroAtVar(i:Fin 3)(p:MvPolynomial (Fin 3) R)(α:Fin 3 →₀ ℕ):
  (zeroAtVar i p).coeff α=if α i=0 then p.coeff α else 0:=by
 unfold zeroAtVar
 rw[coeff_sum]
 simp_rw [coeff_monomial]
 by_cases hα:α i=0
 · rw[ite_eq_left hα]
   by_cases hmem:α∈p.support
   · rw[Finset.sum_eq_single α]
     · simp
     · intro β _ hβα;exact ite_eq_right hβα
     · intro hnot;exact absurd (Finset.mem_filter.mpr ⟨hmem,hα⟩) hnot
   · rw[Finset.sum_eq_zero]
     · exact(notMem_support_iff.mp hmem).symm
     · intro β hβ
       have hβα:β≠α:=fun h=>hmem (h ▸ (Finset.mem_filter.mp hβ).1)
       exact ite_eq_right hβα
 · rw[ite_eq_right hα]
   refine Finset.sum_eq_zero fun β hβ=> ?_
   have hβα:β≠α:=fun h=>hα (h ▸ (Finset.mem_filter.mp hβ).2)
   exact ite_eq_right hβα
lemma coeff_X_mul_divVar(i:Fin 3)(p:MvPolynomial (Fin 3) R)(α:Fin 3 →₀ ℕ):
  (X i*divVar i p).coeff α=if α i=0 then 0 else p.coeff α:=by
 unfold divVar
 rw[Finset.mul_sum,coeff_sum]
 have hterm:∀β:Fin 3 →₀ ℕ,
   (X i*monomial (β-Finsupp.single i 1) (p.coeff β)).coeff α =
    if Finsupp.single i 1+(β-Finsupp.single i 1)=α then p.coeff β else 0:=fun β=>by
  rw[ X,monomial_mul_monomial,one_mul,coeff_monomial]
 simp_rw [hterm]
 by_cases hα:α i=0
 · rw[ite_eq_left hα]
   refine Finset.sum_eq_zero fun β _=> ?_
   refine ite_eq_right fun heq=> ?_
   have hi:=DFunLike.congr_fun heq i
   simp[hα] at hi
 · rw[ite_eq_right hα]
   have hadd:∀β∈p.support.filter (fun β=>β i≠0),
     Finsupp.single i 1+(β-Finsupp.single i 1)=β:=fun β hβ=>by
    have hβi:1≤β i:=Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hβ).2
    ext j
    by_cases hj:j=i
    · subst hj;simp;omega
    · simp[hj]
   rw[Finset.sum_congr rfl fun β hβ=>by rw[hadd β hβ]]
   by_cases hmem:α∈p.support
   · rw[Finset.sum_eq_single α]
     · simp
     · intro β _ hβα;exact ite_eq_right hβα
     · intro hnot;exact absurd (Finset.mem_filter.mpr ⟨hmem,hα⟩) hnot
   · rw[Finset.sum_eq_zero]
     · exact(notMem_support_iff.mp hmem).symm
     · intro β hβ
       have hβα:β≠α:=fun h=>hmem (h ▸ (Finset.mem_filter.mp hβ).1)
       exact ite_eq_right hβα
lemma eq_zeroAtVar_add_X_mul_divVar(i:Fin 3)(p:MvPolynomial (Fin 3) R):
  p=zeroAtVar i p+X i*divVar i p:=by
 ext α
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_zeroAtVar,coeff_X_mul_divVar]
 split_ifs<;>simp
lemma coeff_X_mul_eq_zero_of_zero(i:Fin 3)(q:MvPolynomial (Fin 3) R)
  {α:Fin 3 →₀ ℕ}(hα:α i=0):
  (X i*q).coeff α=0:=by
 rw[ X,coeff_monomial_mul']
 refine ite_eq_right fun hle=> ?_
 have:=hle i
 simp[hα] at this
lemma coeff_mul_X_eq_zero_of_zero(i:Fin 3)(q:MvPolynomial (Fin 3) R)
  {α:Fin 3 →₀ ℕ}(hα:α i=0):
  (q*X i).coeff α=0:=by
 rw[mul_comm];exact coeff_X_mul_eq_zero_of_zero i q hα
lemma coeff_mul_X_add_single(i:Fin 3)(q:MvPolynomial (Fin 3) R)(α:Fin 3 →₀ ℕ):
  (q*X i).coeff (α+Finsupp.single i 1)=q.coeff α:=by
 rw[ X,coeff_mul_monomial,mul_one]
lemma koszul_syzygy_X[IsDomain R](e₀ e₁ e₂:MvPolynomial (Fin 3) R)
  (he:e₀*X 0+e₁*X 1+e₂*X 2=0):
  ∃u₀ u₁ u₂:MvPolynomial (Fin 3) R,
   e₀=u₁*X 2-u₂*X 1 ∧
   e₁=u₂*X 0-u₀*X 2 ∧
   e₂=u₀*X 1-u₁*X 0:=by
 let e₀₀:=zeroAtVar 2 e₀
 let q₀:=divVar 2 e₀
 let e₁₀:=zeroAtVar 2 e₁
 let q₁:=divVar 2 e₁
 have he₀:e₀=e₀₀+X 2*q₀:=eq_zeroAtVar_add_X_mul_divVar 2 e₀
 have he₁:e₁=e₁₀+X 2*q₁:=eq_zeroAtVar_add_X_mul_divVar 2 e₁
 have h2:e₀₀*X 0+e₁₀*X 1=0:=by
  ext α
  by_cases hα2:α 2=0
  · have h0:=congr_arg (fun p:MvPolynomial (Fin 3) R=>p.coeff α) he
    rw[he₀,he₁] at h0
    have hrew:(e₀₀+X 2*q₀)*X 0+(e₁₀+X 2*q₁)*X 1+e₂*X 2 =
      (e₀₀*X 0+e₁₀*X 1)+X 2*(q₀*X 0+q₁*X 1+e₂):=by ring
    rw[hrew,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
     coeff_X_mul_eq_zero_of_zero 2 _ hα2,add_zero] at h0
    simpa using h0
  · rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_zero,
     Finsupp.zero_apply]
    have h0a:(e₀₀*X 0).coeff α=0:=by
     rw[ X,coeff_mul_monomial']
     split_ifs with hle
     · rw[coeff_zeroAtVar]
       have hsub:((α-Finsupp.single (0:Fin 3) 1:Fin 3 →₀ ℕ)) 2≠0:=by simpa using hα2
       rw[ite_eq_right hsub,zero_mul]
     · rfl
    have h1a:(e₁₀*X 1).coeff α=0:=by
     rw[ X,coeff_mul_monomial']
     split_ifs with hle
     · rw[coeff_zeroAtVar]
       have hsub:((α-Finsupp.single (1:Fin 3) 1:Fin 3 →₀ ℕ)) 2≠0:=by simpa using hα2
       rw[ite_eq_right hsub,zero_mul]
     · rfl
    rw[h0a,h1a,add_zero]
 have he₀₀_zero1:zeroAtVar 1 e₀₀=0:=by
  ext α
  rw[coeff_zeroAtVar,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split_ifs with hα1
  · have hc:=congr_arg (fun p:MvPolynomial (Fin 3) R=>p.coeff (α+Finsupp.single 0 1)) h2
    rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_mul_X_add_single,
     AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hc
    have h1z:(e₁₀*X 1).coeff (α+Finsupp.single 0 1)=0:=
     coeff_mul_X_eq_zero_of_zero 1 e₁₀ (by simp[hα1])
    rw[h1z,add_zero] at hc
    exact hc
  · rfl
 let r:=divVar 1 e₀₀
 have he₀₀_eq:e₀₀=X 1*r:=by
  have h:=eq_zeroAtVar_add_X_mul_divVar 1 e₀₀
  rw[he₀₀_zero1,zero_add] at h
  exact h
 have hX1_ne:(X (1:Fin 3):MvPolynomial (Fin 3) R)≠0:=MvPolynomial.X_ne_zero 1
 have hX2_ne:(X (2:Fin 3):MvPolynomial (Fin 3) R)≠0:=MvPolynomial.X_ne_zero 2
 have he₁₀_eq:e₁₀= -r*X 0:=by
  have h1:X 1*(r*X 0+e₁₀)=0:=by
   calc X 1*(r*X 0+e₁₀)=(X 1*r)*X 0+e₁₀*X 1:=by ring
    _=e₀₀*X 0+e₁₀*X 1:=by rw[←he₀₀_eq]
    _=0:=h2
  have h0:=(mul_eq_zero.mp h1).resolve_left hX1_ne
  have h3:e₁₀= -(r*X 0):=eq_neg_of_add_eq_zero_right h0
  rw[h3];ring
 have he₂_eq:e₂= -q₀*X 0-q₁*X 1:=by
  have h1:X 2*(q₀*X 0+q₁*X 1+e₂)=0:=by
   have hrew:(e₀₀+X 2*q₀)*X 0+(e₁₀+X 2*q₁)*X 1+e₂*X 2 =
     (e₀₀*X 0+e₁₀*X 1)+X 2*(q₀*X 0+q₁*X 1+e₂):=by ring
   rw[he₀,he₁] at he
   rw[hrew,h2,zero_add] at he
   exact he
  have h0:=(mul_eq_zero.mp h1).resolve_left hX2_ne
  have h3:e₂= -(q₀*X 0+q₁*X 1):=eq_neg_of_add_eq_zero_right h0
  rw[h3];ring
 refine⟨-q₁,q₀, -r, ?_, ?_, ?_⟩
 · rw[he₀,he₀₀_eq];ring
 · rw[he₁,he₁₀_eq];ring
 · rw[he₂_eq];ring
def translateEquiv(a:Fin 3→R):MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R:=
 AlgEquiv.ofAlgHom
  (aeval (fun i=>X i+C (a i)))
  (aeval (fun i=>X i-C (a i)))
  (algHom_ext fun i=>by simp)
  (algHom_ext fun i=>by simp)
lemma translateEquiv_X(a:Fin 3→R)(i:Fin 3):
  translateEquiv a (X i)=X i+C (a i):=by
 simp[translateEquiv]
lemma translateEquiv_symm_X(a:Fin 3→R)(i:Fin 3):
  (translateEquiv a).symm (X i)=X i-C (a i):=by
 simp[translateEquiv]
lemma translateEquiv_X_sub_C(a:Fin 3→R)(i:Fin 3):
  translateEquiv a (X i-C (a i))=X i:=by
 simp[translateEquiv]
lemma eval_zero_translateEquiv(a:Fin 3→R)(p:MvPolynomial (Fin 3) R):
  eval (0:Fin 3→R) (translateEquiv a p)=eval a p:=by
 induction p using MvPolynomial.induction_on with
 | C r=>simp[translateEquiv]
 | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,map_mul,translateEquiv_X,map_add,eval_X,eval_X,eval_C,
   Pi.zero_apply,zero_add,hp]
lemma koszul_syzygy_shifted[IsDomain R](a:Fin 3→R)(e₀ e₁ e₂:MvPolynomial (Fin 3) R)
  (he:e₀*(X 0-C (a 0))+e₁*(X 1-C (a 1))+e₂*(X 2-C (a 2))=0):
  ∃u₀ u₁ u₂:MvPolynomial (Fin 3) R,
   e₀=u₁*(X 2-C (a 2))-u₂*(X 1-C (a 1)) ∧
   e₁=u₂*(X 0-C (a 0))-u₀*(X 2-C (a 2)) ∧
   e₂=u₀*(X 1-C (a 1))-u₁*(X 0-C (a 0)):=by
 let τ:=translateEquiv a
 have hτ:τ e₀*X 0+τ e₁*X 1+τ e₂*X 2=0:=by
  have h0:=congr_arg τ he
  simp only[map_add,map_mul,map_zero,τ,translateEquiv_X_sub_C] at h0
  exact h0
 obtain⟨v₀,v₁,v₂,h0,h1,h2⟩:=koszul_syzygy_X (τ e₀) (τ e₁) (τ e₂) hτ
 refine⟨τ.symm v₀,τ.symm v₁,τ.symm v₂, ?_, ?_, ?_⟩
 · have:=congr_arg τ.symm h0
   simp only[AlgEquiv.symm_apply_apply,map_sub,map_mul,τ,translateEquiv_symm_X] at this
   exact this
 · have:=congr_arg τ.symm h1
   simp only[AlgEquiv.symm_apply_apply,map_sub,map_mul,τ,translateEquiv_symm_X] at this
   exact this
 · have:=congr_arg τ.symm h2
   simp only[AlgEquiv.symm_apply_apply,map_sub,map_mul,τ,translateEquiv_symm_X] at this
   exact this
lemma det_sub_det_mem_span_of_cross(y:Fin 3→R)
  (M₁ M₂:Matrix (Fin 3) (Fin 3) R)(u:Fin 3→Fin 3→R)
  (h0:∀i,M₁ i 0=M₂ i 0+(u i 1*y 2-u i 2*y 1))
  (h1:∀i,M₁ i 1=M₂ i 1+(u i 2*y 0-u i 0*y 2))
  (h2:∀i,M₁ i 2=M₂ i 2+(u i 0*y 1-u i 1*y 0)):
  M₁.det-M₂.det∈Ideal.span
   ({∑j:Fin 3,M₂ 0 j*y j, ∑j:Fin 3,M₂ 1 j*y j, ∑j:Fin 3,M₂ 2 j*y j}:Set R):=by
 let g0:= ∑j:Fin 3,M₂ 0 j*y j
 let g1:= ∑j:Fin 3,M₂ 1 j*y j
 let g2:= ∑j:Fin 3,M₂ 2 j*y j
 let dot:(Fin 3→R)→(Fin 3→R)→R:=fun a b=>a 0*b 0+a 1*b 1+a 2*b 2
 let det3:(Fin 3→R)→(Fin 3→R)→(Fin 3→R)→R:=fun a b c=>
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)
 let A0:R:= -dot (M₂ 1) (u 2)+dot (M₂ 2) (u 1)+det3 (u 1) (u 2) y
 let A1:R:=dot (M₂ 0) (u 2)-dot (M₂ 2) (u 0)+det3 (u 2) (u 0) y
 let A2:R:= -dot (M₂ 0) (u 1)+dot (M₂ 1) (u 0)+det3 (u 0) (u 1) y
 have hid:M₁.det-M₂.det=A0*g0+A1*g1+A2*g2:=by
  rw[Matrix.det_fin_three M₁,Matrix.det_fin_three M₂]
  simp only[h0,h1,h2,A0,A1,A2,g0,g1,g2,dot,det3,Fin.sum_univ_three]
  ring
 rw[hid]
 have hg0:g0∈Ideal.span ({g0,g1,g2}:Set R):=Ideal.subset_span (by simp)
 have hg1:g1∈Ideal.span ({g0,g1,g2}:Set R):=Ideal.subset_span (by simp)
 have hg2:g2∈Ideal.span ({g0,g1,g2}:Set R):=Ideal.subset_span (by simp)
 exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ A0 hg0) (Ideal.mul_mem_left _ A1 hg1))
  (Ideal.mul_mem_left _ A2 hg2)
lemma det_sub_det_mem_span_of_mulVec_eq[IsDomain R](a:Fin 3→R)
  (M₁ M₂:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R))
  (hEq:∀i:Fin 3,
   ∑j:Fin 3,M₁ i j*(X j-C (a j))= ∑j:Fin 3,M₂ i j*(X j-C (a j))):
  M₁.det-M₂.det∈Ideal.span
   ({∑j:Fin 3,M₂ 0 j*(X j-C (a j)),
    ∑j:Fin 3,M₂ 1 j*(X j-C (a j)),
    ∑j:Fin 3,M₂ 2 j*(X j-C (a j))}:Set (MvPolynomial (Fin 3) R)):=by
 have hrow:∀i:Fin 3, ∃u:Fin 3→MvPolynomial (Fin 3) R,
   M₁ i 0-M₂ i 0=u 1*(X 2-C (a 2))-u 2*(X 1-C (a 1)) ∧
   M₁ i 1-M₂ i 1=u 2*(X 0-C (a 0))-u 0*(X 2-C (a 2)) ∧
   M₁ i 2-M₂ i 2=u 0*(X 1-C (a 1))-u 1*(X 0-C (a 0)):=fun i=>by
  have h0:(M₁ i 0-M₂ i 0)*(X 0-C (a 0))+(M₁ i 1-M₂ i 1)*(X 1-C (a 1)) +
    (M₁ i 2-M₂ i 2)*(X 2-C (a 2))=0:=by
   have hi:=hEq i
   rw[Fin.sum_univ_three,Fin.sum_univ_three] at hi
   linear_combination hi
  obtain⟨u₀,u₁,u₂,h0',h1',h2'⟩:=koszul_syzygy_shifted a _ _ _ h0
  exact⟨![u₀,u₁,u₂],h0',h1',h2'⟩
 choose u hu using hrow
 exact det_sub_det_mem_span_of_cross (fun j=>X j-C (a j)) M₁ M₂ u
  (fun i=>eq_add_of_sub_eq' (hu i).1)
  (fun i=>eq_add_of_sub_eq' (hu i).2.1)
  (fun i=>eq_add_of_sub_eq' (hu i).2.2)
end KoszulSyzygy
section Bezoutian
variable{K:Type*} [CommRing K]
def monomDivDiff(m:Fin 3 →₀ ℕ):Fin 3→MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)
 | 0=> ∑k∈Finset.range (m 0),
   C (X 0^(m 0-1-k)*X 1^(m 1)*X 2^(m 2))*X 0^k
 | 1=> ∑k∈Finset.range (m 1),
   C (X 1^(m 1-1-k)*X 2^(m 2))*(X 0^(m 0)*X 1^k)
 | 2=> ∑k∈Finset.range (m 2),
   C (X 2^(m 2-1-k))*(X 0^(m 0)*X 1^(m 1)*X 2^k)
def divDiff(P:MvPolynomial (Fin 3) K)(j:Fin 3):
  MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K):=
 ∑m∈P.support,C (C (P.coeff m))*monomDivDiff m j
def bezoutian(Q:Fin 3→MvPolynomial (Fin 3) K):
  MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K):=
 Matrix.det (fun i j=>divDiff (Q i) j)
private lemma telescoping_pow{A:Type*} [CommRing A](a b:A)(n:ℕ):
  (a-b) * ∑k∈Finset.range n,a^(n-1-k)*b^k=a^n-b^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul,mul_add]
  have hsplit: ∑k∈Finset.range n,a^(n-k)*b^k =
    a * ∑k∈Finset.range n,a^(n-1-k)*b^k:=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun k hk=> ?_
   have hk_lt:k<n:=Finset.mem_range.mp hk
   have hexp:n-k=(n-1-k)+1:=by omega
   rw[hexp,pow_succ];ring
  rw[hsplit]
  calc (a-b)*(a * ∑k∈Finset.range n,a^(n-1-k)*b^k)+(a-b)*b^n
    = a*((a-b) * ∑k∈Finset.range n,a^(n-1-k)*b^k)+(a-b)*b^n:=by ring
   _=a*(a^n-b^n)+(a-b)*b^n:=by rw[ih]
   _=a^(n+1)-b^(n+1):=by rw[pow_succ,pow_succ];ring
lemma eval_monomDivDiff_identity(m:Fin 3 →₀ ℕ)(b:Fin 3→K):
  ∑j:Fin 3,(X j-C (b j))*eval (fun k=>C (b k)) (monomDivDiff m j) =
   monomial m (1:K)-C (eval b (monomial m 1)):=by
 have hm_eq:(monomial m (1:K):MvPolynomial (Fin 3) K) =
   X 0^(m 0)*X 1^(m 1)*X 2^(m 2):=by
  rw[monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
   Fin.prod_univ_three]
 have hbm_eq:(C (eval b (monomial m (1:K))):MvPolynomial (Fin 3) K) =
   C (b 0)^(m 0)*C (b 1)^(m 1)*C (b 2)^(m 2):=by
  rw[hm_eq];simp[map_mul,map_pow]
 rw[Fin.sum_univ_three,hbm_eq,hm_eq]
 have h0:(X 0-C (b 0))*eval (fun r=>C (b r)) (monomDivDiff m 0) =
   (X 0^(m 0)-C (b 0)^(m 0))*X 1^(m 1)*X 2^(m 2):=by
  have hsum:eval (fun r=>C (b r)) (monomDivDiff m 0) =
    (∑k∈Finset.range (m 0),X 0^(m 0-1-k)*C (b 0)^k)*X 1^(m 1)*X 2^(m 2):=by
   dsimp only[monomDivDiff]
   rw[map_sum,Finset.sum_mul,Finset.sum_mul]
   refine Finset.sum_congr rfl fun k _=> ?_
   simp[map_mul,map_pow];ring
  rw[hsum, ←mul_assoc, ←mul_assoc,telescoping_pow]
 have h1:(X 1-C (b 1))*eval (fun r=>C (b r)) (monomDivDiff m 1) =
   C (b 0)^(m 0)*(X 1^(m 1)-C (b 1)^(m 1))*X 2^(m 2):=by
  have hsum:eval (fun r=>C (b r)) (monomDivDiff m 1) =
    C (b 0)^(m 0)*(∑k∈Finset.range (m 1),X 1^(m 1-1-k)*C (b 1)^k)*X 2^(m 2):=by
   dsimp only[monomDivDiff]
   rw[map_sum,Finset.mul_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun k _=> ?_
   simp[map_mul,map_pow];ring
  rw[hsum]
  calc (X (1:Fin 3)-C (b 1))*(C (b 0)^m 0*(∑k∈Finset.range (m 1),X 1^(m 1-1-k)*C (b 1)^k)*X 2^m 2)
    = C (b 0)^m 0*((X (1:Fin 3)-C (b 1)) * ∑k∈Finset.range (m 1),X 1^(m 1-1-k)*C (b 1)^k)*X 2^m 2:=by ring
   _=C (b 0)^m 0*(X (1:Fin 3)^m 1-C (b 1)^m 1)*X 2^m 2:=by rw[telescoping_pow]
 have h2:(X 2-C (b 2))*eval (fun r=>C (b r)) (monomDivDiff m 2) =
   C (b 0)^(m 0)*C (b 1)^(m 1)*(X 2^(m 2)-C (b 2)^(m 2)):=by
  have hsum:eval (fun r=>C (b r)) (monomDivDiff m 2) =
    C (b 0)^(m 0)*C (b 1)^(m 1)*(∑k∈Finset.range (m 2),X 2^(m 2-1-k)*C (b 2)^k):=by
   dsimp only[monomDivDiff]
   rw[map_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _=> ?_
   simp[map_mul,map_pow];ring
  rw[hsum]
  calc (X (2:Fin 3)-C (b 2))*(C (b 0)^m 0*C (b 1)^m 1 * ∑k∈Finset.range (m 2),X 2^(m 2-1-k)*C (b 2)^k)
    = C (b 0)^m 0*C (b 1)^m 1*((X (2:Fin 3)-C (b 2)) * ∑k∈Finset.range (m 2),X 2^(m 2-1-k)*C (b 2)^k):=by ring
   _=C (b 0)^m 0*C (b 1)^m 1*(X (2:Fin 3)^m 2-C (b 2)^m 2):=by rw[telescoping_pow]
 rw[h0,h1,h2];ring
lemma eval_divDiff_identity(P:MvPolynomial (Fin 3) K)(b:Fin 3→K):
  ∑j:Fin 3,(X j-C (b j))*eval (fun k=>C (b k)) (divDiff P j) =
   P-C (eval b P):=by
 have hlhs: ∑j:Fin 3,(X j-C (b j))*eval (fun k=>C (b k)) (divDiff P j) =
   ∑m∈P.support,C (P.coeff m) *
    ∑j:Fin 3,(X j-C (b j))*eval (fun k=>C (b k)) (monomDivDiff m j):=by
  simp only[divDiff,map_sum,map_mul,eval_C,Finset.mul_sum]
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _=> ?_
  refine Finset.sum_congr rfl fun j _=>by ring
 rw[hlhs]
 simp_rw [eval_monomDivDiff_identity,mul_sub]
 rw[Finset.sum_sub_distrib]
 have h1: ∑m∈P.support,C (P.coeff m)*monomial m (1:K)=P:=by
  conv_rhs=>rw[P.as_sum]
  refine Finset.sum_congr rfl fun m _=>by rw[C_mul_monomial,mul_one]
 have h2:(∑m∈P.support,C (P.coeff m)*C (eval b (monomial m (1:K))):MvPolynomial (Fin 3) K) =
   C (eval b P):=by
  conv_rhs=>rw[P.as_sum]
  rw[map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _=> ?_
  rw[←map_mul]
  congr 1
  rw[eval_monomial,eval_monomial,one_mul]
 rw[h1,h2]
lemma eval_bezoutian(Q:Fin 3→MvPolynomial (Fin 3) K)(b:Fin 3→K):
  eval (fun k=>C (b k)) (bezoutian Q) =
   Matrix.det (fun i j=>eval (fun k=>C (b k)) (divDiff (Q i) j)):=by
 unfold bezoutian
 exact RingHom.map_det (eval (fun k=>C (b k))) _
end Bezoutian
section LocalExtraction
variable{K:Type*} [Field K]
def extractTopCoeff(a:Fin 3→K)(N:ℕ):MvPolynomial (Fin 3) K →ₗ[K] K:=
 (MvPolynomial.lcoeff K
  (Finsupp.single 0 (N-1)+Finsupp.single 1 (N-1)+Finsupp.single 2 (N-1))).comp
  (translateEquiv a).toLinearMap
lemma extractTopCoeff_eq_zero_of_mem_J(a:Fin 3→K){N:ℕ}(hN:1≤N)
  {h:MvPolynomial (Fin 3) K}
  (hh:h∈Ideal.span ({(X 0-C (a 0))^N,(X 1-C (a 1))^N,(X 2-C (a 2))^N}:
   Set (MvPolynomial (Fin 3) K))):
  extractTopCoeff a N h=0:=by
 let topExp:Fin 3 →₀ ℕ:=
  Finsupp.single 0 (N-1)+Finsupp.single 1 (N-1)+Finsupp.single 2 (N-1)
 have htop_lt:∀i:Fin 3,topExp i<N:=fun i=>by
  fin_cases i<;>simp[topExp]<;>omega
 have hgen:∀i:Fin 3, ∀q:MvPolynomial (Fin 3) K,
   extractTopCoeff a N (q*(X i-C (a i))^N)=0:=fun i q=>by
  change (translateEquiv a (q*(X i-C (a i))^N)).coeff topExp=0
  rw[map_mul,map_pow,translateEquiv_X_sub_C,X,monomial_pow,
   coeff_mul_monomial']
  refine ite_eq_right fun hle=> ?_
  have hli:=hle i
  simp[Finsupp.smul_single] at hli
  have:=htop_lt i
  omega
 have hmem_all:∀x∈Ideal.span ({(X 0-C (a 0))^N,(X 1-C (a 1))^N,(X 2-C (a 2))^N}:
   Set (MvPolynomial (Fin 3) K)), ∀r:MvPolynomial (Fin 3) K,
   extractTopCoeff a N (r*x)=0:=by
  intro x hx
  refine Submodule.span_induction
   (p:=fun y _=> ∀r:MvPolynomial (Fin 3) K,extractTopCoeff a N (r*y)=0)
   ?_ (fun r=>by rw[mul_zero,map_zero])
   (fun y z _ _ hy hz r=>by rw[mul_add,map_add,hy r,hz r,add_zero])
   (fun c y _ hy r=>by
    change extractTopCoeff a N (r*(c*y))=0
    rw[←mul_assoc];exact hy (r*c)) hx
  rintro _ (rfl | rfl | rfl) r
  · exact hgen 0 r
  · exact hgen 1 r
  · exact hgen 2 r
 simpa using hmem_all h hh 1
lemma coeff_zero_eq_eval_zero(p:MvPolynomial (Fin 3) K):
  p.coeff 0=eval (0:Fin 3→K) p:=by
 conv_rhs=>rw[p.as_sum]
 rw[map_sum]
 by_cases h0:(0:Fin 3 →₀ ℕ)∈p.support
 · rw[Finset.sum_eq_single (0:Fin 3 →₀ ℕ)]
   · simp
   · intro m _ hm0
     rw[eval_monomial]
     have hex:∃i:Fin 3,m i≠0:=by
      by_contra h;push Not at h
      exact hm0 (Finsupp.ext h)
     obtain⟨i,hi⟩:=hex
     have hprod0:(m.prod fun j k=>(0:Fin 3→K) j^k)=0:=by
      rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
     rw[hprod0,mul_zero]
   · intro hnot;exact absurd h0 hnot
 · rw[notMem_support_iff.mp h0]
   symm
   refine Finset.sum_eq_zero fun m hm=> ?_
   have hm0:m≠0:=fun h=>h0 (h ▸ hm)
   obtain⟨i,hi⟩:∃i:Fin 3,m i≠0:=by
    by_contra h;push Not at h;exact hm0 (Finsupp.ext h)
   rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi),mul_zero]
lemma extractTopCoeff_s_pow_mul(a:Fin 3→K){N:ℕ}(s:MvPolynomial (Fin 3) K):
  extractTopCoeff a N
   (s^3*((X 0-C (a 0))*(X 1-C (a 1))*(X 2-C (a 2)))^(N-1)) =
   (eval a s)^3:=by
 let topExp:Fin 3 →₀ ℕ:=
  Finsupp.single 0 (N-1)+Finsupp.single 1 (N-1)+Finsupp.single 2 (N-1)
 change (translateEquiv a
  (s^3*((X 0-C (a 0))*(X 1-C (a 1))*(X 2-C (a 2)))^(N-1))).coeff topExp=_
 rw[map_mul,map_pow,map_pow,map_mul,map_mul,
  translateEquiv_X_sub_C,translateEquiv_X_sub_C,translateEquiv_X_sub_C]
 have hmon:((X (0:Fin 3)*X 1*X 2:MvPolynomial (Fin 3) K)^(N-1)) =
   monomial topExp (1:K):=by
  rw[mul_pow,mul_pow,X,X,X,monomial_pow,monomial_pow,monomial_pow,
   monomial_mul_monomial,monomial_mul_monomial]
  simp[topExp,Finsupp.smul_single]
 rw[hmon]
 have hcoeff:((translateEquiv a s)^3*monomial topExp (1:K)).coeff (0+topExp) =
   ((translateEquiv a s)^3).coeff 0*1:=coeff_mul_monomial _ _ _ _
 rw[zero_add,mul_one] at hcoeff
 rw[hcoeff,coeff_zero_eq_eval_zero,map_pow,eval_zero_translateEquiv]
lemma det_mem_J_of_ne(a b:Fin 3→K)(hba:b≠a){N:ℕ}
  (A:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K))
  (s:MvPolynomial (Fin 3) K)
  (hEq:∀i:Fin 3, ∑j:Fin 3,A i j*(X j-C (b j))=s*(X i-C (a i))^N):
  A.det∈Ideal.span ({(X 0-C (a 0))^N,(X 1-C (a 1))^N,(X 2-C (a 2))^N}:
   Set (MvPolynomial (Fin 3) K)):=by
 let y:Fin 3→MvPolynomial (Fin 3) K:=fun i=>X i-C (a i)
 let J:Ideal (MvPolynomial (Fin 3) K):=Ideal.span ({y 0^N,y 1^N,y 2^N}:Set _)
 have hy_mem:∀i:Fin 3,y i^N∈J:=fun i=>by
  fin_cases i
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
 have hex:∃k:Fin 3,b k≠a k:=by
  by_contra h;push Not at h;exact hba (funext h)
 obtain⟨k,hk⟩:=hex
 have hdet_mul:A.det*(X k-C (b k))∈J:=by
  have hmul:A.det*(X k-C (b k)) =
    ∑i:Fin 3,(A.adjugate k i*s)*y i^N:=by
   have hadj:∀j:Fin 3,(A.adjugate*A) k j=if k=j then A.det else 0:=fun j=>by
    rw[Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply]
    split_ifs<;>simp
   have h1:A.det*(X k-C (b k)) =
     ∑j:Fin 3,(A.adjugate*A) k j*(X j-C (b j)):=by
    simp_rw [hadj]
    rw[Finset.sum_eq_single k]
    · simp
    · intro j _ hjk;simp[hjk.symm]
    · intro hnot;exact absurd (Finset.mem_univ k) hnot
   rw[h1]
   simp_rw [Matrix.mul_apply,Finset.sum_mul]
   rw[Finset.sum_comm]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[mul_assoc, ←hEq i,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=>by ring
  rw[hmul]
  exact Ideal.sum_mem J fun i _=>Ideal.mul_mem_left J (A.adjugate k i*s) (hy_mem i)
 let c:K:=a k-b k
 have hc:c≠0:=sub_ne_zero.mpr hk.symm
 have hshift:X k-C (b k)=y k+C c:=by
  dsimp only[y,c];rw[map_sub];ring
 rw[hshift] at hdet_mul
 let u:MvPolynomial (Fin 3) K:=
  C c⁻¹ * ∑m∈Finset.range N,(1:MvPolynomial (Fin 3) K)^(N-1-m)*(-C c⁻¹*y k)^m
 have hu_mul:(y k+C c)*u=1-(-C c⁻¹*y k)^N:=by
  have h1:(y k+C c)*C c⁻¹=1-(-C c⁻¹*y k):=by
   rw[add_mul, ←map_mul,mul_inv_cancel₀ hc,map_one];ring
  dsimp only[u]
  rw[←mul_assoc,h1,telescoping_pow (1:MvPolynomial (Fin 3) K) (-C c⁻¹*y k) N,one_pow]
 have hdet_eq:A.det=(A.det*(y k+C c))*u+(A.det*(-C c⁻¹)^N)*y k^N:=by
  calc A.det=A.det*(1-(-C c⁻¹*y k)^N)+A.det*(-C c⁻¹*y k)^N:=by ring
   _=A.det*((y k+C c)*u)+A.det*((-C c⁻¹)^N*y k^N):=by rw[hu_mul,mul_pow]
   _=(A.det*(y k+C c))*u+(A.det*(-C c⁻¹)^N)*y k^N:=by ring
 rw[hdet_eq]
 exact Ideal.add_mem J (Ideal.mul_mem_right u J hdet_mul)
  (Ideal.mul_mem_left J (A.det*(-C c⁻¹)^N) (hy_mem k))
private lemma mem_span_triple_iff{A:Type*} [CommRing A](q₀ q₁ q₂ x:A):
  x∈Ideal.span ({q₀,q₁,q₂}:Set A)↔ ∃c₀ c₁ c₂:A,x=c₀*q₀+c₁*q₁+c₂*q₂:=by
 constructor
 · intro hx
   rw[Ideal.mem_span_insert] at hx
   obtain⟨c₀,y,hy,rfl⟩:=hx
   rw[Ideal.mem_span_insert] at hy
   obtain⟨c₁,z,hz,rfl⟩:=hy
   rw[Ideal.mem_span_singleton] at hz
   obtain⟨c₂,rfl⟩:=hz
   exact⟨c₀,c₁,c₂,by ring⟩
 · rintro ⟨c₀,c₁,c₂,rfl⟩
   exact Ideal.add_mem _
    (Ideal.add_mem _
     (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
     (Ideal.mul_mem_left _ c₁ (Ideal.subset_span (by simp))))
    (Ideal.mul_mem_left _ c₂ (Ideal.subset_span (by simp)))
lemma minimal_prime_local_power(Q:Fin 3→MvPolynomial (Fin 3) K)(a:Fin 3→K)
  (hmin:(Ideal.span ({Q 0,Q 1,Q 2}:Set (MvPolynomial (Fin 3) K))).IsMinimalPrime
   (RingHom.ker (eval a))):
  ∃(N:ℕ) (s:MvPolynomial (Fin 3) K)
   (C_mat:Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)),
   1≤N∧eval a s≠0 ∧
   ∀i:Fin 3,s*(X i-C (a i))^N= ∑l:Fin 3,C_mat i l*Q l:=by
 let R:=MvPolynomial (Fin 3) K
 let I:Ideal R:=Ideal.span ({Q 0,Q 1,Q 2}:Set R)
 let M:Ideal R:=RingHom.ker (eval a)
 have hM_max:M.IsMaximal:=by
  have hsurj:Function.Surjective (eval a:R →+* K):=fun c=>⟨C c,eval_C c⟩
  exact RingHom.ker_isMaximal_of_surjective (eval a) hsurj
 have:M.IsPrime:=hM_max.isPrime
 let R_M:=Localization.AtPrime M
 let ι:R →+* R_M:=algebraMap R R_M
 let I_M:Ideal R_M:=I.map ι
 let M_M:Ideal R_M:=M.map ι
 have hrad:M_M≤I_M.radical:=by
  rw[Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hIP,hP_prime⟩=> ?_
  have hP_comap_prime:(P.comap ι).IsPrime:=Ideal.IsPrime.comap ι
  have hI_le:I≤P.comap ι:=(Ideal.map_le_iff_le_comap.mp hIP)
  have hP_le_M:P.comap ι≤M:=by
   intro x hx
   by_contra hxM
   have hunit:IsUnit (ι x):=IsLocalization.map_units R_M (⟨x,hxM⟩:M.primeCompl)
   exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hx hunit)
  have hM_le:M≤P.comap ι:=hmin.2 ⟨hP_comap_prime,hI_le⟩ hP_le_M
  exact Ideal.map_le_iff_le_comap.mpr hM_le
 have hpow:∀i:Fin 3, ∃(n:ℕ) (t:R),eval a t≠0∧t*(X i-C (a i))^n∈I:=by
  intro i
  have hxi_M:X i-C (a i)∈M:=by
   rw[RingHom.mem_ker,map_sub,eval_X,eval_C,sub_self]
  have hrad_i:ι (X i-C (a i))∈I_M.radical:=hrad (Ideal.mem_map_of_mem ι hxi_M)
  obtain⟨n,hn⟩:=hrad_i
  rw[←map_pow] at hn
  rw[IsLocalization.mem_map_algebraMap_iff M.primeCompl R_M] at hn
  obtain⟨⟨⟨y,hyI⟩,⟨t,htM⟩⟩,hty⟩:=hn
  have hinj:Function.Injective ι:=
   IsLocalization.injective R_M (M:=M.primeCompl) (fun x hx=>mem_nonZeroDivisors_of_ne_zero
    (fun h0=>hx (h0 ▸ M.zero_mem)))
  have hteq:t*(X i-C (a i))^n=y:=hinj (by
   rw[map_mul,mul_comm];exact hty)
  refine⟨n,t, ?_,hteq ▸ hyI⟩
  intro h0;exact htM (RingHom.mem_ker.mpr h0)
 choose n t ht_ne ht_mem using hpow
 let N:ℕ:=max 1 (max (n 0) (max (n 1) (n 2)))
 let s:R:=t 0*t 1*t 2
 have hs_ne:eval a s≠0:=by
  simp only[s,map_mul]
  exact mul_ne_zero (mul_ne_zero (ht_ne 0) (ht_ne 1)) (ht_ne 2)
 have hmem_I:∀i:Fin 3,s*(X i-C (a i))^N∈I:=fun i=>by
  have hni:n i≤N:=by
   fin_cases i
   · exact(le_max_left _ _).trans (le_max_right _ _)
   · exact((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
   · exact((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hpow_dvd:(X i-C (a i))^n i∣(X i-C (a i))^N:=pow_dvd_pow _ hni
  have ht_dvd:t i∣s:=by
   fin_cases i
   · change t 0∣t 0*t 1*t 2;exact⟨t 1*t 2,by ring⟩
   · change t 1∣t 0*t 1*t 2;exact⟨t 0*t 2,by ring⟩
   · change t 2∣t 0*t 1*t 2;exact⟨t 0*t 1,by ring⟩
  obtain⟨u,hu⟩:=ht_dvd
  obtain⟨v,hv⟩:=hpow_dvd
  have heq:s*(X i-C (a i))^N=(u*v)*(t i*(X i-C (a i))^n i):=by
   rw[hu,hv];ring
  rw[heq]
  exact Ideal.mul_mem_left I (u*v) (ht_mem i)
 have hex_row:∀i:Fin 3, ∃c:Fin 3→R,
   s*(X i-C (a i))^N= ∑l:Fin 3,c l*Q l:=fun i=>by
  obtain⟨c₀,c₁,c₂,hci⟩:=(mem_span_triple_iff (Q 0) (Q 1) (Q 2) _).mp (hmem_I i)
  exact⟨![c₀,c₁,c₂],by rw[Fin.sum_univ_three];exact hci⟩
 choose C_mat hC_mat using hex_row
 exact⟨N,s,C_mat,le_max_left 1 _,hs_ne,hC_mat⟩
end LocalExtraction
section MainTheorem
lemma exists_algHom_decomp{E A:Type*} [Field E][Field A][Algebra E A]
  [FiniteDimensional E A][Algebra.IsSeparable E A]:
  let K:=AlgebraicClosure E
  let d:=Module.finrank E A
  ∃σ:Fin d→(A →ₐ[E] K),
   Function.Injective σ ∧
   ∀ℓ:A →ₗ[E] E, ∃c:Fin d→K,
    ∀x:A,algebraMap E K (ℓ x)= ∑i:Fin d,c i*σ i x:=by
 intro K d
 obtain⟨α,hα⟩:=Field.exists_primitive_element E A
 let bα:=IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=E) α)
 let eTop:IntermediateField.adjoin E ({α}:Set A) ≃ₐ[E] A:=
  (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
 let pb:PowerBasis E A:=bα.map eTop
 have hpb_dim:pb.dim=d:=pb.finrank.symm
 let p:Polynomial E:=minpoly E pb.gen
 have hp_sep:p.Separable:=Algebra.IsSeparable.isSeparable E pb.gen
 have hp_deg:p.natDegree=d:=by
  rw[pb.natDegree_minpoly,hpb_dim]
 let pK:Polynomial K:=p.map (algebraMap E K)
 have hpK_splits:pK.Splits:=IsAlgClosed.splits pK
 have hpK_sep:pK.Separable:=hp_sep.map
 have hpK_deg:pK.natDegree=d:=by
  rw[Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective,hp_deg]
 have hpK_nodup:pK.roots.Nodup:=Polynomial.nodup_roots hpK_sep
 have hpK_card:pK.roots.toFinset.card=d:=by
  rw[Multiset.toFinset_card_of_nodup hpK_nodup,hpK_splits.natDegree_eq_card_roots.symm,hpK_deg]
 let eRoot:Fin d ≃ pK.roots.toFinset:=
  (Fintype.equivFinOfCardEq (by simp[hpK_card])).symm
 let r:Fin d→K:=fun i=>(eRoot i).1
 have hr_inj:Function.Injective r:=fun i j hij=>
  eRoot.injective (Subtype.ext hij)
 have hr_root:∀i:Fin d,Polynomial.aeval (r i) p=0:=fun i=>by
  have hmem:r i∈pK.roots:=Multiset.mem_toFinset.mp (eRoot i).2
  have h0:pK.IsRoot (r i):=Polynomial.isRoot_of_mem_roots hmem
  rwa[Polynomial.IsRoot,Polynomial.eval_map_algebraMap] at h0
 let σ:Fin d→(A →ₐ[E] K):=fun i=>pb.lift (r i) (hr_root i)
 have hσ_gen:∀i:Fin d,σ i pb.gen=r i:=fun i=>pb.lift_gen (r i) (hr_root i)
 have hσ_inj:Function.Injective σ:=fun i j hij=>
  hr_inj (by rw[←hσ_gen i, ←hσ_gen j,hij])
 have hli:LinearIndependent K (fun i:Fin d=>(σ i).toLinearMap):=
  (linearIndependent_algHom_toLinearMap E A K).comp σ hσ_inj

 let evEquiv:(A →ₗ[E] K) ≃ₗ[K] (Fin pb.dim→K):=
  { toFun:=fun f j=>f (pb.basis j)
    invFun:=fun v=>pb.basis.constr E v
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl
    left_inv:=fun f=>pb.basis.ext fun j=>by
     change (pb.basis.constr E (fun k=>f (pb.basis k))) (pb.basis j)=f (pb.basis j)
     rw[Module.Basis.constr_basis]
    right_inv:=fun v=>funext fun j=>by
     change (pb.basis.constr E v) (pb.basis j)=v j
     rw[Module.Basis.constr_basis] }
 have hfinrank:Module.finrank K (A →ₗ[E] K)=Fintype.card (Fin d):=by
  rw[evEquiv.finrank_eq,Module.finrank_fin_fun,Fintype.card_fin,hpb_dim]
 have:FiniteDimensional K (A →ₗ[E] K):=evEquiv.symm.finiteDimensional
 have:Nonempty (Fin d):=⟨⟨0,Module.finrank_pos⟩⟩
 have hspan:Submodule.span K (Set.range (fun i:Fin d=>(σ i).toLinearMap))= ⊤ :=
  hli.span_eq_top_of_card_eq_finrank hfinrank.symm
 refine⟨σ,hσ_inj,fun ℓ=> ?_⟩
 let ℓK:A →ₗ[E] K:=(Algebra.linearMap E K).comp ℓ
 have hmem:ℓK∈Submodule.span K (Set.range (fun i:Fin d=>(σ i).toLinearMap)):=by
  rw[hspan];trivial
 obtain⟨c,hc⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
 refine⟨fun i=>c i,fun x=> ?_⟩
 have hx:=LinearMap.congr_fun hc.symm x
 simpa[ℓK,Finsupp.sum_fintype,LinearMap.smul_apply,smul_eq_mul] using hx
lemma isMinimalPrime_eval_ker_of_isMinimalPrime{E:Type*} [Field E]
  (m:Ideal (MvPolynomial (Fin 3) E)) [m.IsMaximal]
  (P:Fin 3→MvPolynomial (Fin 3) E)
  (hmin:(Ideal.span ({P 0,P 1,P 2}:Set (MvPolynomial (Fin 3) E))).IsMinimalPrime m)
  (σ:(MvPolynomial (Fin 3) E ⧸ m) →ₐ[E] AlgebraicClosure E):
  let K:=AlgebraicClosure E
  let φ:MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) K:=MvPolynomial.map (algebraMap E K)
  let a:Fin 3→K:=fun j=>σ (Ideal.Quotient.mk m (X j))
  (Ideal.span ({φ (P 0),φ (P 1),φ (P 2)}:Set (MvPolynomial (Fin 3) K))).IsMinimalPrime
   (RingHom.ker (eval a)):=by
 intro K φ a
 let R_E:=MvPolynomial (Fin 3) E
 let R_K:=MvPolynomial (Fin 3) K
 let I:Ideal R_E:=Ideal.span ({P 0,P 1,P 2}:Set R_E)
 let I_K:Ideal R_K:=Ideal.span ({φ (P 0),φ (P 1),φ (P 2)}:Set R_K)
 let M:Ideal R_K:=RingHom.ker (eval a)
 have heval_φ:∀f:R_E,eval a (φ f)=σ (Ideal.Quotient.mk m f):=fun f=>by
  induction f using MvPolynomial.induction_on with
  | C c=>
   rw[map_C,eval_C]
   change algebraMap E K c=σ (algebraMap E (R_E ⧸ m) c)
   rw[σ.commutes]
  | add f g hf hg=>simp[map_add,hf,hg]
  | mul_X f i hf=>simp[map_mul,φ,map_X,eval_X,a,hf]
 have hM_comap:M.comap φ=m:=by
  ext f
  rw[Ideal.mem_comap,RingHom.mem_ker,heval_φ]
  let:Field (R_E ⧸ m):=Ideal.Quotient.field m
  rw[map_eq_zero_iff σ σ.injective,Ideal.Quotient.eq_zero_iff_mem]
 have hM_max:M.IsMaximal:=
  RingHom.ker_isMaximal_of_surjective (eval a) (fun c=>⟨C c,eval_C c⟩)
 have hI_le_M:I_K≤M:=by
  rw[Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  · change P 0∈M.comap φ;rw[hM_comap];exact hmin.1.2 (Ideal.subset_span (by simp))
  · change P 1∈M.comap φ;rw[hM_comap];exact hmin.1.2 (Ideal.subset_span (by simp))
  · change P 2∈M.comap φ;rw[hM_comap];exact hmin.1.2 (Ideal.subset_span (by simp))
 refine⟨⟨hM_max.isPrime,hI_le_M⟩,fun Q ⟨hQ_prime,hIQ⟩ hQM=> ?_⟩
 have hI_le_Qcomap:I≤Q.comap φ:=by
  rw[Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  · exact hIQ (Ideal.subset_span (by simp))
  · exact hIQ (Ideal.subset_span (by simp))
  · exact hIQ (Ideal.subset_span (by simp))
 have hQcomap_le_m:Q.comap φ≤ m:=by
  rw[←hM_comap];exact Ideal.comap_mono hQM
 have hQcomap_eq:Q.comap φ=m:=
  le_antisymm hQcomap_le_m (hmin.2 ⟨Ideal.IsPrime.comap φ,hI_le_Qcomap⟩ hQcomap_le_m)

 let:Field (R_E ⧸ m):=Ideal.Quotient.field m
 have:Q.IsPrime:=hQ_prime
 have:IsDomain (R_K ⧸ Q):=Ideal.Quotient.isDomain Q
 let ψ:(R_E ⧸ m) →+* (R_K ⧸ Q):=
  Ideal.Quotient.lift m ((Ideal.Quotient.mk Q).comp φ) fun x hx=>by
   rw[RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
   rw[←hQcomap_eq] at hx
   exact hx
 let:Algebra (R_E ⧸ m) (R_K ⧸ Q):=ψ.toAlgebra
 have hψ_inj:Function.Injective ψ:=RingHom.injective ψ
 have:Algebra.IsIntegral (R_E ⧸ m) (R_K ⧸ Q):=by
  refine⟨fun x=> ?_⟩
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective x
  induction g using MvPolynomial.induction_on with
  | C c=>
   have hc_int:IsIntegral E c:=Algebra.IsIntegral.isIntegral c
   obtain⟨q,hq_mon,hq_eval⟩:=hc_int
   let ιE:E →+* (R_E ⧸ m):=(Ideal.Quotient.mk m).comp C
   refine⟨q.map ιE,hq_mon.map ιE, ?_⟩
   rw[Polynomial.eval₂_map]
   have hcomp:(algebraMap (R_E ⧸ m) (R_K ⧸ Q)).comp ιE =
     ((Ideal.Quotient.mk Q).comp C).comp (algebraMap E K):=by
    ext e
    change ψ (Ideal.Quotient.mk m (C e))=Ideal.Quotient.mk Q (C (algebraMap E K e))
    change Ideal.Quotient.mk Q (φ (C e))=_
    rw[map_C]
   rw[hcomp]
   change Polynomial.eval₂ (((Ideal.Quotient.mk Q).comp C).comp (algebraMap E K))
    (((Ideal.Quotient.mk Q).comp C) c) q=0
   rw[←Polynomial.hom_eval₂,hq_eval,map_zero]
  | add g₁ g₂ h₁ h₂=>exact h₁.add h₂
  | mul_X g i hg=>
   have hXi:IsIntegral (R_E ⧸ m) (Ideal.Quotient.mk Q (X i)):=by
    have heq:Ideal.Quotient.mk Q (X i)=algebraMap (R_E ⧸ m) (R_K ⧸ Q) (Ideal.Quotient.mk m (X i)):=by
     change Ideal.Quotient.mk Q (X i)=Ideal.Quotient.mk Q (φ (X i))
     rw[map_X]
    rw[heq];exact isIntegral_algebraMap
   rw[map_mul];exact hg.mul hXi
 have hfield:IsField (R_K ⧸ Q):=
  (Algebra.IsIntegral.isField_iff_isField hψ_inj).mp (Field.toIsField (R_E ⧸ m))
 have hQ_max:Q.IsMaximal:=(Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
 exact(hQ_max.eq_of_le hM_max.ne_top hQM).ge
end MainTheorem
end
end BezoutianSpan7000
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BezoutianSpan4Cap7014
noncomputable section
open scoped BigOperators Classical
open MvPolynomial BezoutianSpan7000
def Cap4_3(d t u w:ℕ):Set (Fin 3 →₀ ℕ):=
 {e | e 2≤u∧e 1+e 2≤t∧e 1+2*e 2≤w∧e 0+e 1+e 2≤d}
section SupportBounds
variable{K:Type*} [CommRing K]
private lemma support_C_mul_X_pow_subset{A:Type*} [CommRing A](c:A)(e₀ e₁ e₂:ℕ):
  ∀α∈(C c*(X (0:Fin 3)^e₀*X 1^e₁*X 2^e₂:MvPolynomial (Fin 3) A)).support,
   α 0=e₀∧α 1=e₁∧α 2=e₂:=by
 intro α hα
 have hmon:(C c*(X (0:Fin 3)^e₀*X 1^e₁*X 2^e₂:MvPolynomial (Fin 3) A)) =
   monomial (Finsupp.single 0 e₀+Finsupp.single 1 e₁+Finsupp.single 2 e₂) c:=by
  rw[ X,X,X,monomial_pow,monomial_pow,monomial_pow,
   monomial_mul_monomial,monomial_mul_monomial,C_mul_monomial]
  simp[Finsupp.smul_single]
 rw[hmon] at hα
 have heq:α=Finsupp.single 0 e₀+Finsupp.single 1 e₁+Finsupp.single 2 e₂:=
  Finset.mem_singleton.mp (support_monomial_subset hα)
 rw[heq];simp
private lemma support_C_eq_zero{A:Type*} [CommRing A]{c:A}{β:Fin 3 →₀ ℕ}
  (hβ:β∈(C c:MvPolynomial (Fin 3) A).support):β=0:=by
 rw[C_apply] at hβ
 exact Finset.mem_singleton.mp (support_monomial_subset hβ)
lemma support4_divDiff_0{P:MvPolynomial (Fin 3) K}{d t u w:ℕ}
  (hP:∀m∈P.support,m∈Cap4_3 d t u w){α:Fin 3 →₀ ℕ}(hα:α∈(divDiff P 0).support):
  1≤d∧α∈Cap4_3 (d-1) 0 0 0:=by
 unfold divDiff at hα
 obtain⟨m,hm,hαm⟩:=Finset.mem_biUnion.mp (support_sum hα)
 have hαm':α∈(monomDivDiff (K:=K) m 0).support:=by
  obtain⟨β,hβ,γ,hγ,hadd⟩:=Finset.mem_add.mp (support_mul _ _ hαm)
  have hβ0:β=0:=support_C_eq_zero (A:=MvPolynomial (Fin 3) K) hβ
  subst hβ0;rw[zero_add] at hadd;exact hadd ▸ hγ
 dsimp only[monomDivDiff] at hαm'
 obtain⟨k,hk,hαk⟩:=Finset.mem_biUnion.mp (support_sum hαm')
 have hk_lt:k< m 0:=Finset.mem_range.mp hk
 have hterm:C (X 0^(m 0-1-k)*X 1^m 1*X 2^m 2:MvPolynomial (Fin 3) K) *
   (X (0:Fin 3):MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K))^k =
   C (X 0^(m 0-1-k)*X 1^m 1*X 2^m 2)*(X 0^k*X 1^0*X 2^0):=by
  simp
 rw[hterm] at hαk
 obtain⟨h0,h1,h2⟩:=support_C_mul_X_pow_subset _ k 0 0 α hαk
 have hm_cap:=hP m hm
 refine⟨by have:=hm_cap.2.2.2;omega, ?_, ?_, ?_, ?_⟩
 · omega
 · omega
 · omega
 · have:=hm_cap.2.2.2;omega
lemma support4_divDiff_1{P:MvPolynomial (Fin 3) K}{d t u w:ℕ}
  (hP:∀m∈P.support,m∈Cap4_3 d t u w){α:Fin 3 →₀ ℕ}(hα:α∈(divDiff P 1).support):
  1≤d∧1≤t∧1≤w∧α∈Cap4_3 (d-1) (t-1) 0 (w-1):=by
 unfold divDiff at hα
 obtain⟨m,hm,hαm⟩:=Finset.mem_biUnion.mp (support_sum hα)
 have hαm':α∈(monomDivDiff (K:=K) m 1).support:=by
  obtain⟨β,hβ,γ,hγ,hadd⟩:=Finset.mem_add.mp (support_mul _ _ hαm)
  have hβ0:β=0:=support_C_eq_zero (A:=MvPolynomial (Fin 3) K) hβ
  subst hβ0;rw[zero_add] at hadd;exact hadd ▸ hγ
 dsimp only[monomDivDiff] at hαm'
 obtain⟨k,hk,hαk⟩:=Finset.mem_biUnion.mp (support_sum hαm')
 have hk_lt:k< m 1:=Finset.mem_range.mp hk
 have hterm:C (X 1^(m 1-1-k)*X 2^m 2:MvPolynomial (Fin 3) K) *
   ((X (0:Fin 3):MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K))^m 0*X 1^k) =
   C (X 1^(m 1-1-k)*X 2^m 2)*(X 0^m 0*X 1^k*X 2^0):=by
  simp
 rw[hterm] at hαk
 obtain⟨h0,h1,h2⟩:=support_C_mul_X_pow_subset _ (m 0) k 0 α hαk
 have hm_cap:=hP m hm
 refine⟨by have:=hm_cap.2.2.2;omega,by have:=hm_cap.2.1;omega,
  by have:=hm_cap.2.2.1;omega, ?_, ?_, ?_, ?_⟩
 · omega
 · have:=hm_cap.2.1;omega
 · have:=hm_cap.2.2.1;omega
 · have:=hm_cap.2.2.2;omega
lemma support4_divDiff_2{P:MvPolynomial (Fin 3) K}{d t u w:ℕ}
  (hP:∀m∈P.support,m∈Cap4_3 d t u w){α:Fin 3 →₀ ℕ}(hα:α∈(divDiff P 2).support):
  1≤d∧1≤t∧1≤u∧2≤w∧α∈Cap4_3 (d-1) (t-1) (u-1) (w-2):=by
 unfold divDiff at hα
 obtain⟨m,hm,hαm⟩:=Finset.mem_biUnion.mp (support_sum hα)
 have hαm':α∈(monomDivDiff (K:=K) m 2).support:=by
  obtain⟨β,hβ,γ,hγ,hadd⟩:=Finset.mem_add.mp (support_mul _ _ hαm)
  have hβ0:β=0:=support_C_eq_zero (A:=MvPolynomial (Fin 3) K) hβ
  subst hβ0;rw[zero_add] at hadd;exact hadd ▸ hγ
 dsimp only[monomDivDiff] at hαm'
 obtain⟨k,hk,hαk⟩:=Finset.mem_biUnion.mp (support_sum hαm')
 have hk_lt:k< m 2:=Finset.mem_range.mp hk
 obtain⟨h0,h1,h2⟩:=support_C_mul_X_pow_subset _ (m 0) (m 1) k α hαk
 have hm_cap:=hP m hm
 refine⟨by have:=hm_cap.2.2.2;omega,by have:=hm_cap.2.1;omega,
  by have:=hm_cap.1;omega,by have:=hm_cap.2.2.1;omega, ?_, ?_, ?_, ?_⟩
 · have:=hm_cap.1;omega
 · have:=hm_cap.2.1;omega
 · have:=hm_cap.2.2.1;omega
 · have:=hm_cap.2.2.2;omega
lemma support4_bezoutian{L0:ℕ×ℕ×ℕ×ℕ}{s:Fin 3→ℕ×ℕ×ℕ×ℕ}
  {Q:Fin 3→MvPolynomial (Fin 3) K}
  (hs1:(s 0).1+(s 1).1+(s 2).1≤L0.1+3)
  (hs2:(s 0).2.1+(s 1).2.1+(s 2).2.1≤L0.2.1+2)
  (hs3:(s 0).2.2.1+(s 1).2.2.1+(s 2).2.2.1≤L0.2.2.1+1)
  (hs4:(s 0).2.2.2+(s 1).2.2.2+(s 2).2.2.2≤L0.2.2.2+3)
  (hQ:∀i, ∀m∈(Q i).support,m∈Cap4_3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2):
  ∀α∈(bezoutian Q).support,α∈Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2:=by
 intro α hα
 have hdet_eq:bezoutian Q= ∑σ:Equiv.Perm (Fin 3),
   (Equiv.Perm.sign σ:ℤ) • ∏i:Fin 3,divDiff (Q (σ i)) i:=by
  unfold bezoutian;exact Matrix.det_apply (Matrix.of fun i j=>divDiff (Q i) j)
 rw[hdet_eq] at hα
 obtain⟨σ,_,hασ⟩:=Finset.mem_biUnion.mp (support_sum hα)
 have hαprod:α∈(∏i:Fin 3,divDiff (Q (σ i)) i).support:=by
  have hsmul:(Equiv.Perm.sign σ:ℤ)•(∏i:Fin 3,divDiff (Q (σ i)) i) =
    C ((Equiv.Perm.sign σ:ℤ):MvPolynomial (Fin 3) K) *
     (∏i:Fin 3,divDiff (Q (σ i)) i):=by
   rw[zsmul_eq_mul,map_intCast]
  rw[hsmul] at hασ
  obtain⟨β,hβ,γ,hγ,hadd⟩:=Finset.mem_add.mp (support_mul _ _ hασ)
  have hβ0:β=0:=support_C_eq_zero (A:=MvPolynomial (Fin 3) K) hβ
  subst hβ0;rw[zero_add] at hadd;exact hadd ▸ hγ
 rw[Fin.prod_univ_three] at hαprod
 obtain⟨α01,hα01,α2,hα2,hadd2⟩:=Finset.mem_add.mp (support_mul _ _ hαprod)
 obtain⟨α0,hα0,α1,hα1,hadd1⟩:=Finset.mem_add.mp (support_mul _ _ hα01)
 have hα_eq:α=α0+α1+α2:=by rw[←hadd2, ←hadd1]
 obtain⟨hd0,hcap0⟩:=support4_divDiff_0 (hQ (σ 0)) hα0
 obtain⟨hd1,ht1,hw1,hcap1⟩:=support4_divDiff_1 (hQ (σ 1)) hα1
 obtain⟨hd2,ht2,hu2,hw2,hcap2⟩:=support4_divDiff_2 (hQ (σ 2)) hα2
 have hsum1:(s (σ 0)).1+(s (σ 1)).1+(s (σ 2)).1=(s 0).1+(s 1).1+(s 2).1:=by
  have:=Equiv.sum_comp σ (fun i=>(s i).1)
  simpa[Fin.sum_univ_three] using this
 have hsum2:(s (σ 0)).2.1+(s (σ 1)).2.1+(s (σ 2)).2.1 =
   (s 0).2.1+(s 1).2.1+(s 2).2.1:=by
  have:=Equiv.sum_comp σ (fun i=>(s i).2.1)
  simpa[Fin.sum_univ_three] using this
 have hsum3:(s (σ 0)).2.2.1+(s (σ 1)).2.2.1+(s (σ 2)).2.2.1 =
   (s 0).2.2.1+(s 1).2.2.1+(s 2).2.2.1:=by
  have:=Equiv.sum_comp σ (fun i=>(s i).2.2.1)
  simpa[Fin.sum_univ_three] using this
 have hsum4:(s (σ 0)).2.2.2+(s (σ 1)).2.2.2+(s (σ 2)).2.2.2 =
   (s 0).2.2.2+(s 1).2.2.2+(s 2).2.2.2:=by
  have:=Equiv.sum_comp σ (fun i=>(s i).2.2.2)
  simpa[Fin.sum_univ_three] using this
 rw[hα_eq]
 simp only[Cap4_3,Set.mem_ofPred_eq,Finsupp.coe_add,Pi.add_apply] at hcap0 hcap1 hcap2 ⊢
 refine⟨by omega,by omega,by omega,by omega⟩
end SupportBounds
section MainTheorem
theorem support4Cap3_spans_of_isMinimalPrime{E: Type*} [Field E]
    (m: Ideal (MvPolynomial (Fin 3) E)) [m.IsMaximal]
    [Module.Finite E (MvPolynomial (Fin 3) E ⧸ m)]
    [Algebra.IsSeparable E (MvPolynomial (Fin 3) E ⧸ m)]
    (L0: ℕ × ℕ × ℕ × ℕ)(s: Fin 3→ ℕ × ℕ × ℕ × ℕ)
    (P: Fin 3→ MvPolynomial (Fin 3) E)
    (hs1: (s 0).1 + (s 1).1 + (s 2).1≤ L0.1 + 3)
    (hs2: (s 0).2.1 + (s 1).2.1 + (s 2).2.1≤ L0.2.1 + 2)
    (hs3: (s 0).2.2.1 + (s 1).2.2.1 + (s 2).2.2.1≤ L0.2.2.1 + 1)
    (hs4: (s 0).2.2.2 + (s 1).2.2.2 + (s 2).2.2.2≤ L0.2.2.2 + 3)
    (hP:∀i, ∀α∈ (P i).support, α∈ Cap4_3 (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2)
    (hmin: (Ideal.span ({P 0, P 1, P 2}: Set (MvPolynomial (Fin 3) E))).IsMinimalPrime m):
    Submodule.span E
      ((fun α=>Ideal.Quotient.mk m (monomial α (1: E))) ''
        Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)= ⊤ := by
  let A:= MvPolynomial (Fin 3) E ⧸ m
  let: Field A:= Ideal.Quotient.field m
  let S: Submodule E A:=
    Submodule.span E ((fun α=>Ideal.Quotient.mk m (monomial α (1: E))) ''
      Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)
  by_contra hS_ne_top

  obtain⟨W, hW⟩:= Submodule.exists_isCompl S
  have hW_ne_bot: W≠ ⊥ := fun hbot=>
    hS_ne_top (by simpa[hbot] using hW.codisjoint.eq_top)
  obtain⟨w₀, hw₀_mem, hw₀_ne⟩:= Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let bW:= Module.Basis.ofVectorSpace E W
  have hw₀_repr_ne:∃j, bW.repr ⟨w₀, hw₀_mem⟩ j≠ 0:= by
    by_contra h;push Not at h
    have h0: (⟨w₀, hw₀_mem⟩: W)= 0:=
      bW.repr.injective (Finsupp.ext fun j=>by simpa using h j)
    exact hw₀_ne (congr_arg Subtype.val h0)
  obtain⟨j₀, hj₀⟩:= hw₀_repr_ne
  let projW: A →ₗ[E] W:= W.projectionOnto S hW.symm
  let ℓ: A →ₗ[E] E:= ((Finsupp.lapply j₀).comp bW.repr.toLinearMap).comp projW
  have hℓ_S:∀x∈ S, ℓ x= 0:= fun x hx=>by
    change (bW.repr (W.projectionOnto S hW.symm x)) j₀= 0
    have h0: W.projectionOnto S hW.symm x= 0:=
      Submodule.projectionOnto_apply_right hW.symm ⟨x, hx⟩
    rw[h0, map_zero, Finsupp.zero_apply]
  have hℓ_ne: ℓ w₀≠ 0:= by
    change (bW.repr (W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩: W))) j₀≠ 0
    have h1: W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩: W)= ⟨w₀, hw₀_mem⟩:=
      Submodule.projectionOnto_apply_left hW.symm ⟨w₀, hw₀_mem⟩
    rw[h1]
    exact hj₀

  let K:= AlgebraicClosure E
  let d:= Module.finrank E A
  obtain⟨σ, hσ_inj, hσ_decomp⟩:= exists_algHom_decomp (E:= E) (A:= A)
  obtain⟨c, hc⟩:= hσ_decomp ℓ
  have hex_c:∃i₀: Fin d, c i₀≠ 0:= by
    by_contra h;push Not at h
    have h0: algebraMap E K (ℓ w₀)= 0:= by
      rw[hc w₀];exact Finset.sum_eq_zero fun i _=>by rw[h i, zero_mul]
    exact hℓ_ne ((map_eq_zero_iff (algebraMap E K) (algebraMap E K).injective).mp h0)
  obtain⟨i₀, hi₀⟩:= hex_c
  let φ: MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) K:= MvPolynomial.map (algebraMap E K)
  let Q: Fin 3→ MvPolynomial (Fin 3) K:= fun l=>φ (P l)
  have hQ_supp:∀l, ∀α∈ (Q l).support,
      α∈ Cap4_3 (s l).1 (s l).2.1 (s l).2.2.1 (s l).2.2.2:= fun l α hα=>
    hP l α (MvPolynomial.support_map_subset (algebraMap E K) (P l) hα)
  let a: Fin d→ (Fin 3→ K):= fun i j=>σ i (Ideal.Quotient.mk m (X j))
  have ha_inj: Function.Injective a:= fun i j hij=>by
    apply hσ_inj
    refine AlgHom.ext fun x=> ?_
    obtain⟨f, rfl⟩:= Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C r=>
      change σ i (algebraMap E A r)= σ j (algebraMap E A r)
      rw[AlgHom.commutes, AlgHom.commutes]
    | add f₁ f₂ h₁ h₂=>simp[map_add, h₁, h₂]
    | mul_X f k hf=>
      simp only[map_mul, hf]
      have hk: σ i (Ideal.Quotient.mk m (X k))= σ j (Ideal.Quotient.mk m (X k)):=
        congr_fun hij k
      rw[hk]
  have ha_mon:∀(i: Fin d) (α: Fin 3 →₀ ℕ),
      σ i (Ideal.Quotient.mk m (monomial α (1: E)))= eval (a i) (monomial α (1: K)):= fun i α=>by
    rw[monomial_eq, map_one, one_mul, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
      Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
      map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _=>by simp[a, map_pow]
  have hQ_zero:∀(i: Fin d) (l: Fin 3), eval (a i) (Q l)= 0:= fun i l=>by
    have hev: eval (a i) (φ (P l))= σ i (Ideal.Quotient.mk m (P l)):= by
      induction (P l) using MvPolynomial.induction_on with
      | C r=>
        rw[map_C, eval_C]
        change algebraMap E K r= σ i (algebraMap E A r)
        rw[AlgHom.commutes]
      | add f₁ f₂ h₁ h₂=>simp[map_add, h₁, h₂]
      | mul_X f k hf=>simp[map_mul, φ, map_X, eval_X, a, hf]
    rw[hev]
    have hPl_m: P l∈ m:= hmin.1.2 (Ideal.subset_span (by fin_cases l<;>simp))
    rw[Ideal.Quotient.eq_zero_iff_mem.mpr hPl_m, map_zero]

  have hmin_K:= isMinimalPrime_eval_ker_of_isMinimalPrime m P hmin (σ i₀)
  obtain⟨N, sw, C_mat, hN, hsw_ne, hC_eq⟩:= minimal_prime_local_power Q (a i₀) hmin_K
  let B:= bezoutian Q
  have hB_supp:= support4_bezoutian hs1 hs2 hs3 hs4 hQ_supp

  let Ψ: MvPolynomial (Fin 3) K →ₗ[K] K:=
    (extractTopCoeff (a i₀) N).comp (LinearMap.mulLeft K C_mat.det)
  have hΨ_eval:∀i: Fin d,
      Ψ (eval (fun k=>C (a i k)) B)= if i= i₀ then (eval (a i₀) sw) ^ 3 else 0:= by
    intro i
    let D_mat: Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K):=
      Matrix.of fun l j=>eval (fun k=>C (a i k)) (divDiff (Q l) j)
    let A_mat: Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K):= C_mat * D_mat
    have hdet_eq: C_mat.det * eval (fun k=>C (a i k)) B= A_mat.det:= by
      rw[eval_bezoutian]
      exact(Matrix.det_mul C_mat D_mat).symm
    change extractTopCoeff (a i₀) N (C_mat.det * eval (fun k=>C (a i k)) B)= _
    rw[hdet_eq]
    have hA_mulVec:∀r: Fin 3,
        ∑j: Fin 3, A_mat r j * (X j - C (a i j))= sw * (X r - C (a i₀ r)) ^ N:= fun r=>by
      simp_rw [A_mat, Matrix.mul_apply, Finset.sum_mul]
      rw[Finset.sum_comm]
      have hinner:∀l: Fin 3,
          ∑j: Fin 3, C_mat r l * D_mat l j * (X j - C (a i j))= C_mat r l * Q l:= fun l=>by
        have hid:= eval_divDiff_identity (Q l) (a i)
        rw[hQ_zero i l, map_zero, sub_zero] at hid
        calc ∑j: Fin 3, C_mat r l * D_mat l j * (X j - C (a i j))
            = C_mat r l * ∑j: Fin 3, (X j - C (a i j)) * D_mat l j:= by
              rw[Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
          _= C_mat r l * Q l:= by
              rw[show(∑j: Fin 3, (X j - C (a i j)) * D_mat l j)= Q l from hid]
      simp_rw [hinner]
      exact(hC_eq r).symm
    by_cases hi: i= i₀
    · subst hi
      rw[ite_eq_left rfl]
      let y: Fin 3→ MvPolynomial (Fin 3) K:= fun j=>X j - C (a i j)
      let M₂: Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K):=
        Matrix.diagonal (fun j=>sw * y j ^ (N - 1))
      have hM₂_mul:∀r: Fin 3,
          ∑j: Fin 3, M₂ r j * y j= sw * y r ^ N:= fun r=>by
        rw[Finset.sum_eq_single r]
        · simp only[M₂, Matrix.diagonal_apply_eq]
          rw[mul_assoc, ←pow_succ, Nat.sub_add_cancel hN]
        · intro j _ hjr;simp[M₂, Matrix.diagonal_apply_ne _ hjr.symm]
        · intro hnot;exact absurd (Finset.mem_univ r) hnot
      have hdiff_mem:= det_sub_det_mem_span_of_mulVec_eq (a i) A_mat M₂
        (fun r=>(hA_mulVec r).trans (hM₂_mul r).symm)
      have hspan_le: Ideal.span ({∑j: Fin 3, M₂ 0 j * y j, ∑j: Fin 3, M₂ 1 j * y j,
          ∑j: Fin 3, M₂ 2 j * y j}: Set (MvPolynomial (Fin 3) K)) ≤
          Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N}: Set (MvPolynomial (Fin 3) K)):= by
        rw[Ideal.span_le]
        rintro _ (rfl | rfl | rfl)
        · rw[hM₂_mul 0];exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw[hM₂_mul 1];exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw[hM₂_mul 2];exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
      have hdiff0: extractTopCoeff (a i) N (A_mat.det - M₂.det)= 0:=
        extractTopCoeff_eq_zero_of_mem_J (a i) hN (hspan_le hdiff_mem)
      have hM₂_det: M₂.det= sw ^ 3 * (y 0 * y 1 * y 2) ^ (N - 1):= by
        rw[Matrix.det_diagonal, Fin.prod_univ_three, mul_pow, mul_pow];ring
      have heq_ext: extractTopCoeff (a i) N A_mat.det= extractTopCoeff (a i) N M₂.det:=
        sub_eq_zero.mp (by rw[←map_sub];exact hdiff0)
      rw[heq_ext, hM₂_det]
      exact extractTopCoeff_s_pow_mul (a i) sw
    · rw[ite_eq_right hi]
      have hne: a i≠ a i₀:= fun h=>hi (ha_inj h)
      exact extractTopCoeff_eq_zero_of_mem_J (a i₀) hN
        (det_mem_J_of_ne (a i₀) (a i) hne A_mat sw hA_mulVec)

  have hsum_zero: ∑α∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1)))= 0:= by
    refine Finset.sum_eq_zero fun α hα=> ?_
    have hmemS: Ideal.Quotient.mk m (monomial α (1: E))∈ S:=
      Submodule.subset_span ⟨α, hB_supp α hα, rfl⟩
    rw[hℓ_S _ hmemS, map_zero, mul_zero]
  have hsum_nonzero: ∑α∈ B.support,
      Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
      c i₀ * (eval (a i₀) sw) ^ 3:= by
    have hexpand:∀α∈ B.support,
        Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
        ∑i: Fin d, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1: K))):= fun α _=>by
      rw[hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _=> ?_
      rw[ha_mon i α];ring
    rw[Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hinner:∀i: Fin d,
        ∑α∈ B.support, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1: K))) =
        c i * Ψ (eval (fun k=>C (a i k)) B):= fun i=>by
      rw[←Finset.mul_sum]
      congr 1
      conv_rhs=>rw[B.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _=> ?_
      have hev: eval (fun k=>C (a i k)) (monomial α (B.coeff α)) =
          (eval (a i) (monomial α (1: K))) • (B.coeff α):= by
        rw[eval_monomial, eval_monomial, one_mul, Algebra.smul_def, mul_comm]
        congr 1
        rw[Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
          Finsupp.prod_fintype _ _ (fun _=>pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun j _=>by rw[map_pow];rfl
      rw[hev, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hinner, hΨ_eval]
    rw[Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii₀;simp[hii₀]
    · intro hnot;exact absurd (Finset.mem_univ i₀) hnot
  rw[hsum_zero] at hsum_nonzero
  exact mul_ne_zero hi₀ (pow_ne_zero 3 hsw_ne) hsum_nonzero.symm
end MainTheorem
end
end BezoutianSpan4Cap7014
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace CurveRRConst7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open CurveRR7000 SurfaceInter7000 IsDedekindDomain
section PlaceResidue
def residueEquivValSubring{F R K:Type*} [Field F][CommRing R][IsDedekindDomain R]
  [Field K][Algebra F R][Algebra F K][Algebra R K][IsScalarTower F R K]
  [IsFractionRing R K](p:HeightOneSpectrum R)
  [Algebra F (p.valuation K).valuationSubring]
  [IsScalarTower F (p.valuation K).valuationSubring K]:
  letI:p.asIdeal.IsMaximal:=p.isMaximal
  letI:Field (R ⧸ p.asIdeal):=Ideal.Quotient.field p.asIdeal
  (R ⧸ p.asIdeal) ≃ₐ[F] IsLocalRing.ResidueField (p.valuation K).valuationSubring:=by
 let:p.asIdeal.IsMaximal:=p.isMaximal
 let:Field (R ⧸ p.asIdeal):=Ideal.Quotient.field p.asIdeal
 let V:=(p.valuation K).valuationSubring
 let ιR:R →ₐ[F] V:=
  { toFun:=fun r=>⟨algebraMap R K r,p.valuation_le_one r⟩
    map_one':=Subtype.ext (map_one _)
    map_mul':=fun a b=>Subtype.ext (map_mul _ _ _)
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun a b=>Subtype.ext (map_add _ _ _)
    commutes':=fun c=>Subtype.ext (by
     change algebraMap R K (algebraMap F R c)=algebraMap V K (algebraMap F V c)
     rw[←IsScalarTower.algebraMap_apply F R K, ←IsScalarTower.algebraMap_apply F V K]) }
 let resV:V →ₐ[F] IsLocalRing.ResidueField V:=Ideal.Quotient.mkₐ F (IsLocalRing.maximalIdeal V)
 let φ:R →ₐ[F] IsLocalRing.ResidueField V:=resV.comp ιR
 have hker:RingHom.ker φ.toRingHom=p.asIdeal:=by
  ext r
  rw[RingHom.mem_ker]
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR r)=0↔r∈p.asIdeal
  rw[Ideal.Quotient.eq_zero_iff_mem,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  constructor
  · intro hnu
    rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem,
     ←HeightOneSpectrum.valuation_of_algebraMap (K:=K)]
    by_contra hnot
    have hge:1≤p.valuation K (algebraMap R K r):=not_lt.mp hnot
    have heq:p.valuation K (algebraMap R K r)=1:=le_antisymm (p.valuation_le_one r) hge
    apply hnu
    have hrK:algebraMap R K r≠0:=fun h0=>by
     rw[h0,map_zero] at heq;exact WithZero.zero_ne_coe heq
    have hinv:(algebraMap R K r)⁻¹∈V:=by
     change p.valuation K (algebraMap R K r)⁻¹≤1
     rw[map_inv₀,heq,inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap R K r)⁻¹,hinv⟩,
     Subtype.ext (mul_inv_cancel₀ hrK)⟩
  · intro hr hu
    obtain⟨u,hu'⟩:=hu
    have h1:algebraMap R K r*((u⁻¹:Vˣ):V).1=1:=
     congr_arg Subtype.val (show ιR r*((u⁻¹:Vˣ):V)=1 by rw[←hu'];exact Units.mul_inv u)
    have hlt:p.valuation K (algebraMap R K r)<1:=by
     rw[HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_lt_one_iff_mem]
     exact hr
    have hle:p.valuation K ((u⁻¹:Vˣ):V).1≤1:=((u⁻¹:Vˣ):V).2
    have hprod:p.valuation K (1:K)<1:=by
     rw[←h1,map_mul]
     exact(mul_le_mul' le_rfl hle).trans_lt (by rw[mul_one];exact hlt)
    rw[map_one] at hprod
    exact lt_irrefl 1 hprod
 have hsurj:Function.Surjective φ:=by
  intro y
  obtain⟨⟨x,hx⟩,rfl⟩:=Ideal.Quotient.mk_surjective y
  have hx_le:p.valuation K x≤1:=hx
  obtain⟨r,s,hs0,hx_eq⟩:=IsFractionRing.div_surjective (A:=R) x
  by_cases hr0:r=0
  · refine⟨0, ?_⟩
    have hx0:x=0:=by rw[←hx_eq,hr0,map_zero,zero_div]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR 0) =
     Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) ⟨x,hx⟩
    congr 1;exact Subtype.ext (by simp[hx0])
  ·
   have hs_ne:s≠0:=nonZeroDivisors.ne_zero hs0
   have hss:Ideal.span ({s}:Set R)≠ ⊥ := by simp[hs_ne]
   have hsr:Ideal.span ({r}:Set R)≠ ⊥ := by simp[hr0]
   have hle_val:p.intValuation r≤p.intValuation s:=by
    rw[←hx_eq,map_div₀,HeightOneSpectrum.valuation_of_algebraMap,
     HeightOneSpectrum.valuation_of_algebraMap] at hx_le
    have hs_pos:(0:WithZero (Multiplicative ℤ))<p.intValuation s:=
     WithZero.pos_iff_ne_zero.mpr (p.intValuation_ne_zero' ⟨s,hs0⟩)
    exact(div_le_one₀ hs_pos).mp hx_le
   have hcnt_le:(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal ≤
     (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r}:Set R))).count p.asIdeal:=by
    rw[p.intValuation_if_neg hr0,p.intValuation_if_neg hs_ne,WithZero.exp_le_exp] at hle_val
    rw[Ideal.count_associates_factors_eq hsr p.isPrime p.ne_bot,
     Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot] at hle_val
    omega
   obtain⟨Q,hQp,hIs_eq⟩:=Ideal.eq_prime_pow_mul_coprime hss p.asIdeal
   set k:=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal
   have hcop:Q⊔p.asIdeal= ⊤ := by rw[sup_comm];exact hQp
   obtain⟨q,hqQ,u,hup,hqu⟩:=Submodule.mem_sup.mp (show(1:R)∈Q⊔p.asIdeal by rw[hcop];trivial)
   have hq_not_p:q∉p.asIdeal:=fun hqp=>by
    have h1:(1:R)∈p.asIdeal:=hqu ▸ add_mem hqp hup
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
   have hq_ne:q≠0:=fun h0=>hq_not_p (h0 ▸ p.asIdeal.zero_mem)

   obtain⟨Qr,_,hIr_eq⟩:=Ideal.eq_prime_pow_mul_coprime hsr p.asIdeal
   have hr_pk:r∈p.asIdeal^k:=by
    have hle:Ideal.span ({r}:Set R)≤p.asIdeal^k:=by
     rw[hIr_eq]
     exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right hcnt_le)
    exact hle (Ideal.subset_span (Set.mem_singleton r))
   have hqr_s:q*r∈Ideal.span ({s}:Set R):=by
    rw[hIs_eq,mul_comm q r]
    exact Ideal.mul_mem_mul hr_pk hqQ
   obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp hqr_s

   have hq_unit:IsUnit (Ideal.Quotient.mk p.asIdeal q):=
    isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hq_not_p)
   obtain⟨c_q,hc_q⟩:=hq_unit.exists_right_inv
   obtain⟨c,rfl⟩:=Ideal.Quotient.mk_surjective c_q
   have hqc:q*c-1∈p.asIdeal:=by
    rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_one,hc_q,sub_self]
   refine⟨a*c, ?_⟩
   change Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) (ιR (a*c)) =
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal V) ⟨x,hx⟩
   rw[Ideal.Quotient.eq,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   obtain⟨w,hw⟩:=hu
   have hsub_eq:algebraMap R K (a*c)-x =
     algebraMap R K a*algebraMap R K (q*c-1)/algebraMap R K q:=by
    have hqK:algebraMap R K q≠0:=(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hq_ne
    have hsK:algebraMap R K s≠0:=(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hs_ne
    have hxa:x=algebraMap R K a/algebraMap R K q:=by
     rw[←hx_eq]
     have haK:algebraMap R K q*algebraMap R K r=algebraMap R K s*algebraMap R K a:=by
      rw[←map_mul, ←map_mul,ha,mul_comm]
     field_simp [hqK,hsK]
     linear_combination haK
    rw[hxa,map_mul,map_sub,map_mul,map_one]
    field_simp [hqK]
   have hlt1:p.valuation K (algebraMap R K (a*c)-x)<1:=by
    rw[hsub_eq,map_div₀,map_mul]
    have hq1:p.valuation K (algebraMap R K q)=1:=by
     rw[HeightOneSpectrum.valuation_of_algebraMap,p.intValuation_eq_one_iff];exact hq_not_p
    have hqc_lt:p.valuation K (algebraMap R K (q*c-1))<1:=by
     rw[HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.intValuation_lt_one_iff_mem]
     exact hqc
    rw[hq1,div_one]
    exact(mul_le_mul' (p.valuation_le_one a) le_rfl).trans_lt (by rw[one_mul];exact hqc_lt)
   have h1:(algebraMap R K (a*c)-x)*((w⁻¹:Vˣ):V).1=1:=
    congr_arg Subtype.val (show(ιR (a*c)-⟨x,hx⟩)*((w⁻¹:Vˣ):V)=1 by
     rw[←hw];exact Units.mul_inv w)
   have hprod:p.valuation K (1:K)<1:=by
    rw[←h1,map_mul]
    exact(mul_le_mul' le_rfl ((w⁻¹:Vˣ):V).2).trans_lt (by rw[mul_one];exact hlt1)
   rw[map_one] at hprod
   exact lt_irrefl 1 hprod
 exact AlgEquiv.ofBijective
  (Ideal.Quotient.liftₐ p.asIdeal φ fun r hr=>by
   rw[←hker] at hr;exact hr)
  ⟨by
   rw[RingHom.injective_iff_ker_eq_bot]
   ext z
   obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective z
   simp only[RingHom.mem_ker,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
   change r∈RingHom.ker φ.toRingHom↔r∈p.asIdeal
   rw[hker],
   fun y=>by
   obtain⟨r,rfl⟩:=hsurj y
   exact⟨Ideal.Quotient.mk p.asIdeal r,rfl⟩⟩
private lemma finrank_eq_of_algEquiv_residueField{F V A:Type*} [Field F][CommRing V]
  [IsLocalRing V][Algebra F V][CommRing A][Algebra F A]
  (e:A ≃ₐ[F] IsLocalRing.ResidueField V):
  Module.finrank F A=Module.finrank F (IsLocalRing.ResidueField V):=by
 let f:A ≃ₗ[F] IsLocalRing.ResidueField V:=
  { toFun:=e
    invFun:=e.symm
    left_inv:=e.left_inv
    right_inv:=e.right_inv
    map_add':=e.map_add
    map_smul':=fun c x=>by
     have h1:e (c•x)=algebraMap F (IsLocalRing.ResidueField V) c*e x:=by
      rw[Algebra.smul_def,map_mul,e.commutes]
     rw[h1]
     obtain⟨v,hv⟩:=IsLocalRing.residue_surjective (e x)
     rw[←hv]
     change IsLocalRing.residue V (algebraMap F V c)*IsLocalRing.residue V v =
      IsLocalRing.residue V (c•v)
     rw[←map_mul,Algebra.smul_def] }
 exact f.finrank_eq
private lemma finrank_residueField_eq_of_algEquiv{F V₁ V₂:Type*} [Field F]
  [CommRing V₁][IsLocalRing V₁][Algebra F V₁]
  [CommRing V₂][IsLocalRing V₂][Algebra F V₂]
  (eV:V₁ ≃ₐ[F] V₂):
  Module.finrank F (IsLocalRing.ResidueField V₁) =
   Module.finrank F (IsLocalRing.ResidueField V₂):=by
 have hmem_iff:∀x:V₁,eV x∈IsLocalRing.maximalIdeal V₂↔x∈IsLocalRing.maximalIdeal V₁:=by
  intro x
  rw[IsLocalRing.mem_maximalIdeal,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,mem_nonunits_iff]
  constructor
  · intro h2 h1;exact h2 (h1.map eV.toRingHom)
  · intro h1 h2;exact h1 (by simpa using h2.map eV.symm.toRingHom)
 let q₁:V₁ →+* IsLocalRing.ResidueField V₂:=(IsLocalRing.residue V₂).comp eV.toRingHom
 let q₂:V₂ →+* IsLocalRing.ResidueField V₁:=(IsLocalRing.residue V₁).comp eV.symm.toRingHom
 let f:IsLocalRing.ResidueField V₁ →+* IsLocalRing.ResidueField V₂:=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal V₁) q₁ fun x hx=>by
   change IsLocalRing.residue V₂ (eV x)=0
   rw[IsLocalRing.residue_eq_zero_iff]
   exact(hmem_iff x).mpr hx
 let g:IsLocalRing.ResidueField V₂ →+* IsLocalRing.ResidueField V₁:=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal V₂) q₂ fun y hy=>by
   change IsLocalRing.residue V₁ (eV.symm y)=0
   rw[IsLocalRing.residue_eq_zero_iff, ←hmem_iff,eV.apply_symm_apply]
   exact hy
 let fLin:IsLocalRing.ResidueField V₁ ≃ₗ[F] IsLocalRing.ResidueField V₂:=
  { toFun:=f
    invFun:=g
    left_inv:=fun z=>by
     obtain⟨x,rfl⟩:=IsLocalRing.residue_surjective z
     change g (IsLocalRing.residue V₂ (eV x))=IsLocalRing.residue V₁ x
     change IsLocalRing.residue V₁ (eV.symm (eV x))=IsLocalRing.residue V₁ x
     rw[eV.symm_apply_apply]
    right_inv:=fun z=>by
     obtain⟨y,rfl⟩:=IsLocalRing.residue_surjective z
     change f (IsLocalRing.residue V₁ (eV.symm y))=IsLocalRing.residue V₂ y
     change IsLocalRing.residue V₂ (eV (eV.symm y))=IsLocalRing.residue V₂ y
     rw[eV.apply_symm_apply]
    map_add':=f.map_add
    map_smul':=fun c z=>by
     obtain⟨x,rfl⟩:=IsLocalRing.residue_surjective z
     change f (IsLocalRing.residue V₁ (c•x))=IsLocalRing.residue V₂ (c•eV x)
     change IsLocalRing.residue V₂ (eV (c•x))=IsLocalRing.residue V₂ (c•eV x)
     rw[map_smul] }
 exact fLin.finrank_eq
lemma place_deg_eq_finrank_residueField{F K:Type*} [Field F][Field K][Algebra F K]
  [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
  [Algebra (InftyRing F) K][IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  (P:Place F K)
  [instAlg:Algebra F (Place.val F K P).valuationSubring]
  [instTower:IsScalarTower F (Place.val F K P).valuationSubring K]:
  Place.deg F K P =
   Module.finrank F (IsLocalRing.ResidueField (Place.val F K P).valuationSubring):=by
 cases P with
 | inl v=>
  have e:= @residueEquivValSubring F (O_fin F K) K _ _ _ _ _ _ _ _ _ v instAlg instTower
  exact finrank_eq_of_algEquiv_residueField e
 | inr w=>
  have e:= @residueEquivValSubring F (O_inf F K) K _ _ _ _ _ _ _ _ _ w instAlg instTower
  exact finrank_eq_of_algEquiv_residueField e
private lemma placeValSubring_ne_top_aux{F L:Type*} [Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (InftyRing F) L][IsScalarTower (InftyRing F) (RatFunc F) L]
  [IsScalarTower F (InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (P:Place F L):(Place.val F L P).valuationSubring≠ ⊤ := by
 intro htop
 obtain⟨π,_,hπ⟩:=Place.exists_uniformizer F L P
 have hmem:π⁻¹∈(Place.val F L P).valuationSubring:=by rw[htop];trivial
 rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg] at hmem
 have h1:(1:ℤ)≤0:=WithZero.exp_le_exp.mp (by rw[WithZero.exp_zero];exact hmem)
 omega
private lemma placeValSubring_mem_F_aux{F L:Type*} [Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (InftyRing F) L][IsScalarTower (InftyRing F) (RatFunc F) L]
  [IsScalarTower F (InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (P:Place F L)(c:F):algebraMap F L c∈(Place.val F L P).valuationSubring:=by
 rw[Valuation.mem_valuationSubring_iff]
 cases P with
 | inl v=>
  change v.valuation L (algebraMap F L c)≤1
  rw[IsScalarTower.algebraMap_apply F (O_fin F L) L];exact v.valuation_le_one _
 | inr w=>
  change w.valuation L (algebraMap F L c)≤1
  rw[IsScalarTower.algebraMap_apply F (O_inf F L) L];exact w.valuation_le_one _
end PlaceResidue
section ChangeGenerator
theorem exists_place_equiv_of_ringEquiv
  {F K₁ K₂:Type*} [Field F][Field K₁][Field K₂][Algebra F K₁][Algebra F K₂]
  [Algebra (RatFunc F) K₁][IsScalarTower F (RatFunc F) K₁]
  [Algebra F[X] K₁][IsScalarTower F[X] (RatFunc F) K₁][IsScalarTower F F[X] K₁]
  [Algebra (InftyRing F) K₁][IsScalarTower (InftyRing F) (RatFunc F) K₁]
  [IsScalarTower F (InftyRing F) K₁]
  [FiniteDimensional (RatFunc F) K₁][Algebra.IsSeparable (RatFunc F) K₁]
  [Algebra (RatFunc F) K₂][IsScalarTower F (RatFunc F) K₂]
  [Algebra F[X] K₂][IsScalarTower F[X] (RatFunc F) K₂][IsScalarTower F F[X] K₂]
  [Algebra (InftyRing F) K₂][IsScalarTower (InftyRing F) (RatFunc F) K₂]
  [IsScalarTower F (InftyRing F) K₂]
  [FiniteDimensional (RatFunc F) K₂][Algebra.IsSeparable (RatFunc F) K₂]
  (σ:K₁ ≃ₐ[F] K₂):
  ∃e:Place F K₁ ≃ Place F K₂,
   (∀P x,Place.val F K₂ (e P) (σ x)=Place.val F K₁ P x) ∧
   (∀P x,Place.ord F K₂ (e P) (σ x)=Place.ord F K₁ P x) ∧
   (∀P,Place.deg F K₂ (e P)=Place.deg F K₁ P):=by

 let mapV:ValuationSubring K₁→ValuationSubring K₂:=fun V=>
  { toSubring:=V.toSubring.map σ.toRingHom
    mem_or_inv_mem':=fun y=>by
     obtain⟨x,rfl⟩:=σ.surjective y
     rcases V.mem_or_inv_mem x with hx | hx
     · exact Or.inl ⟨x,hx,rfl⟩
     · exact Or.inr ⟨x⁻¹,hx,map_inv₀ σ x⟩ }
 let invV:ValuationSubring K₂→ValuationSubring K₁:=fun V=>
  { toSubring:=V.toSubring.map σ.symm.toRingHom
    mem_or_inv_mem':=fun x=>by
     obtain⟨y,rfl⟩:=σ.symm.surjective x
     rcases V.mem_or_inv_mem y with hy | hy
     · exact Or.inl ⟨y,hy,rfl⟩
     · exact Or.inr ⟨y⁻¹,hy,map_inv₀ σ.symm y⟩ }
 have hmap_ne_top:∀V:ValuationSubring K₁,V≠ ⊤ → mapV V≠ ⊤ := fun V hne htop=>by
  apply hne;ext x;simp only[ValuationSubring.mem_top,iff_true]
  have hmem:σ x∈mapV V:=by rw[htop];trivial
  obtain⟨x',hx',hxx'⟩:=hmem
  exact σ.injective hxx' ▸ hx'
 have hinv_ne_top:∀V:ValuationSubring K₂,V≠ ⊤ → invV V≠ ⊤ := fun V hne htop=>by
  apply hne;ext y;simp only[ValuationSubring.mem_top,iff_true]
  have hmem:σ.symm y∈invV V:=by rw[htop];trivial
  obtain⟨y',hy',hyy'⟩:=hmem
  exact σ.symm.injective hyy' ▸ hy'
 have hmap_inv:∀V:ValuationSubring K₂,mapV (invV V)=V:=fun V=>by
  ext y;constructor
  · rintro ⟨x,⟨y',hy',rfl⟩,rfl⟩;simpa using hy'
  · intro hy;exact⟨σ.symm y,⟨y,hy,rfl⟩,σ.apply_symm_apply y⟩
 have hinv_map:∀V:ValuationSubring K₁,invV (mapV V)=V:=fun V=>by
  ext x;constructor
  · rintro ⟨y,⟨x',hx',rfl⟩,rfl⟩;simpa using hx'
  · intro hx;exact⟨σ x,⟨x,hx,rfl⟩,σ.symm_apply_apply x⟩
 have hfwd:∀P:Place F K₁,
   ∃! Q:Place F K₂,(Place.val F K₂ Q).valuationSubring=mapV (Place.val F K₁ P).valuationSubring:=
  fun P=>exists_unique_place_of_valuationSubring (C:=F) (L:=K₂)
   (mapV (Place.val F K₁ P).valuationSubring)
   (fun c=>⟨algebraMap F K₁ c,placeValSubring_mem_F_aux P c,σ.commutes c⟩)
   (hmap_ne_top _ (placeValSubring_ne_top_aux P))
 have hbwd:∀Q:Place F K₂,
   ∃! P:Place F K₁,(Place.val F K₁ P).valuationSubring=invV (Place.val F K₂ Q).valuationSubring:=
  fun Q=>exists_unique_place_of_valuationSubring (C:=F) (L:=K₁)
   (invV (Place.val F K₂ Q).valuationSubring)
   (fun c=>⟨algebraMap F K₂ c,placeValSubring_mem_F_aux Q c,σ.symm.commutes c⟩)
   (hinv_ne_top _ (placeValSubring_ne_top_aux Q))
 let toFun:Place F K₁→ Place F K₂:=fun P=>(hfwd P).choose
 let invFun:Place F K₂→ Place F K₁:=fun Q=>(hbwd Q).choose
 have hto_spec:∀P,(Place.val F K₂ (toFun P)).valuationSubring =
   mapV (Place.val F K₁ P).valuationSubring:=fun P=>(hfwd P).choose_spec.1
 have hinv_spec:∀Q,(Place.val F K₁ (invFun Q)).valuationSubring =
   invV (Place.val F K₂ Q).valuationSubring:=fun Q=>(hbwd Q).choose_spec.1
 let e:Place F K₁ ≃ Place F K₂:=
  { toFun:=toFun
    invFun:=invFun
    left_inv:=fun P=>by
     have h1:(Place.val F K₁ (invFun (toFun P))).valuationSubring =
       (Place.val F K₁ P).valuationSubring:=by
      rw[hinv_spec,hto_spec,hinv_map]
     exact(exists_unique_place_of_valuationSubring (C:=F) (L:=K₁)
      (Place.val F K₁ P).valuationSubring (placeValSubring_mem_F_aux P)
      (placeValSubring_ne_top_aux P)).unique h1 rfl
    right_inv:=fun Q=>by
     have h1:(Place.val F K₂ (toFun (invFun Q))).valuationSubring =
       (Place.val F K₂ Q).valuationSubring:=by
      rw[hto_spec,hinv_spec,hmap_inv]
     exact(exists_unique_place_of_valuationSubring (C:=F) (L:=K₂)
      (Place.val F K₂ Q).valuationSubring (placeValSubring_mem_F_aux Q)
      (placeValSubring_ne_top_aux Q)).unique h1 rfl }

 have hval_eq:∀P x,Place.val F K₂ (e P) (σ x)=Place.val F K₁ P x:=by
  intro P x




  by_cases hx0:x=0
  · subst hx0;simp
  obtain⟨π₁,hπ₁0,hπ₁⟩:=Place.exists_uniformizer F K₁ P
  obtain⟨π₂,hπ₂0,hπ₂⟩:=Place.exists_uniformizer F K₂ (e P)
  have hle_iff:∀y:K₁,Place.val F K₂ (e P) (σ y)≤1↔Place.val F K₁ P y≤1:=by
   intro y
   change σ y∈(Place.val F K₂ (toFun P)).valuationSubring↔y∈(Place.val F K₁ P).valuationSubring
   rw[hto_spec]
   exact⟨fun ⟨z,hz,hzy⟩=>σ.injective hzy ▸ hz,fun hy=>⟨y,hy,rfl⟩⟩
  have hlt_iff:∀y:K₁,y≠0→(Place.val F K₂ (e P) (σ y)<1↔Place.val F K₁ P y<1):=by
   intro y hy
   have h1:Place.val F K₁ P y<1↔ ¬ Place.val F K₁ P y⁻¹≤1:=by
    rw[map_inv₀,not_le]
    exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
   have h2:Place.val F K₂ (e P) (σ y)<1↔ ¬ Place.val F K₂ (e P) (σ y⁻¹)≤1:=by
    rw[map_inv₀,map_inv₀,not_le]
    exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr
     ((Valuation.ne_zero_iff _).mpr (by simpa using hy)))).symm
   rw[h1,h2,hle_iff]
  have heq1_iff:∀y:K₁,y≠0→(Place.val F K₂ (e P) (σ y)=1↔Place.val F K₁ P y=1):=by
   intro y hy;constructor<;>intro h
   · exact le_antisymm ((hle_iff y).mp h.le) (not_lt.mp fun hlt=>(lt_irrefl (1:WithZero (Multiplicative ℤ)))
      (h ▸ (hlt_iff y hy).mpr hlt))
   · exact le_antisymm ((hle_iff y).mpr h.le) (not_lt.mp fun hlt=>(lt_irrefl (1:WithZero (Multiplicative ℤ)))
      (h ▸ (hlt_iff y hy).mp hlt))
  have hπ₁_lt:Place.val F K₂ (e P) (σ π₁)<1:=
   (hlt_iff π₁ hπ₁0).mpr (by rw[hπ₁, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
  have hπ₂_lt:Place.val F K₁ P (σ.symm π₂)<1:=
   (hlt_iff (σ.symm π₂) (by simpa using hπ₂0)).mp (by
    rw[σ.apply_symm_apply,hπ₂, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
  have hπ₁_le:Place.val F K₂ (e P) (σ π₁)≤WithZero.exp (-1:ℤ):=by
   have hne:Place.val F K₂ (e P) (σ π₁)≠0:=(Valuation.ne_zero_iff _).mpr (by simpa using hπ₁0)
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₁_lt
   rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
  have hπ₂_le:Place.val F K₁ P (σ.symm π₂)≤WithZero.exp (-1:ℤ):=by
   have hne:Place.val F K₁ P (σ.symm π₂)≠0:=(Valuation.ne_zero_iff _).mpr (by simpa using hπ₂0)
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₂_lt
   rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
  have hπ₁_eq:Place.val F K₂ (e P) (σ π₁)=WithZero.exp (-1:ℤ):=by
   apply le_antisymm hπ₁_le
   by_contra hlt
   push Not at hlt
   have hdiv_lt:Place.val F K₂ (e P) (σ (π₁/σ.symm π₂))<1:=by
    rw[map_div₀,σ.apply_symm_apply,map_div₀,hπ₂]
    have hpos:(0:WithZero (Multiplicative ℤ))<WithZero.exp (-1:ℤ):=WithZero.zero_lt_coe _
    exact(div_lt_one₀ hpos).mpr hlt
   have hdiv_lt1:Place.val F K₁ P (π₁/σ.symm π₂)<1:=
    (hlt_iff _ (div_ne_zero hπ₁0 (by simpa using hπ₂0))).mp hdiv_lt
   rw[map_div₀,hπ₁] at hdiv_lt1
   have hpos:(0:WithZero (Multiplicative ℤ))<Place.val F K₁ P (σ.symm π₂):=
    WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (by simpa using hπ₂0))
   have hlt_exp:WithZero.exp (-1:ℤ)<Place.val F K₁ P (σ.symm π₂):=
    (div_lt_one₀ hpos).mp hdiv_lt1
   exact not_lt.mpr hπ₂_le hlt_exp

  let k:ℤ:=Place.ord F K₁ P x
  have hk_val:Place.val F K₁ P x=WithZero.exp (-k):=by
   change Place.val F K₁ P x=WithZero.exp (-(if x=0 then 0 else -WithZero.log (Place.val F K₁ P x)))
   rw[ite_eq_right hx0,neg_neg,WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx0)]
  let u:K₁:=x/π₁^k
  have hu0:u≠0:=div_ne_zero hx0 (zpow_ne_zero k hπ₁0)
  have hu1:Place.val F K₁ P u=1:=by
   dsimp only[u]
   rw[map_div₀,map_zpow₀,hk_val,hπ₁, ←WithZero.exp_zsmul,smul_eq_mul,mul_neg_one,
    div_self (WithZero.coe_ne_zero)]
  have hu2:Place.val F K₂ (e P) (σ u)=1:=(heq1_iff u hu0).mpr hu1
  have hx_eq:x=u*π₁^k:=(div_mul_cancel₀ x (zpow_ne_zero k hπ₁0)).symm
  rw[hx_eq,map_mul,map_zpow₀,map_mul,map_zpow₀,map_mul,map_zpow₀,hu1,hu2,one_mul,one_mul,hπ₁,hπ₁_eq]
 have hord_eq:∀P x,Place.ord F K₂ (e P) (σ x)=Place.ord F K₁ P x:=by
  intro P x
  by_cases hx0:x=0
  · subst hx0;simp[Place.ord]
  · have hσx0:σ x≠0:=by simpa using hx0
    unfold Place.ord
    rw[ite_eq_right hx0,ite_eq_right hσx0,hval_eq P x]
 have hdeg_eq:∀P,Place.deg F K₂ (e P)=Place.deg F K₁ P:=by
  intro P
  let V₁:=(Place.val F K₁ P).valuationSubring
  let V₂:=(Place.val F K₂ (e P)).valuationSubring
  let:Algebra F V₁:=
   RingHom.toAlgebra ((algebraMap F K₁).codRestrict V₁.toSubring fun c=>placeValSubring_mem_F_aux P c)
  let:Algebra F V₂:=
   RingHom.toAlgebra ((algebraMap F K₂).codRestrict V₂.toSubring fun c=>placeValSubring_mem_F_aux (e P) c)
  have:IsScalarTower F V₁ K₁:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  have:IsScalarTower F V₂ K₂:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  rw[place_deg_eq_finrank_residueField P,place_deg_eq_finrank_residueField (e P)]
  let eV:V₁ ≃ₐ[F] V₂:=
   { toFun:=fun x=>⟨σ x.1,by
      change σ x.1∈(Place.val F K₂ (toFun P)).valuationSubring
      rw[hto_spec];exact⟨x.1,x.2,rfl⟩⟩
     invFun:=fun y=>⟨σ.symm y.1,by
      have hy:y.1∈mapV V₁:=hto_spec P ▸ y.2
      obtain⟨x,hx,hxy⟩:=hy
      have hxy':σ x=y.1:=hxy
      rw[←hxy',σ.symm_apply_apply];exact hx⟩
     left_inv:=fun x=>Subtype.ext (σ.symm_apply_apply x.1)
     right_inv:=fun y=>Subtype.ext (σ.apply_symm_apply y.1)
     map_mul':=fun a b=>Subtype.ext (map_mul σ a.1 b.1)
     map_add':=fun a b=>Subtype.ext (map_add σ a.1 b.1)
     commutes':=fun c=>Subtype.ext (σ.commutes c) }
  exact(finrank_residueField_eq_of_algEquiv eV).symm
 exact⟨e,hval_eq,hord_eq,hdeg_eq⟩
def poleDivElem(F K:Type*)[Field F][Field K][Algebra F K]
  [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
  [Algebra (InftyRing F) K][IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  (u:K):Divisor F K:=
 (principalDiv F K u).mapRange (fun n=>max 0 (-n)) (by simp)
lemma poleDivElem_apply{F K:Type*} [Field F][Field K][Algebra F K]
  [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
  [Algebra (InftyRing F) K][IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  {u:K}(hu:u≠0)(P:Place F K):
  poleDivElem F K u P=max 0 (-Place.ord F K P u):=by
 simp only[poleDivElem,Finsupp.mapRange_apply,principalDiv_apply F K hu]
lemma poleDivElem_X{F K:Type*} [Field F][Field K][Algebra F K]
  [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
  [Algebra (InftyRing F) K][IsScalarTower (InftyRing F) (RatFunc F) K]
  [IsScalarTower F (InftyRing F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]:
  poleDivElem F K (algebraMap (RatFunc F) K RatFunc.X)=poleDivX F K:=by
 have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
  (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
 ext P
 rw[poleDivElem_apply hX0]
 cases P with
 | inl v=>
  rw[poleDivX_inl]
  have hnn:0≤Place.ord F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X):=by
   have hle:Place.val F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X)≤1:=by
    have hXeq:algebraMap (RatFunc F) K RatFunc.X=algebraMap F[X] K Polynomial.X:=by
     rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,RatFunc.algebraMap_X]
    rw[hXeq]
    change v.valuation K (algebraMap F[X] K Polynomial.X)≤1
    rw[IsScalarTower.algebraMap_apply F[X] (O_fin F K) K];exact v.valuation_le_one _
   unfold Place.ord;rw[ite_eq_right hX0]
   have hne:Place.val F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X)≠0:=
    (Valuation.ne_zero_iff _).mpr hX0
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_le_exp] at hle
   omega
  exact max_eq_left (by omega)
 | inr w=>
  rw[poleDivX_inr]
  have hord:Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
    -(w.asIdeal.ramificationIdx (InftyRing F):ℤ):=by
   have hlo:=inftyPlace_liesOver F K w
   have hval_inv:w.valuation K (algebraMap (RatFunc F) K (RatFunc.X)⁻¹) =
     WithZero.exp (-(w.asIdeal.ramificationIdx (InftyRing F):ℤ)):=by
    have hmem_inf:(RatFunc.X:RatFunc F)⁻¹∈InftyRing F:=by
     rw[Valuation.mem_valuationSubring_iff,inftyVal_X_inv]
     exact WithZero.exp_le_exp.mpr (by omega)
    have h1:algebraMap (RatFunc F) K (RatFunc.X)⁻¹ =
      algebraMap (InftyRing F) K ⟨(RatFunc.X:RatFunc F)⁻¹,hmem_inf⟩:=
     (IsScalarTower.algebraMap_apply (InftyRing F) (RatFunc F) K ⟨(RatFunc.X:RatFunc F)⁻¹,hmem_inf⟩).symm
    rw[h1,IsScalarTower.algebraMap_apply (InftyRing F) (RatFunc F) K,
     ←HeightOneSpectrum.valuation_liesOver (A:=InftyRing F) (K:=RatFunc F) (L:=K)
      (inftyMaxIdeal F) w,
     HeightOneSpectrum.valuation_of_algebraMap]
    have hXinv_val:(inftyMaxIdeal F).intValuation ⟨(RatFunc.X:RatFunc F)⁻¹,hmem_inf⟩ =
      WithZero.exp (-1:ℤ):=by
     rw[←HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc F),
      inftyMaxIdeal_valuation_eq_inftyVal]
     exact inftyVal_X_inv
    rw[hXinv_val, ←WithZero.exp_nsmul]
    simp
   have hval_X:Place.val F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
     WithZero.exp (w.asIdeal.ramificationIdx (InftyRing F):ℤ):=by
    have hinv:algebraMap (RatFunc F) K RatFunc.X =
      (algebraMap (RatFunc F) K (RatFunc.X)⁻¹)⁻¹:=by
     rw[map_inv₀,inv_inv]
    change w.valuation K (algebraMap (RatFunc F) K RatFunc.X)=_
    rw[hinv,map_inv₀,hval_inv, ←WithZero.exp_neg,neg_neg]
   unfold Place.ord;rw[ite_eq_right hX0,hval_X,WithZero.log_exp]
  rw[hord,neg_neg]
  exact max_eq_right (Nat.cast_nonneg _)
theorem deg_poleDivElem_eq_finrank
  {F K₁ K₂:Type*} [Field F][Field K₁][Field K₂][Algebra F K₁][Algebra F K₂]
  [Algebra (RatFunc F) K₁][IsScalarTower F (RatFunc F) K₁]
  [Algebra F[X] K₁][IsScalarTower F[X] (RatFunc F) K₁][IsScalarTower F F[X] K₁]
  [Algebra (InftyRing F) K₁][IsScalarTower (InftyRing F) (RatFunc F) K₁]
  [IsScalarTower F (InftyRing F) K₁]
  [FiniteDimensional (RatFunc F) K₁][Algebra.IsSeparable (RatFunc F) K₁]
  [Algebra (RatFunc F) K₂][IsScalarTower F (RatFunc F) K₂]
  [Algebra F[X] K₂][IsScalarTower F[X] (RatFunc F) K₂][IsScalarTower F F[X] K₂]
  [Algebra (InftyRing F) K₂][IsScalarTower (InftyRing F) (RatFunc F) K₂]
  [IsScalarTower F (InftyRing F) K₂]
  [FiniteDimensional (RatFunc F) K₂][Algebra.IsSeparable (RatFunc F) K₂]
  (σ:K₁ ≃ₐ[F] K₂)(u:K₁)(hu:σ u=algebraMap (RatFunc F) K₂ RatFunc.X):
  Divisor.deg F K₁ (poleDivElem F K₁ u)=(Module.finrank (RatFunc F) K₂:ℤ):=by
 obtain⟨e,_,hord,hdeg⟩:=exists_place_equiv_of_ringEquiv σ
 have hX0:algebraMap (RatFunc F) K₂ RatFunc.X≠0:=
  (map_ne_zero_iff _ (algebraMap (RatFunc F) K₂).injective).mpr RatFunc.X_ne_zero
 have hu0:u≠0:=fun h0=>hX0 (by rw[←hu,h0,map_zero])
 have heq:Divisor.deg F K₁ (poleDivElem F K₁ u)=Divisor.deg F K₂ (poleDivX F K₂):=by
  rw[←poleDivElem_X (F:=F) (K:=K₂)]
  have hcoeff:∀P:Place F K₁,
    poleDivElem F K₂ (algebraMap (RatFunc F) K₂ RatFunc.X) (e P)=poleDivElem F K₁ u P:=by
   intro P
   rw[poleDivElem_apply hX0,poleDivElem_apply hu0, ←hu,hord P u]
  unfold Divisor.deg
  rw[Finsupp.sum,Finsupp.sum]
  have hsupp:(poleDivElem F K₂ (algebraMap (RatFunc F) K₂ RatFunc.X)).support =
    (poleDivElem F K₁ u).support.map e.toEmbedding:=by
   ext Q
   simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
   constructor
   · intro hQ
     refine⟨e.symm Q, ?_,e.apply_symm_apply Q⟩
     rwa[←hcoeff (e.symm Q),e.apply_symm_apply Q]
   · rintro ⟨P,hP,rfl⟩
     rwa[hcoeff P]
  rw[hsupp,Finset.sum_map]
  refine Finset.sum_congr rfl fun P _=> ?_
  simp only[Equiv.toEmbedding_apply,hcoeff P,hdeg P]
 rw[heq,deg_poleDivX F K₂]
end ChangeGenerator
section ConstantFieldDef
variable(F K:Type*)[Field F][Field K][Algebra F K]
def constField:IntermediateField F K where
 toSubalgebra:=integralClosure F K
 inv_mem' x hx:=by
  by_cases hx0:x=0
  · rw[hx0,inv_zero];exact zero_mem (integralClosure F K)
  · have halg:IsAlgebraic F x:=IsIntegral.isAlgebraic hx
    exact(halg.inv).isIntegral
instance isConstantField_constField:IsConstantField (constField F K) K where
 mem_range_of_isAlgebraic {x} hx:=by
  have:Algebra.IsIntegral F (constField F K):=⟨fun y=>isIntegral_algebraMap_iff.mp y.2⟩
  have hxF:IsIntegral F x:=isIntegral_trans (R:=F) (A:=constField F K) x hx.isIntegral
  exact⟨⟨x,hxF⟩,rfl⟩
def ConstFiber(_F K:Type*):Type _:=K
instance (priority:=high) instSMulInftyRingRatFunc (E:Type*) [Field E]:
  SMul (InftyRing E) (RatFunc E):=
 (ValuationSubring.instAlgebraSubtypeMem (InftyRing E)).toSMul
private def ratFuncMapConstPoly:F[X] →+* RatFunc (constField F K):=
 (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))).comp
  (Polynomial.mapRingHom (algebraMap F (constField F K)))
private lemma ratFuncMapConstPoly_injective:Function.Injective (ratFuncMapConstPoly F K):=
 (IsFractionRing.injective (Polynomial (constField F K)) (RatFunc (constField F K))).comp
  (Polynomial.map_injective _ (algebraMap F (constField F K)).injective)
def ratFuncMapConst:RatFunc F →+* RatFunc (constField F K):=
 IsFractionRing.lift (ratFuncMapConstPoly_injective F K)
lemma ratFuncMapConst_algebraMap(g:F[X]):
  ratFuncMapConst F K (algebraMap F[X] (RatFunc F) g) =
   algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))
    (g.map (algebraMap F (constField F K))):=
 IsFractionRing.lift_algebraMap (ratFuncMapConstPoly_injective F K) g
lemma ratFuncMapConst_C(c:F):
  ratFuncMapConst F K (RatFunc.C c)=RatFunc.C (algebraMap F (constField F K) c):=by
 change ratFuncMapConst F K (algebraMap F[X] (RatFunc F) (Polynomial.C c))=_
 rw[ratFuncMapConst_algebraMap,Polynomial.map_C]
 rfl
lemma ratFuncMapConst_X:
  ratFuncMapConst F K RatFunc.X=RatFunc.X:=by
 rw[←RatFunc.algebraMap_X,ratFuncMapConst_algebraMap,Polynomial.map_X,RatFunc.algebraMap_X]
end ConstantFieldDef
section ConstantFieldBase
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
lemma transcendental_X_over_constField:
  Transcendental (constField F K) (algebraMap (RatFunc F) K RatFunc.X):=by
 intro halg
 have:Algebra.IsIntegral F (constField F K):=⟨fun y=>isIntegral_algebraMap_iff.mp y.2⟩
 have hxF:IsAlgebraic F (algebraMap (RatFunc F) K RatFunc.X):=
  (isIntegral_trans (R:=F) (A:=constField F K) _ halg.isIntegral).isAlgebraic
 obtain⟨p,hp0,hp⟩:=hxF
 have hp_rat:Polynomial.aeval (RatFunc.X:RatFunc F) p=0:=by
  apply(algebraMap (RatFunc F) K).injective
  rw[map_zero]
  have hcomp:IsScalarTower.toAlgHom F (RatFunc F) K (Polynomial.aeval (RatFunc.X:RatFunc F) p) =
    Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) p:=by
   rw[←Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom F (RatFunc F) K)]
   rfl
  exact hcomp.trans hp
 have hrat_eq:∀q:F[X],Polynomial.aeval (RatFunc.X:RatFunc F) q=algebraMap F[X] (RatFunc F) q:=by
  intro q
  induction q using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add,map_add,ha,hb]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,RatFunc.algebraMap_X]
   rfl
 rw[hrat_eq p] at hp_rat
 exact hp0 ((map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp hp_rat)
private def ratFuncConstPoly:Polynomial (constField F K) →ₐ[constField F K] K:=
 Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)
private lemma ratFuncConstPoly_injective:Function.Injective (ratFuncConstPoly F K):=by
 rw[RingHom.injective_iff_ker_eq_bot]
 ext p
 simp only[RingHom.mem_ker,Ideal.mem_bot]
 refine⟨fun hp=> ?_,fun h0=>by rw[h0,map_zero]⟩
 by_contra hp0
 exact transcendental_X_over_constField F K ⟨p,hp0,hp⟩
def ratFuncConstToK:RatFunc (constField F K) →ₐ[constField F K] K:=
 IsFractionRing.liftAlgHom (K:=RatFunc (constField F K)) (ratFuncConstPoly_injective F K)
lemma ratFuncConstToK_algebraMap(g:Polynomial (constField F K)):
  ratFuncConstToK F K (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) g) =
   Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) g:=
 IsFractionRing.lift_algebraMap (ratFuncConstPoly_injective F K) g
lemma ratFuncConstToK_X:
  ratFuncConstToK F K RatFunc.X=algebraMap (RatFunc F) K RatFunc.X:=by
 rw[←RatFunc.algebraMap_X,ratFuncConstToK_algebraMap,Polynomial.aeval_X]
lemma ratFuncConstToK_map_ratFunc(r:RatFunc F):
  ratFuncConstToK F K (ratFuncMapConst F K r)=algebraMap (RatFunc F) K r:=by
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (A:=F[X]) r
 have hpoly:∀g:F[X],
   ratFuncConstToK F K (ratFuncMapConst F K (algebraMap F[X] (RatFunc F) g)) =
    algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) g):=by
  intro g
  rw[ratFuncMapConst_algebraMap,ratFuncConstToK_algebraMap,Polynomial.aeval_map_algebraMap]
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add,map_add,map_add,ha,hb]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,RatFunc.algebraMap_X]
   congr 1
   change algebraMap F K c=algebraMap (RatFunc F) K (RatFunc.C c)
   exact IsScalarTower.algebraMap_apply F (RatFunc F) K c
 rw[map_div₀,map_div₀,map_div₀,hpoly p,hpoly q]
namespace ConstFiber
instance instField:Field (ConstFiber F K):=inferInstanceAs (Field K)
instance instAlgebraConst:Algebra (constField F K) (ConstFiber F K):=
 inferInstanceAs (Algebra (constField F K) K)
instance instAlgebraRatFuncConst:Algebra (RatFunc (constField F K)) (ConstFiber F K):=
 (ratFuncConstToK F K).toRingHom.toAlgebra
instance instIsScalarTowerConstRatFunc:
  IsScalarTower (constField F K) (RatFunc (constField F K)) (ConstFiber F K):=
 IsScalarTower.of_algebraMap_eq fun c=>((ratFuncConstToK F K).commutes c).symm
instance instAlgebraPolyConst:Algebra (Polynomial (constField F K)) (ConstFiber F K):=
 ((algebraMap (RatFunc (constField F K)) (ConstFiber F K)).comp
  (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)))).toAlgebra
instance instIsScalarTowerPoly:
  IsScalarTower (Polynomial (constField F K)) (RatFunc (constField F K)) (ConstFiber F K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance instIsScalarTowerConstPoly:
  IsScalarTower (constField F K) (Polynomial (constField F K)) (ConstFiber F K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (constField F K) (ConstFiber F K) c =
   algebraMap (RatFunc (constField F K)) (ConstFiber F K)
    (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K))
     (algebraMap (constField F K) (Polynomial (constField F K)) c))
  rw[←IsScalarTower.algebraMap_apply (constField F K) (Polynomial (constField F K)) (RatFunc (constField F K)),
   ←IsScalarTower.algebraMap_apply (constField F K) (RatFunc (constField F K)) (ConstFiber F K)]
instance instAlgebraInftyConst:Algebra (InftyRing (constField F K)) (ConstFiber F K):=
 ((algebraMap (RatFunc (constField F K)) (ConstFiber F K)).comp
  (algebraMap (InftyRing (constField F K)) (RatFunc (constField F K)))).toAlgebra
instance instIsScalarTowerInfty:
  IsScalarTower (InftyRing (constField F K)) (RatFunc (constField F K)) (ConstFiber F K):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
instance instIsScalarTowerConstInfty:
  IsScalarTower (constField F K) (InftyRing (constField F K)) (ConstFiber F K):=
 IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap (constField F K) (ConstFiber F K) c =
   algebraMap (RatFunc (constField F K)) (ConstFiber F K)
    (algebraMap (InftyRing (constField F K)) (RatFunc (constField F K))
     (algebraMap (constField F K) (InftyRing (constField F K)) c))
  rw[←IsScalarTower.algebraMap_apply (constField F K) (InftyRing (constField F K)) (RatFunc (constField F K)),
   ←IsScalarTower.algebraMap_apply (constField F K) (RatFunc (constField F K)) (ConstFiber F K)]
instance instIsConstantField:IsConstantField (constField F K) (ConstFiber F K):=
 isConstantField_constField F K
@[instance_reducible]
def algRatFunc:Algebra (RatFunc F) (RatFunc (constField F K)):=
 (ratFuncMapConst F K).toAlgebra
lemma isScalarTower_ratFunc:
  letI:=algRatFunc F K
  letI:Algebra (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra (RatFunc F) K)
  IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K):=by
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let:Algebra (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra (RatFunc F) K)
 exact IsScalarTower.of_algebraMap_eq fun r=>(ratFuncConstToK_map_ratFunc F K r).symm
instance instFiniteDimensional [FiniteDimensional (RatFunc F) K]:
  FiniteDimensional (RatFunc (constField F K)) (ConstFiber F K):=by
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let:Algebra (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra (RatFunc F) K)
 have:IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K):=isScalarTower_ratFunc F K
 have:FiniteDimensional (RatFunc F) (ConstFiber F K):=inferInstanceAs (FiniteDimensional (RatFunc F) K)
 exact Module.Finite.of_restrictScalars_finite (RatFunc F) _ _
instance instIsSeparable [Algebra.IsSeparable (RatFunc F) K]:
  Algebra.IsSeparable (RatFunc (constField F K)) (ConstFiber F K):=by
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let:Algebra (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra (RatFunc F) K)
 have:IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K):=isScalarTower_ratFunc F K
 have:Algebra.IsSeparable (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra.IsSeparable (RatFunc F) K)
 exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K)
end ConstFiber
end ConstantFieldBase
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (InftyRing F) K][IsScalarTower (InftyRing F) (RatFunc F) K]
variable[IsScalarTower F (InftyRing F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace ConstFiber
omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
 [IsScalarTower F (InftyRing F) K][Algebra.IsSeparable (RatFunc F) K] in
lemma finiteDimensional_constField:FiniteDimensional F (constField F K):=by

 have hli:∀{n:ℕ} (v:Fin n→constField F K),
   LinearIndependent F v→ LinearIndependent (RatFunc F) (fun i=>(v i:K)):=by
  intro n v hv
  rw[Fintype.linearIndependent_iff]
  intro g hg

  have hex:∀i:Fin n, ∃p q:F[X],q≠0∧g i=algebraMap F[X] (RatFunc F) p/algebraMap F[X] (RatFunc F) q:=by
   intro i
   obtain⟨p,q,hq,heq⟩:=IsFractionRing.div_surjective (A:=F[X]) (g i)
   exact⟨p,q,nonZeroDivisors.ne_zero hq,heq.symm⟩
  choose p q hq0 hgpq using hex
  let D:F[X]:= ∏i:Fin n,q i
  have hD0:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hq0 i
  let a:Fin n→F[X]:=fun i=>p i*(∏j∈Finset.univ.erase i,q j)
  have ha_eq:∀i:Fin n,algebraMap F[X] (RatFunc F) (a i)=algebraMap F[X] (RatFunc F) D*g i:=by
   intro i
   rw[hgpq i]
   have hD_split:D=q i * ∏j∈Finset.univ.erase i,q j:=
    (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
   have hqR:algebraMap F[X] (RatFunc F) (q i)≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (hq0 i)
   dsimp only[a]
   rw[hD_split,map_mul,map_mul]
   field_simp [hqR]
  have hsum_poly: ∑i:Fin n,(algebraMap F[X] K (a i))*(v i:K)=0:=by
   have h1: ∑i:Fin n,(algebraMap F[X] (RatFunc F) (a i))•(v i:K)=0:=by
    simp_rw [ha_eq,mul_smul, ←Finset.smul_sum,hg,smul_zero]
   simpa only[Algebra.smul_def,IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using h1

  let P:Polynomial (constField F K):= ∑i:Fin n,(a i).map (algebraMap F (constField F K))*Polynomial.C (v i)
  have hP_eval:Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) P=0:=by
   dsimp only[P]
   rw[map_sum]
   have hterm:∀i:Fin n,
     Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)
      ((a i).map (algebraMap F (constField F K))*Polynomial.C (v i)) =
     algebraMap F[X] K (a i)*(v i:K):=fun i=>by
    rw[map_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap]
    congr 1
    induction (a i) using Polynomial.induction_on' with
    | add u w hu hw=>rw[map_add,map_add,hu,hw]
    | monomial m c=>
     rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X]
     have hC:algebraMap F[X] K (Polynomial.C c)=algebraMap F K c:=
      (IsScalarTower.algebraMap_apply F F[X] K c).symm
     have hX:algebraMap F[X] K Polynomial.X=algebraMap (RatFunc F) K RatFunc.X:=by
      rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K];rfl
     rw[hC,hX]
   simp_rw [hterm]
   exact hsum_poly
  have hP0:P=0:=by
   by_contra hne
   exact transcendental_X_over_constField F K ⟨P,hne,hP_eval⟩
  have ha0:∀i:Fin n,a i=0:=by
   have hcoeff:∀m:ℕ, ∀i:Fin n,(a i).coeff m=0:=by
    intro m
    have hPm:P.coeff m=0:=by rw[hP0,Polynomial.coeff_zero]
    have hexp:P.coeff m= ∑i:Fin n,((a i).coeff m)•(v i):=by
     dsimp only[P]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_congr rfl fun i _=> ?_
     rw[Polynomial.lcoeff_apply,Polynomial.coeff_mul_C,Polynomial.coeff_map,Algebra.smul_def]
    rw[hexp] at hPm
    exact Fintype.linearIndependent_iff.mp hv (fun i=>(a i).coeff m) hPm
   intro i
   ext m
   exact hcoeff m i
  intro i
  have hprod0:algebraMap F[X] (RatFunc F) D*g i=0:=by
   rw[←ha_eq i,ha0 i,map_zero]
  have hDR:algebraMap F[X] (RatFunc F) D≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hD0
  exact(mul_eq_zero.mp hprod0).resolve_left hDR
 let b:=Module.Basis.ofVectorSpace F (constField F K)
 have hfin:Finite (Module.Basis.ofVectorSpaceIndex F (constField F K)):=by
  by_contra hinf
  rw[not_finite_iff_infinite] at hinf
  let d:=Module.finrank (RatFunc F) K
  let emb:Fin (d+1)→Module.Basis.ofVectorSpaceIndex F (constField F K):=
   fun i=>Infinite.natEmbedding _ i.1
  have hinj:Function.Injective emb:=fun i j hij=>
   Fin.ext ((Infinite.natEmbedding _).injective hij)
  have hli_d:=hli (b ∘ emb) (b.linearIndependent.comp emb hinj)
  have hle:=hli_d.fintype_card_le_finrank
  simp only[Fintype.card_fin] at hle
  omega
 let:Fintype (Module.Basis.ofVectorSpaceIndex F (constField F K)):=Fintype.ofFinite _
 exact Module.Finite.of_basis b
omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
 [IsScalarTower F (InftyRing F) K][Algebra.IsSeparable (RatFunc F) K] in
private lemma ratFunc_constField_li:
  letI:=finiteDimensional_constField F K
  letI:=algRatFunc F K
  LinearIndependent (RatFunc F)
   (fun i:Fin (Module.finrank F (constField F K))=>
    RatFunc.C (Module.finBasis F (constField F K) i)):=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let b:=Module.finBasis F (constField F K)
 let r:ℕ:=Module.finrank F (constField F K)
 rw[Fintype.linearIndependent_iff]
 intro g hg
 have hK: ∑i:Fin r,g i•(b i:K)=0:=by
  have h1:=congr_arg (ratFuncConstToK F K) hg
  rw[map_zero,map_sum] at h1
  refine(Finset.sum_congr rfl fun i _=> ?_).trans h1
  rw[Algebra.smul_def,Algebra.smul_def,map_mul]
  congr 1
  · change algebraMap (RatFunc F) K (g i)=ratFuncConstToK F K (ratFuncMapConst F K (g i))
    exact(ratFuncConstToK_map_ratFunc F K (g i)).symm
  · change (b i:K)=ratFuncConstToK F K (algebraMap (constField F K) (RatFunc (constField F K)) (b i))
    rw[(ratFuncConstToK F K).commutes]
    rfl
 have hex:∀i:Fin r, ∃p q:F[X],q≠0∧g i=algebraMap F[X] (RatFunc F) p/algebraMap F[X] (RatFunc F) q:=by
  intro i;obtain⟨p,q,hq,heq⟩:=IsFractionRing.div_surjective (A:=F[X]) (g i)
  exact⟨p,q,nonZeroDivisors.ne_zero hq,heq.symm⟩
 choose p q hq0 hgpq using hex
 let D:F[X]:= ∏i:Fin r,q i
 have hD0:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hq0 i
 let a:Fin r→F[X]:=fun i=>p i*(∏j∈Finset.univ.erase i,q j)
 have ha_eq:∀i:Fin r,algebraMap F[X] (RatFunc F) (a i)=algebraMap F[X] (RatFunc F) D*g i:=by
  intro i;rw[hgpq i]
  have hD_split:D=q i * ∏j∈Finset.univ.erase i,q j:=
   (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
  have hqR:algebraMap F[X] (RatFunc F) (q i)≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (hq0 i)
  dsimp only[a];rw[hD_split,map_mul,map_mul];field_simp [hqR]
 have hsum_poly: ∑i:Fin r,algebraMap F[X] K (a i)*(b i:K)=0:=by
  have h1: ∑i:Fin r,(algebraMap F[X] (RatFunc F) (a i))•(b i:K)=0:=by
   simp_rw [ha_eq,mul_smul, ←Finset.smul_sum,hK,smul_zero]
  simpa only[Algebra.smul_def,IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using h1
 let P:Polynomial (constField F K):= ∑i:Fin r,(a i).map (algebraMap F (constField F K))*Polynomial.C (b i)
 have hP_eval:Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X) P=0:=by
  dsimp only[P];rw[map_sum]
  have hterm:∀i:Fin r,
    Polynomial.aeval (algebraMap (RatFunc F) K RatFunc.X)
     ((a i).map (algebraMap F (constField F K))*Polynomial.C (b i)) =
    algebraMap F[X] K (a i)*(b i:K):=fun i=>by
   rw[map_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap];congr 1
   induction (a i) using Polynomial.induction_on' with
   | add u w hu hw=>rw[map_add,map_add,hu,hw]
   | monomial m c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
     Polynomial.aeval_C,Polynomial.aeval_X]
    have hC:algebraMap F[X] K (Polynomial.C c)=algebraMap F K c:=
     (IsScalarTower.algebraMap_apply F F[X] K c).symm
    have hX:algebraMap F[X] K Polynomial.X=algebraMap (RatFunc F) K RatFunc.X:=by
     rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K];rfl
    rw[hC,hX]
  simp_rw [hterm];exact hsum_poly
 have hP0:P=0:=by
  by_contra hne;exact transcendental_X_over_constField F K ⟨P,hne,hP_eval⟩
 intro i
 have ha0:a i=0:=by
  ext m
  have hPm:P.coeff m=0:=by rw[hP0,Polynomial.coeff_zero]
  have hexp:P.coeff m= ∑j:Fin r,((a j).coeff m)•(b j):=by
   dsimp only[P]
   rw[←Polynomial.lcoeff_apply,map_sum]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[Polynomial.lcoeff_apply,Polynomial.coeff_mul_C,Polynomial.coeff_map,Algebra.smul_def]
  rw[hexp] at hPm
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j=>(a j).coeff m) hPm i
 have hprod0:algebraMap F[X] (RatFunc F) D*g i=0:=by rw[←ha_eq i,ha0,map_zero]
 have hDR:algebraMap F[X] (RatFunc F) D≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hD0
 exact(mul_eq_zero.mp hprod0).resolve_left hDR
omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
 [IsScalarTower F (InftyRing F) K][Algebra.IsSeparable (RatFunc F) K] in
private lemma ratFunc_constField_span:
  letI:=finiteDimensional_constField F K
  letI:=algRatFunc F K
  Submodule.span (RatFunc F)
   (Set.range (fun i:Fin (Module.finrank F (constField F K))=>
    RatFunc.C (Module.finBasis F (constField F K) i)))= ⊤ := by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let b:=Module.finBasis F (constField F K)
 let r:ℕ:=Module.finrank F (constField F K)
 let M:Submodule (RatFunc F) (RatFunc (constField F K)):=
  Submodule.span (RatFunc F) (Set.range (fun i:Fin r=>RatFunc.C (b i)))
 have hC_expand:∀c:constField F K,
   RatFunc.C c= ∑i:Fin r,(RatFunc.C (b.repr c i))•RatFunc.C (b i):=by
  intro c
  conv_lhs=>rw[←b.sum_repr c,map_sum]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[Algebra.smul_def,Algebra.smul_def,map_mul]
  congr 1
  change RatFunc.C (algebraMap F (constField F K) (b.repr c i)) =
   ratFuncMapConst F K (RatFunc.C (b.repr c i))
  exact(ratFuncMapConst_C F K (b.repr c i)).symm
 have h1_mem:(1:RatFunc (constField F K))∈M:=by
  have hC1:(1:RatFunc (constField F K)) =
    ∑i:Fin r,(RatFunc.C (b.repr 1 i))•RatFunc.C (b i):=by
   rw[←map_one RatFunc.C,hC_expand 1]
  rw[hC1]
  exact Submodule.sum_mem M fun i _=>Submodule.smul_mem M _ (Submodule.subset_span ⟨i,rfl⟩)
 let S:Subalgebra (RatFunc F) (RatFunc (constField F K)):=
  { carrier:=M
    add_mem':=M.add_mem
    zero_mem':=M.zero_mem
    one_mem':=h1_mem
    mul_mem':=by
     intro x y hx hy
     obtain⟨fx,hfx⟩:=(Submodule.mem_span_range_iff_exists_fun (RatFunc F)).mp hx
     obtain⟨fy,hfy⟩:=(Submodule.mem_span_range_iff_exists_fun (RatFunc F)).mp hy
     have hxy:x*y= ∑k:Fin r,
       (∑i:Fin r, ∑j:Fin r,
        fx i*fy j*RatFunc.C (b.repr (b i*b j) k))•RatFunc.C (b k):=by
      rw[←hfx, ←hfy,Finset.sum_mul]
      have hstep:∀i:Fin r,
        (fx i•RatFunc.C (b i))*(∑j:Fin r,fy j•RatFunc.C (b j)) =
         ∑j:Fin r, ∑k:Fin r,
          (fx i*fy j*RatFunc.C (b.repr (b i*b j) k))•RatFunc.C (b k):=by
       intro i
       rw[Finset.mul_sum]
       refine Finset.sum_congr rfl fun j _=> ?_
       rw[smul_mul_smul_comm, ←map_mul,hC_expand (b i*b j),Finset.smul_sum]
       refine Finset.sum_congr rfl fun k _=> ?_
       rw[smul_smul]
      simp_rw [hstep]
      calc ∑i:Fin r, ∑j:Fin r, ∑k:Fin r,
         (fx i*fy j*RatFunc.C (b.repr (b i*b j) k))•RatFunc.C (b k)
        = ∑i:Fin r, ∑k:Fin r, ∑j:Fin r,
          (fx i*fy j*RatFunc.C (b.repr (b i*b j) k))•RatFunc.C (b k):=
         Finset.sum_congr rfl fun i _=>Finset.sum_comm
       _= ∑k:Fin r, ∑i:Fin r, ∑j:Fin r,
          (fx i*fy j*RatFunc.C (b.repr (b i*b j) k))•RatFunc.C (b k):=
         Finset.sum_comm
       _=_:=Finset.sum_congr rfl fun k _=>by
         rw[Finset.sum_smul]
         refine Finset.sum_congr rfl fun i _=> ?_
         rw[Finset.sum_smul]
     rw[hxy]
     exact Submodule.sum_mem M fun k _=>Submodule.smul_mem M _ (Submodule.subset_span ⟨k,rfl⟩)
    algebraMap_mem':=fun f=>by
     simpa[Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem M f h1_mem }
 have hfdS:FiniteDimensional (RatFunc F) S:=
  Module.Finite.span_of_finite (RatFunc F) (Set.finite_range _)
 have hS_inv:∀x∈S,x⁻¹∈S:=by
  intro x hx
  by_cases hx0:x=0
  · rw[hx0,inv_zero];exact S.zero_mem
  · have hlin:Function.Injective (LinearMap.mulLeft (RatFunc F) (⟨x,hx⟩:S)):=fun a b hab=>
     Subtype.ext (mul_left_cancel₀ hx0 (congr_arg Subtype.val hab))
    have hsurj:=LinearMap.surjective_of_injective hlin
    obtain⟨y,hy⟩:=hsurj 1
    have hy_eq:x⁻¹=y.1:=by
     apply mul_left_cancel₀ hx0
     rw[mul_inv_cancel₀ hx0]
     exact(congr_arg Subtype.val hy).symm
    exact hy_eq ▸ y.2
 have hpoly_S:∀p:Polynomial (constField F K),
   algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) p∈S:=by
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact S.add_mem ha hb
  | monomial m c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
   have hc:algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) (Polynomial.C c)∈S:=by
    change RatFunc.C c∈M
    rw[hC_expand c]
    exact Submodule.sum_mem M fun i _=>Submodule.smul_mem M _ (Submodule.subset_span ⟨i,rfl⟩)
   have hX:algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) Polynomial.X∈S:=by
    rw[RatFunc.algebraMap_X]
    have h1:(RatFunc.X:RatFunc (constField F K)) =
      algebraMap (RatFunc F) (RatFunc (constField F K)) RatFunc.X:=by
     change (RatFunc.X:RatFunc (constField F K))=ratFuncMapConst F K RatFunc.X
     exact(ratFuncMapConst_X F K).symm
    exact h1 ▸ S.algebraMap_mem RatFunc.X
   exact S.mul_mem hc (S.pow_mem hX m)
 rw[eq_top_iff]
 intro z _
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (A:=Polynomial (constField F K)) z
 rw[div_eq_mul_inv]
 exact S.mul_mem (hpoly_S p) (hS_inv _ (hpoly_S q))
omit [Algebra (InftyRing F) K] [IsScalarTower (InftyRing F) (RatFunc F) K]
 [IsScalarTower F (InftyRing F) K] in
lemma finrank_constField_mul_constFiber:
  letI:=finiteDimensional_constField F K
  Module.finrank F (constField F K) *
    Module.finrank (RatFunc (constField F K)) (ConstFiber F K) =
   Module.finrank (RatFunc F) K:=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 let:Algebra (RatFunc F) (RatFunc (constField F K)):=algRatFunc F K
 let:Algebra (RatFunc F) (ConstFiber F K):=inferInstanceAs (Algebra (RatFunc F) K)
 have:IsScalarTower (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K):=isScalarTower_ratFunc F K
 let b:=Module.finBasis F (constField F K)
 let r:ℕ:=Module.finrank F (constField F K)
 let bRF:Module.Basis (Fin r) (RatFunc F) (RatFunc (constField F K)):=
  Module.Basis.mk (ratFunc_constField_li F K) (by rw[ratFunc_constField_span F K])
 have hfd_rf:FiniteDimensional (RatFunc F) (RatFunc (constField F K)):=Module.Finite.of_basis bRF
 have hfin_rf:Module.finrank (RatFunc F) (RatFunc (constField F K))=r:=by
  rw[Module.finrank_eq_card_basis bRF,Fintype.card_fin]
 have htower:=Module.finrank_mul_finrank (RatFunc F) (RatFunc (constField F K)) (ConstFiber F K)
 rw[hfin_rf] at htower
 exact htower
theorem exists_place_equiv_constField:
  letI:=finiteDimensional_constField F K
  ∃e:Place F K ≃ Place (constField F K) (ConstFiber F K),
   (∀P x,Place.val (constField F K) (ConstFiber F K) (e P) x=Place.val F K P x) ∧
   (∀P x,Place.ord (constField F K) (ConstFiber F K) (e P) x=Place.ord F K P x) ∧
   (∀P,Place.deg F K P =
    Module.finrank F (constField F K)*Place.deg (constField F K) (ConstFiber F K) (e P)):=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 have hval_ne_top_F:∀P:Place F K,(Place.val F K P).valuationSubring≠ ⊤ := fun P htop=>by
  obtain⟨π,_,hπ⟩:=Place.exists_uniformizer F K P
  have hmem:π⁻¹∈(Place.val F K P).valuationSubring:=by rw[htop];trivial
  rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg] at hmem
  have h1:(1:ℤ)≤0:=WithZero.exp_le_exp.mp (by rw[WithZero.exp_zero];exact hmem)
  omega
 have hval_ne_top_C:∀Q:Place (constField F K) (ConstFiber F K),
   (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring≠ ⊤ := fun Q htop=>by
  obtain⟨π,_,hπ⟩:=Place.exists_uniformizer (constField F K) (ConstFiber F K) Q
  have hmem:π⁻¹∈(Place.val (constField F K) (ConstFiber F K) Q).valuationSubring:=by rw[htop];trivial
  rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg] at hmem
  have h1:(1:ℤ)≤0:=WithZero.exp_le_exp.mp (by rw[WithZero.exp_zero];exact hmem)
  omega
 have hval_F:∀(P:Place F K) (c:F),algebraMap F K c∈(Place.val F K P).valuationSubring:=by
  intro P c;rw[Valuation.mem_valuationSubring_iff]
  cases P with
  | inl v=>
   change v.valuation K (algebraMap F K c)≤1
   rw[IsScalarTower.algebraMap_apply F (O_fin F K) K];exact v.valuation_le_one _
  | inr w=>
   change w.valuation K (algebraMap F K c)≤1
   rw[IsScalarTower.algebraMap_apply F (O_inf F K) K];exact w.valuation_le_one _
 have hval_F'_of_F:∀(V:ValuationSubring K),(∀c:F,algebraMap F K c∈V) →
   ∀c:constField F K,(c:K)∈V:=by
  intro V hFV c
  obtain⟨p,hp_mon,hp_eval⟩:=c.2
  have hV_int:IsIntegral V (c:K):=by
   let φ:F →+* V:=(algebraMap F K).codRestrict V.toSubring hFV
   refine⟨p.map φ,hp_mon.map φ, ?_⟩
   rw[Polynomial.eval₂_map]
   have hcomp:(algebraMap V K).comp φ=algebraMap F K:=RingHom.ext fun _=>rfl
   change Polynomial.eval₂ ((algebraMap V K).comp φ) c.1 p=0
   rw[hcomp];exact hp_eval
  exact mem_valuationSubring_of_isIntegral V hV_int
 have hval_C:∀(Q:Place (constField F K) (ConstFiber F K)) (c:constField F K),
   algebraMap (constField F K) (ConstFiber F K) c ∈
    (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring:=by
  intro Q c;rw[Valuation.mem_valuationSubring_iff]
  cases Q with
  | inl v=>
   change v.valuation (ConstFiber F K) (algebraMap (constField F K) (ConstFiber F K) c)≤1
   rw[IsScalarTower.algebraMap_apply (constField F K) (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)]
   exact v.valuation_le_one _
  | inr w=>
   change w.valuation (ConstFiber F K) (algebraMap (constField F K) (ConstFiber F K) c)≤1
   rw[IsScalarTower.algebraMap_apply (constField F K) (O_inf (constField F K) (ConstFiber F K)) (ConstFiber F K)]
   exact w.valuation_le_one _
 have hfwd:∀P:Place F K, ∃! Q:Place (constField F K) (ConstFiber F K),
   (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring =
    (Place.val F K P).valuationSubring:=fun P=>by
  let VP:ValuationSubring (ConstFiber F K):=(Place.val F K P).valuationSubring
  exact exists_unique_place_of_valuationSubring (C:=constField F K) (L:=ConstFiber F K)
   VP (fun c=>hval_F'_of_F _ (hval_F P) c) (hval_ne_top_F P)
 have hbwd:∀Q:Place (constField F K) (ConstFiber F K), ∃! P:Place F K,
   (Place.val F K P).valuationSubring =
    (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring:=fun Q=>by
  let VQ:ValuationSubring K:=(Place.val (constField F K) (ConstFiber F K) Q).valuationSubring
  exact exists_unique_place_of_valuationSubring (C:=F) (L:=K)
   VQ (fun c=>hval_C Q (algebraMap F (constField F K) c)) (hval_ne_top_C Q)
 let toFun:Place F K→ Place (constField F K) (ConstFiber F K):=fun P=>(hfwd P).choose
 let invFun:Place (constField F K) (ConstFiber F K)→ Place F K:=fun Q=>(hbwd Q).choose
 have hto_spec:∀P,(Place.val (constField F K) (ConstFiber F K) (toFun P)).valuationSubring =
   (Place.val F K P).valuationSubring:=fun P=>(hfwd P).choose_spec.1
 have hinv_spec:∀Q,(Place.val F K (invFun Q)).valuationSubring =
   (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring:=fun Q=>(hbwd Q).choose_spec.1
 let e:Place F K ≃ Place (constField F K) (ConstFiber F K):=
  { toFun:=toFun
    invFun:=invFun
    left_inv:=fun P=>
     (exists_unique_place_of_valuationSubring (C:=F) (L:=K)
      (Place.val F K P).valuationSubring (hval_F P) (hval_ne_top_F P)).unique
      (by rw[hinv_spec,hto_spec]) rfl
    right_inv:=fun Q=>
     (exists_unique_place_of_valuationSubring (C:=constField F K) (L:=ConstFiber F K)
      (Place.val (constField F K) (ConstFiber F K) Q).valuationSubring (hval_C Q) (hval_ne_top_C Q)).unique
      (by rw[hto_spec,hinv_spec]) rfl }
 have hval_eq:∀P x,Place.val (constField F K) (ConstFiber F K) (e P) x=Place.val F K P x:=by
  intro P x
  let xK:K:=x
  change Place.val (constField F K) (ConstFiber F K) (e P) x=Place.val F K P xK
  by_cases hx0:x=0
  · have hxK0:xK=0:=hx0
    rw[hx0,hxK0,map_zero,map_zero]
  have hxK0:xK≠0:=hx0
  obtain⟨π₁,hπ₁0,hπ₁⟩:=Place.exists_uniformizer F K P
  obtain⟨π₂,hπ₂0,hπ₂⟩:=Place.exists_uniformizer (constField F K) (ConstFiber F K) (e P)
  have hle_iff:∀y:ConstFiber F K,
    let yK:K:=y
    Place.val (constField F K) (ConstFiber F K) (e P) y≤1↔Place.val F K P yK≤1:=by
   intro y
   change y∈(Place.val (constField F K) (ConstFiber F K) (toFun P)).valuationSubring↔
    (y:K)∈(Place.val F K P).valuationSubring
   rw[hto_spec P]
   exact Iff.rfl
  have hlt_iff:∀y:ConstFiber F K,y≠0 →
    let yK:K:=y
    (Place.val (constField F K) (ConstFiber F K) (e P) y<1↔Place.val F K P yK<1):=by
   intro y hy
   let yK:K:=y
   have hyK:yK≠0:=hy
   have h1:Place.val F K P yK<1↔ ¬ Place.val F K P yK⁻¹≤1:=by
    rw[map_inv₀,not_le]
    exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hyK))).symm
   have h2:Place.val (constField F K) (ConstFiber F K) (e P) y<1↔
     ¬ Place.val (constField F K) (ConstFiber F K) (e P) y⁻¹≤1:=by
    rw[map_inv₀,not_le]
    exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
   change Place.val (constField F K) (ConstFiber F K) (e P) y<1↔Place.val F K P yK<1
   rw[h1,h2]
   exact not_congr (hle_iff y⁻¹)
  have heq1_iff:∀y:ConstFiber F K,y≠0 →
    let yK:K:=y
    (Place.val (constField F K) (ConstFiber F K) (e P) y=1↔Place.val F K P yK=1):=by
   intro y hy;constructor<;>intro h
   · exact le_antisymm ((hle_iff y).mp h.le) (not_lt.mp fun hlt=>(lt_irrefl (1:WithZero (Multiplicative ℤ)))
      (h ▸ (hlt_iff y hy).mpr hlt))
   · exact le_antisymm ((hle_iff y).mpr h.le) (not_lt.mp fun hlt=>(lt_irrefl (1:WithZero (Multiplicative ℤ)))
      (h ▸ (hlt_iff y hy).mp hlt))
  let π₁':ConstFiber F K:=π₁
  let π₂K:K:=π₂
  have hπ₁'0:π₁'≠0:=hπ₁0
  have hπ₂K0:π₂K≠0:=hπ₂0
  have hπ₁_lt:Place.val (constField F K) (ConstFiber F K) (e P) π₁'<1:=
   (hlt_iff π₁' hπ₁'0).mpr (by change Place.val F K P π₁<1;rw[hπ₁, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
  have hπ₂_lt:Place.val F K P π₂K<1:=
   (hlt_iff π₂ hπ₂0).mp (by rw[hπ₂, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
  have hπ₁_le:Place.val (constField F K) (ConstFiber F K) (e P) π₁'≤WithZero.exp (-1:ℤ):=by
   have hne:Place.val (constField F K) (ConstFiber F K) (e P) π₁'≠0:=(Valuation.ne_zero_iff _).mpr hπ₁'0
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₁_lt
   rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
  have hπ₂_le:Place.val F K P π₂K≤WithZero.exp (-1:ℤ):=by
   have hne:Place.val F K P π₂K≠0:=(Valuation.ne_zero_iff _).mpr hπ₂K0
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₂_lt
   rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
  have hπ₁_eq:Place.val (constField F K) (ConstFiber F K) (e P) π₁'=WithZero.exp (-1:ℤ):=by
   apply le_antisymm hπ₁_le
   by_contra hlt;push Not at hlt
   have hdiv_lt:Place.val (constField F K) (ConstFiber F K) (e P) (π₁'/π₂)<1:=by
    rw[map_div₀,hπ₂]
    exact(div_lt_one₀ (WithZero.zero_lt_coe _)).mpr hlt
   have hdiv_lt1:Place.val F K P (π₁/π₂K)<1:=
    (hlt_iff (π₁'/π₂) (div_ne_zero hπ₁'0 hπ₂0)).mp hdiv_lt
   rw[map_div₀,hπ₁] at hdiv_lt1
   have hpos:(0:WithZero (Multiplicative ℤ))<Place.val F K P π₂K:=
    WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hπ₂K0)
   exact not_lt.mpr hπ₂_le ((div_lt_one₀ hpos).mp hdiv_lt1)
  let k:ℤ:=Place.ord F K P xK
  have hk_val:Place.val F K P xK=WithZero.exp (-k):=by
   change Place.val F K P xK=WithZero.exp (-(if xK=0 then 0 else -WithZero.log (Place.val F K P xK)))
   rw[ite_eq_right hxK0,neg_neg,WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxK0)]
  let u:ConstFiber F K:=x/π₁'^k
  let uK:K:=u
  have hu0:u≠0:=div_ne_zero hx0 (zpow_ne_zero k hπ₁'0)
  have hu1:Place.val F K P uK=1:=by
   change Place.val F K P (xK/π₁^k)=1
   rw[map_div₀,map_zpow₀,hk_val,hπ₁, ←WithZero.exp_zsmul,smul_eq_mul,mul_neg_one,
    div_self WithZero.coe_ne_zero]
  have hu2:Place.val (constField F K) (ConstFiber F K) (e P) u=1:=(heq1_iff u hu0).mpr hu1
  have hx_eq:x=u*π₁'^k:=(div_mul_cancel₀ x (zpow_ne_zero k hπ₁'0)).symm
  have hxK_eq:xK=uK*π₁^k:=hx_eq
  rw[hx_eq,hxK_eq,map_mul,map_zpow₀,map_mul,map_zpow₀,hu1,hu2,one_mul,one_mul,hπ₁,hπ₁_eq]
 have hord_eq:∀P x,Place.ord (constField F K) (ConstFiber F K) (e P) x=Place.ord F K P x:=by
  intro P x
  let xK:K:=x
  change Place.ord (constField F K) (ConstFiber F K) (e P) x=Place.ord F K P xK
  by_cases hx0:x=0
  · have hxK:xK=0:=hx0
    unfold Place.ord
    rw[ite_eq_left hx0,ite_eq_left hxK]
  · have hxK:xK≠0:=hx0
    unfold Place.ord
    rw[ite_eq_right hx0,ite_eq_right hxK]
    exact congr_arg (fun v=> -WithZero.log v) (hval_eq P x)
 have hdeg_eq:∀P,Place.deg F K P =
   Module.finrank F (constField F K)*Place.deg (constField F K) (ConstFiber F K) (e P):=by
  intro P
  let V:=(Place.val F K P).valuationSubring
  let V':=(Place.val (constField F K) (ConstFiber F K) (e P)).valuationSubring
  have hV:V'=V:=hto_spec P
  let:Algebra F V:=
   RingHom.toAlgebra ((algebraMap F K).codRestrict V.toSubring fun c=>hval_F P c)
  let:Algebra (constField F K) V:=
   RingHom.toAlgebra ((algebraMap (constField F K) K).codRestrict V.toSubring
    fun c=>hval_F'_of_F V (hval_F P) c)
  let:Algebra (constField F K) V':=
   RingHom.toAlgebra ((algebraMap (constField F K) (ConstFiber F K)).codRestrict V'.toSubring
    fun c=>hval_C (e P) c)
  have:IsScalarTower F V K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  have:IsScalarTower (constField F K) V' (ConstFiber F K):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  have:IsScalarTower F (constField F K) V:=
   IsScalarTower.of_algebraMap_eq fun _=>Subtype.ext rfl
  have:IsScalarTower F (constField F K) (IsLocalRing.ResidueField V):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  rw[place_deg_eq_finrank_residueField P,place_deg_eq_finrank_residueField (e P)]
  have hres_eq:Module.finrank (constField F K) (IsLocalRing.ResidueField V') =
    Module.finrank (constField F K) (IsLocalRing.ResidueField V):=by
   let eVV:V' ≃ₐ[constField F K] V:=
    { toFun:=fun x=>⟨x.1,hV ▸ x.2⟩
      invFun:=fun y=>⟨y.1,hV.symm ▸ y.2⟩
      left_inv:=fun _=>Subtype.ext rfl
      right_inv:=fun _=>Subtype.ext rfl
      map_mul':=fun _ _=>Subtype.ext rfl
      map_add':=fun _ _=>Subtype.ext rfl
      commutes':=fun _=>Subtype.ext rfl }
   exact finrank_residueField_eq_of_algEquiv eVV
  have hfd_res:FiniteDimensional (constField F K) (IsLocalRing.ResidueField V):=by
   have hpos:0<Place.deg (constField F K) (ConstFiber F K) (e P):=Place.deg_pos _ _ (e P)
   rw[place_deg_eq_finrank_residueField (e P),hres_eq] at hpos
   exact Module.finite_of_finrank_pos hpos
  rw[hres_eq]
  exact(Module.finrank_mul_finrank F (constField F K) (IsLocalRing.ResidueField V)).symm
 exact⟨e,hval_eq,hord_eq,hdeg_eq⟩
private lemma not_sq_dvd_map_of_separable{E E':Type*} [Field E][Field E'][Algebra E E']
  [FiniteDimensional E E'][Algebra.IsSeparable E E']
  {f:E[X]}(hf_irr:Irreducible f){g:E'[X]}(hg_prime:Prime g):
  ¬ g^2∣f.map (algebraMap E E'):=by
 intro hsq
 have hf0:f≠0:=hf_irr.ne_zero
 have hg0:g≠0:=hg_prime.ne_zero
 obtain⟨α,hα⟩:=Field.exists_primitive_element E E'
 let m:E[X]:=minpoly E α
 have hm_sep:m.Separable:=Algebra.IsSeparable.isSeparable E α
 let bα:=IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=E) α)
 let eTop:IntermediateField.adjoin E ({α}:Set E') ≃ₐ[E] E':=
  (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
 let pb:PowerBasis E E':=bα.map eTop
 have hpb_gen:pb.gen=α:=rfl
 have hpb_dim:pb.dim=m.natDegree:=rfl
 let pf:Ideal E[X]:=Ideal.span ({f}:Set E[X])
 have:pf.IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible hf_irr
 let Lf:=E[X] ⧸ pf
 let:Field Lf:=Ideal.Quotient.field pf
 let q_f:E[X] →+* Lf:=Ideal.Quotient.mk pf
 let mL:Polynomial Lf:=m.map (algebraMap E Lf)
 have hmL_sep:mL.Separable:=hm_sep.map
 have hmin_map:∀c:E', ∃u:E[X],Polynomial.aeval α u=c:=by
  intro c
  refine⟨∑i:Fin pb.dim,Polynomial.monomial (i:ℕ) (pb.basis.repr c i), ?_⟩
  rw[map_sum]
  conv_rhs=>rw[←pb.basis.sum_repr c]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
   Polynomial.aeval_X,Algebra.smul_def,pb.basis_eq_pow,hpb_gen]
 let mL_id:Ideal (Polynomial Lf):=Ideal.span ({mL}:Set (Polynomial Lf))
 let Rquot:=Polynomial Lf ⧸ mL_id
 let eval_α:E[X] →ₐ[E] E':=Polynomial.aeval α
 have heval_surj:Function.Surjective eval_α:=fun c=>hmin_map c
 have heval_ker:RingHom.ker eval_α.toRingHom=Ideal.span ({m}:Set E[X]):=by
  ext u;rw[RingHom.mem_ker,Ideal.mem_span_singleton];exact minpoly.dvd_iff.symm
 let toRquot:E[X] →ₐ[E] Rquot:=
  (Ideal.Quotient.mkₐ Lf mL_id |>.restrictScalars E).comp (Polynomial.mapAlgHom (Algebra.ofId E Lf))
 have hto_ker:Ideal.span ({m}:Set E[X])≤RingHom.ker toRquot.toRingHom:=by
  rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
  change Ideal.Quotient.mk mL_id mL=0
  rw[Ideal.Quotient.eq_zero_iff_mem];exact Ideal.subset_span (Set.mem_singleton mL)
 let eF':(E[X] ⧸ Ideal.span ({m}:Set E[X])) ≃ₐ[E] E':=
  ((Ideal.quotientKerAlgEquivOfSurjective heval_surj).symm.trans
   (Ideal.quotientEquivAlgOfEq E heval_ker)).symm
 let ιF':E' →ₐ[E] Rquot:=
  (Ideal.Quotient.liftₐ (Ideal.span ({m}:Set E[X])) toRquot fun u hu=>hto_ker hu).comp eF'.symm.toAlgHom
 let Ψ:Polynomial E' →+* Rquot:=
  Polynomial.eval₂RingHom ιF'.toRingHom (Ideal.Quotient.mk mL_id (Polynomial.C (q_f Polynomial.X)))
 have hcomp_ι:ιF'.toRingHom.comp (algebraMap E E') =
   (Ideal.Quotient.mk mL_id).comp (Polynomial.C.comp (algebraMap E Lf)):=by
  ext c
  change (Ideal.Quotient.liftₐ (Ideal.span ({m}:Set E[X])) toRquot fun u hu=>hto_ker hu)
   (eF'.symm (algebraMap E E' c))=_
  rw[AlgEquiv.commutes]
  change toRquot (Polynomial.C c)=Ideal.Quotient.mk mL_id (Polynomial.C (algebraMap E Lf c))
  change Ideal.Quotient.mk mL_id (Polynomial.map (algebraMap E Lf) (Polynomial.C c))=_
  rw[Polynomial.map_C]
 have hΨ_map:∀q:E[X],Ψ (q.map (algebraMap E E'))=Ideal.Quotient.mk mL_id (Polynomial.C (q_f q)):=by
  intro q
  dsimp only[Ψ]
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_map,hcomp_ι]
  change Polynomial.eval₂RingHom ((Ideal.Quotient.mk mL_id).comp (Polynomial.C.comp (algebraMap E Lf)))
   (Ideal.Quotient.mk mL_id (Polynomial.C (q_f Polynomial.X))) q=_
  induction q using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add,map_add,map_add,map_add,ha,hb]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.eval₂_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
   rfl
 let f':E'[X]:=f.map (algebraMap E E')
 have hΨ_f':Ψ f'=0:=by
  rw[hΨ_map f]
  have hqf0:q_f f=0:=by
   rw[Ideal.Quotient.eq_zero_iff_mem];exact Ideal.subset_span (Set.mem_singleton f)
  rw[hqf0,map_zero,map_zero]
 obtain⟨k,hk⟩:=hsq
 let h:E'[X]:=g*k
 have hh2:f'∣h^2:=⟨k,by dsimp only[h,f'];rw[hk];ring⟩
 have hΨh2:(Ψ h)^2=0:=by
  obtain⟨u,hu⟩:=hh2
  rw[←map_pow,hu,map_mul,hΨ_f', ←map_zero Ψ, ←map_mul,zero_mul,map_zero]
 have hΨh0:Ψ h=0:=by
  obtain⟨r,hr⟩:=Ideal.Quotient.mk_surjective (Ψ h)
  rw[←hr] at hΨh2 ⊢
  rw[←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hΨh2
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have hmL_sqf:Squarefree mL:=hmL_sep.squarefree
  by_cases hr0:r=0
  · subst hr0;exact dvd_zero mL
  · rw[UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmL_sep.ne_zero
     (pow_ne_zero 2 hr0)] at hΨh2
    rw[UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmL_sep.ne_zero hr0]
    rw[Multiset.le_iff_count]
    intro q
    have hq_le1:(UniqueFactorizationMonoid.normalizedFactors mL).count q≤1:=by
     by_contra hgt;push Not at hgt
     have hq_mem:q∈UniqueFactorizationMonoid.normalizedFactors mL:=
      Multiset.count_pos.mp (by omega)
     have hq_irr:Irreducible q:=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
     have hq2_dvd:q^2∣mL:=by
      have h2le:Multiset.replicate 2 q≤UniqueFactorizationMonoid.normalizedFactors mL:=by
       rw[Multiset.le_iff_count]
       intro x
       rw[Multiset.count_replicate]
       split_ifs with hx
       · subst hx;omega
       · omega
      have hprod:=Multiset.prod_dvd_prod_of_le h2le
      rw[Multiset.prod_replicate] at hprod
      exact hprod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hmL_sep.ne_zero).dvd
     exact hq_irr.not_isUnit (hmL_sqf q (by simpa[sq] using hq2_dvd))
    have hq2:=Multiset.le_iff_count.mp hΨh2 q
    rw[UniqueFactorizationMonoid.normalizedFactors_pow,Multiset.count_nsmul] at hq2
    omega
 have hg_deg_pos:0<g.natDegree:=by
  by_contra h0
  have hg0':g.natDegree=0:=by omega
  have hgu:IsUnit g:=Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
   isUnit_iff_ne_zero.mpr (fun h0=>hg0 (by rw[Polynomial.eq_C_of_natDegree_eq_zero hg0',h0,map_zero])),
   (Polynomial.eq_C_of_natDegree_eq_zero hg0').symm⟩
  exact hg_prime.not_isUnit hgu
 have hh0:h≠0:=fun hh0'=>by
  have:f'=0:=by dsimp only[f'];rw[hk,show g^2*k=g*h from by dsimp only[h];ring,hh0',mul_zero]
  exact hf0 (Polynomial.map_injective (algebraMap E E') (algebraMap E E').injective (by simpa[f'] using this))
 have hh_lt:h.natDegree<f.natDegree:=by
  have hdeg_f':f'.natDegree=f.natDegree:=
   Polynomial.natDegree_map_eq_of_injective (algebraMap E E').injective f
  have hdeg_mul:f'.natDegree=g.natDegree+h.natDegree:=by
   have:f'=g*h:=by dsimp only[f',h];rw[hk];ring
   rw[this,Polynomial.natDegree_mul hg0 hh0]
  omega
 let u:Fin pb.dim→E[X]:=fun i=>
  ∑j∈Finset.range f.natDegree,Polynomial.monomial j (pb.basis.repr (h.coeff j) i)
 have hu_lt:∀i,(u i).natDegree<f.natDegree:=fun i=>by
  have hf_pos:0<f.natDegree:=by omega
  have hle:(u i).natDegree≤f.natDegree-1:=
   Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj=>
    (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
  omega
 have hh_decomp:h= ∑i:Fin pb.dim,(u i).map (algebraMap E E')*Polynomial.C (α^(i:ℕ)):=by
  ext j
  conv_rhs=>rw[←Polynomial.lcoeff_apply,map_sum]
  simp only[Polynomial.lcoeff_apply]
  by_cases hj:j<f.natDegree
  · have hterm:∀i:Fin pb.dim,
      ((u i).map (algebraMap E E')*Polynomial.C (α^(i:ℕ))).coeff j =
      (pb.basis.repr (h.coeff j) i)•(pb.basis i):=fun i=>by
     rw[Polynomial.coeff_mul_C,Polynomial.coeff_map]
     have huc:(u i).coeff j=pb.basis.repr (h.coeff j) i:=by
      dsimp only[u]
      rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single j]
      · simp[Polynomial.lcoeff_apply]
      · intro k _ hkj;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hkj]
      · intro hnot;exact absurd (Finset.mem_range.mpr hj) hnot
     rw[huc,Algebra.smul_def]
     congr 1
     exact(pb.basis_eq_pow i).symm
    simp_rw [hterm]
    exact(pb.basis.sum_repr (h.coeff j)).symm
  · have hhj:h.coeff j=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw[hhj]
    symm
    refine Finset.sum_eq_zero fun i _=> ?_
    rw[Polynomial.coeff_mul_C,Polynomial.coeff_map,
     Polynomial.coeff_eq_zero_of_natDegree_lt ((hu_lt i).trans_le (not_lt.mp hj)),
     map_zero,zero_mul]
 have hι_α:ιF' α=Ideal.Quotient.mk mL_id Polynomial.X:=by
  have hX:eF'.symm α=Ideal.Quotient.mk (Ideal.span ({m}:Set E[X])) Polynomial.X:=by
   apply eF'.injective
   rw[eF'.apply_symm_apply]
   have h1:eF' (Ideal.Quotient.mk (Ideal.span ({m}:Set E[X])) Polynomial.X)=eval_α Polynomial.X:=by
    dsimp only[eF']
    simp[Ideal.quotientKerAlgEquivOfSurjective,Ideal.quotientEquivAlgOfEq]
    rfl
   rw[h1]
   exact(Polynomial.aeval_X α).symm
  change (Ideal.Quotient.liftₐ (Ideal.span ({m}:Set E[X])) toRquot fun u hu=>hto_ker hu) (eF'.symm α)=_
  rw[hX]
  change Ideal.Quotient.mk mL_id (Polynomial.map (algebraMap E Lf) Polynomial.X)=_
  rw[Polynomial.map_X]
 let Rpoly:Polynomial Lf:= ∑i:Fin pb.dim,Polynomial.monomial (i:ℕ) (q_f (u i))
 have hΨ_eq:Ψ h=Ideal.Quotient.mk mL_id Rpoly:=by
  rw[hh_decomp,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[map_mul,hΨ_map (u i)]
  have hC:Ψ (Polynomial.C (α^(i:ℕ)))=Ideal.Quotient.mk mL_id (Polynomial.X^(i:ℕ)):=by
   dsimp only[Ψ]
   rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,map_pow]
   change (ιF' α)^(i:ℕ)=_
   rw[hι_α, ←map_pow]
  rw[hC, ←map_mul,Polynomial.C_mul_X_pow_eq_monomial]
 rw[hΨ_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hΨh0
 have hRpoly0:Rpoly=0:=by
  by_contra hne
  obtain⟨q_r,hqr⟩:=hΨh0
  have hqr0:q_r≠0:=fun h0=>hne (by rw[hqr,h0,mul_zero])
  have hdeg_mL:mL.natDegree=pb.dim:=by
   rw[hpb_dim]
   exact Polynomial.natDegree_map_eq_of_injective (algebraMap E Lf).injective m
  have hdeg_le:mL.natDegree≤Rpoly.natDegree:=by
   rw[hqr,Polynomial.natDegree_mul hmL_sep.ne_zero hqr0];omega
  have hdim_pos:0<pb.dim:=by
   rw[hpb_dim];exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=E) α)
  have hdeg_lt:Rpoly.natDegree≤pb.dim-1:=
   Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _=>
    (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.2)
  omega
 have hu0:∀i:Fin pb.dim,u i=0:=by
  intro i
  have hc:Rpoly.coeff (i:ℕ)=0:=by rw[hRpoly0,Polynomial.coeff_zero]
  have hcoeff_eq:Rpoly.coeff (i:ℕ)=q_f (u i):=by
   dsimp only[Rpoly]
   rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single i]
   · simp[Polynomial.lcoeff_apply]
   · intro j _ hji
     have:(j:ℕ)≠(i:ℕ):=fun h=>hji (Fin.ext h)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,this]
   · intro hnot;exact absurd (Finset.mem_univ i) hnot
  rw[hcoeff_eq] at hc
  have hf_dvd:f∣u i:=by
   rw[←Ideal.mem_span_singleton]
   exact(Ideal.Quotient.eq_zero_iff_mem).mp hc
  by_contra hui0
  have hle:=Polynomial.natDegree_le_of_dvd hf_dvd hui0
  exact not_lt.mpr hle (hu_lt i)
 apply hh0
 rw[hh_decomp]
 exact Finset.sum_eq_zero fun i _=>by rw[hu0 i,Polynomial.map_zero,zero_mul]
lemma ramificationIdx_constField_eq
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  (e:Place F K ≃ Place (constField F K) (ConstFiber F K))
  (hord:∀P x,Place.ord (constField F K) (ConstFiber F K) (e P) x=Place.ord F K P x)
  (P:Place F K):
  Place.ramificationIdx F K P =
   Place.ramificationIdx (constField F K) (ConstFiber F K) (e P):=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K

 have hF'_le:Module.finrank F (constField F K)≤Module.finrank (RatFunc F) K:=by
  have hmul:=finrank_constField_mul_constFiber F K
  have hpos:1≤Module.finrank (RatFunc (constField F K)) (ConstFiber F K):=Module.finrank_pos
  nlinarith
 have hF'_sep:Algebra.IsSeparable F (constField F K):=by
  apply isSeparable_of_finrank_lt_char
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (lt_of_le_of_lt hF'_le hlt)


 cases hP:P with
 | inr w=>

  have hQ_inr:∃w':HeightOneSpectrum (O_inf (constField F K) (ConstFiber F K)),e (Sum.inr w)=Sum.inr w':=by
   cases hQ:e (Sum.inr w) with
   | inr w'=>exact⟨w',rfl⟩
   | inl v'=>
    exfalso
    have hord_X:Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X)<0:=by
     have h1:=poleDivElem_X (F:=F) (K:=K)
     have h2:=congr_arg (fun D:Divisor F K=>D (Sum.inr w)) h1
     have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
     rw[poleDivElem_apply hX0,poleDivX_inr] at h2
     have hpos:=Place.ramificationIdx_pos F K (Sum.inr w)
     change 1≤w.asIdeal.ramificationIdx (InftyRing F) at hpos
     omega
    have hord_X':0≤Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
      (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X):=by
     have h1:=poleDivElem_X (F:=constField F K) (K:=ConstFiber F K)
     have h2:=congr_arg (fun D:Divisor (constField F K) (ConstFiber F K)=>D (Sum.inl v')) h1
     have hX0':algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
     rw[poleDivElem_apply hX0',poleDivX_inl] at h2
     omega
    have hXeq:(algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X:K) =
      algebraMap (RatFunc F) K RatFunc.X:=ratFuncConstToK_X F K
    rw[←hQ,hord (Sum.inr w),hXeq] at hord_X'
    omega
  obtain⟨w',hw'⟩:=hQ_inr
  rw[hw']
  have h1:=congr_arg (fun D:Divisor F K=>D (Sum.inr w)) (poleDivElem_X (F:=F) (K:=K))
  have h2:=congr_arg (fun D:Divisor (constField F K) (ConstFiber F K)=>D (Sum.inr w'))
   (poleDivElem_X (F:=constField F K) (K:=ConstFiber F K))
  have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
   (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
  have hX0':algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X≠0:=
   (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
  rw[poleDivElem_apply hX0,poleDivX_inr] at h1
  rw[poleDivElem_apply hX0',poleDivX_inr] at h2
  have hXeq:(algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X:K) =
    algebraMap (RatFunc F) K RatFunc.X:=ratFuncConstToK_X F K
  rw[←hw',hord (Sum.inr w),hXeq] at h2
  have he1:(w.asIdeal.ramificationIdx (InftyRing F):ℤ) =
    (w'.asIdeal.ramificationIdx (InftyRing (constField F K)):ℤ):=h1.symm.trans h2
  exact Int.ofNat.inj he1
 | inl v=>

  have hQ_inl:∃v':HeightOneSpectrum (O_fin (constField F K) (ConstFiber F K)),e (Sum.inl v)=Sum.inl v':=by
   cases hQ:e (Sum.inl v) with
   | inl v'=>exact⟨v',rfl⟩
   | inr w'=>
    exfalso
    have hord_X:0≤Place.ord F K (Sum.inl v) (algebraMap (RatFunc F) K RatFunc.X):=by
     have h1:=congr_arg (fun D:Divisor F K=>D (Sum.inl v)) (poleDivElem_X (F:=F) (K:=K))
     have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
     rw[poleDivElem_apply hX0,poleDivX_inl] at h1
     omega
    have hord_X':Place.ord (constField F K) (ConstFiber F K) (Sum.inr w')
      (algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X)<0:=by
     have h1:=congr_arg (fun D:Divisor (constField F K) (ConstFiber F K)=>D (Sum.inr w'))
      (poleDivElem_X (F:=constField F K) (K:=ConstFiber F K))
     have hX0':algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc (constField F K)) (ConstFiber F K)).injective).mpr RatFunc.X_ne_zero
     rw[poleDivElem_apply hX0',poleDivX_inr] at h1
     have hpos:=Place.ramificationIdx_pos (constField F K) (ConstFiber F K) (Sum.inr w')
     change 1≤w'.asIdeal.ramificationIdx (InftyRing (constField F K)) at hpos
     omega
    have hXeq:(algebraMap (RatFunc (constField F K)) (ConstFiber F K) RatFunc.X:K) =
      algebraMap (RatFunc F) K RatFunc.X:=ratFuncConstToK_X F K
    rw[←hQ,hord (Sum.inl v),hXeq] at hord_X'
    omega
  obtain⟨v',hv'⟩:=hQ_inl
  rw[hv']



  have hp_ne:v.asIdeal.under F[X]≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral F[X] (O_fin F K):=IsIntegralClosure.isIntegral_algebra F[X] K
   exact v.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p:HeightOneSpectrum F[X]:=⟨v.asIdeal.under F[X],inferInstance,hp_ne⟩
  have:v.asIdeal.LiesOver p.asIdeal:=⟨rfl⟩
  obtain⟨f,hf_gen⟩:=IsPrincipalIdealRing.principal p.asIdeal
  have hf_span:p.asIdeal=Ideal.span ({f}:Set F[X]):=by simpa[Ideal.submodule_span_eq] using hf_gen
  have hf0:f≠0:=fun h0=>hp_ne (by rw[show v.asIdeal.under F[X]=p.asIdeal from rfl,hf_span,h0,Ideal.span_singleton_zero])
  have hf_prime:Prime f:=(Ideal.span_singleton_prime hf0).mp (hf_span ▸ p.isPrime)
  have hf_irr:Irreducible f:=hf_prime.irreducible
  have hp'_ne:v'.asIdeal.under (Polynomial (constField F K))≠ ⊥ := by
   intro hbot
   have:Algebra.IsIntegral (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)):=
    IsIntegralClosure.isIntegral_algebra (Polynomial (constField F K)) (ConstFiber F K)
   exact v'.ne_bot (Ideal.eq_bot_of_under_eq_bot hbot)
  let p':HeightOneSpectrum (Polynomial (constField F K)):=⟨v'.asIdeal.under _,inferInstance,hp'_ne⟩
  have:v'.asIdeal.LiesOver p'.asIdeal:=⟨rfl⟩
  obtain⟨g,hg_gen⟩:=IsPrincipalIdealRing.principal p'.asIdeal
  have hg_span:p'.asIdeal=Ideal.span ({g}:Set (Polynomial (constField F K))):=by
   simpa[Ideal.submodule_span_eq] using hg_gen
  have hg0:g≠0:=fun h0=>hp'_ne (by rw[show v'.asIdeal.under _=p'.asIdeal from rfl,hg_span,h0,Ideal.span_singleton_zero])
  have hg_prime:Prime g:=(Ideal.span_singleton_prime hg0).mp (hg_span ▸ p'.isPrime)

  let f':Polynomial (constField F K):=f.map (algebraMap F (constField F K))
  have hf'_eq:algebraMap (Polynomial (constField F K)) (ConstFiber F K) f'=algebraMap F[X] K f:=by
   have h1:=ratFuncConstToK_map_ratFunc F K (algebraMap F[X] (RatFunc F) f)
   rw[ratFuncMapConst_algebraMap F K f] at h1
   change ratFuncConstToK F K (algebraMap (Polynomial (constField F K)) (RatFunc (constField F K)) f') =
    algebraMap F[X] K f
   rw[h1,IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]

  have hord_f:Place.ord F K (Sum.inl v) (algebraMap F[X] K f)=(v.asIdeal.ramificationIdx F[X]:ℤ):=by
   have hval_p:p.intValuation f=WithZero.exp (-1:ℤ):=by
    have hirr:Irreducible p.asIdeal:=(Ideal.prime_of_isPrime p.ne_bot p.isPrime).irreducible
    rw[p.intValuation_if_neg hf0, ←hf_span,
     Ideal.count_associates_factors_eq p.ne_bot p.isPrime p.ne_bot,
     UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
     normalize_eq,Multiset.count_singleton_self]
    simp
   have hval_f:v.valuation K (algebraMap F[X] K f) =
     WithZero.exp (-(v.asIdeal.ramificationIdx F[X]:ℤ)):=by
    rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,
     ←HeightOneSpectrum.valuation_liesOver (A:=F[X]) (K:=RatFunc F) (L:=K) p v,
     HeightOneSpectrum.valuation_of_algebraMap,hval_p, ←WithZero.exp_nsmul]
    simp
   have hfK:algebraMap F[X] K f≠0:=by
    rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
    exact(map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
     ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
   unfold Place.ord;rw[ite_eq_right hfK]
   change -WithZero.log (v.valuation K (algebraMap F[X] K f))=_
   rw[hval_f,WithZero.log_exp,neg_neg]

  have hgf':g∣f':=by
   rw[←Ideal.mem_span_singleton, ←hg_span]
   change algebraMap (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)) f'∈v'.asIdeal
   rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ←HeightOneSpectrum.valuation_of_algebraMap (K:=ConstFiber F K)]
   change v'.valuation (ConstFiber F K)
    (algebraMap (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)
     (algebraMap (Polynomial (constField F K)) (O_fin (constField F K) (ConstFiber F K)) f'))<1
   rw[←IsScalarTower.algebraMap_apply (Polynomial (constField F K))
    (O_fin (constField F K) (ConstFiber F K)) (ConstFiber F K)]
   have hord_pos:0<Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
     (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f'):=by
    rw[←hv',hord (Sum.inl v),hf'_eq,hord_f]
    exact Nat.cast_pos.mpr (Place.ramificationIdx_pos F K (Sum.inl v))
   have hfK':algebraMap (Polynomial (constField F K)) (ConstFiber F K) f'≠0:=by
    rw[hf'_eq,IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
    exact(map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
     ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
   unfold Place.ord at hord_pos;rw[ite_eq_right hfK'] at hord_pos
   change 0 < -WithZero.log (v'.valuation (ConstFiber F K)
    (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f')) at hord_pos
   have hne:v'.valuation (ConstFiber F K)
     (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f')≠0:=
    (Valuation.ne_zero_iff _).mpr hfK'
   rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
  have hnot_g2:¬ g^2∣f':=not_sq_dvd_map_of_separable hf_irr hg_prime

  have hval_p':p'.intValuation f'=WithZero.exp (-1:ℤ):=by
   obtain⟨k,hk⟩:=hgf'
   have hk_not_g:¬ g∣k:=fun hgk=>hnot_g2 (by
    obtain⟨t,rfl⟩:=hgk;exact⟨t,by rw[hk];ring⟩)
   have hk_not_p':k∉p'.asIdeal:=by rw[hg_span,Ideal.mem_span_singleton];exact hk_not_g
   have hg_val:p'.intValuation g=WithZero.exp (-1:ℤ):=by
    have hirr:Irreducible p'.asIdeal:=(Ideal.prime_of_isPrime p'.ne_bot p'.isPrime).irreducible
    rw[p'.intValuation_if_neg hg0, ←hg_span,
     Ideal.count_associates_factors_eq p'.ne_bot p'.isPrime p'.ne_bot,
     UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
     normalize_eq,Multiset.count_singleton_self]
    simp
   have hk_val:p'.intValuation k=1:=p'.intValuation_eq_one_iff.mpr hk_not_p'
   rw[hk,map_mul,hg_val,hk_val,mul_one]
  have hord_f':Place.ord (constField F K) (ConstFiber F K) (Sum.inl v')
    (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') =
    (v'.asIdeal.ramificationIdx (Polynomial (constField F K)):ℤ):=by
   have hval_f':v'.valuation (ConstFiber F K) (algebraMap (Polynomial (constField F K)) (ConstFiber F K) f') =
     WithZero.exp (-(v'.asIdeal.ramificationIdx (Polynomial (constField F K)):ℤ)):=by
    rw[IsScalarTower.algebraMap_apply (Polynomial (constField F K)) (RatFunc (constField F K)) (ConstFiber F K),
     ←HeightOneSpectrum.valuation_liesOver (A:=Polynomial (constField F K))
      (K:=RatFunc (constField F K)) (L:=ConstFiber F K) p' v',
     HeightOneSpectrum.valuation_of_algebraMap,hval_p', ←WithZero.exp_nsmul]
    simp
   have hfK:algebraMap (Polynomial (constField F K)) (ConstFiber F K) f'≠0:=by
    rw[hf'_eq,IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
    exact(map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr
     ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hf0)
   unfold Place.ord;rw[ite_eq_right hfK]
   change -WithZero.log (v'.valuation (ConstFiber F K) _)=_
   rw[hval_f',WithZero.log_exp,neg_neg]
  rw[←hv',hord (Sum.inl v),hf'_eq,hord_f] at hord_f'
  exact Int.ofNat.inj hord_f'
lemma deg_diffDiv_constField
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F):
  letI:=finiteDimensional_constField F K
  Divisor.deg F K (diffDiv F K) =
   2*(Module.finrank F (constField F K):ℤ)*((genus (constField F K) (ConstFiber F K):ℤ)-1) +
    2*(Module.finrank (RatFunc F) K:ℤ):=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 obtain⟨e,_,hord,hdeg⟩:=exists_place_equiv_constField F K
 have hchar:ringChar (constField F K)=ringChar F:=by
  have:CharP (constField F K) (ringChar F):=
   (RingHom.charP_iff_charP (algebraMap F (constField F K)) (ringChar F)).mp (ringChar.charP F)
  exact ringChar.eq (constField F K) (ringChar F)
 have htame':ringChar (constField F K)=0 ∨
   Module.finrank (RatFunc (constField F K)) (ConstFiber F K)<ringChar (constField F K):=by
  rw[hchar]
  have hmul:=finrank_constField_mul_constFiber F K
  have hpos:1≤Module.finrank F (constField F K):=Module.finrank_pos
  rcases htame with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (by nlinarith)
 have hdiff_eq:∀P,diffDiv (constField F K) (ConstFiber F K) (e P)=diffDiv F K P:=fun P=>by
  rw[tame_diffDiv_apply F K htame P,
   tame_diffDiv_apply (constField F K) (ConstFiber F K) htame' (e P),
   ramificationIdx_constField_eq F K htame e hord P]
 have hdeg_scale:Divisor.deg F K (diffDiv F K) =
   (Module.finrank F (constField F K):ℤ) *
    Divisor.deg (constField F K) (ConstFiber F K) (diffDiv (constField F K) (ConstFiber F K)):=by
  unfold Divisor.deg
  rw[Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  have hsupp:(diffDiv (constField F K) (ConstFiber F K)).support =
    (diffDiv F K).support.map e.toEmbedding:=by
   ext Q;simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
   constructor
   · intro hQ;refine⟨e.symm Q, ?_,e.apply_symm_apply Q⟩
     rwa[←hdiff_eq (e.symm Q),e.apply_symm_apply Q]
   · rintro ⟨P,hP,rfl⟩;rwa[hdiff_eq P]
  rw[hsupp,Finset.sum_map]
  refine Finset.sum_congr rfl fun P _=> ?_
  simp only[Equiv.toEmbedding_apply,hdiff_eq P,hdeg P,Nat.cast_mul];ring
 rw[hdeg_scale,riemannHurwitz_different (constField F K) (ConstFiber F K)]
 have hmul_z:((Module.finrank F (constField F K):ℤ) *
   (Module.finrank (RatFunc (constField F K)) (ConstFiber F K):ℤ)) =
   (Module.finrank (RatFunc F) K:ℤ):=by
  exact_mod_cast finrank_constField_mul_constFiber F K
 linear_combination 2*hmul_z
theorem finrank_constFiber_eq_one_of_deg_diffDiv_eq_zero
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  (h0:Divisor.deg F K (diffDiv F K)=0):
  Module.finrank (RatFunc (constField F K)) (ConstFiber F K)=1:=by
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 have hRH:=deg_diffDiv_constField F K htame
 rw[h0] at hRH
 have hmul:(Module.finrank F (constField F K):ℤ) *
   (Module.finrank (RatFunc (constField F K)) (ConstFiber F K):ℤ) =
   (Module.finrank (RatFunc F) K:ℤ):=by
  exact_mod_cast finrank_constField_mul_constFiber F K
 have hpos_r:(1:ℤ)≤(Module.finrank F (constField F K):ℤ):=
  Nat.one_le_cast.mpr Module.finrank_pos
 have hpos_d':(1:ℤ)≤(Module.finrank (RatFunc (constField F K)) (ConstFiber F K):ℤ):=
  Nat.one_le_cast.mpr Module.finrank_pos
 have hg_nn:(0:ℤ)≤(genus (constField F K) (ConstFiber F K):ℤ):=Nat.cast_nonneg _
 have hfac:(Module.finrank F (constField F K):ℤ) *
   (2*(genus (constField F K) (ConstFiber F K):ℤ)-2 +
    2*(Module.finrank (RatFunc (constField F K)) (ConstFiber F K):ℤ))=0:=by
  linear_combination -hRH+2*hmul
 have hzero:2*(genus (constField F K) (ConstFiber F K):ℤ)-2 +
   2*(Module.finrank (RatFunc (constField F K)) (ConstFiber F K):ℤ)=0:=
  (mul_eq_zero.mp hfac).resolve_left (by omega)
 omega
lemma pushforward_coker_linearIndependent_bound_tame
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  {Δ:Divisor F K}{s:Fin (Module.finrank (RatFunc F) K)→K}
  (hs_indep:LinearIndependent (RatFunc F) s)
  (hs_mem:∀i,s i∈rrSpace F K Δ)
  {r:ℕ}(q:Fin r→pushforwardCoker F K Δ s)
  (hq:letI:=isScalarTower_F_poly_K F K;LinearIndependent F q):
  2*(r:ℤ)+Divisor.deg F K (diffDiv F K)≤2*Divisor.deg F K Δ:=by
 let:IsScalarTower F F[X] K:=isScalarTower_F_poly_K F K
 let:FiniteDimensional F (constField F K):=finiteDimensional_constField F K
 let d:ℕ:=Module.finrank (RatFunc F) K
 have hd_pos:1≤d:=Module.finrank_pos
 obtain⟨e,hval_e,hord_e,hdeg_e⟩:=exists_place_equiv_constField F K
 let F':=constField F K
 let K':=ConstFiber F K
 let c_dim:ℕ:=Module.finrank F F'
 have hc_pos:1≤c_dim:=Module.finrank_pos
 let d':ℕ:=Module.finrank (RatFunc F') K'
 have hmul_cd:c_dim*d'=d:=finrank_constField_mul_constFiber F K

 have hlift:∀j:Fin r, ∃y:finiteRRSpace F K Δ,Submodule.Quotient.mk y=q j:=
  fun j=>Submodule.Quotient.mk_surjective _ (q j)
 choose y hy using hlift
 have hinf_fin:Finite (HeightOneSpectrum (O_inf F K)):=finite_inftyPlaces F K
 let:Fintype (HeightOneSpectrum (O_inf F K)):=Fintype.ofFinite _
 let m_inf:ℕ:=
  (Finset.univ.sup fun j:Fin r=>Finset.univ.sup fun w:HeightOneSpectrum (O_inf F K)=>
   (WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat)
 let g':ℕ:=genus F' K'

 let Δ':Divisor F' K':=Finsupp.equivMapDomain e Δ
 have hΔ'_apply:∀P:Place F K,Δ' (e P)=Δ P:=fun P=>by
  simp only[Δ',Finsupp.equivMapDomain_apply,e.symm_apply_apply]
 have hdeg_Δ:Divisor.deg F K Δ=(c_dim:ℤ)*Divisor.deg F' K' Δ':=by
  unfold Divisor.deg
  rw[Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  have hsupp:Δ'.support=Δ.support.map e.toEmbedding:=by
   ext Q;simp only[Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
   constructor
   · intro hQ;refine⟨e.symm Q, ?_,e.apply_symm_apply Q⟩
     rwa[←hΔ'_apply (e.symm Q),e.apply_symm_apply Q]
   · rintro ⟨P,hP,rfl⟩;rwa[hΔ'_apply P]
  rw[hsupp,Finset.sum_map]
  refine Finset.sum_congr rfl fun P _=> ?_
  simp only[Equiv.toEmbedding_apply,hΔ'_apply P,hdeg_e P,Nat.cast_mul];ring
 let n:ℕ:=max m_inf (2*g'+(|Divisor.deg F' K' Δ'|).toNat+1)
 let D_n:Divisor F K:=Δ+(n:ℤ)•poleDivX F K
 let D'_n:Divisor F' K':=Δ'+(n:ℤ)•poleDivX F' K'
 have hD'_apply:∀P:Place F K,D'_n (e P)=D_n P:=by
  intro P
  simp only[D_n,D'_n,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hΔ'_apply P]
  congr 2
  rw[←poleDivElem_X (F:=F) (K:=K), ←poleDivElem_X (F:=F') (K:=K')]
  have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
   (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
  have hX0':algebraMap (RatFunc F') K' RatFunc.X≠0:=
   (map_ne_zero_iff _ (algebraMap (RatFunc F') K').injective).mpr RatFunc.X_ne_zero
  rw[poleDivElem_apply hX0,poleDivElem_apply hX0',hord_e P]
  have hXeq:(algebraMap (RatFunc F') K' RatFunc.X:K)=algebraMap (RatFunc F) K RatFunc.X:=
   ratFuncConstToK_X F K
  rw[hXeq]

 have hrr_mem_iff:∀x:K,x∈rrSpace F K D_n↔(x:K')∈rrSpace F' K' D'_n:=by
  intro x;constructor
  · intro hx Q
    have h1:=hx (e.symm Q)
    rw[←hval_e (e.symm Q) x, ←hD'_apply (e.symm Q),e.apply_symm_apply Q] at h1
    exact h1
  · intro hx P
    have h1:=hx (e P)
    rw[hval_e P x,hD'_apply P] at h1
    exact h1

 have hmem_sX:∀(i:Fin d) (k:Fin (n+1)),
   algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i∈rrSpace F K D_n:=by
  intro i k P
  cases P with
  | inl v=>
   change v.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i) ≤
    WithZero.exp (D_n (Sum.inl v))
   rw[map_mul,IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]
   have hD:D_n (Sum.inl v)=Δ (Sum.inl v):=by simp[D_n,poleDivX_inl]
   rw[hD]
   exact(mul_le_mul' (v.valuation_le_one _) (hs_mem i (Sum.inl v))).trans (by rw[one_mul])
  | inr w=>
   change w.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i) ≤
    WithZero.exp (D_n (Sum.inr w))
   rw[map_mul]
   have hX_val:w.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))) =
     WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (InftyRing F):ℤ)):=by
    rw[map_pow,map_pow]
    have h1:Place.val F K (Sum.inr w) (algebraMap F[X] K Polynomial.X) =
      WithZero.exp (w.asIdeal.ramificationIdx (InftyRing F):ℤ):=by
     have hX0:algebraMap (RatFunc F) K RatFunc.X≠0:=
      (map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
     have hXeq:algebraMap F[X] K Polynomial.X=algebraMap (RatFunc F) K RatFunc.X:=by
      rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K];rfl
     have hp:=congr_arg (fun D:Divisor F K=>D (Sum.inr w)) (poleDivElem_X (F:=F) (K:=K))
     rw[poleDivElem_apply hX0,poleDivX_inr] at hp
     have hpos:0≤(w.asIdeal.ramificationIdx (InftyRing F):ℤ):=Nat.cast_nonneg _
     have hord:Place.ord F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X) =
       -(w.asIdeal.ramificationIdx (InftyRing F):ℤ):=by
      have h1:=Place.ramificationIdx_pos F K (Sum.inr w)
      change 1≤w.asIdeal.ramificationIdx (InftyRing F) at h1
      omega
     unfold Place.ord at hord;rw[ite_eq_right hX0] at hord
     have hval_ne:Place.val F K (Sum.inr w) (algebraMap (RatFunc F) K RatFunc.X)≠0:=
      (Valuation.ne_zero_iff _).mpr hX0
     rw[hXeq, ←WithZero.exp_log hval_ne]
     congr 1;omega
    change (Place.val F K (Sum.inr w) (algebraMap F[X] K Polynomial.X))^(k:ℕ)=_
    rw[h1, ←WithZero.exp_nsmul,nsmul_eq_mul]
   rw[hX_val]
   have h2:=hs_mem i (Sum.inr w)
   calc WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (InftyRing F):ℤ))*w.valuation K (s i)
     ≤ WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (InftyRing F):ℤ)) *
       WithZero.exp (Δ (Sum.inr w)):=mul_le_mul' le_rfl h2
    _=WithZero.exp (Δ (Sum.inr w)+(k:ℤ)*(w.asIdeal.ramificationIdx (InftyRing F):ℤ)):=by
      rw[←WithZero.exp_add];congr 1;ring
    _≤WithZero.exp (D_n (Sum.inr w)):=by
      rw[WithZero.exp_le_exp]
      simp only[D_n,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,poleDivX_inr]
      have hk_le:(k:ℤ)≤(n:ℤ):=by exact_mod_cast Nat.le_of_lt_succ k.2
      have he_nn:(0:ℤ)≤(w.asIdeal.ramificationIdx (InftyRing F):ℤ):=Nat.cast_nonneg _
      nlinarith
 have hmem_y:∀j:Fin r,(y j).1∈rrSpace F K D_n:=by
  intro j P
  cases P with
  | inl v=>
   have hD:D_n (Sum.inl v)=Δ (Sum.inl v):=by simp[D_n,poleDivX_inl]
   rw[hD];exact(y j).2 v
  | inr w=>
   by_cases hy0:(y j).1=0
   · rw[hy0];simp
   · have hle_m:((WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat:ℤ)≤(n:ℤ):=by
      have h1:(WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat≤ m_inf:=by
       refine le_trans ?_ (Finset.le_sup (f:=fun j':Fin r=>
        Finset.univ.sup fun w':HeightOneSpectrum (O_inf F K)=>
         (WithZero.log (w'.valuation K (y j').1)-Δ (Sum.inr w')).toNat) (Finset.mem_univ j))
       exact Finset.le_sup (f:=fun w':HeightOneSpectrum (O_inf F K)=>
        (WithZero.log (w'.valuation K (y j).1)-Δ (Sum.inr w')).toNat) (Finset.mem_univ w)
      exact_mod_cast h1.trans (le_max_left _ _)
     have hne:w.valuation K (y j).1≠0:=(Valuation.ne_zero_iff _).mpr hy0
     change w.valuation K (y j).1≤WithZero.exp (D_n (Sum.inr w))
     rw[←WithZero.exp_log hne,WithZero.exp_le_exp]
     simp only[D_n,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,poleDivX_inr]
     have he_pos:(1:ℤ)≤(w.asIdeal.ramificationIdx (InftyRing F):ℤ):=by
      exact_mod_cast Place.ramificationIdx_pos F K (Sum.inr w)
     have htoNat:=Int.self_le_toNat (WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w))
     nlinarith
 let Φ:(Fin d×Fin (n+1)→F)×(Fin r→F) →ₗ[F] rrSpace F K D_n:=
  { toFun:=fun ⟨a,b⟩=>
     ⟨(∑p:Fin d×Fin (n+1),a p•(algebraMap F[X] K (Polynomial.X^(p.2:ℕ))*s p.1)) +
     (∑j:Fin r,b j•(y j).1),
      add_mem (Submodule.sum_mem _ fun p _=>Submodule.smul_mem _ _ (hmem_sX p.1 p.2))
       (Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (hmem_y j))⟩
    map_add':=fun ⟨a₁,b₁⟩ ⟨a₂,b₂⟩=>Subtype.ext (by
     change (∑p,(a₁ p+a₂ p)•_)+(∑j,(b₁ j+b₂ j)•_) =
      ((∑p,a₁ p•_)+(∑j,b₁ j•_))+((∑p,a₂ p•_)+(∑j,b₂ j•_))
     simp only[add_smul,Finset.sum_add_distrib]
     abel)
    map_smul':=fun c ⟨a,b⟩=>Subtype.ext (by
     change (∑p,(c*a p)•_)+(∑j,(c*b j)•_) =
      c•((∑p,a p•_)+(∑j,b j•_))
     simp only[mul_smul, ←Finset.smul_sum,smul_add]) }
 have hΦ_inj:Function.Injective Φ:=by
  rw[injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ hab
  have hval:(∑p:Fin d×Fin (n+1),a p•(algebraMap F[X] K (Polynomial.X^(p.2:ℕ))*s p.1)) +
    (∑j:Fin r,b j•(y j).1)=0:=congr_arg Subtype.val hab
  let poly:Fin d→F[X]:=fun i=> ∑k:Fin (n+1),Polynomial.C (a (i,k))*Polynomial.X^(k:ℕ)
  have hsum_poly: ∑p:Fin d×Fin (n+1),a p•(algebraMap F[X] K (Polynomial.X^(p.2:ℕ))*s p.1) =
    ∑i:Fin d,(poly i)•s i:=by
   rw[Fintype.sum_prod_type]
   refine Finset.sum_congr rfl fun i _=> ?_
   dsimp only[poly]
   rw[Finset.sum_smul]
   refine Finset.sum_congr rfl fun k _=> ?_
   rw[Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
   congr 1
   change algebraMap F K (a (i,k))=algebraMap F[X] K (algebraMap F F[X] (a (i,k)))
   exact IsScalarTower.algebraMap_apply F F[X] K _
  rw[hsum_poly] at hval
  have hq_zero: ∑j:Fin r,b j•q j=0:=by
   have hmem_push: ∑j:Fin r,b j•(y j).1∈pushforwardSubmod F K s:=by
    have hneg: ∑j:Fin r,b j•(y j).1= -(∑i:Fin d,(poly i)•s i):=
     eq_neg_of_add_eq_zero_right hval
    rw[hneg]
    exact neg_mem (Submodule.sum_mem _ fun i _=>
     Submodule.smul_mem _ (poly i) (Submodule.subset_span ⟨i,rfl⟩))
   let S_sub:=(pushforwardSubmod F K s).comap (finiteRRSpace F K Δ).subtype
   have hsub_eq: ∑j:Fin r,b j•q j =
     S_sub.mkQ (∑j:Fin r,b j•y j):=by
    rw[map_sum]
    refine Finset.sum_congr rfl fun j _=> ?_
    rw[←hy j]
    change b j•S_sub.mkQ (y j)=S_sub.mkQ (b j•y j)
    exact(map_smul (S_sub.restrictScalars F).mkQ (b j) (y j)).symm
   rw[hsub_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
   change (∑j:Fin r,b j•y j).1∈pushforwardSubmod F K s
   simpa only[Submodule.coe_sum,Submodule.coe_smul_of_tower] using hmem_push
  have hb0:b=0:=funext fun j=>Fintype.linearIndependent_iff.mp hq b hq_zero j
  rw[hb0] at hval
  simp only[Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] at hval
  have hrat_zero: ∑i:Fin d,(algebraMap F[X] (RatFunc F) (poly i))•s i=0:=by
   simpa only[Algebra.smul_def, ←IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using hval
  have hpoly0:∀i:Fin d,poly i=0:=fun i=>
   (map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp
    (Fintype.linearIndependent_iff.mp hs_indep _ hrat_zero i)
  have ha0:a=0:=by
   funext ⟨i,k⟩
   have hc:=congr_arg (fun p:F[X]=>p.coeff (k:ℕ)) (hpoly0 i)
   dsimp only[poly] at hc
   rw[←Polynomial.lcoeff_apply,map_sum,Polynomial.coeff_zero] at hc
   rw[Finset.sum_eq_single k] at hc
   · simpa[Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow] using hc
   · intro k' _ hne
     have hne':(k:ℕ)≠(k':ℕ):=fun h=>hne (Fin.ext h.symm)
     simp[Polynomial.lcoeff_apply,hne']
   · intro hk_not;exact absurd (Finset.mem_univ k) hk_not
  exact Prod.ext ha0 hb0

 let:Module F (rrSpace F' K' D'_n):=Module.compHom (rrSpace F' K' D'_n) (algebraMap F F')
 have:IsScalarTower F F' (rrSpace F' K' D'_n):=IsScalarTower.of_algebraMap_smul fun _ _=>rfl
 let eRR:rrSpace F K D_n ≃ₗ[F] rrSpace F' K' D'_n:=
  { toFun:=fun x=>⟨x.1,(hrr_mem_iff x.1).mp x.2⟩
    invFun:=fun y=>⟨y.1,(hrr_mem_iff y.1).mpr y.2⟩
    left_inv:=fun _=>Subtype.ext rfl
    right_inv:=fun _=>Subtype.ext rfl
    map_add':=fun _ _=>Subtype.ext rfl
    map_smul':=fun c x=>Subtype.ext (by
     change c•x.1=(algebraMap F F' c)•(x.1:K')
     rw[Algebra.smul_def,Algebra.smul_def, ←IsScalarTower.algebraMap_apply F F' K]) }
 have hfd_RR':FiniteDimensional F' (rrSpace F' K' D'_n):=finiteDimensional_rrSpace F' K' D'_n
 have hfd_RR'_F:FiniteDimensional F (rrSpace F' K' D'_n):=
  Module.Finite.trans F' (rrSpace F' K' D'_n)
 have hfd_RR:FiniteDimensional F (rrSpace F K D_n):=
  Module.Finite.equiv eRR.symm
 have hfin_RR:Module.finrank F (rrSpace F K D_n)=c_dim*rrDim F' K' D'_n:=by
  rw[eRR.finrank_eq]
  exact(Module.finrank_mul_finrank F F' (rrSpace F' K' D'_n)).symm
 have hfin_le:=LinearMap.finrank_le_finrank_of_injective hΦ_inj
 rw[Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi_fintype,hfin_RR] at hfin_le
 simp only[Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
  Fintype.card_fin,smul_eq_mul,mul_one] at hfin_le

 have hdeg_D'n:Divisor.deg F' K' D'_n=Divisor.deg F' K' Δ'+(n:ℤ)*(d':ℤ):=by
  rw[Divisor.deg_add,Divisor.deg_smul,deg_poleDivX F' K']
 have hdeg_W_sub:Divisor.deg F' K' (canonicalDiv F' K'-D'_n)<0:=by
  rw[Divisor.deg_sub,deg_canonicalDiv F' K',hdeg_D'n]
  have habs: -(|Divisor.deg F' K' Δ'|)≤Divisor.deg F' K' Δ':=neg_abs_le _
  have hn2:2*g'+(|Divisor.deg F' K' Δ'|).toNat+1≤n:=le_max_right _ _
  have hn2_z:2*(g':ℤ) + |Divisor.deg F' K' Δ'| + 1≤(n:ℤ):=by
   have hcast:((2*g'+(|Divisor.deg F' K' Δ'|).toNat+1:ℕ):ℤ)≤(n:ℤ):=Nat.cast_le.mpr hn2
   simpa[Int.toNat_of_nonneg (abs_nonneg _)] using hcast
  have hd'_z:(1:ℤ)≤(d':ℤ):=Nat.one_le_cast.mpr Module.finrank_pos
  nlinarith
 have hrr_W:rrDim F' K' (canonicalDiv F' K'-D'_n)=0:=
  rrDim_eq_zero_of_deg_lt_zero F' K' hdeg_W_sub
 have hRR:=riemannRoch F' K' D'_n
 rw[hrr_W,Nat.cast_zero,sub_zero,hdeg_D'n] at hRR
 have hle_z:((d*(n+1)+r:ℕ):ℤ)≤((c_dim*rrDim F' K' D'_n:ℕ):ℤ):=
  Nat.cast_le.mpr hfin_le
 push_cast at hle_z
 rw[hRR] at hle_z
 have hRH:=deg_diffDiv_constField F K htame
 have hmul_z:(c_dim:ℤ)*(d':ℤ)=(d:ℤ):=by exact_mod_cast hmul_cd
 have hmul_c:(c_dim:ℤ)*(Divisor.deg F' K' Δ'+(n:ℤ)*(d':ℤ)+1-(g':ℤ)) =
   Divisor.deg F K Δ+(n:ℤ)*(d:ℤ)+(c_dim:ℤ)*(1-(g':ℤ)):=by
  rw[hdeg_Δ];linear_combination (n:ℤ)*hmul_z
 rw[hmul_c] at hle_z
 change Divisor.deg F K (diffDiv F K)=2*(c_dim:ℤ)*((g':ℤ)-1)+2*(d:ℤ) at hRH
 linarith
theorem pushforward_cokernel_bound_tame
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  {Δ:Divisor F K}{s:Fin (Module.finrank (RatFunc F) K)→K}
  (hs_indep:LinearIndependent (RatFunc F) s)
  (hs_mem:∀i,s i∈rrSpace F K Δ):
  letI:=isScalarTower_F_poly_K F K
  FiniteDimensional F (pushforwardCoker F K Δ s) ∧
   2*(Module.finrank F (pushforwardCoker F K Δ s):ℤ)+Divisor.deg F K (diffDiv F K) ≤
    2*Divisor.deg F K Δ:=by
 let:IsScalarTower F F[X] K:=isScalarTower_F_poly_K F K
 let b:=Module.Basis.ofVectorSpace F (pushforwardCoker F K Δ s)
 have hfin_idx:Finite (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)):=by
  by_contra hinf
  rw[not_finite_iff_infinite] at hinf
  let B:ℕ:=(2 * |Divisor.deg F K Δ|).toNat+1
  let emb:Fin B→Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s):=
   fun i=>Infinite.natEmbedding _ i.1
  have hemb_inj:Function.Injective emb:=fun i j hij=>
   Fin.ext ((Infinite.natEmbedding _).injective hij)
  have hli:LinearIndependent F (b ∘ emb):=b.linearIndependent.comp emb hemb_inj
  have hbound:=pushforward_coker_linearIndependent_bound_tame F K htame hs_indep hs_mem (b ∘ emb) hli
  have hdiff_nn:0≤Divisor.deg F K (diffDiv F K):=by
   unfold Divisor.deg;rw[Finsupp.sum]
   exact Finset.sum_nonneg fun P _=>mul_nonneg (diffDiv_nonneg F K P) (Nat.cast_nonneg _)
  have hle_abs:Divisor.deg F K Δ≤ |Divisor.deg F K Δ| := le_abs_self _
  have hB_cast:(B:ℤ)=2 * |Divisor.deg F K Δ| + 1:=by
   simp only[B,Nat.cast_add,Nat.cast_one]
   rw[Int.toNat_of_nonneg (by positivity)]
  linarith
 let:Fintype (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)):=Fintype.ofFinite _
 have hfd:FiniteDimensional F (pushforwardCoker F K Δ s):=Module.Finite.of_basis b
 let e:=Fintype.equivFin (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s))
 let b':=b.reindex e
 have hcard:Fintype.card (Module.Basis.ofVectorSpaceIndex F (pushforwardCoker F K Δ s)) =
   Module.finrank F (pushforwardCoker F K Δ s):=(Module.finrank_eq_card_basis b).symm
 have hbound:=pushforward_coker_linearIndependent_bound_tame F K htame hs_indep hs_mem b' b'.linearIndependent
 rw[hcard] at hbound
 exact⟨hfd,hbound⟩
theorem different_deg_le_two_mul_deg_of_span_tame
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  {Δ:Divisor F K}{S:Set K}
  (hS_mem:S⊆rrSpace F K Δ)
  (hS_span:Submodule.span (RatFunc F) S= ⊤):
  Divisor.deg F K (diffDiv F K)≤2*Divisor.deg F K Δ:=by
 obtain⟨b,hb_sub,hb_span,hb_li⟩:=exists_linearIndependent (RatFunc F) S
 let b_basis:Module.Basis b (RatFunc F) K:=
  Module.Basis.mk hb_li (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hb_span,hS_span])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc F) K:=
  (Module.finrank_eq_card_basis b_basis).symm
 let e:Fin (Module.finrank (RatFunc F) K) ≃ b:=(Fintype.equivFinOfCardEq hcard).symm
 let s:Fin (Module.finrank (RatFunc F) K)→K:=fun i=>(e i:K)
 have h:=(pushforward_cokernel_bound_tame F K htame (hb_li.comp e e.injective)
  (fun i=>hS_mem (hb_sub (e i).2))).2
 linarith [Nat.cast_nonneg (α:=ℤ)
  (letI:=isScalarTower_F_poly_K F K;Module.finrank F (pushforwardCoker F K Δ s))]
theorem bad_fibers_bound_tame
  (htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  {Δ:Divisor F K}{s:Fin (Module.finrank (RatFunc F) K)→K}
  (hs_indep:LinearIndependent (RatFunc F) s)
  (hs_mem:∀i,s i∈rrSpace F K Δ)
  (T:Finset (HeightOneSpectrum F[X]))
  (hT:∀p∈T, ∃y∈finiteRRSpace F K Δ,
   y∉pushforwardSubmod F K s⊔p.asIdeal•finiteRRSpace F K Δ):
  2*(∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal):ℤ)+Divisor.deg F K (diffDiv F K) ≤
   2*Divisor.deg F K Δ:=by
 classical
 let:IsScalarTower F F[X] K:=isScalarTower_F_poly_K F K
 obtain⟨hfdQ,hboundQ⟩:=pushforward_cokernel_bound_tame F K htame hs_indep hs_mem
 let S_sub:=(pushforwardSubmod F K s).comap (finiteRRSpace F K Δ).subtype
 let pQ:HeightOneSpectrum F[X]→ Submodule F[X] (pushforwardCoker F K Δ s):=
  fun p=>p.asIdeal•(⊤ : Submodule F[X] (pushforwardCoker F K Δ s))
 have hQp_nontriv:∀p:T, ∃u:pushforwardCoker F K Δ s ⧸ pQ p.1,u≠0:=by
  intro p
  obtain⟨y,hyN,hy_not⟩:=hT p.1 p.2
  let q:pushforwardCoker F K Δ s:=Submodule.Quotient.mk ⟨y,hyN⟩
  refine⟨Submodule.Quotient.mk q, ?_⟩
  rw[ne_eq,Submodule.Quotient.mk_eq_zero]
  intro hmem
  apply hy_not
  have hsmul_le:∀z:pushforwardCoker F K Δ s,z∈pQ p.1 →
    ∀w:finiteRRSpace F K Δ,Submodule.Quotient.mk w=z →
     w.1∈pushforwardSubmod F K s⊔p.1.asIdeal•finiteRRSpace F K Δ:=by
   intro z hz
   refine Submodule.smul_induction_on hz ?_ ?_
   · intro a ha z' _ w hw
     obtain⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ z'
     have hdiff:(w-a•u).1∈pushforwardSubmod F K s:=by
      have:Submodule.Quotient.mk (p:=S_sub) (w-a•u)=0:=by
       rw[Submodule.Quotient.mk_sub,hw,Submodule.Quotient.mk_smul,sub_self]
      exact(Submodule.Quotient.mk_eq_zero S_sub).mp this
     have hdecomp:w.1=(w-a•u).1+a•u.1:=by change w.1=(w.1-a•u.1)+a•u.1;abel
     rw[hdecomp]
     exact Submodule.add_mem_sup hdiff (Submodule.smul_mem_smul ha u.2)
   · intro z₁ z₂ ih₁ ih₂ w hw
     obtain⟨u₁,rfl⟩:=Submodule.Quotient.mk_surjective _ z₁
     obtain⟨u₂,rfl⟩:=Submodule.Quotient.mk_surjective _ z₂
     have hdiff:(w-(u₁+u₂)).1∈pushforwardSubmod F K s:=by
      have:Submodule.Quotient.mk (p:=S_sub) (w-(u₁+u₂))=0:=by
       rw[Submodule.Quotient.mk_sub,Submodule.Quotient.mk_add,hw,sub_self]
      exact(Submodule.Quotient.mk_eq_zero S_sub).mp this
     have hdecomp:w.1=(w-(u₁+u₂)).1+(u₁.1+u₂.1):=by
      change w.1=(w.1-(u₁.1+u₂.1))+(u₁.1+u₂.1);abel
     rw[hdecomp]
     exact add_mem (Submodule.mem_sup_left hdiff) (add_mem (ih₁ u₁ rfl) (ih₂ u₂ rfl))
  exact hsmul_le q hmem ⟨y,hyN⟩ rfl
 let:∀p:T,AddCommGroup (pushforwardCoker F K Δ s ⧸ pQ p.1):=
  fun p=>Submodule.Quotient.addCommGroup (pQ p.1)
 let:AddCommGroup (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1):=Pi.addCommGroup
 let:∀p:T,Module F (pushforwardCoker F K Δ s ⧸ pQ p.1):=
  fun p=>Submodule.Quotient.module' (pQ p.1)
 let:Module F (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1):=Pi.module _ _ _
 let Ψ:pushforwardCoker F K Δ s →ₗ[F] (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1):=
  { toFun:=fun q p=>Submodule.Quotient.mk q
    map_add':=fun _ _=>by ext p;rfl
    map_smul':=fun _ _=>by ext p;rfl }
 have hΨ_surj:Function.Surjective Ψ:=by
  intro target
  choose x hx using fun p:T=>Submodule.Quotient.mk_surjective (pQ p.1) (target p)
  have hcrt:∀p:T, ∃e:F[X],
    (1-e∈p.1.asIdeal)∧(∀q:T,q≠p→e∈q.1.asIdeal):=by
   intro p
   let J:Ideal F[X]:= ∏q∈T.erase p.1,q.asIdeal
   have hcop:p.1.asIdeal⊔J= ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_right fun q hq=>
     Ideal.isCoprime_iff_sup_eq.mpr (p.1.isMaximal.coprime_of_ne q.isMaximal
      (fun h=>(Finset.mem_erase.mp hq).1.symm (HeightOneSpectrum.ext h))))
   obtain⟨a,ha,e,he,hae⟩:=Submodule.mem_sup.mp (show(1:F[X])∈p.1.asIdeal⊔J by rw[hcop];trivial)
   refine⟨e, ?_,fun q hqp=> ?_⟩
   · have:1-e=a:=by linear_combination -hae
     rw[this];exact ha
   · have hq_mem:q.1∈T.erase p.1:=Finset.mem_erase.mpr ⟨fun h=>hqp (Subtype.ext h),q.2⟩
     have hJ_le:J≤q.1.asIdeal:=by
      change ∏r∈T.erase p.1,r.asIdeal≤q.1.asIdeal
      rw[←Finset.mul_prod_erase (T.erase p.1) (fun r=>r.asIdeal) hq_mem]
      exact Ideal.mul_le_left
     exact hJ_le he
  choose e he_self he_other using hcrt
  refine⟨∑p:T,(e p)•x p, ?_⟩
  ext q
  change (pQ q.1).mkQ (∑p:T,(e p)•x p)=target q
  rw[map_sum,Finset.sum_eq_single q]
  · rw[←hx q]
    change (pQ q.1).mkQ ((e q)•x q)=(pQ q.1).mkQ (x q)
    rw[←sub_eq_zero, ←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    have hrew:(e q)•x q-x q= -((1-e q)•x q):=by rw[sub_smul,one_smul];abel
    rw[hrew]
    exact neg_mem (Submodule.smul_mem_smul (he_self q) Submodule.mem_top)
  · intro p _ hpq
    rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (he_other p q hpq.symm) Submodule.mem_top
  · intro hnot;exact absurd (Finset.mem_univ q) hnot
 have hfd_pi:FiniteDimensional F (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1):=
  Module.Finite.of_surjective Ψ hΨ_surj
 have hfd_Qp:∀p:T,FiniteDimensional F (pushforwardCoker F K Δ s ⧸ pQ p.1):=fun p=>
  Module.Finite.of_surjective ((pQ p.1).restrictScalars F).mkQ (Submodule.Quotient.mk_surjective _)
 have hdim_Qp:∀p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal) ≤
   Module.finrank F (pushforwardCoker F K Δ s ⧸ pQ p.1):=by
  intro p
  obtain⟨u₀,hu₀⟩:=hQp_nontriv p
  let φ:(F[X] ⧸ p.1.asIdeal) →ₗ[F] (pushforwardCoker F K Δ s ⧸ pQ p.1):=
   { toFun:=fun c=>Quotient.liftOn' c (fun f=>f•u₀) (fun f₁ f₂ h=>by
      have hsub:f₁-f₂∈p.1.asIdeal:=(Submodule.quotientRel_def p.1.asIdeal).mp h
      change f₁•u₀=f₂•u₀
      rw[←sub_eq_zero, ←sub_smul]
      obtain⟨q₀,rfl⟩:=Submodule.Quotient.mk_surjective _ u₀
      change Submodule.Quotient.mk (p:=pQ p.1) ((f₁-f₂)•q₀)=0
      rw[Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hsub Submodule.mem_top)
     map_add':=fun c₁ c₂=>Quotient.inductionOn' c₁ fun f₁=>Quotient.inductionOn' c₂ fun f₂=>
      add_smul f₁ f₂ u₀
     map_smul':=fun a c=>Quotient.inductionOn' c fun f=>by
      have hmk_f:(Quotient.mk'' f:F[X] ⧸ p.1.asIdeal)=Ideal.Quotient.mk p.1.asIdeal f:=rfl
      have hmk:a•Ideal.Quotient.mk p.1.asIdeal f =
        Ideal.Quotient.mk p.1.asIdeal (Polynomial.C a*f):=by
       change Ideal.Quotient.mk p.1.asIdeal (a•f)=_
       rw[Polynomial.smul_eq_C_mul]
      dsimp only[RingHom.id_apply]
      rw[hmk_f,hmk]
      change (Polynomial.C a*f)•u₀=a•(f•u₀)
      rw[mul_smul]
      have:(Polynomial.C a:F[X])=algebraMap F F[X] a:=rfl
      rw[this,algebraMap_smul] }
  have hφ_inj:Function.Injective φ:=by
   rw[injective_iff_map_eq_zero]
   intro c hc
   induction c using Quotient.inductionOn' with
   | h f=>
    change Ideal.Quotient.mk p.1.asIdeal f=0
    rw[Ideal.Quotient.eq_zero_iff_mem]
    by_contra hf_not
    have hsup:Ideal.span ({f}:Set F[X])⊔p.1.asIdeal= ⊤ := by
     rw[sup_comm]
     by_contra hne
     have heq:=p.1.isMaximal.eq_of_le hne le_sup_left
     exact hf_not (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
    obtain⟨u,hu,g,hg,hug⟩:=Submodule.mem_sup.mp
     (show(1:F[X])∈Ideal.span ({f}:Set F[X])⊔p.1.asIdeal by rw[hsup];trivial)
    obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hu
    apply hu₀
    have hg0:g•u₀=0:=by
     obtain⟨q₀,rfl⟩:=Submodule.Quotient.mk_surjective _ u₀
     change Submodule.Quotient.mk (p:=pQ p.1) (g•q₀)=0
     rw[Submodule.Quotient.mk_eq_zero]
     exact Submodule.smul_mem_smul hg Submodule.mem_top
    have hfc:f•u₀=0:=hc
    calc u₀=(1:F[X])•u₀:=(one_smul _ _).symm
     _=(f*a+g)•u₀:=by rw[hug]
     _=a•(f•u₀)+g•u₀:=by rw[add_smul,mul_comm f a,mul_smul]
     _=0:=by rw[hfc,smul_zero,hg0,add_zero]
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj
 have hpi_le_Q:Module.finrank F (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1) ≤
   Module.finrank F (pushforwardCoker F K Δ s):=by
  have h:=LinearMap.finrank_range_add_finrank_ker Ψ
  rw[LinearMap.range_eq_top.mpr hΨ_surj,finrank_top] at h
  omega
 have hsum_le: ∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal) ≤
   Module.finrank F (pushforwardCoker F K Δ s):=by
  have h1: ∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal) =
    ∑p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal):=(Finset.sum_coe_sort T _).symm
  rw[h1]
  calc ∑p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal)
    ≤ ∑p:T,Module.finrank F (pushforwardCoker F K Δ s ⧸ pQ p.1):=
     Finset.sum_le_sum fun p _=>hdim_Qp p
   _=Module.finrank F (∀p:T,pushforwardCoker F K Δ s ⧸ pQ p.1):=
     (Module.finrank_pi_fintype F).symm
   _≤Module.finrank F (pushforwardCoker F K Δ s):=hpi_le_Q
 have hsum_z:(∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal):ℤ) ≤
   (Module.finrank F (pushforwardCoker F K Δ s):ℤ):=by exact_mod_cast hsum_le
 linarith
theorem missing_rational_lifts_bound_tame
    (htame: ringChar F= 0∨ Module.finrank (RatFunc F) K < ringChar F)
    {Δ: Divisor F K}{s: Fin (Module.finrank (RatFunc F) K)→ K}
    (hs_indep: LinearIndependent (RatFunc F) s)
    (hs_mem:∀i, s i∈ rrSpace F K Δ)
    (T: Finset F)
    (hT:∀t₀∈ T, ∃v: HeightOneSpectrum (O_fin F K),
      v.asIdeal.under F[X]= Ideal.span ({Polynomial.X - Polynomial.C t₀}: Set F[X]) ∧
      ((∀i, v.valuation K (s i) < WithZero.exp (Δ (Sum.inl v))) ∨
       (Δ (Sum.inl v)= 0∧ 2≤ Place.deg F K (Sum.inl v) ∧
         ∀i, ∃c: F, v.valuation K (s i - algebraMap F K c) < 1))):
    2 * (T.card: ℤ) + Divisor.deg F K (diffDiv F K)≤ 2 * Divisor.deg F K Δ:= by
  classical
  let mkP: F→ HeightOneSpectrum F[X]:= fun t₀=>
    let hirr: Irreducible (Polynomial.X - Polynomial.C t₀):= Polynomial.irreducible_X_sub_C t₀
    ⟨Ideal.span ({Polynomial.X - Polynomial.C t₀}: Set F[X]),
      (PrincipalIdealRing.isMaximal_of_irreducible hirr).isPrime,
      by simp[Polynomial.X_sub_C_ne_zero]⟩
  have hmkP_inj: Function.Injective mkP:= fun t₁ t₂ h=>by
    have hspan: Ideal.span ({Polynomial.X - Polynomial.C t₁}: Set F[X]) =
        Ideal.span ({Polynomial.X - Polynomial.C t₂}: Set F[X]):= congr_arg HeightOneSpectrum.asIdeal h
    have hmem: Polynomial.X - Polynomial.C t₁∈ Ideal.span ({Polynomial.X - Polynomial.C t₂}: Set F[X]):= by
      rw[←hspan];exact Ideal.subset_span (Set.mem_singleton _)
    obtain⟨q, hq⟩:= Ideal.mem_span_singleton.mp hmem
    have heval:= congr_arg (Polynomial.eval t₂) hq
    simp only[Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      sub_self, zero_mul] at heval
    exact(sub_eq_zero.mp heval).symm
  let TP: Finset (HeightOneSpectrum F[X]):= T.image mkP
  have hTP_bad:∀p∈ TP, ∃y∈ finiteRRSpace F K Δ,
      y ∉ pushforwardSubmod F K s ⊔ p.asIdeal • finiteRRSpace F K Δ:= by
    intro p hp
    obtain⟨t₀, ht₀, rfl⟩:= Finset.mem_image.mp hp
    obtain⟨v, hv_under, hcase⟩:= hT t₀ ht₀
    have hv_Xsub: v.valuation K (algebraMap F[X] K (Polynomial.X - Polynomial.C t₀)) < 1:= by
      rw[IsScalarTower.algebraMap_apply F[X] (O_fin F K) K, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      have hmem: Polynomial.X - Polynomial.C t₀∈ v.asIdeal.under F[X]:= by
        rw[hv_under];exact Ideal.subset_span (Set.mem_singleton _)
      exact hmem
    have hv_p_lt:∀g∈ (mkP t₀).asIdeal, v.valuation K (algebraMap F[X] K g) < 1:= by
      intro g hg
      obtain⟨q, rfl⟩:= Ideal.mem_span_singleton.mp hg
      rw[map_mul, map_mul]
      have hqv: v.valuation K (algebraMap F[X] K q)≤ 1:= by
        rw[IsScalarTower.algebraMap_apply F[X] (O_fin F K) K];exact v.valuation_le_one _
      exact(mul_le_mul' le_rfl hqv).trans_lt (by rw[mul_one];exact hv_Xsub)
    rcases hcase with hdrop | ⟨hΔ0, hdeg2, hresF⟩
    · obtain⟨π_v, hπv0, hπv_val⟩:= Place.exists_uniformizer F K (Sum.inl v)
      let y₀: K:= π_v ^ (-Δ (Sum.inl v))
      have hy₀_val: v.valuation K y₀= WithZero.exp (Δ (Sum.inl v)):= by
        change Place.val F K (Sum.inl v) (π_v ^ (-Δ (Sum.inl v)))= _
        rw[map_zpow₀, hπv_val, ←WithZero.exp_zsmul];simp
      have hbad_fin: { u: HeightOneSpectrum (O_fin F K) |
          WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀ }.Finite:= by
        have h1: { u: HeightOneSpectrum (O_fin F K) | 1 < u.valuation K y₀ }.Finite:=
          HeightOneSpectrum.Support.finite (O_fin F K) y₀
        have h2: { u: HeightOneSpectrum (O_fin F K) | Δ (Sum.inl u) < 0 }.Finite:=
          Set.Finite.of_finite_image (f:= Sum.inl)
            (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩=>
              heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
            (fun _ _ _ _ h=>Sum.inl.inj h)
        refine(h1.union h2).subset fun u hu=> ?_
        by_cases hΔ: Δ (Sum.inl u) < 0
        · exact Or.inr hΔ
        · left;push Not at hΔ
          exact lt_of_le_of_lt (show(1: WithZero (Multiplicative ℤ))≤ WithZero.exp (Δ (Sum.inl u)) by
            rw[←WithZero.exp_zero, WithZero.exp_le_exp];exact hΔ) hu
      let S: Finset (HeightOneSpectrum (O_fin F K)):= insert v hbad_fin.toFinset
      let target: S→ K:= fun u=>if u.1= v then 1 else 0
      let prec: S→ ℕ:= fun u=>
        if u.1= v then 1 else (WithZero.log (u.1.valuation K y₀) - Δ (Sum.inl u.1)).toNat
      obtain⟨z, hz⟩:= dedekind_crt_approx (K:= K) (R:= O_fin F K) S target prec
        (fun u=>by simp only[target];split_ifs<;>simp)
      let y: K:= algebraMap (O_fin F K) K z * y₀
      have hzv: v.valuation K (algebraMap (O_fin F K) K z)= 1:= by
        have hsub:= hz ⟨v, Finset.mem_insert_self v _⟩
        simp only[target, prec, ↓reduceIte] at hsub
        have hlt1: v.valuation K (algebraMap (O_fin F K) K z - 1) < 1:=
          hsub.trans_lt (by rw[←WithZero.exp_zero, WithZero.exp_lt_exp];omega)
        have hrew: algebraMap (O_fin F K) K z= 1 + (algebraMap (O_fin F K) K z - 1):= by ring
        rw[hrew, Valuation.map_add_of_distinct_val (v.valuation K) (by rw[map_one];exact ne_of_gt hlt1),
          map_one, max_eq_left (le_of_lt hlt1)]
      have hy_val_v: v.valuation K y= WithZero.exp (Δ (Sum.inl v)):= by
        rw[map_mul, hzv, one_mul, hy₀_val]
      have hy_mem: y∈ finiteRRSpace F K Δ:= by
        intro u
        by_cases huv: u= v
        · subst huv;exact le_of_eq hy_val_v
        · by_cases hu_bad: WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀
          · have hzu:= hz ⟨u, Finset.mem_insert_of_mem (hbad_fin.mem_toFinset.mpr hu_bad)⟩
            simp only[target, prec, huv, ↓reduceIte, sub_zero] at hzu
            have hu_ne: u.valuation K y₀≠ 0:= ne_of_gt (lt_of_le_of_lt zero_le hu_bad)
            rw[map_mul]
            calc u.valuation K (algebraMap (O_fin F K) K z) * u.valuation K y₀
                ≤ WithZero.exp (-((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat: ℤ)) *
                    WithZero.exp (WithZero.log (u.valuation K y₀)):= by
                  rw[WithZero.exp_log hu_ne];exact mul_le_mul' hzu le_rfl
              _= WithZero.exp (WithZero.log (u.valuation K y₀) -
                    ((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat: ℤ)):= by
                  rw[←WithZero.exp_add];congr 1;ring
              _≤ WithZero.exp (Δ (Sum.inl u)):= by
                  rw[WithZero.exp_le_exp]
                  linarith [Int.self_le_toNat (WithZero.log (u.valuation K y₀) - Δ (Sum.inl u))]
          · push Not at hu_bad
            rw[map_mul];exact(mul_le_mul' (u.valuation_le_one z) hu_bad).trans (by rw[one_mul])
      refine⟨y, hy_mem, fun hmem=> ?_⟩
      have hlt_all:∀w∈ pushforwardSubmod F K s ⊔ (mkP t₀).asIdeal • finiteRRSpace F K Δ,
          v.valuation K w < WithZero.exp (Δ (Sum.inl v)):= by
        intro w hw
        obtain⟨w₁, hw₁, w₂, hw₂, rfl⟩:= Submodule.mem_sup.mp hw
        refine(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
        · refine Submodule.span_induction
            (p:= fun x _=>v.valuation K x < WithZero.exp (Δ (Sum.inl v))) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩;exact hdrop i
          · simp
          · intro a b _ _ ha hb;exact(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
          · intro f a _ ha
            rw[Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F[X] (O_fin F K) K]
            exact(mul_le_mul' (v.valuation_le_one _) le_rfl).trans_lt (by rw[one_mul];exact ha)
        · refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw[Algebra.smul_def, map_mul]
            have h1: v.valuation K (algebraMap F[X] K g)≤ WithZero.exp (-1):=
              (withZero_lt_one_iff_le_exp_neg_one _).mp (hv_p_lt g hg)
            calc v.valuation K (algebraMap F[X] K g) * v.valuation K u
                ≤ WithZero.exp (-1: ℤ) * WithZero.exp (Δ (Sum.inl v)):= mul_le_mul' h1 (hu v)
              _= WithZero.exp (Δ (Sum.inl v) - 1):= by rw[←WithZero.exp_add];congr 1;ring
              _ < WithZero.exp (Δ (Sum.inl v)):= WithZero.exp_lt_exp.mpr (by omega)
          · intro a b ha hb;exact(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
      exact(lt_irrefl _) (hy_val_v ▸ hlt_all y hmem)
    · have: v.asIdeal.IsMaximal:= v.isMaximal
      let: Field (O_fin F K ⧸ v.asIdeal):= Ideal.Quotient.field v.asIdeal
      have hnot_surj:¬ Function.Surjective (algebraMap F (O_fin F K ⧸ v.asIdeal)):= fun hsurj=>by
        have h:= LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap F (O_fin F K ⧸ v.asIdeal))
        rw[LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
        change 2≤ Module.finrank F (O_fin F K ⧸ v.asIdeal) at hdeg2
        omega
      rw[Function.Surjective] at hnot_surj;push Not at hnot_surj
      obtain⟨q₀, hq₀⟩:= hnot_surj
      obtain⟨b, rfl⟩:= Ideal.Quotient.mk_surjective q₀
      have hneg_fin: { u: HeightOneSpectrum (O_fin F K) | Δ (Sum.inl u) < 0 }.Finite:=
        Set.Finite.of_finite_image (f:= Sum.inl)
          (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩=>
            heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
          (fun _ _ _ _ h=>Sum.inl.inj h)
      let S: Finset (HeightOneSpectrum (O_fin F K)):= insert v hneg_fin.toFinset
      let target: S→ K:= fun u=>if u.1= v then 1 else 0
      let prec: S→ ℕ:= fun u=>if u.1= v then 1 else (-Δ (Sum.inl u.1)).toNat
      obtain⟨z, hz⟩:= dedekind_crt_approx (K:= K) (R:= O_fin F K) S target prec
        (fun u=>by simp only[target];split_ifs<;>simp)
      have hz_sub: z - 1∈ v.asIdeal:= by
        have h1:= hz ⟨v, Finset.mem_insert_self v _⟩
        simp only[target, prec, ↓reduceIte] at h1
        rw[←map_one (algebraMap (O_fin F K) K), ←map_sub,
          HeightOneSpectrum.valuation_of_algebraMap] at h1
        exact(HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp
          (h1.trans_lt (by rw[←WithZero.exp_zero, WithZero.exp_lt_exp];omega))
      let y: K:= algebraMap (O_fin F K) K (z * b)
      have hy_mem: y∈ finiteRRSpace F K Δ:= by
        intro u
        by_cases huv: u= v
        · rw[huv, hΔ0, WithZero.exp_zero];exact v.valuation_le_one (z * b)
        · by_cases hΔ: Δ (Sum.inl u) < 0
          · have hzu:= hz ⟨u, Finset.mem_insert_of_mem (hneg_fin.mem_toFinset.mpr hΔ)⟩
            simp only[target, prec, huv, ↓reduceIte, sub_zero] at hzu
            simp only[y, map_mul]
            calc u.valuation K (algebraMap (O_fin F K) K z) * u.valuation K (algebraMap (O_fin F K) K b)
                ≤ WithZero.exp (-((-Δ (Sum.inl u)).toNat: ℤ)) * 1:= mul_le_mul' hzu (u.valuation_le_one b)
              _= WithZero.exp (-((-Δ (Sum.inl u)).toNat: ℤ)):= mul_one _
              _≤ WithZero.exp (Δ (Sum.inl u)):= by
                  rw[WithZero.exp_le_exp];linarith [Int.self_le_toNat (-Δ (Sum.inl u))]
          · push Not at hΔ
            exact(u.valuation_le_one (z * b)).trans (by rw[←WithZero.exp_zero, WithZero.exp_le_exp];exact hΔ)
      refine⟨y, hy_mem, fun hmem=> ?_⟩
      have hres_all:∀w∈ pushforwardSubmod F K s ⊔ (mkP t₀).asIdeal • finiteRRSpace F K Δ,
          ∃c: F, v.valuation K (w - algebraMap F K c) < 1:= by
        intro w hw
        obtain⟨w₁, hw₁, w₂, hw₂, rfl⟩:= Submodule.mem_sup.mp hw
        have hw₁_res:∃c: F, v.valuation K (w₁ - algebraMap F K c) < 1:= by
          refine Submodule.span_induction
            (p:= fun x _=> ∃c: F, v.valuation K (x - algebraMap F K c) < 1) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩;exact hresF i
          · exact⟨0, by simp⟩
          · rintro a₁ a₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            refine⟨c₁ + c₂, ?_⟩
            have hrew: (a₁ + a₂) - algebraMap F K (c₁ + c₂) =
                (a₁ - algebraMap F K c₁) + (a₂ - algebraMap F K c₂):= by rw[map_add];ring
            rw[hrew];exact(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc₁ hc₂)
          · rintro f a ha_mem ⟨c, hc⟩
            refine⟨f.eval t₀ * c, ?_⟩
            obtain⟨q, hq⟩:= Polynomial.dvd_iff_isRoot.mpr (show(f - Polynomial.C (f.eval t₀)).IsRoot t₀ by simp)
            have ha_le1: v.valuation K a≤ 1:= by
              have:= pushforwardSubmod_le_finiteRRSpace F K hs_mem ha_mem v
              simpa[hΔ0] using this
            have hrew: f • a - algebraMap F K (f.eval t₀ * c) =
                algebraMap F[X] K (f - Polynomial.C (f.eval t₀)) * a +
                algebraMap F K (f.eval t₀) * (a - algebraMap F K c):= by
              rw[Algebra.smul_def, map_sub, map_mul, IsScalarTower.algebraMap_apply F F[X] K]
              change algebraMap F[X] K f * a - algebraMap F[X] K (Polynomial.C (f.eval t₀)) * algebraMap F K c =
                (algebraMap F[X] K f - algebraMap F[X] K (Polynomial.C (f.eval t₀))) * a +
                algebraMap F[X] K (Polynomial.C (f.eval t₀)) * (a - algebraMap F K c)
              ring
            rw[hrew]
            refine(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
            · rw[hq, map_mul, map_mul, map_mul]
              have hq_le: v.valuation K (algebraMap F[X] K q)≤ 1:= by
                rw[IsScalarTower.algebraMap_apply F[X] (O_fin F K) K];exact v.valuation_le_one _
              exact(mul_le_mul' (mul_le_mul' le_rfl hq_le) ha_le1).trans_lt (by simpa using hv_Xsub)
            · rw[map_mul]
              have hc_le: v.valuation K (algebraMap F K (f.eval t₀))≤ 1:= by
                rw[IsScalarTower.algebraMap_apply F (O_fin F K) K];exact v.valuation_le_one _
              exact(mul_le_mul' hc_le le_rfl).trans_lt (by rw[one_mul];exact hc)
        have hw₂_lt: v.valuation K w₂ < 1:= by
          refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw[Algebra.smul_def, map_mul]
            have hu1: v.valuation K u≤ 1:= by simpa[hΔ0] using hu v
            exact(mul_le_mul' le_rfl hu1).trans_lt (by rw[mul_one];exact hv_p_lt g hg)
          · intro a b ha hb;exact(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
        obtain⟨c, hc⟩:= hw₁_res
        refine⟨c, ?_⟩
        have hrew: (w₁ + w₂) - algebraMap F K c= (w₁ - algebraMap F K c) + w₂:= by ring
        rw[hrew];exact(Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc hw₂_lt)
      obtain⟨c, hc⟩:= hres_all y hmem
      have hmem_v: z * b - algebraMap F (O_fin F K) c∈ v.asIdeal:= by
        rw[←HeightOneSpectrum.intValuation_lt_one_iff_mem,
          ←HeightOneSpectrum.valuation_of_algebraMap (K:= K)]
        change v.valuation K (algebraMap (O_fin F K) K (z * b - algebraMap F (O_fin F K) c)) < 1
        rw[map_sub, ←IsScalarTower.algebraMap_apply F (O_fin F K) K];exact hc
      apply hq₀ c
      have h1: Ideal.Quotient.mk v.asIdeal (z * b)= algebraMap F (O_fin F K ⧸ v.asIdeal) c:= by
        rw[←sub_eq_zero]
        change Ideal.Quotient.mk v.asIdeal (z * b) - Ideal.Quotient.mk v.asIdeal (algebraMap F (O_fin F K) c)= 0
        rw[←map_sub, Ideal.Quotient.eq_zero_iff_mem];exact hmem_v
      have h2: Ideal.Quotient.mk v.asIdeal (z * b)= Ideal.Quotient.mk v.asIdeal b:= by
        rw[←sub_eq_zero, ←map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have: z * b - b= (z - 1) * b:= by ring
        rw[this];exact Ideal.mul_mem_right b _ hz_sub
      exact h1.symm.trans h2
  have hbound:= bad_fibers_bound_tame F K htame hs_indep hs_mem TP hTP_bad
  have hsum_eq: (∑p∈ TP, Module.finrank F (F[X] ⧸ p.asIdeal): ℤ)= (T.card: ℤ):= by
    rw[Finset.sum_image (fun a _ b _ h=>hmkP_inj h)]
    have h1:∀t₀∈ T, Module.finrank F (F[X] ⧸ (mkP t₀).asIdeal)= 1:= fun t₀ _=>by
      change Module.finrank F (F[X] ⧸ Ideal.span ({Polynomial.X - Polynomial.C t₀}: Set F[X]))= 1
      rw[finrank_poly_quotient_eq_natDegree F (Polynomial.irreducible_X_sub_C t₀),
        Polynomial.natDegree_X_sub_C]
    rw[←Nat.cast_sum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw[hsum_eq] at hbound
  exact hbound
end ConstFiber
end ConstantFieldReduction
end
end CurveRRConst7000
