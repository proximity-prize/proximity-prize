import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
noncomputable def triEval {F:Type*} [Field F]
  (Q:Polynomial (Polynomial (Polynomial F)))(z:F)(P:Polynomial F):
  Polynomial F:=
 Polynomial.eval P
  (Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q)
end
section
open Polynomial
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def aHn (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem coeff_dXPoly (f:Polynomial (Polynomial A))(j:ℕ):
  (aHn f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[aHn,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases c:j∈f.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro b _ a
   simp[a]
  ·intro h
   exact absurd c h
 ·rw[Finset.sum_eq_zero]
  ·rw[Polynomial.notMem_support_iff.mp c,Polynomial.derivative_zero]
  ·intro b a
   have:b≠j:=fun h=>c (h ▸ a)
   simp[this]
end DerivX
section Twist
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
noncomputable def bSN:F →+* F:=((frobeniusEquiv F 2).symm:F ≃+* F).toRingHom
@[simp] theorem sqrtF_sq (x:F):bSN x^2=x:=by
 have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
 rw[frobenius_def] at h
 exact h
lemma hDs:Function.Injective (bSN:F->F):=
 (frobeniusEquiv F 2).symm.injective
noncomputable def ctL {A:Type*} [CommRing A](g:A->A)
  (f:Polynomial A):Polynomial A:=
 ∑ j∈f.support,Polynomial.monomial j (g (f.coeff j))
lemma lp6{A:Type*} [CommRing A](g:A->A)(d:g 0=0)
  (f:Polynomial A)(j:ℕ):(ctL g f).coeff j=g (f.coeff j):=by
 classical
 simp only[ctL,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases c:j∈f.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro b _ a
   simp[a]
  ·intro h
   exact absurd c h
 ·rw[Finset.sum_eq_zero]
  ·rw[Polynomial.notMem_support_iff.mp c,d]
  ·intro b a
   have:b≠j:=fun h=>c (h ▸ a)
   simp[this]
noncomputable def aID:
  Polynomial (Polynomial (Polynomial F)) →+* Polynomial (Polynomial (Polynomial F)):=
 (Polynomial.expand (Polynomial (Polynomial F)) 2).toRingHom.comp
  ((Polynomial.mapRingHom (Polynomial.expand (Polynomial F) 2).toRingHom).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))))
noncomputable def cQT (R:Polynomial (Polynomial (Polynomial F))):
  Polynomial (Polynomial (Polynomial F)):=
 (ctL (Polynomial.contract 2) (Polynomial.contract 2 R)).map
  (Polynomial.mapRingHom (Polynomial.mapRingHom bSN))
lemma dil(A:Polynomial (Polynomial (Polynomial F))):
  aID A=Polynomial.expand (Polynomial (Polynomial F)) 2
   ((A.map (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))).map
    (Polynomial.expand (Polynomial F) 2).toRingHom):=by
 simp only[aID,RingHom.comp_apply,Polynomial.coe_mapRingHom]
 rfl
lemma flB(R:Polynomial (Polynomial (Polynomial F)))
  (g:R.derivative=0)(f:aHn R=0):
  aID (cQT R)=R:=by
 have d:(frobenius F 2).comp (bSN:F →+* F)=RingHom.id F:=by
  ext x
  exact frobenius_apply_frobeniusEquiv_symm F 2 x
 have e:(Polynomial.mapRingHom (frobenius F 2)).comp
   (Polynomial.mapRingHom (bSN:F →+* F))=RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,d,Polynomial.mapRingHom_id]
 have b:(Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2))).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (bSN:F →+* F)))=
   RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,e,Polynomial.mapRingHom_id]
 have c:(ctL (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.expand (Polynomial F) 2).toRingHom=Polynomial.contract 2 R:=by
  refine Polynomial.ext_iff.2 fun j=> ?_
  rw[Polynomial.coeff_map,lp6 _ (by ext n;rw[Polynomial.coeff_contract (by norm_num)];simp)]
  have h:Polynomial.derivative ((Polynomial.contract 2 R).coeff j)=0:=by
   rw[Polynomial.coeff_contract (by norm_num)]
   rw[<- coeff_dXPoly,f,Polynomial.coeff_zero]
  exact Polynomial.expand_contract 2 h (by norm_num)
 have a:((ctL (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.mapRingHom (Polynomial.mapRingHom (bSN:F →+* F)))).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))=
   ctL (Polynomial.contract 2) (Polynomial.contract 2 R):=by
  rw[Polynomial.map_map,b,Polynomial.map_id]
 rw[dil]
 unfold cQT
 rw[a,c]
 exact Polynomial.expand_contract 2 g (by norm_num)
lemma lLU(B:Polynomial (Polynomial F))(Q:Polynomial F):
  (B.map (frobenius (Polynomial F) 2)).eval (Q^2)=(B.eval Q)^2:=by
 calc
  (B.map (frobenius (Polynomial F) 2)).eval (Q^2)=
    B.eval₂ ((frobenius (Polynomial F) 2).comp (RingHom.id _))
     (frobenius (Polynomial F) 2 Q):=by
    rw[Polynomial.eval_map,frobenius_def]
    rfl
  _=frobenius (Polynomial F) 2 (B.eval₂ (RingHom.id _) Q):=
    (Polynomial.hom_eval₂ B (RingHom.id _) (frobenius (Polynomial F) 2) Q).symm
  _=(B.eval Q)^2:=by
    rw[frobenius_def]
    rfl
lemma hDm(A:Polynomial (Polynomial (Polynomial F)))(t:F)
  (P:Polynomial F):
  triEval (aID A) (t^2) P=(triEval A t P)^2:=by
 have a:((Polynomial.mapRingHom (Polynomial.evalRingHom (t^2))).comp
   (Polynomial.expand (Polynomial F) 2).toRingHom).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))=
   (frobenius (Polynomial F) 2).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom t)):=by
  apply Polynomial.ringHom_ext
  ·intro b
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.expand_C,
    Polynomial.coe_evalRingHom,frobenius_def,<- Polynomial.C_pow]
   congr 1
   have h:=Polynomial.hom_eval₂ b (RingHom.id F) (frobenius F 2) t
   rw[Polynomial.eval_map]
   simp only[frobenius_def] at h
   rw[show (frobenius F 2).comp (RingHom.id F)=frobenius F 2 from rfl] at h
   rw[show Polynomial.eval t b=Polynomial.eval₂ (RingHom.id F) t b from rfl,h]
  ·simp[frobenius_def]
 unfold triEval
 rw[dil,Polynomial.map_expand,Polynomial.expand_eval,Polynomial.map_map,
  Polynomial.map_map,a,<- Polynomial.map_map]
 exact lLU _ P
lemma ecq(A:Polynomial (Polynomial (Polynomial F))):
  (aID A).natDegree=A.natDegree*2:=by
 rw[dil,Polynomial.natDegree_expand]
 congr 1
 rw[Polynomial.natDegree_map_eq_of_injective,Polynomial.natDegree_map_eq_of_injective]
 ·exact Polynomial.map_injective _ (Polynomial.map_injective _ (frobenius_inj F 2))
 ·exact Polynomial.expand_injective (by norm_num)
lemma lpf(A:Polynomial (Polynomial (Polynomial F)))(j a:ℕ):
  ((aID A).coeff (j*2)).coeff (a*2)=
   ((A.coeff j).coeff a).map (frobenius F 2):=by
 rw[dil,Polynomial.coeff_expand_mul (by norm_num),Polynomial.coeff_map,
  Polynomial.coeff_map]
 simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
 rw[Polynomial.coeff_expand_mul (by norm_num),Polynomial.coe_mapRingHom,
  Polynomial.coeff_map]
 rfl
lemma hyO(A:Polynomial (Polynomial (Polynomial F)))
  (h:IsUnit (aID A)):IsUnit A:=by
 have j:A.natDegree=0:=by
  have:=Polynomial.natDegree_eq_zero_of_isUnit h
  rw[ecq] at this
  omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero j] at h ⊢
 rw[Polynomial.isUnit_C]
 set a:=A.coeff 0
 have k:IsUnit ((a.map (Polynomial.mapRingHom (frobenius F 2))).map
   (Polynomial.expand F 2).toRingHom |> fun x=>Polynomial.expand (Polynomial F) 2
    (a.map (Polynomial.mapRingHom (frobenius F 2)))):=by
  simpa [dil] using h
 have c:IsUnit (Polynomial.expand (Polynomial F) 2
   (a.map (Polynomial.mapRingHom (frobenius F 2)))):=k
 have d:=Polynomial.natDegree_eq_zero_of_isUnit c
 rw[Polynomial.natDegree_expand,Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (frobenius_inj F 2))] at d
 have g:a.natDegree=0:=by omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero g] at c ⊢
 rw[Polynomial.isUnit_C]
 set e:=a.coeff 0
 have f:IsUnit (e.map (frobenius F 2)):=by
  simpa [Polynomial.isUnit_C] using c
 have b:=Polynomial.natDegree_eq_zero_of_isUnit f
 rw[Polynomial.natDegree_map_eq_of_injective (frobenius_inj F 2)] at b
 rw[Polynomial.eq_C_of_natDegree_eq_zero b] at f ⊢
 rw[Polynomial.isUnit_C]
 rw[Polynomial.map_C,Polynomial.isUnit_C] at f
 rw[isUnit_iff_ne_zero] at f ⊢
 intro l
 apply f
 rw[l,map_zero]
lemma hC9(R:Polynomial (Polynomial (Polynomial F)))
  (c:Irreducible R)(g:R.derivative=0)(f:aHn R=0):
  Irreducible (cQT R):=by
 have e:=flB R g f
 refine⟨?_, ?_⟩
 ·intro j
  apply c.not_isUnit
  rw[<- e]
  exact j.map aID
 ·intro a b d
  have h:=c.isUnit_or_isUnit (show R=aID a*aID b by
   rw[<- e,d,map_mul])
  rcases h with h | h
  ·exact Or.inl (hyO a h)
  ·exact Or.inr (hyO b h)
end Twist
end
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.hDK
open Polynomial ubi ubw
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
lemma hJC(F:ContactPoly K)(a:F.natDegree<=1)(P:K[X]):
  evalContact F P=(F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative:=by
 have e:F=C (F.coeff 0)+C (F.coeff 1)*(Polynomial.X:ContactPoly K):=by
  ext i
  rcases i with _|(_|i)
  ·simp[coeff_mul_X]
  ·simp[coeff_mul_X]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree < i+2)]
   simp[coeff_mul_X]
 conv=>lhs;rw[e]
 simp[evalContact]
