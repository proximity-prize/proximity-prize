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
  (Q:Polynomial (Polynomial (Polynomial F))) (z:F) (P:Polynomial F):
  Polynomial F:=
 Polynomial.eval P
  (Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q)
end
section
open Polynomial
section DerivX
variable {A:Type*} [CommRing A]
noncomputable def Bx8 (f:Polynomial (Polynomial A)):Polynomial (Polynomial A):=
 ∑ j∈f.support,Polynomial.monomial j (Polynomial.derivative (f.coeff j))
@[simp] theorem EVq (f:Polynomial (Polynomial A)) (j:ℕ):
  (Bx8 f).coeff j=Polynomial.derivative (f.coeff j):=by
 classical
 simp only[Bx8,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases hj:j∈f.support
 .rw[Finset.sum_eq_single j]
  .simp
  .intro b _ hb
   simp[hb]
  .intro h
   exact absurd hj h
 .rw[Finset.sum_eq_zero]
  .rw[Polynomial.notMem_support_iff.mp hj,Polynomial.derivative_zero]
  .intro b hb
   have:b≠j:=fun h=>hj (h ▸ hb)
   simp[this]
end DerivX
section Twist
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
noncomputable def Cyl:F→+*F:=((frobeniusEquiv F 2).symm:F ≃+*F).toRingHom
@[simp] theorem TGR (x:F):Cyl x^2=x:=by
 have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
 rw[frobenius_def] at h
 exact h
theorem Msi:Function.Injective (Cyl:F->F):=
 (frobeniusEquiv F 2).symm.injective
noncomputable def FlE {A:Type*} [CommRing A] (g:A→A)
  (f:Polynomial A):Polynomial A:=
 ∑ j∈f.support,Polynomial.monomial j (g (f.coeff j))
theorem RpP {A:Type*} [CommRing A] (g:A→A) (hg:g 0=0)
  (f:Polynomial A) (j:ℕ):(FlE g f).coeff j=g (f.coeff j):=by
 classical
 simp only[FlE,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 by_cases hj:j∈f.support
 .rw[Finset.sum_eq_single j]
  .simp
  .intro b _ hb
   simp[hb]
  .intro h
   exact absurd hj h
 .rw[Finset.sum_eq_zero]
  .rw[Polynomial.notMem_support_iff.mp hj,hg]
  .intro b hb
   have:b≠j:=fun h=>hj (h ▸ hb)
   simp[this]
noncomputable def B1B:
  Polynomial (Polynomial (Polynomial F))→+*Polynomial (Polynomial (Polynomial F)):=
 (Polynomial.expand (Polynomial (Polynomial F)) 2).toRingHom.comp
  ((Polynomial.mapRingHom (Polynomial.expand (Polynomial F) 2).toRingHom).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))))
noncomputable def GTx (R:Polynomial (Polynomial (Polynomial F))):
  Polynomial (Polynomial (Polynomial F)):=
 (FlE (Polynomial.contract 2) (Polynomial.contract 2 R)).map
  (Polynomial.mapRingHom (Polynomial.mapRingHom Cyl))
theorem G2d (A:Polynomial (Polynomial (Polynomial F))):
  B1B A=Polynomial.expand (Polynomial (Polynomial F)) 2
   ((A.map (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))).map
    (Polynomial.expand (Polynomial F) 2).toRingHom):=by
 simp only[B1B,RingHom.comp_apply,Polynomial.coe_mapRingHom]
 rfl
theorem Jh8 (R:Polynomial (Polynomial (Polynomial F)))
  (hY:R.derivative=0) (hX:Bx8 R=0):
  B1B (GTx R)=R:=by
 have hσ:(frobenius F 2).comp (Cyl:F→+*F)=RingHom.id F:=by
  ext x
  exact frobenius_apply_frobeniusEquiv_symm F 2 x
 have h2:(Polynomial.mapRingHom (frobenius F 2)).comp
   (Polynomial.mapRingHom (Cyl:F→+*F))=RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,hσ,Polynomial.mapRingHom_id]
 have hcomp:(Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2))).comp
   (Polynomial.mapRingHom (Polynomial.mapRingHom (Cyl:F→+*F)))=
   RingHom.id _:=by
  rw[Polynomial.mapRingHom_comp,h2,Polynomial.mapRingHom_id]
 have K3:(FlE (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.expand (Polynomial F) 2).toRingHom=Polynomial.contract 2 R:=by
  refine Polynomial.ext_iff.2 fun j=>?_
  rw[Polynomial.coeff_map,RpP _ (by ext n;rw[Polynomial.coeff_contract (by norm_num)];simp)]
  have hd:Polynomial.derivative ((Polynomial.contract 2 R).coeff j)=0:=by
   rw[Polynomial.coeff_contract (by norm_num)]
   rw[<-EVq,hX,Polynomial.coeff_zero]
  exact Polynomial.expand_contract 2 hd (by norm_num)
 have C7P:((FlE (Polynomial.contract 2) (Polynomial.contract 2 R)).map
   (Polynomial.mapRingHom (Polynomial.mapRingHom (Cyl:F→+*F)))).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))=
   FlE (Polynomial.contract 2) (Polynomial.contract 2 R):=by
  rw[Polynomial.map_map,hcomp,Polynomial.map_id]
 rw[G2d]
 unfold GTx
 rw[C7P,K3]
 exact Polynomial.expand_contract 2 hY (by norm_num)
theorem SBI (B:Polynomial (Polynomial F)) (Q:Polynomial F):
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
theorem Mse (A:Polynomial (Polynomial (Polynomial F))) (t:F)
  (P:Polynomial F):
  triEval (B1B A) (t^2) P=(triEval A t P)^2:=by
 have K2:((Polynomial.mapRingHom (Polynomial.evalRingHom (t^2))).comp
   (Polynomial.expand (Polynomial F) 2).toRingHom).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (frobenius F 2)))=
   (frobenius (Polynomial F) 2).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom t)):=by
  apply Polynomial.ringHom_ext
  .intro b
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.expand_C,
    Polynomial.coe_evalRingHom,frobenius_def,<-Polynomial.C_pow]
   congr 1
   have h:=Polynomial.hom_eval₂ b (RingHom.id F) (frobenius F 2) t
   rw[Polynomial.eval_map]
   simp only[frobenius_def] at h
   rw[show (frobenius F 2).comp (RingHom.id F)=frobenius F 2 from rfl] at h
   rw[show Polynomial.eval t b=Polynomial.eval₂ (RingHom.id F) t b from rfl,h]
  .simp[frobenius_def]
 unfold triEval
 rw[G2d,Polynomial.map_expand,Polynomial.expand_eval,Polynomial.map_map,
  Polynomial.map_map,K2,<-Polynomial.map_map]
 exact SBI _ P
theorem H9X (A:Polynomial (Polynomial (Polynomial F))):
  (B1B A).natDegree=A.natDegree*2:=by
 rw[G2d,Polynomial.natDegree_expand]
 congr 1
 rw[Polynomial.natDegree_map_eq_of_injective,Polynomial.natDegree_map_eq_of_injective]
 .exact Polynomial.map_injective _ (Polynomial.map_injective _ (frobenius_inj F 2))
 .exact Polynomial.expand_injective (by norm_num)
theorem Roh (A:Polynomial (Polynomial (Polynomial F))) (j a:ℕ):
  ((B1B A).coeff (j*2)).coeff (a*2)=
   ((A.coeff j).coeff a).map (frobenius F 2):=by
 rw[G2d,Polynomial.coeff_expand_mul (by norm_num),Polynomial.coeff_map,
  Polynomial.coeff_map]
 simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
 rw[Polynomial.coeff_expand_mul (by norm_num),Polynomial.coe_mapRingHom,
  Polynomial.coeff_map]
 rfl
theorem MpT (A:Polynomial (Polynomial (Polynomial F)))
  (h:IsUnit (B1B A)):IsUnit A:=by
 have h0:A.natDegree=0:=by
  have:=Polynomial.natDegree_eq_zero_of_isUnit h
  rw[H9X] at this
  omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero h0] at h ⊢
 rw[Polynomial.isUnit_C]
 set XY:=A.coeff 0
 have h1:IsUnit ((XY.map (Polynomial.mapRingHom (frobenius F 2))).map
   (Polynomial.expand F 2).toRingHom |>fun x=>Polynomial.expand (Polynomial F) 2
    (XY.map (Polynomial.mapRingHom (frobenius F 2)))):=by
  simpa [G2d] using h
 have h1':IsUnit (Polynomial.expand (Polynomial F) 2
   (XY.map (Polynomial.mapRingHom (frobenius F 2)))):=h1
 have CRu:=Polynomial.natDegree_eq_zero_of_isUnit h1'
 rw[Polynomial.natDegree_expand,Polynomial.natDegree_map_eq_of_injective
  (Polynomial.map_injective _ (frobenius_inj F 2))] at CRu
 have ha0:XY.natDegree=0:=by omega
 rw[Polynomial.eq_C_of_natDegree_eq_zero ha0] at h1' ⊢
 rw[Polynomial.isUnit_C]
 set AVr:=XY.coeff 0
 have h2:IsUnit (AVr.map (frobenius F 2)):=by
  simpa [Polynomial.isUnit_C] using h1'
 have B1W:=Polynomial.natDegree_eq_zero_of_isUnit h2
 rw[Polynomial.natDegree_map_eq_of_injective (frobenius_inj F 2)] at B1W
 rw[Polynomial.eq_C_of_natDegree_eq_zero B1W] at h2 ⊢
 rw[Polynomial.isUnit_C]
 rw[Polynomial.map_C,Polynomial.isUnit_C] at h2
 rw[isUnit_iff_ne_zero] at h2 ⊢
 intro hz
 apply h2
 rw[hz,map_zero]
theorem MsY (R:Polynomial (Polynomial (Polynomial F)))
  (ADE:Irreducible R) (hY:R.derivative=0) (hX:Bx8 R=0):
  Irreducible (GTx R):=by
 have hR:=Jh8 R hY hX
 refine ⟨?_,?_⟩
 .intro hu
  apply ADE.not_isUnit
  rw[<-hR]
  exact hu.map B1B
 .intro a b hab
  have h:=ADE.isUnit_or_isUnit (show R=B1B a*B1B b by
   rw[<-hR,hab,map_mul])
  rcases h with h | h
  .exact Or.inl (MpT a h)
  .exact Or.inr (MpT b h)
end Twist
end
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAnn
open Polynomial ubi ubw
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K] [CharP K 2]
theorem Mxm (F:Wa K) (linear:F.natDegree<=1) (P:K[X]):
  ABm F P=(F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative:=by
 have e:F=C (F.coeff 0)+C (F.coeff 1)*(Polynomial.X:Wa K):=by
  ext i
  rcases i with _|(_|i)
  .simp[coeff_mul_X]
  .simp[coeff_mul_X]
  .rw[coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree< i+2)]
   simp[coeff_mul_X]
 conv=>lhs;rw[e]
 simp[ABm]
