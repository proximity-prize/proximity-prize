import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial
theorem generic_point{E:Type} [Field E](q:ℕ)[Fact q.Prime][CharP E q]
  (P:Ideal (MvPolynomial (Fin 4) E))[P.IsPrime]:
  let K:=FractionRing (MvPolynomial (Fin 4) E ⧸ P)
  ∃x:Fin 4→K,
   RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P ∧
   (∀z:K, ∃a b:MvPolynomial (Fin 4) E,aeval x b≠0 ∧
    aeval x a=z*aeval x b) ∧
   ∀a:K,a^q∈IntermediateField.adjoin E (Set.range fun i=>x i^q):=by
 let R:=MvPolynomial (Fin 4) E ⧸ P
 let K:=FractionRing R
 let f:MvPolynomial (Fin 4) E →ₐ[E] K:=
  (IsScalarTower.toAlgHom E R K).comp (Ideal.Quotient.mkₐ E P)
 let x:Fin 4→K:=fun i=>f (X i)
 let L:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
 haveI:CharP K q:=charP_of_injective_algebraMap (algebraMap E K).injective q
 refine⟨x, ?_, ?_, ?_⟩
 · have he:aeval x=f:=by ext i;rw[aeval_X]
   rw[he]
   ext F
   rw[RingHom.mem_ker]
   change algebraMap R K (Ideal.Quotient.mk P F)=0↔F∈P
   rw[map_eq_zero_iff _ (IsFractionRing.injective R K),Ideal.Quotient.eq_zero_iff_mem]
 · have he:aeval x=f:=by ext i;rw[aeval_X]
   rw[he]
   intro z
   obtain⟨r,s,hs,rfl⟩:=IsFractionRing.div_surjective R z
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective r
   obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective s
   have hb:f b≠0:=(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hs)
   exact⟨a,b,hb,(div_mul_cancel₀ (f a) hb).symm⟩
 · have hR (r:R):(algebraMap R K r)^q∈L:=by
    obtain⟨F,rfl⟩:=Ideal.Quotient.mk_surjective r
    change (f F)^q∈L
    induction F using MvPolynomial.induction_on with
    | C a=>
     rw[show f (C a)=algebraMap E K a from f.commutes a]
     exact pow_mem (L.algebraMap_mem a) q
    | add a b ha hb=>
     rw[map_add,add_pow_expChar]
     exact add_mem ha hb
    | mul_X a i ha=>
     rw[map_mul,mul_pow]
     exact mul_mem ha (IntermediateField.subset_adjoin E _ ⟨i,rfl⟩)
   intro a
   obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective R a
   rw[div_pow]
   exact L.div_mem (hR r) (hR s)

end Aster71.Layers.Frob
end
