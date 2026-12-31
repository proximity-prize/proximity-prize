import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertAlgHom
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionLower.FrobGrowth
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Layers.Frob
section
open Polynomial
variable{E K:Type} [Field E][Field K][Algebra E K]
 {q:ℕ} [Fact q.Prime][CharP K q]
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
private theorem powers(B:IntermediateField E K)(x:K)
  (hp:x^q∈B)(hx:x∉B):
  LinearIndependent B (fun i:Fin q=>x^(i:ℕ)):=by
 let a:B:=⟨x^q,hp⟩
 have ha:∀b:B,b^q≠a:=by
  intro b h
  have hb:(b:K)^q=x^q:=by
   simpa[a] using congrArg (fun z:B=>(z:K)) h
  have hh:(b:K)=x:=frobenius_inj K q hb
  exact hx (hh ▸ b.property)
 have hir:=irreducible_X_pow_sub_C_of_prime (Fact.out:q.Prime) ha
 have hz:aeval x (X^q-C a)=0:=by
  rw[map_sub,map_pow,aeval_X,aeval_C]
  exact sub_self (x^q)
 have hd:(minpoly B x).natDegree=q:=by
  have he:=minpoly.eq_of_irreducible_of_monic hir hz
   (monic_X_pow_sub_C a (Fact.out:q.Prime).ne_zero)
  rw[←he,natDegree_X_pow_sub_C]
 have h:=linearIndependent_pow (K:=B) x
 rw[hd] at h
 exact h

theorem independent_one(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)(hd:∃i:Fin 4,x i∉B):
  ∃i:Fin 4,LinearIndependent B (fun a:Fin q=>x i^a.val):=by
 obtain⟨i,hi⟩:=hd
 exact⟨i,powers B (x i) (hp _) hi⟩

theorem independent_at(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)(i j:Fin 4)
  (h₁:x i∉B)(hj:x j∉IntermediateField.adjoin B {x i}):
  LinearIndependent B (fun ab:Fin q×Fin q=>x i^ab.1.val*x j^ab.2.val):=by
 let D:=IntermediateField.adjoin B {x i}
 have h₂:x i∈D:=IntermediateField.mem_adjoin_simple_self B (x i)
 have hxi:=powers B (x i) (hp _) h₁
 have hxj:=powers D (x j) (D.algebraMap_mem (⟨(x j)^q,hp _⟩:B)) hj
 let a:D:=⟨x i,h₂⟩
 apply Fintype.linearIndependent_iff.mpr
 intro f h ab
 let g (v:Fin q):= ∑u:Fin q,f (u,v)•(a^(u:ℕ))
 have he (v:Fin q):g v•(x j^(v:ℕ)) =
   ∑u:Fin q,f (u,v)•(x i^(u:ℕ)*x j^(v:ℕ)):=by
  simp only[g,Finset.sum_smul,smul_assoc]
  simp[Algebra.smul_def,a]
 have hzero: ∑v:Fin q,g v•(x j^(v:ℕ))=0:=by
  simp only[he]
  rw[Fintype.sum_prod_type_right] at h
  exact h
 have hv:g ab.2=0:=Fintype.linearIndependent_iff.mp hxj g hzero ab.2
 have hk: ∑u:Fin q,f (u,ab.2)•(x i^(u:ℕ))=0:=by
  have h':=congrArg (algebraMap D K) hv
  simpa[g,Algebra.smul_def,a] using h'
 exact Fintype.linearIndependent_iff.mp hxi (fun u=>f (u,ab.2)) hk ab.1

theorem independent_pair(x:Fin 4→K)(B:IntermediateField E K)
  (hp:∀a:K,a^q∈B)
  (hd:∀i:Fin 4, ∃j:Fin 4,x j∉IntermediateField.adjoin B {x i}):
  ∃i j:Fin 4,i≠j∧LinearIndependent B
   (fun ab:Fin q×Fin q=>x i^ab.1.val*x j^ab.2.val):=by
 obtain⟨i,hi⟩:=hd 0
 have h₁:x i∉B:=by
  intro h
  exact hi ((IntermediateField.adjoin B {x 0}).algebraMap_mem (⟨x i,h⟩:B))
 obtain⟨j,hj⟩:=hd i
 let D:=IntermediateField.adjoin B {x i}
 have h₂:x i∈D:=IntermediateField.mem_adjoin_simple_self B (x i)
 refine⟨i,j,?_,?_⟩
 · rintro rfl
   exact hj h₂
 exact independent_at x B hp i j h₁ hj

end
section
open Polynomial Finset
variable{E K:Type} [Field E][Field K][Algebra E K]
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
private theorem one_fraction(y:Fin 4→K)(a:IntermediateField.adjoin E (Set.range y)):
  ∃P Q:MvPolynomial (Fin 4) E,MvPolynomial.aeval y Q≠(0:K) ∧
   MvPolynomial.aeval y Q*(a:K)=MvPolynomial.aeval y P:=by
 obtain⟨P,Q,h⟩:=(IntermediateField.mem_adjoin_range_iff E y a).mp a.property
 by_cases hq:MvPolynomial.aeval y Q=(0:K)
 · rw[hq,div_zero] at h
   exact⟨0,1,by rw[map_one];exact one_ne_zero,by rw[h,mul_zero,map_zero]⟩
 exact⟨P,Q,hq,by rw[mul_comm];exact(eq_div_iff hq).mp h⟩

private theorem single_span{q:ℕ}(z:K)(hz:∃a:E,z^q=algebraMap E K a)
  (hq:0<q){u:K}(hu:u∈IntermediateField.adjoin E {z}):
  ∃a:Fin q→E, ∑j:Fin q,a j•z^j.val=u:=by
 obtain⟨a,ha⟩:=hz
 have hm:(X^q-C a).Monic:=monic_X_pow_sub_C a hq.ne'
 have he:aeval z (X^q-C a)=0:=by
  rw[map_sub,map_pow,aeval_X,aeval_C,ha,sub_self]
 have hi:IsIntegral E z:=⟨_,hm,he⟩
 change u∈(IntermediateField.adjoin E {z}).toSubalgebra at hu
 rw[IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
  Algebra.adjoin_singleton_eq_range_aeval] at hu
 obtain⟨f,rfl⟩:=hu
 apply(Submodule.mem_span_range_iff_exists_fun E).mp
 refine PowerBasis.mem_span_pow'.mpr ⟨f %ₘ (X^q-C a),?_,?_⟩
 · simpa only[degree_X_pow_sub_C hq] using degree_modByMonic_lt f hm
 · conv_lhs=>rw[←modByMonic_add_div f (X^q-C a)]
   rw[map_add,map_mul,AlgHom.toRingHom_eq_coe]
   simp only[AlgHom.coe_toRingHom,he,zero_mul,add_zero]

theorem clear_powers{q:ℕ}(y:Fin 4→K)(z:K)
  (hz:z^q∈IntermediateField.adjoin E (Set.range y))(hq:0<q)
  {ι:Type} [Fintype ι](u:ι→K)
  (hu:∀i,u i∈IntermediateField.adjoin (IntermediateField.adjoin E (Set.range y)) {z}):
  ∃(c:K) (P:ι→Fin q→MvPolynomial (Fin 4) E),c≠0 ∧
   ∀i,c*u i= ∑j:Fin q,z^j.val*MvPolynomial.aeval y (P i j):=by
 classical
 let B:=IntermediateField.adjoin E (Set.range y)
 have hz':∃b:B,z^q=algebraMap B K b:=⟨⟨_,hz⟩,rfl⟩
 choose a ha using fun i=>single_span z hz' hq (hu i)
 choose P Q hQ hP using fun t:ι×Fin q=>one_fraction (E:=E) y (a t.1 t.2)
 let ψ:MvPolynomial (Fin 4) E →ₐ[E] K:=MvPolynomial.aeval y
 let V (t:ι×Fin q):= ∏s∈univ.erase t,Q s
 refine⟨ψ (∏t,Q t),fun i j=>V (i,j)*P (i,j),?_,?_⟩
 · rw[map_prod]
   exact prod_ne_zero_iff.mpr fun t _=>hQ t
 intro i
 rw[←ha i,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[←Finset.prod_erase_mul univ Q (mem_univ (i,j)),map_mul,
  Algebra.smul_def,map_mul]
 have key:ψ (Q (i,j))*algebraMap B K (a i j)=ψ (P (i,j)):=hP (i,j)
 change ψ (V (i,j))*ψ (Q (i,j))*(algebraMap B K (a i j)*z^j.val) =
  z^j.val*(ψ (V (i,j))*ψ (P (i,j)))
 rw[←key]
 ac_rfl

end
section
open MvPolynomial Module Finset
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]{q:ℕ}
set_option maxHeartbeats 1000000
variable(E) in
def spaceAt(x:Fin 4→K)(n:ℕ):Submodule E K:=
 (restrictTotalDegree (Fin 4) E n).map (aeval x).toLinearMap

instance (x:Fin 4→K) (n:ℕ):Module.Finite E (spaceAt E x n):=by
 unfold spaceAt
 infer_instance

theorem spaceAt_mem{x:Fin 4→K}{n:ℕ}{P:MvPolynomial (Fin 4) E}
  (hp:P.totalDegree≤n):aeval x P∈spaceAt E x n:=
 ⟨P,(mem_restrictTotalDegree _ _ P).mpr hp,rfl⟩

theorem from_powers[Fact q.Prime][CharP K q]
  (x:Fin 4→K)(n:ℕ):
  finrank E (spaceAt E (fun i=>x i^q) n)≤finrank E (spaceAt E x n):=by
 let b:=finBasis E (spaceAt E x n)
 let p:=fun i=>((b i:spaceAt E x n):K)^q
 let W:=Submodule.span E (Set.range p)
 have hm (w:K) (hw:w∈spaceAt E x n):w^q∈W:=by
  let u:spaceAt E x n:=⟨w,hw⟩
  have hu:(∑i,(b.repr u i)•((b i:spaceAt E x n):K))=w:=by
   have e:=congrArg (spaceAt E x n).subtype (b.sum_repr u)
   rw[map_sum] at e
   exact e
  rw[←hu, ←frobenius_def,map_sum]
  refine Submodule.sum_mem _ fun i _=> ?_
  rw[frobenius_def,smul_pow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 have hle:spaceAt E (fun i=>x i^q) n≤W:=by
  rintro _ ⟨P,hP,rfl⟩
  change aeval _ P∈W
  rw[P.as_sum,map_sum]
  refine Submodule.sum_mem _ fun d hd=> ?_
  have hl:=(le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ P).mp hP)
  have he:(monomial d (1:E)).totalDegree≤n:=(totalDegree_monomial_le _ _).trans hl
  have hp:=hm _ (spaceAt_mem (x:=x) he)
  rw[aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp), ←Finset.prod_pow] at hp
  rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp), ←Algebra.smul_def]
  apply Submodule.smul_mem
  simpa only[←pow_mul,Nat.mul_comm q] using hp
 letI:Module.Finite E W:=Module.Finite.span_of_finite _ (Set.finite_range _)
 have hh:finrank E W≤_:=finrank_range_le_card p
 exact(Submodule.finrank_mono hle).trans (by simpa using hh)
end
end Aster71.Layers.Frob
end
set_option maxHeartbeats 1000000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Module Finset
open scoped Classical
variable{E K:Type} [Field E][Field K][Algebra E K]{q:ℕ}
private theorem mon_piece(x:Fin 4→K)(n:ℕ)(hq:0<q)
  (d:Fin 4 →₀ ℕ)(hd: ∑i∈d.support,d i≤q*n):
  ∃(r:Fin 4→Fin q) (P:MvPolynomial (Fin 4) E),
   P.totalDegree≤n ∧
   (∏i,x i^d i)=(∏i,x i^(r i).val)*aeval (fun i=>x i^q) P:=by
 let r:=fun i=>(⟨d i%q,Nat.mod_lt _ hq⟩:Fin q)
 let e:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>d i/q)
 have he (i:Fin 4):e i=d i/q:=rfl
 refine⟨r,monomial e 1, ?_, ?_⟩
 · apply(totalDegree_monomial_le _ _).trans
   rw[Finsupp.sum_fintype _ _ (by simp)]
   apply Nat.le_of_mul_le_mul_left _ hq
   rw[Finset.mul_sum]
   change d.sum (fun _ j=>j)≤q*n at hd
   rw[Finsupp.sum_fintype _ _ (by simp)] at hd
   apply le_trans _ hd
   exact Finset.sum_le_sum fun i _=>by rw[he,Nat.mul_comm];exact Nat.div_mul_le_self _ _
 · rw[aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp),
    ←Finset.prod_mul_distrib]
   apply Finset.prod_congr rfl
   intro i _
   rw[←pow_mul, ←pow_add,he]
   exact congrArg (x i ^ ·) (Nat.mod_add_div _ _).symm

private theorem piece_sum{m:ℕ}(x:Fin 4→K)(z c:K)(n D:ℕ)(hq:0<q)
  (hc:c≠0)(R:(Fin 4→Fin q)→Fin m→MvPolynomial (Fin 4) E)
  (hr:∀r,c*(∏i,x i^(r i).val) =
   ∑j:Fin m,z^j.val*aeval (fun i=>x i^q) (R r j))
  (hD:∀r j,(R r j).totalDegree≤D):
  finrank E (spaceAt E x (q*n))≤ m*finrank E (spaceAt E (fun i=>x i^q) (D+n)):=by
 let y:=fun i=>x i^q
 let V:=spaceAt E y (D+n)
 let f:(Fin m→V) →ₗ[E] K:= ∑j:Fin m,
  (c⁻¹*z^j.val)•V.subtype.comp (LinearMap.proj j)
 have hfin:finrank E (LinearMap.range f)≤ m*finrank E V:=by
  refine(LinearMap.finrank_range_le f).trans ?_
  rw[Module.finrank_pi_fintype,Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin]
 refine(Submodule.finrank_mono (show spaceAt E x (q*n)≤LinearMap.range f from ?_)).trans hfin
 rintro _ ⟨P,hP,rfl⟩
 change aeval x P∈LinearMap.range f
 rw[P.as_sum,map_sum]
 refine Submodule.sum_mem _ fun d hd=> ?_
 have hl:=(le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ P).mp hP)
 rw[aeval_monomial,Finsupp.prod_fintype _ _ (by simp), ←Algebra.smul_def]
 apply Submodule.smul_mem
 obtain⟨r,Q,hQ,he⟩:=mon_piece (E:=E) x n hq d hl
 rw[he]
 have hj (j:Fin m):(R r j*Q).totalDegree≤D+n:=
  (totalDegree_mul _ _).trans (Nat.add_le_add (hD r j) hQ)
 let v:Fin m→V:=fun j=>⟨aeval y (R r j*Q),spaceAt_mem (hj j)⟩
 refine⟨v, ?_⟩
 calc
  f v=c⁻¹*(∑j:Fin m,z^j.val*aeval y (R r j))*aeval y Q:=by
   rw[Finset.mul_sum,Finset.sum_mul]
   unfold f
   rw[LinearMap.sum_apply]
   apply sum_congr rfl
   intro j _
   change (c⁻¹*z^j.val)*aeval y (R r j*Q)=_
   rw[map_mul]
   ring
  _=_:=by rw[show(∑j:Fin m,z^j.val*aeval y (R r j))=_ from (hr r).symm,inv_mul_cancel_left₀ hc]

theorem spaceAt_rank(P:Ideal (MvPolynomial (Fin 4) E))(x:Fin 4→K)
  (hx:RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P)(n:ℕ):
  affineHilbertFunction P n=finrank E (spaceAt E x n):=by
 let f:MvPolynomial (Fin 4) E →ₐ[E] K:=aeval x
 let g:=Ideal.Quotient.liftₐ P f fun a ha=>by
  have ht:a∈RingHom.ker f.toRingHom:=hx.symm ▸ ha
  exact RingHom.mem_ker.mp ht
 have hinj:Function.Injective g.toLinearMap:=by
  intro a b heq
  obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
  have hsub:f (u-v)=0:=by rw[map_sub,sub_eq_zero];exact heq
  have hP:u-v∈P:=hx ▸ RingHom.mem_ker.mpr hsub
  exact sub_eq_zero.mp (by rw[←map_sub];exact Ideal.Quotient.eq_zero_iff_mem.mpr hP)
 have hm:(quotientDegreeLE P n).map g.toLinearMap=spaceAt E x n:=by
  unfold quotientDegreeLE
  rw[←Submodule.map_comp]
  rfl
 rw[←hm]
 exact(Submodule.equivMapOfInjective g.toLinearMap hinj _).finrank_eq

theorem no_pencil[Fact q.Prime][CharP K q]{d m:ℕ}(hd':0<d)
  (hm:0< m)(hmq:m<q^d)(P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=d)
  (x:Fin 4→K)
  (hx:RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P)
  (z:K)(hz:z^m∈IntermediateField.adjoin E (Set.range fun i=>x i^q))
  (h:∀i,x i∈IntermediateField.adjoin
    (IntermediateField.adjoin E (Set.range fun i=>x i^q)) {z}):False:=by
 let y:=fun i=>x i^q
 let u:=fun r:Fin 4→Fin q=> ∏i,x i^(r i).val
 let B:=IntermediateField.adjoin E (Set.range y)
 have hu (r):u r∈IntermediateField.adjoin B {z}:=
  prod_mem fun i _=>pow_mem (h i) _
 obtain⟨c,R,hc,hR⟩:=clear_powers y z hz hm u hu
 let D:=Finset.univ.sup fun r=>Finset.univ.sup fun j=>(R r j).totalDegree
 have hD (r j):(R r j).totalDegree≤D:=by
  exact le_trans (Finset.le_sup (f:=fun k=>(R r k).totalDegree) (mem_univ j))
   (Finset.le_sup (f:=fun a=>Finset.univ.sup fun k=>(R a k).totalDegree) (mem_univ r))
 have hq:q.Prime:=Fact.out
 apply growth_bound hd' hm hmq P hd hq.one_lt D
 intro n
 rw[spaceAt_rank P x hx,spaceAt_rank P x hx]
 exact(piece_sum x z c n D hq.pos hc R hR hD).trans
  (Nat.mul_le_mul_left m (from_powers (q:=q) x (D+n)))

theorem point_pair{q:ℕ} [Fact q.Prime][CharP K q](P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=2)
  (x:Fin 4→K)
  (hx:RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P)
  (hp:∀a:K,a^q∈IntermediateField.adjoin E (Set.range fun i=>x i^q)):
  let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
  ∃i j:Fin 4,i≠j∧LinearIndependent B
   (fun ab:Fin q×Fin q=>x i^ab.1.val*x j^ab.2.val):=by
 apply independent_pair x _ hp
 intro i
 by_contra! h
 have hq:q.Prime:=Fact.out
 exact no_pencil (q:=q) (by decide) hq.pos (by nlinarith [hq.one_lt]) P hd x hx (x i) (hp _) h

theorem point_one{q:ℕ} [Fact q.Prime][CharP K q](P:Ideal (MvPolynomial (Fin 4) E))
  (hd:(affineHilbertPolynomial P).natDegree=1)
  (x:Fin 4→K)
  (hx:RingHom.ker (aeval x:MvPolynomial (Fin 4) E →ₐ[E] K).toRingHom=P)
  (hp:∀a:K,a^q∈IntermediateField.adjoin E (Set.range fun i=>x i^q)):
  let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
  ∃i:Fin 4,LinearIndependent B
   (fun a:Fin q=>x i^a.val):=by
 apply independent_one x _ hp
 by_contra! h
 have hq:q.Prime:=Fact.out
 let B:=IntermediateField.adjoin E (Set.range fun i=>x i^q)
 apply no_pencil (q:=q) (d:=1) (m:=1) (by decide) (by decide)
  (by simpa using hq.one_lt) P hd x hx 1 (by simp)
 intro i
 exact(IntermediateField.adjoin B ({1}:Set K)).algebraMap_mem (⟨x i,h i⟩:B)

end Aster71.Layers.Frob
end
