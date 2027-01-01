import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ProximityPrize.SubmissionLower.Sky022
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Choose
import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.FlowTileSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Sections
open Module Finset
open scoped Classical
section
variable{K R T ι:Type*} [Field K][CommRing R][IsDomain R][Algebra K R]
variable[CommRing T][IsDomain T][Algebra K T]
/-- Polynomials that lie in V after multiplication by the chosen product. -/
def slice(V:Submodule K R)(M:R):Submodule K R:=
 V.comap (LinearMap.mulLeft K M)
theorem mem_slice{V:Submodule K R}{M p:R}:p∈slice V M↔M*p∈V:=Iff.rfl
theorem slice_finite(V:Submodule K R)[Module.Finite K V]{M:R}(hM:M≠0):
  Module.Finite K (slice V M):=by
 let f:slice V M →ₗ[K] V:=
  ((LinearMap.mulLeft K M).domRestrict (slice V M)).codRestrict V (fun p=>p.property)
 exact Module.Finite.of_injective f (fun x y e=>
  Subtype.ext (mul_left_cancel₀ hM (congrArg Subtype.val e)))
private theorem split_image(A:Submodule K R)[Module.Finite K A](f:R →ₗ[K] T):
  finrank K (A.map f)+finrank K (A⊓LinearMap.ker f:Submodule K R)=finrank K A:=by
 have h:=(f.domRestrict A).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(A.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict A)).map A.subtype=A⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
private theorem slice_sum(s:Finset ι)(φ:ι→R →ₐ[K] T)
  (V W:Submodule K R)[Module.Finite K V][Module.Finite K W]
  (h:∀p∈V,(∀i∈s,φ i p=0)→p∈W):
  finrank K V≤finrank K W + ∑i∈s,finrank K (V.map (φ i).toLinearMap):=by
 induction s using Finset.induction_on generalizing V with
 | empty=>
  rw[sum_empty,add_zero]
  exact Submodule.finrank_mono (show V≤W from fun p hp=>h p hp (by simp))
 | @insert i s hi ih=>
  let U:=V⊓LinearMap.ker (φ i).toLinearMap
  have hu:U≤V:=inf_le_left
  letI:Module.Finite K U:=Submodule.finiteDimensional_of_le hu
  have h':∀p∈U,(∀j∈s,φ j p=0)→p∈W:=by
   intro p hp hφ
   apply h p hp.1
   intro j hj
   rcases mem_insert.mp hj with rfl|hj
   · exact hp.2
   exact hφ j hj
  have hl:(∑j∈s,finrank K (U.map (φ j).toLinearMap)) ≤
    ∑j∈s,finrank K (V.map (φ j).toLinearMap):=
   Finset.sum_le_sum fun j _=>Submodule.finrank_mono
    (Submodule.map_mono (f:=(φ j).toLinearMap) hu)
  have he:finrank K (V.map (φ i).toLinearMap)+finrank K U=finrank K V:=
   split_image V (φ i).toLinearMap
  rw[sum_insert hi,add_left_comm, ←he]
  exact Nat.add_le_add_left ((ih U h').trans (Nat.add_le_add_left hl _)) _
private theorem product_dvd(s:Finset ι)(φ:ι→R →ₐ[K] T)(g:ι→R)
  (hd:∀i∈s, ∀p,φ i p=0→ g i∣p)
  (hf:∀i∈s, ∀j∈s,i≠j→φ i (g j)≠0)
  (p:R)(hp:∀i∈s,φ i p=0):
  (∏i∈s,g i)∣p:=by
 induction s using Finset.induction_on generalizing p with
 | empty=>simp
 | @insert i s hi ih=>
  obtain⟨q,rfl⟩:=hd i (mem_insert_self ..) p (hp _ (mem_insert_self ..))
  have hm:∀j∈s,φ j q=0:=by
   intro j hj
   have hv:=hp j (mem_insert_of_mem hj)
   rw[map_mul] at hv
   exact(mul_eq_zero.mp hv).resolve_left
    (hf j (mem_insert_of_mem hj) i (mem_insert_self ..) (by rintro rfl;contradiction))
  rw[prod_insert hi]
  exact mul_dvd_mul_left _
   (ih (fun j hj=>hd j (mem_insert_of_mem hj))
    (fun j hj k hk=>hf j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) q hm)
theorem product_rank(V:Submodule K R)[Module.Finite K V](s:Finset ι)
  (φ:ι→R →ₐ[K] T)(g:ι→R)
  (hn:∀i∈s,g i≠0)
  (hd:∀i∈s, ∀p,φ i p=0→ g i∣p)
  (hf:∀i∈s, ∀j∈s,i≠j→φ i (g j)≠0):
  finrank K V≤finrank K (slice V (∏i∈s,g i)) +
   ∑i∈s,finrank K (V.map (φ i).toLinearMap):=by
 let M:= ∏i∈s,g i
 have hm:M≠0:=prod_ne_zero_iff.mpr hn
 let f:=LinearMap.mulLeft K M
 have hi:Function.Injective f:=fun _ _ h=>mul_left_cancel₀ hm h
 letI:=slice_finite V hm
 rw[((slice V M).equivMapOfInjective f hi).finrank_eq]
 apply slice_sum
 intro p hp h
 obtain⟨q,rfl⟩:=product_dvd s φ g hd hf p h
 exact⟨q,hp,rfl⟩
end
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial
open scoped Classical
variable{σ ι K:Type*} [Field K]
def factor (j : σ) (c : K) : MvPolynomial σ K := «X» j - C c
def axis(j:σ)(c:K):MvPolynomial σ K →ₐ[K] MvPolynomial σ K:=
 aeval fun x => if x = j then C c else «X» x
theorem factor_ne(j:σ)(c:K):factor j c≠0:=by
 intro h
 have hh:=congrArg (eval (fun _:σ=>c+1)) h
 simp[factor] at hh
theorem factors_ne(s:Finset ι)(j:ι→σ)(c:ι→K):
  (∏i∈s,factor (j i) (c i))≠0:=
 prod_ne_zero_iff.mpr (fun _ _=>factor_ne _ _)
@[simp] theorem axis_X (j:σ) (c:K) (x:σ):
  axis j c («X» x) = if x = j then C c else «X» x := aeval_X _ _
@[simp] theorem axis_C (j:σ) (c d:K):axis j c (C d)=C d:=aeval_C _ _
@[simp] theorem axis_factor (j:σ) (c:K):axis j c (factor j c)=0:=by
 simp[factor]
theorem axis_other{j k:σ}{c d:K}(hn:(j,c)≠(k,d)):
  axis j c (factor k d)≠0:=by
 rw[factor,map_sub,axis_X,axis_C]
 split
 · rename_i h
   exact sub_ne_zero.mpr fun he=>hn (Prod.ext h.symm ((C_injective σ K) he))
 exact factor_ne k d
theorem factor_dvd_diff(j:σ)(c:K)(p:MvPolynomial σ K):
  factor j c∣p-axis j c p:=by
 induction p using MvPolynomial.induction_on with
 | C r=>simp
 | add p q hp hq=>
  rw[map_add,add_sub_add_comm]
  exact dvd_add hp hq
 | mul_X p i hp=>
  have hx : factor j c ∣ «X» i - axis j c («X» i) := by
   rw[axis_X]
   split
   · rename_i hi
     subst i
     exact dvd_refl _
   simp
  rw [map_mul,show p * «X» i - axis j c p * axis j c («X» i) =
   (p - axis j c p) * «X» i + axis j c p * («X» i - axis j c («X» i)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)
theorem factor_dvd_axis{j:σ}{c:K}{p:MvPolynomial σ K}
  (hp:axis j c p=0):factor j c∣p:=by
 simpa only[hp,sub_zero] using factor_dvd_diff j c p
theorem slice_rank_sum(V:Submodule K (MvPolynomial σ K))[Module.Finite K V]
  (s:Finset ι)(j:ι→σ)(c:ι→K)(hpair:Set.InjOn (fun i=>(j i,c i)) ↑s):
  finrank K V≤finrank K (slice V (∏i∈s,factor (j i) (c i))) +
   ∑i∈s,finrank K (V.map (axis (j i) (c i)).toLinearMap):=by
 exact product_rank V s (fun i=>axis (j i) (c i)) (fun i=>factor (j i) (c i))
  (fun i _=>factor_ne _ _) (fun _ _ _ h=>factor_dvd_axis h)
  (fun _ hi _ hk h=>axis_other fun he=>h (hpair hi hk he))
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical Pointwise
universe u
variable{σ ν K:Type u}{ι:Type*} [Field K]
variable(E:(Fin 3 ⊕ ν) ≃ σ)
def multiplicity(s:Finset ι)(j:ι→σ)(x:σ):ℕ:=
 (s.filter fun i=>j i=x).card
def exponents(s:Finset ι)(j:ι→σ):σ →₀ ℕ:=
 ∑i∈s,Finsupp.single (j i) 1
theorem exponents_apply(s:Finset ι)(j:ι→σ)(x:σ):
  exponents s j x=multiplicity s j x:=by
 simp[exponents,Finsupp.finsetSum_apply,Finsupp.single_apply,multiplicity]
private theorem factor_box(j:σ)(c:K):
  two K (factor j c)≤boxSpace E K (jetF E (Finsupp.single j 1))
   (idxF E (Finsupp.single j 1)) (fun x=>seedF E x (Finsupp.single j 1)):=by
 let B:=boxSpace E K (jetF E (Finsupp.single j 1))
  (idxF E (Finsupp.single j 1)) (fun x=>seedF E x (Finsupp.single j 1))
 have h:(1:Submodule K (MvPolynomial σ K))≤B:=Submodule.one_le.mpr (box_one E)
 have hx : «X» j ∈ B := (monomial_mem_restrictSupport K).mpr
  (.inl ⟨le_rfl,le_rfl,fun _=>le_rfl⟩)
 have hc:C c∈B:=h (Submodule.mem_one.mpr ⟨c,rfl⟩)
 exact sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr (B.sub_mem hx hc))
theorem product_box[Fintype σ](s:Finset ι)(j:ι→σ)(c:ι→K):
  (∏i∈s,two K (factor (j i) (c i))) ≤
   boxSpace E K (jetF E (exponents s j)) (idxF E (exponents s j))
    (fun x=>seedF E x (exponents s j)):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  exact Submodule.one_le.mpr (box_one E)
 | @insert i s hi ih=>
  have he:exponents (insert i s) j=Finsupp.single (j i) 1+exponents s j:=by
   rw[exponents,sum_insert hi,exponents]
  rw[prod_insert hi,he,jetF_add,idxF_add]
  simp only[seedF_add]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>box_mul E (factor_box E (j i) (c i) hx) (ih hy)
/-- A capacity inequality for each of the two jet weights and each seed
coordinate guarantees the required power inclusion. -/
theorem balanced[Fintype σ](A:ν→ℕ)(s:Finset ι)(j:ι→σ)(c:ι→K)
  {a b:ℕ}
  (hj:a*(multiplicity s j (xSlot E 0)+multiplicity s j (xSlot E 1) +
   multiplicity s j (xSlot E 2))≤b*88024)
  (hw:a*(multiplicity s j (xSlot E 1)+2*multiplicity s j (xSlot E 2))≤b*28896)
  (hs:∀x,a*multiplicity s j (seedSlot E x)≤b*(A x+1)):
  (∏i∈s,two K (factor (j i) (c i)))^a≤(paddedBox E K A)^b:=by
 rw[paddedBox,box_power_eq E (m:=14448) (D:=88024) (by decide)]
 have hl:=pow_le_pow_left' (product_box E s j c) a
 intro p hp
 have h:=box_pow E (hl hp)
 simp only[jetF,idxF,seedF,exponents_apply] at h
 exact box_incl E hj hw hs h
theorem nb6S[Fintype σ](A:ν→ℕ)(s:Finset ι)(j:ι→σ)(c:ι→K)
  (hx:multiplicity s j (xSlot E 0)=88)
  (hy:multiplicity s j (xSlot E 1)=43)
  (hz:multiplicity s j (xSlot E 2)=0)
  (hs:∀x,69200*multiplicity s j (seedSlot E x)≤103*(A x+1)):
  (∏i∈s,two K (factor (j i) (c i)))^(69200:ℕ)≤(paddedBox E K A)^(103:ℕ):=by
 have hj:69200*(multiplicity s j (xSlot E 0)+multiplicity s j (xSlot E 1) +
   multiplicity s j (xSlot E 2))≤103*88024:=by rw[hx,hy,hz];decide
 have hw:69200*(multiplicity s j (xSlot E 1) +
   2*multiplicity s j (xSlot E 2))≤103*28896:=by rw[hy,hz];decide
 have hh:=balanced E A s j c (a:=69200) (b:=103) hj hw hs
 exact hh
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
theorem axis_monomial(j:σ)(c r:K)(d:σ →₀ ℕ):
  axis j c (monomial d r)=c^(d j)•monomial (d.erase j) r:=by
 have he:d=d.erase j+Finsupp.single j (d j):=by
  ext k
  by_cases hk:k=j
  · subst k;simp
  simp[Finsupp.erase_ne hk,hk]
 have hf:axis j c (monomial (d.erase j) r)=monomial (d.erase j) r:=by
  rw[axis,aeval_monomial,monomial_eq,algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr (fun k hk=> ?_)
  have hn:k≠j:=by
   rintro rfl
   exact Finsupp.mem_support_iff.mp hk Finsupp.erase_same
  rw[if_neg hn]
 conv_lhs=>rw[he,monomial_add_single,map_mul,hf,map_pow,axis,aeval_X,if_pos rfl]
 rw[mul_comm,←map_pow,C_mul']
theorem axis_box_le(hv:V≤boxSpace E K D w A)(x:σ)(c:K):
  V.map (axis x c).toLinearMap≤boxSpace E K D w A:=by
 rintro _ ⟨p,hp,rfl⟩
 have h:=(mem_restrictSupport_iff K).mp (hv hp)
 change axis x c p∈_
 rw[as_sum p,map_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[axis_monomial]
 apply Submodule.smul_mem
 apply(monomial_mem_restrictSupport _).mpr
 left
 obtain⟨h₁,h₂,h₃⟩:=h hd
 have ht (i:σ):(d.erase x) i≤d i:=by
  by_cases he:i=x
  · subst i;simp
  exact le_of_eq (Finsupp.erase_ne he)
 exact⟨(Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)).trans h₁,
  (Nat.add_le_add (ht _) (Nat.mul_le_mul_left _ (ht _))).trans h₂,
  fun i=>(ht _).trans (h₃ i)⟩
theorem generic_axis(e:(τ ⊕ ν) ≃ σ)(x:τ)(c:K)(p:MvPolynomial σ K):
  generic e K (axis (e (.inl x)) c p) =
   axis x (algebraMap K (Param K ν) c) (generic e K p):=by
 induction p using MvPolynomial.induction_on with
 | C r=>
  have he:generic e K (C r)=C (algebraMap K (Param K ν) r):=
   (generic e K).commutes r
  rw[axis,aeval_C,algebraMap_eq,he,axis,aeval_C,algebraMap_eq]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp,map_mul,map_mul]
  congr 1
  obtain⟨v,rfl⟩:=e.surjective i
  cases v with
  | inl k=>
   by_cases hk:k=x
   · subst k
     rw[axis,aeval_X,if_pos rfl,generic_left,axis,aeval_X,if_pos rfl]
     exact(generic e K).commutes c
   · simp[axis,generic_left,hk]
  | inr k=>
   change generic e K (axis _ _ (seedPoly e K k)) =
    axis _ _ (generic e K (seedPoly e K k))
   rw[generic_right,AlgHom.commutes]
   have he:axis (e (.inl x)) c (seedPoly e K k)=seedPoly e K k:=by
    simp[axis,seedPoly]
   rw[he,generic_right]
theorem lift_axis_le(e:(τ ⊕ ν) ≃ σ)(V:Submodule K (MvPolynomial σ K))
  (x:τ)(c:K):
  liftSystem (Param K ν) (generic e K) (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (liftSystem (Param K ν) (generic e K) V).map
    (axis x (algebraMap K (Param K ν) c)).toLinearMap:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
 exact⟨_,change_mem (Param K ν) (generic e K) hp,(generic_axis e x c p).symm⟩
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.axis_rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A)(x:τ)(c:K):
  finrank K (V.map (axis (e (.inl x)) c).toLinearMap) ≤
   (∏i,(gone j A i+1))*finrank (Param K ν)
    ((liftSystem (Param K ν) (generic e K) V).map
     (axis x (algebraMap K (Param K ν) c)).toLinearMap):=by
 exact(h.rank ord (axis_box_le hv _ _)).trans
  (Nat.mul_le_mul_left _ (Submodule.finrank_mono (lift_axis_le e V x c)))
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical
universe u
section
variable{σ τ K:Type u} [Field K]
variable{j:σ}(e:{x:σ // x≠j} ≃ τ)(c:K)
def keep:τ ↪ σ:=e.symm.toEmbedding.trans (Function.Embedding.subtype _)
def cut:MvPolynomial σ K →ₐ[K] MvPolynomial τ K:=
 aeval fun x => if h : x ≠ j then «X» (e ⟨x,h⟩) else C c
theorem cut_keep (x : τ) : cut e c («X» (keep e x)) = «X» x := by
 change cut e c («X» (e.symm x).val) = _
 rw[cut,aeval_X,dif_pos (e.symm x).property]
 simp
theorem cut_factor:cut e c (factor j c)=0:=by
 simp[factor,cut]
theorem cut_axis:(rename (keep e)).comp (cut e c)=axis j c:=by
 apply MvPolynomial.algHom_ext
 intro x
 by_cases h:x=j
 · subst x
   simp[cut]
 simp only[AlgHom.comp_apply,axis_X,if_neg h,cut,aeval_X,dif_pos h,rename_X]
 change («X» (e.symm (e ⟨x,h⟩)).val : MvPolynomial σ K) = «X» x
 simp
theorem cut_rank(V:Submodule K (MvPolynomial σ K)):
  finrank K (V.map (axis j c).toLinearMap)=finrank K (V.map (cut e c).toLinearMap):=by
 let r:=(rename (keep e):MvPolynomial τ K →ₐ[K] MvPolynomial σ K).toLinearMap
 have hr:Function.Injective r:=rename_injective _ (keep e).injective
 rw[←cut_axis e c]
 change finrank K (V.map (r.comp (cut e c).toLinearMap))=_
 rw[Submodule.map_comp]
 exact((V.map (cut e c).toLinearMap).equivMapOfInjective r hr).symm.finrank_eq
end
variable{σ K:Type u}{ι:Type*} [Field K][Fintype σ]
variable{n a b:ℕ}{d:ℕ→ℕ}
variable{D V:Submodule K (MvPolynomial σ K)}
theorem axis_rank_bound[Module.Finite K V](s:Finset ι)(j:ι→σ)(c:ι→K)
  (hn:Fintype.card σ=n)(hp:0<n)
  (hstage:Stage D (enlarge V) ⊥ n d)
  (hab:(∏i∈s,two K (factor (j i) (c i)))^a≤D^b):
  (n-1).factorial*(a * ∑i∈s,finrank K (V.map (axis (j i) (c i)).toLinearMap)) ≤
   b*d (n-1):=by
 let τ:=ULift.{u} (Fin (n-1))
 have ht:Fintype.card τ=n-1:=by simp[τ]
 have hsize (i:ι):Fintype.card {x:σ // x≠j i}=n-1:=by
  rw[Fintype.card_subtype_compl (fun x=>x=j i),Fintype.card_subtype_eq,hn]
 let e (i:ι):{x:σ // x≠j i} ≃ τ:=
  (Fintype.equivFinOfCardEq (hsize i)).trans Equiv.ulift.symm
 letI:=hstage.good.2
 letI:=hstage.finite
 have hm:Motion D (enlarge V) ⊥ (Fintype.card τ+1) d:=by
  rw[ht,Nat.sub_add_cancel hp]
  exact hstage.motion
 have h:=motion_sections (s:=s) (V:=V) MonomialOrder.lex _ (fraction_model K τ).injective
  (fun i=>keep (e i)) (fun i=>cut (e i) (c i)) (fun i _=>cut_keep _ _)
  (le_refl (enlarge V)) (fun i=>factor (j i) (c i)) (fun i _=>factor_ne _ _)
  (fun i _=>cut_factor _ _) hstage.good.1 hab hm
 rw[ht] at h
 have he (i:ι):finrank K (V.map (axis (j i) (c i)).toLinearMap) =
   finrank K (V.map (cut (e i) (c i)).toLinearMap):=cut_rank (e i) (c i) V
 simpa only[he] using h
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module Koala29.Sections
open scoped Classical
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}{ρ:Type*}
private theorem sum_bound{s:Finset ρ}{u v:ρ→ℕ}{r r' a b m n z:ℕ}
  (hr:r≤r' + ∑i∈s,u i)(hv:∀i∈s,u i≤ m*v i)
  (h:n.factorial*(a * ∑i∈s,v i)≤b*z):
  a*n.factorial*r≤a*n.factorial*r'+b*m*z:=by
 apply(Nat.mul_le_mul_left (a*n.factorial) hr).trans
 rw[mul_add]
 apply Nat.add_le_add_left
 have hx:=Finset.sum_le_sum hv
 rw[←Finset.mul_sum] at hx
 apply(Nat.mul_le_mul_left (a*n.factorial) hx).trans
 simpa only[mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left m h
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{H:Submodule (Param K ν) (MvPolynomial τ (Param K ν))}
variable{n a b:ℕ}{d:ℕ→ℕ}
theorem Aligned.discount_rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A)
  (s:Finset ρ)(j₀:ρ→τ)(c:ρ→K)(hd:Fintype.card τ=n+1)
  (hstage:Stage H (enlarge (liftSystem (Param K ν) (generic e K) V)) ⊥ (n+1) d)
  (hpair:Set.InjOn (fun i=>(j₀ i,c i)) ↑s)
  (hab:(∏i∈s,two (Param K ν) (factor (j₀ i)
   (algebraMap K (Param K ν) (c i))))^a≤H^b):
  a*n.factorial*finrank K V ≤
   a*n.factorial*finrank K (discount V
    (∏i∈s,factor (e (.inl (j₀ i))) (c i))) +
   b*(∏i,(gone j A i+1))*d n:=by
 have hp:Set.InjOn (fun i=>(e (.inl (j₀ i)),c i)) ↑s:=by
  intro i hi l hl he
  apply hpair hi hl
  simpa only[Prod.mk.injEq,Equiv.apply_eq_iff_eq,Sum.inl.injEq] using he
 have hs:=slice_rank_sum V s (fun i=>e (.inl (j₀ i))) c hp
 have hb:=axis_rank_bound s j₀ (fun i=>algebraMap K (Param K ν) (c i))
  hd (Nat.zero_lt_succ _) hstage hab
 exact sum_bound (m:= ∏i,(gone j A i+1)) hs
  (fun i _=>h.axis_rank ord hv (j₀ i) (c i)) hb
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71.Multi
open scoped Classical
universe u
variable{σ τ ν K:Type u} [Field K]
/-- At each coordinate a proper ideal rules out at most one constant. -/
theorem avoid_axis[Infinite K](x:σ)(P:Finset (Ideal (MvPolynomial σ K)))
  (hp:∀p∈P,p.IsPrime):
  ∃b:ℕ ↪ K, ∀n, ∀p∈P,factor x (b n)∉p:=by
 let bad (p:Ideal (MvPolynomial σ K)):={c:K | factor x c∈p}
 have h (p:Ideal (MvPolynomial σ K)) (pP:p∈P):(bad p).Finite:=by
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra hn
  have he:C (c-d)∈p:=by
   rw[show(C (c-d):MvPolynomial σ K)=factor x d-factor x c by
    rw[map_sub,factor,factor];ring]
   exact p.sub_mem hd hc
  have hu:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
   (C:K →+* MvPolynomial σ K)
  exact(hp p pP).ne_top (p.eq_top_of_isUnit_mem he hu)
 have hf:(⋃ p∈(P:Set _),bad p).Finite:=P.finite_toSet.biUnion h
 let b:=hf.infinite_compl.natEmbedding _
 refine⟨b.trans (Function.Embedding.subtype _),?_⟩
 intro n p hp' hm
 exact(b n).property (Set.mem_iUnion₂.mpr ⟨p,hp',hm⟩)
theorem weight_factor(j:σ)(c:K)(w:(σ →₀ ℕ)→ℕ)
  (hw:∀a b,w (a+b)=w a+w b):
  wt w (factor j c)=w (Finsupp.single j 1):=by
 have hw0:w 0=0:=by have:=hw 0 0;rw[add_zero] at this;omega
 apply le_antisymm
 · apply Finset.sup_le
   intro x hx
   by_cases h:x=0
   · rw[h,hw0];exact Nat.zero_le _
   have he:Finsupp.single j 1=x:=by
    by_contra hc
    exact MvPolynomial.mem_support_iff.mp hx (by
     rw[factor,coeff_sub,coeff_C_of_ne_zero h,coeff_X,if_neg hc,sub_zero])
   rw[he]
 · apply Finset.le_sup (f:=w)
   rw[MvPolynomial.mem_support_iff,factor,coeff_sub,coeff_X_same,
    coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),sub_zero]
   exact one_ne_zero
theorem weight_factors{ι:Type*}(s:Finset ι)(j:ι→σ)(c:ι→K)
  (w:(σ →₀ ℕ)→ℕ)(hw:∀a b,w (a+b)=w a+w b):
  wt w (∏i∈s,factor (j i) (c i))= ∑i∈s,w (Finsupp.single (j i) 1):=by
 induction s using Finset.induction_on with
 | empty=>
  have hw0:w 0=0:=by have:=hw 0 0;rw[add_zero] at this;omega
  simp[wt,hw0]
 | @insert i s hi ih=>
  rw[prod_insert hi,sum_insert hi,←ih,←weight_factor (j i) (c i) w hw]
  exact sup_weight_mul_field w hw (factor_ne _ _) (factors_ne s j c)
theorem multiplicity_fst[Fintype τ](r:τ→ℕ)(x:τ):
  multiplicity (univ:Finset (Σ y,Fin (r y))) Sigma.fst x=r x:=by
 rw[←exponents_apply,exponents,Finsupp.finsetSum_apply,Fintype.sum_sigma]
 simp[Finsupp.single_apply]
theorem choose_sections[Infinite K][Fintype τ]
  (e:(τ ⊕ ν) ≃ σ)(r:τ→ℕ)(P:Finset (Ideal (MvPolynomial σ K)))
  (hp:∀p∈P,p.IsPrime):
  ∃(s:Finset (Σ x,Fin (r x))) (j:(Σ x,Fin (r x))→τ)
   (c:(Σ x,Fin (r x))→K),
   Set.InjOn (fun i=>(j i,c i)) ↑s∧(∀x,multiplicity s j x=r x) ∧
   (∏i∈s,factor (e (.inl (j i))) (c i))≠0 ∧
   (∀p∈P,(∏i∈s,factor (e (.inl (j i))) (c i))∉p) ∧
   ∀w:(σ →₀ ℕ)→ℕ,(∀a b,w (a+b)=w a+w b) →
    wt w (∏i∈s,factor (e (.inl (j i))) (c i)) =
     ∑x,r x*w (Finsupp.single (e (.inl x)) 1):=by
 choose b hb using fun x=>avoid_axis (e (.inl x)) P hp
 let c (i:Σ x,Fin (r x)):=b i.1 i.2.val
 refine⟨univ,Sigma.fst,c,?_,multiplicity_fst r,
  factors_ne univ (fun i:Σ y,Fin (r y)=>e (.inl i.1)) c,?_,?_⟩
 · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ h
   have eq:x=y:=congrArg Prod.fst h
   subst y
   have he:b x i.val=b x j.val:=congrArg Prod.snd h
   have hij:i=j:=Fin.ext ((b x).injective he)
   rw[hij]
 · intro p pP h
   letI:p.IsPrime:=hp p pP
   obtain⟨i,_,hi⟩:=(Ideal.IsPrime.prod_mem_iff (s:=univ)
    (x:=fun i:Σ y,Fin (r y)=>factor (e (.inl i.1)) (c i)) (p:=p)).mp h
   exact hb i.1 i.2.val p pP hi
 intro w hw
 rw[weight_factors univ (fun i:Σ y,Fin (r y)=>e (.inl i.1)) c w hw,Fintype.sum_sigma]
 simp
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala29.Sections
open Finset Atlas71 Atlas71.Multi
open scoped Classical
variable{σ τ ι κ ν:Type} [Fintype τ]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}
variable{e:(τ ⊕ ν) ≃ σ}{j:(κ ⊕ ν) ≃ ι}
private theorem weight_at(e:(τ ⊕ ν) ≃ σ)(r:τ→ℕ)(y:τ):
  ∑x,r x*(Finsupp.single (e (.inl x)) 1:σ →₀ ℕ) (e (.inl y))=r y:=by
 simp[Finsupp.single_apply]
theorem weight_jet(h:Aligned E F e j)(r:τ→ℕ):
  ∑x,r x*jetF E (Finsupp.single (e (.inl x)) 1) =
   r (xSlot F 0)+r (xSlot F 1)+r (xSlot F 2):=by
 simp only[jetF, ←h.jet,Nat.mul_add,Finset.sum_add_distrib,weight_at]
theorem weight_idx(h:Aligned E F e j)(r:τ→ℕ):
  ∑x,r x*idxF E (Finsupp.single (e (.inl x)) 1) =
   r (xSlot F 1)+2*r (xSlot F 2):=by
 simp only[idxF, ←h.jet,Nat.mul_add,Finset.sum_add_distrib,weight_at]
 rw[←weight_at e r (xSlot F 2),Finset.mul_sum]
 exact congrArg (r (xSlot F 1) + ·) (sum_congr rfl fun _ _=>Nat.mul_left_comm ..)
theorem weight_seed(h:Aligned E F e j)(r:τ→ℕ)(i:κ):
  ∑x,r x*seedF E (j (.inl i)) (Finsupp.single (e (.inl x)) 1) =
   r (seedSlot F i):=by
 simp only[seedF, ←h.seed,weight_at]
theorem weight_param(h:Aligned E F e j)(r:τ→ℕ)(i:ν):
  ∑x,r x*seedF E (j (.inr i)) (Finsupp.single (e (.inl x)) 1)=0:=by
 simp[seedF, ←h.param,Finsupp.single_apply]
end Koala29.Sections
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Atlas71.Multi
set_option autoImplicit false
section
open Finset
set_option maxHeartbeats 900000
private theorem scale_exact{ρ:ℚ}(hρ:0≤ρ):
  (ρ.den:ℚ)*ρ=(ρ.num.toNat:ℚ):=by
 rw[Rat.den_mul_eq_num,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hρ)]
private theorem scale_le_nat{ρ:ℚ}(hρ:0≤ρ){a b:ℕ}
  (h:(a:ℚ)≤ρ*(b:ℚ)):ρ.den*a≤ρ.num.toNat*b:=by
 have hh:=mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ρ.den)
 rw[←mul_assoc,scale_exact hρ] at hh
 exact_mod_cast hh
private theorem scale_price_le{ρ u v:ℚ}(hρ:0≤ρ)
  (h:(ρ.den:ℚ)*u≤(ρ.num.toNat:ℚ)*v):u≤ρ*v:=by
 apply(mul_le_mul_iff_right₀ (show(0:ℚ)<ρ.den from Nat.cast_pos.mpr ρ.den_pos)).mp
 rwa[←mul_assoc,scale_exact hρ]
theorem price_normal_scaled{D H ρ:ℚ}{k:ℕ}{q:ℕ→ℚ}
  (hD:0<D)(h:(∑i∈range k,q i)+H≤ρ*D):
  (∑i∈range k,1/88024*normalized (q i) D)≤ρ-H/D:=by
 have hs:(∑i∈range k,1/88024*normalized (q i) D)=(∑i∈range k,q i)/D:=by
  rw[Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold normalized
  ring
 rw[hs,le_sub_iff_add_le,←add_div,div_le_iff₀ hD]
 exact h
end
section
open Module Finset MvPolynomial
open scoped Classical Pointwise
set_option maxHeartbeats 1000000
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
variable(E:(Fin 3 ⊕ ι) ≃ σ){A A':ι→ℕ}{ρ:ℚ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
/-- Enlarge the one-step exponents before comparing with the rational box. -/
theorem enlarge_scaled_bounds(hv:V≤boxSpace E K D w A')
  (hj:(D:ℚ)+3≤ρ*88024)(hi:(w:ℚ)+3≤ρ*28896)
  (hs:∀i,(A' i:ℚ)+1≤ρ*((A i:ℚ)+1)):
  (∀g∈enlarge V,(wt (jetF E) g:ℚ)≤ρ*88024) ∧
  (∀g∈enlarge V,(wt (idxF E) g:ℚ)≤ρ*28896) ∧
  (∀g∈enlarge V, ∀i,(wt (seedF E i) g:ℚ)≤ρ*((A i:ℚ)+1)):=by
 have he:enlarge V≤boxSpace E K (D+3) (w+3) (fun i=>A' i+1):=
  box_enlarge E hv le_rfl le_rfl (fun _=>le_rfl)
 refine⟨fun g hg=>le_trans ?_ hj,fun g hg=>le_trans ?_ hi,fun g hg i=>le_trans ?_ (hs i)⟩
 · exact_mod_cast ((box_mem E).mp (he hg)).1
 · exact_mod_cast ((box_mem E).mp (he hg)).2.1
 · exact_mod_cast ((box_mem E).mp (he hg)).2.2 i
end
section
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ][Fintype ι]
local notation "R" => MvPolynomial σ K
variable(E:(Fin 3 ⊕ ι) ≃ σ){A:ι→ℕ}{ρ:ℚ}{f:MvPolynomial σ K}
theorem envelope_power_scaled(hρ:0≤ρ)
  (hj:(wt (jetF E) f:ℚ)≤ρ*88024)
  (hi:(wt (idxF E) f:ℚ)≤ρ*28896)
  (hs:∀i,(wt (seedF E i) f:ℚ)≤ρ*((A i:ℚ)+1)):
  (envelope E f)^ρ.den≤(paddedBox E K A)^ρ.num.toNat:=by
 have hj':=scale_le_nat hρ (b:=88024) (a:=wt (jetF E) f) (by simpa using hj)
 have hi':=scale_le_nat hρ (b:=28896) (a:=wt (idxF E) f) (by simpa using hi)
 have hs' (i:ι):ρ.den*wt (seedF E i) f≤ρ.num.toNat*(A i+1):=
  scale_le_nat hρ (by simpa only[Nat.cast_add,Nat.cast_one] using hs i)
 change _≤(boxSpace E K 88024 (2*14448) (fun i=>A i+1))^ρ.num.toNat
 rw[box_power_eq E (by decide)]
 intro g hg
 exact box_incl E hj' hi' hs' (box_pow E hg)
variable[Infinite K]{n:ℕ}
theorem price_scaled(hdim:dim (⊥ : Ideal R)≤n+2)(hρ:0≤ρ)
  (hj:(wt (jetF E) f:ℚ)≤ρ*88024)
  (hi:(wt (idxF E) f:ℚ)≤ρ*28896)
  (hs:∀i,(wt (seedF E i) f:ℚ)≤ρ*((A i:ℚ)+1)):
  price E (paddedBox E K A) (n+1) f ≤
   ρ*mixed (⊥ : Ideal R) (paddedBox E K A :: List.replicate (n+1) (paddedBox E K A)):=by
 have hb:=padded_good E K A
 have he:=envelope_good E f
 have hl:=ProperList.replicate hb (n+1)
 have hd:dim (⊥ : Ideal R)≤(List.replicate (n+1) (paddedBox E K A)).length+1:=by
  simpa using hdim
 have hh:=mixed_mono hl hd (he.pow ρ.den) (hb.pow ρ.num.toNat)
  (envelope_power_scaled E hρ hj hi hs)
 rw[mixed_pow hl hd he,mixed_pow hl hd hb] at hh
 exact scale_price_le hρ hh
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ][Fintype ι][Infinite K]
local notation "R" => MvPolynomial σ K
variable{M:Submodule K (MvPolynomial σ K)}
variable(E:(Fin 3 ⊕ ι) ≃ σ){A:ι→ℕ}{n:ℕ}{d:ℕ→ℕ}{ρ:ℚ}
/-- Shrinking the input system changes only the budget for common factors.
The index inequality continues to use the ambient padded box. -/
theorem separated_scaled
  (p:Stage (paddedBox E K A) M ⊥ (n+2) d)
  (hM:M≠ ⊥)(hinc:M≤paddedBox E K A)
  (hI:IndexTwo (paddedBox E K A) n)
  (hρ:0≤ρ)
  (hρj:∀g∈M,(wt (jetF E) g:ℚ)≤ρ*88024)
  (hρi:∀g∈M,(wt (idxF E) g:ℚ)≤ρ*28896)
  (hρs:∀g∈M, ∀i,(wt (seedF E i) g:ℚ)≤ρ*((A i:ℚ)+1)):
  ∃c:R,c≠0∧(∀g∈M,c∣g) ∧
   price E (paddedBox E K A) (n+1) c+(d 1:ℚ)≤ρ*d 0 ∧
   ∃S,Removed (discount M c) n S ∧
    (d 0:ℚ)*(fee (paddedBox E K A) S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hM
 let B:=paddedBox E K A
 let N:=discount M c
 have hN:N≠ ⊥ := discount_ne hM hdiv
 have hsub:N≤B:=fun _ hx=>divide_box E hc (hinc hx)
 have:=p.good.2
 have:Module.Finite K N:=Submodule.finiteDimensional_of_le hsub
 have q:Stage B N ⊥ (n+2) d:=
  Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
 obtain⟨⟨f,hf⟩,ht,hz,hu⟩:=((general_attain E hN).and
  (general_filtered q.ample q.good q.free)).choose
 have hfree:=hpr.free ht.1
 have hstep:=hu.rank hz hf
 rw[bot_sup_eq] at hstep
 have hcap:=box_sharp E (m:=14448) (D:=88024) (by decide) (fun i=>A i+1) ht.1
 refine⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
 have hb:=hz.cut_dim q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).dim_deg
 have he:price E B (n+1) f=(d 1:ℚ):=by
  rw[deg,htd,mixed] at hval
  rw[price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
  exact hval
 change price E B (n+1) c+(d 1:ℚ)≤_
 rw[←he]
 refine(price_add E B q.good q.dim_le hc ht.1).trans ?_
 obtain⟨h0,hm⟩:=q.dim_deg
 rw[deg,h0,List.replicate_succ] at hm
 have hcf:c*f∈M:=hf
 exact(price_scaled E (n:=n) (A:=A) q.dim_le hρ
  (hρj _ hcf) (hρi _ hcf) (hρs _ hcf)).trans_eq (congrArg (ρ * ·) hm)
end
end
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Atlas71.Multi
set_option autoImplicit false
section
open MvPolynomial
variable{σ K τ F:Type} [Field K][Field F][Algebra K F]
variable{V W:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}{x:MvPolynomial τ F}
set_option maxHeartbeats 1100000
/-- Multiplication by π g carries the enlarged restricted system back into
the enlarged original system. Consequently one can also remove x. -/
theorem section_discount_le(hsub:V≤discount W g):
  discount (enlarge (liftSystem F π V)) x ≤
   discount (enlarge (liftSystem F π W)) (π g*x):=by
 have hl:liftSystem F π V≤discount (liftSystem F π W) (π g):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  change π g*π u∈liftSystem F π W
  rw[←_root_.map_mul]
  exact change_mem F π (show g*u∈W from hsub hu)
 have hwide:enlarge (liftSystem F π V)≤discount (enlarge (liftSystem F π W)) (π g):=by
  apply enlarge_le
  intro u hu e he
  change π g*(u*monomial e 1)∈enlarge (liftSystem F π W)
  rw[←mul_assoc]
  exact enlarged (show π g*u∈liftSystem F π W from hl hu) he
 intro z hz
 change π g*x*z∈enlarge (liftSystem F π W)
 rw[mul_assoc]
 exact hwide (show x*z∈enlarge (liftSystem F π V) from hz)
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable{D:Submodule F (MvPolynomial τ F)}{S:List (Ideal (MvPolynomial τ F))} [Infinite F]
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}{m:ι→ℕ}{v:ι→ℚ}
variable{V:Submodule K (MvPolynomial σ K)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem Probe.section_squared(P:Probe N π J (n+2) b)(hd:dim J=n)
  (hS:Removed (discount (enlarge (liftSystem F π V)) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y)
  (hg:g≠0)(hsub:V≤discount (N.V t) g)
  (hout:g∉J.comap π):
  ((t-N.top (J.comap π)-van N (J.comap π) f:ℕ):ℚ)^2 ≤
   (S.map (P.T.mass n)).sum:=by
 let l:=t-N.top (J.comap π)-van N (J.comap π) f
 have hv:van N (J.comap π) g=0:=
  Nat.eq_zero_of_not_pos (mt (van_pos N (P.prime.comap π) hg).mp hout)
 have hprod:π (g*f)=(π g*x)*y:=by rw[_root_.map_mul,he,mul_assoc]
 have ho':=P.removed t ht (π g*x) y (g*f) hprod (mul_ne_zero hg hf)
 rw[van_mul N _ hg hf,hv,zero_add] at ho'
 have ho:∀z∈discount (enlarge (liftSystem F π V)) x,P.T.order z l:=
  fun z hz=>ho' z (section_discount_le (π:=π) (x:=x) hsub hz)
 by_cases hl:0<l
 · have h:=hS.localTest P.T (by rw[P.center,hd])
    (by rw[P.center];exact Ideal.span_le.mpr fun g hg=>P.vanish _ _ (ho g hg) hl) l ho
   rwa[P.initial,mul_one] at h
 · change ((l:ℚ)^2)≤_
   rw[Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
   apply List.sum_nonneg
   intro q hq
   obtain⟨Q,hh,rfl⟩:=List.mem_map.mp hq
   exact P.T.nonneg (hS.has Q hh).2.2.le
theorem section_paid_squares
  (hD:Good D)(hd:∀i∈U,dim (J' i)=n)
  (hj:Set.InjOn J' U)
  (P:∀i,Probe N π (J' i) (n+2) (m i))
  (hw:∀i∈U,0≤v i)(hm:∀i∈U,v i*m i≤deg (J' i) D)
  (hS:Removed (discount (enlarge (liftSystem F π V)) x) n S)
  (ht:t≤N.T)(hf:f≠0)(he:π f=x*y)
  (hg:g≠0)(hsub:V≤discount (N.V t) g)
  (hout:∀i∈U,g∉(J' i).comap π):
  (∑i∈U,v i*((t-N.top ((J' i).comap π)-van N ((J' i).comap π) f:ℕ):ℚ)^2) ≤
   fee D S:=by
 refine collect (T:=fun i=>(P i).T) (v:=v) (n:=n) hD
  (fun Q hQ=>⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
 · intro i hi;rw[(P i).center,hd i hi]
 · intro i hi j hk he
   change (P i).T.center=(P j).T.center at he
   rw[(P i).center,(P j).center] at he
   exact hj hi hk he
 · intro i hi
   rw[(P i).center]
   have hb:=(P i).bound
   rw[hd i hi] at hb
   exact(mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
 · exact fun i hi=>mul_le_mul_of_nonneg_left
    ((P i).section_squared (hd i hi) hS ht hf he hg hsub (hout i hi)) (hw i hi)
end
end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Module
open scoped Classical
private theorem scale_number{z m k x t N:ℕ}
  (hz:z≤x-k*m+t)(ht:k*m≤x)
  (hn:x+t≤N)(hm:N≤672*m):
  (z:ℚ)≤(1-(k:ℚ)/672)*N:=by
 have hi:(z:ℚ)≤ ↑(x-k*m+t):=by exact_mod_cast hz
 rw[Nat.cast_add,Nat.cast_sub ht,Nat.cast_mul] at hi
 have hj:(x:ℚ)+t≤N:=by exact_mod_cast hn
 have hk:(k:ℚ)*N≤k*(672*(m:ℚ)):=by exact_mod_cast Nat.mul_le_mul_left k hm
 linarith only[hi,hj,hk]
variable{σ τ ι κ ν K:Type} [Field K]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{k:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}
private theorem weight_step{p:MvPolynomial σ K}(hp:p≠0)
  (hg:g≠0){u:(σ →₀ ℕ)→ℕ}(hu:∀a b,u (a+b)=u a+u b):
  wt u (g^k*p)=k*wt u g+wt u p:=by
 rw[←wt_pow hu hg]
 exact sup_weight_mul_field _ hu (pow_ne_zero _ hg) hp
private theorem sharpen[Fintype σ](hg:g≠0)
  (hj:wt (jetF E) g=131)(hi:wt (idxF E) g=43)
  (hv:V≤boxSpace E K 88021 28892 A)(k:ℕ):
  discount V (g^k)≤boxSpace E K (88021-k*131) (28892-k*43)
    (fun i=>A i-k*wt (seedF E i) g) ∧
   (k=672→discount V (g^k)= ⊥):=by
 have step (p:MvPolynomial σ K) (hp:p∈discount V (g^k)) (hn:p≠0):
   k*131+wt (jetF E) p≤88021∧k*43+wt (idxF E) p≤28892 ∧
    ∀i,k*wt (seedF E i) g+wt (seedF E i) p≤A i:=by
  have hu:g^k*p∈boxSpace E K 88021 28892 A:=hv hp
  rw[box_mem] at hu
  simp only[weight_step hn hg (jetF_add E),weight_step hn hg (idxF_add E),
   weight_step hn hg (seedF_add E _),hj,hi] at hu
  exact hu
 constructor
 · intro p hp
   by_cases hn:p=0
   · rw[hn];exact Submodule.zero_mem _
   obtain⟨hu,hv',hs⟩:=step p hp hn
   refine(box_mem E).mpr ⟨by omega,by omega,fun i=> ?_⟩
   have:=hs i
   omega
 · intro hk
   apply bot_unique
   intro p hp
   rw[Submodule.mem_bot]
   by_contra hn
   have hu:=(step p hp hn).1
   omega
variable[Fintype τ][Fintype κ][Fintype ν][Fintype ι]
theorem Aligned.box_scaled(h:Aligned E F e j)
  (hlim:∀i,A i+1=3120000∨A i+1=276800)
  (hg:g≠0)(hj:wt (jetF E) g=131)(hi:wt (idxF E) g=43)
  (hs:∀i,wt (seedF E (j (.inl i))) g =
   if A (j (.inl i))+1=3120000 then 4643 else 412)
  (hv:V≤boxSpace E K 88021 28892 A)(hk:k≤672):
  discount V (g^k)≤boxSpace E K 88021 28892 A ∧
  (k=672→discount V (g^k)= ⊥) ∧
  ∀f∈enlarge (liftSystem (Param K ν) (generic e K) (discount V (g^k))),
   (wt (jetF F) f:ℚ)≤(1-(k:ℚ)/672)*88024 ∧
   (wt (idxF F) f:ℚ)≤(1-(k:ℚ)/672)*28896 ∧
   ∀i,(wt (seedF F i) f:ℚ)≤(1-(k:ℚ)/672)*((rest j A i:ℚ)+1):=by
 letI:=Fintype.ofEquiv (τ ⊕ ν) e
 obtain⟨hv',hz⟩:=sharpen hg hj hi hv k
 refine⟨hv'.trans (box_incl E (Nat.sub_le _ _) (Nat.sub_le _ _)
  (fun _=>Nat.sub_le _ _)),hz, ?_⟩
 intro f hf
 by_cases he:k=672
 · rw[hz he] at hf
   have hb:enlarge (⊥ : Submodule (Param K ν) (MvPolynomial τ (Param K ν)))≤ ⊥ := by
    apply enlarge_le
    intro p hp u hu
    rw[Submodule.mem_bot] at hp
    simp[hp]
   simp[liftSystem] at hf
   have hf0:=hb hf
   rw[Submodule.mem_bot] at hf0
   norm_num[hf0,he,wt]
 let B:=fun i=>A i-k*wt (seedF E i) g
 have hb:enlarge (liftSystem (Param K ν) (generic e K) (discount V (g^k))) ≤
   boxSpace F (Param K ν) (88021-k*131+3) (28892-k*43+3)
    (fun i=>rest j B i+1):=
  box_enlarge F (h.box_le hv') le_rfl le_rfl (fun _=>le_rfl)
 obtain⟨hj',hi',hs'⟩:=(box_mem F).mp (hb hf)
 refine⟨?_,?_,fun i=> ?_⟩
 · simpa only[Nat.cast_ofNat] using
    scale_number (N:=88024) hj' (by omega) (by decide) (by decide)
 · simpa only[Nat.cast_ofNat] using
    scale_number (N:=28896) hi' (by omega) (by decide) (by decide)
 · have h₀:=hs' i
   unfold rest B at h₀
   rw[hs] at h₀
   have h₁:=hlim (j (.inl i))
   have h₂:=scale_number (N:=A (j (.inl i))+1) h₀
    (by split<;>omega) le_rfl (by split<;>omega)
   simpa only[Nat.cast_add,Nat.cast_one,rest] using h₂
end Atlas71.Multi
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala29.Sections
theorem rank_jump_nat{n l v w m a b:ℕ}(ha:0<a)
  (hv:69200*n.factorial*v≤69200*n.factorial*w+103*m*b)
  (hs:6*a*m=(n+1)*n.factorial*(92151602049024*l))(hm:0< m):
  6*(v:ℚ)/(92151602049024*l) ≤
   6*(w:ℚ)/(92151602049024*l)+ (n+1:ℚ)*(103/69200)*(b/a):=by
 have haa:0<(a:ℚ):=Nat.cast_pos.mpr ha
 have hmm:0<(m:ℚ):=Nat.cast_pos.mpr hm
 have he:6*(a:ℚ)*m=(n+1:ℚ)*n.factorial*(92151602049024*l):=by exact_mod_cast hs
 have vs:69200*(n.factorial:ℚ)*v≤69200*n.factorial*w+103*m*b:=by exact_mod_cast hv
 have hx:(6:ℚ)/(92151602049024*l)=(n+1:ℚ)*n.factorial/(a*m):=by
  have hl:(92151602049024:ℚ)*l≠0:=by
   intro hz
   rw[hz,mul_zero] at he
   exact(mul_pos (mul_pos (by norm_num) haa) hmm).ne' he
  apply(div_eq_div_iff hl (mul_pos haa hmm).ne').mpr
  rw[←mul_assoc]
  exact he
 rw[mul_comm (6:ℚ),mul_div_assoc,hx,mul_comm (6:ℚ),mul_div_assoc (w:ℚ) 6,hx]
 have hi:=mul_le_mul_of_nonneg_left vs (show 0≤(n+1:ℚ) by positivity)
 field_simp
 linarith only[hi,vs]
theorem prev_le{n:ℕ}{q:ℕ→ℚ}
  (hd:n=3∨n=4)(hx:0<q 1)
  (hh:q 1*q 3≤(q 2)^2):
  q (n-1)≤q 1*(q 2/q 1)^(n-2):=by
 rcases hd with rfl|rfl
 · norm_num
   field_simp
   exact le_rfl
 norm_num
 field_simp
 linarith only[hh]
theorem price_height{w x y T:ℚ}(hx:0<x)(h:w^2≤T^2*(x^2-y)):
  w^2≤T^2*x*(x-y/x):=by
 exact h.trans_eq (by field_simp)
end Koala29.Sections
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Iris71.Gap
/-- Below c a single transverse derivative controls the order. Between
c and two the multiplicity cap at a polar site is integral. -/
structure Rate(E t A c:ℚ):Prop where
 one:1≤A
 quad:E^2≤t*A^2*(E-1)
 line:(E*(t+2)≤t*A*(E+1)∧c^2≤t*(A*c-1))∨E≤A*(E-1)
variable{E t A c z:ℚ}
theorem Rate.high(H:Rate E t A c)(he:1<E)(ht:0<t)
  (hz:2≤z)(hl:A*z≤E):E*z^2≤t*((E+z-1)*(A*z)-E*z):=by
 have he':0<E:=by linarith
 have ha:0<A:=by linarith only[H.one]
 have hz':1≤z:=by linarith
 rcases H.line with hline|hline
 · have hcore:E*z≤t*((E+z-1)*A-E):=by
    rcases le_total E (t*A) with h|h
    · have h₁:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
      linarith only[h₁,hline.1]
    · apply le_of_mul_le_mul_left _ ha
      have h₁:=mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
      linarith only[H.quad,h₁]
   linarith only[mul_le_mul_of_nonneg_right hcore (show 0≤z by linarith)]
 · exact FactorRate.affine ⟨H.one,H.quad,Or.inr hline⟩ he ht hz' hl
theorem Rate.middle(H:Rate E t A c)(he:3≤E)(ht:0<t)
  (h:E*(t+2)≤t*A*(E+1)∧c^2≤t*(A*c-1))
  (h₂:A*(E-1)≤E)(hl:c≤z)(hu:z≤2):
  z^2≤t*(A*z-1):=by
 have ha:0≤A:=by linarith only[H.one]
 have hA:2*A≤E:=by nlinarith only[mul_nonneg ha (sub_nonneg.mpr he),h₂]
 have h4:4≤t*(2*A-1):=by
  apply le_of_mul_le_mul_left _ (show 0<E by linarith)
  linarith only[h.1,mul_le_mul_of_nonneg_left hA ht.le]
 rcases le_total (z+c) (t*A) with h₀|h₀
 · linarith only[mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₀),h.2]
 · have hh:t*A≤z+2:=by linarith only[hl,hu,h₀]
   linarith only[mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]
theorem Rate.large(H:Rate E t A c)(he:1<E)(ht:0<t)
  (hz:1≤z)(hl:E≤A*z):E*z^2≤t*(A*z*(A*z-1)):=by
 have he':0<E:=by linarith
 have hz':0<z:=by linarith
 have ha:0<A:=by linarith only[H.one]
 apply le_of_mul_le_mul_left _ he'
 have h₁:=mul_le_mul_of_nonneg_right H.quad (sq_nonneg z)
 have h₂:=mul_le_mul_of_nonneg_right hl (show 0≤t*A*z by positivity)
 linarith only[h₁,h₂]
theorem Rate.support(H:Rate E t A c)(he₀:3≤E)(ht:0<t)
  (hz:1≤z)(hz₀:c≤z):
  ∃c:ℚ,0<c∧ ∀m f:ℚ,m*(m-1)≤f→((m≤z∧(z<2→m≤1))∨E*(m-1)≤f) →
   c*(m-A*z)≤t*f-E*z^2:=by
 have he:1<E:=by linarith
 by_cases hstrong:E≤A*(E-1)
 · obtain⟨d,hd,hs⟩:=FactorRate.support ⟨H.one,H.quad,Or.inr hstrong⟩ he ht hz
   exact⟨d,hd,fun m f hq hm=>hs m f hq (hm.imp_left And.left)⟩
 by_cases hsmall:z<2
 · have hh:=H.middle he₀ ht (H.line.resolve_right hstrong)
    (le_of_not_ge hstrong) hz₀ hsmall.le
   refine⟨t*E,mul_pos ht (by linarith),?_⟩
   intro m f hq hm
   have hfm:E*(m-1)≤f:=by
    rcases hm with hm|hm
    · have h₀:0≤E-m:=by linarith only[hm.2 hsmall,he]
      linarith only[mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
    exact hm
   linarith only[mul_le_mul_of_nonneg_left hh (show 0≤E by linarith),
    mul_le_mul_of_nonneg_left hfm ht.le]
 have htwo:=le_of_not_gt hsmall
 rcases le_total (A*z) E with hl|hl
 · refine⟨t*(E+z-1),mul_pos ht (by linarith), ?_⟩
   intro m f hq hm
   have hze:z≤E:=by
    have h:=mul_le_mul_of_nonneg_right H.one (show 0≤z by linarith)
    linarith only[h,hl]
   have hbound:(E+z-1)*m-E*z≤f:=by
    rcases hm with hm|hm
    · replace hm:=hm.1
      have h:=mul_nonneg (sub_nonneg.mpr (hm.trans hze)) (sub_nonneg.mpr hm)
      linarith only[h,hq]
    · rcases le_total E m with h|h
      · have hh:=mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hze.trans h))
        linarith only[hh,hq]
      · have hh:=mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
        linarith only[hh,hm]
   linarith only[H.high he ht htwo hl,mul_le_mul_of_nonneg_left hbound ht.le]
 · refine⟨t*(2*A*z-1),mul_pos ht (by linarith only[he,hl]), ?_⟩
   intro m f hq _
   have h:=mul_nonneg ht.le (sq_nonneg (m-A*z))
   linarith only[H.large he ht hz hl,mul_le_mul_of_nonneg_left hq ht.le,h]
variable{ι:Type*}{I:Finset ι}{weight m f:ι→ℚ}
variable {W a V y «Y» : ℚ}
def top («Y» c : ℚ) := c * «Y» * (100/109)
def PolarCap («Y» c y m : ℚ) : Prop :=
 (m ≤ y/«Y» ∧ (y/«Y» < 2 → m ≤ 1)) ∧
 (c ≤ y/«Y» → m ≤ y/top «Y» c ∧ (y/top «Y» c < 2 → m ≤ 1))
structure Tilt (E W V a «Y» c η : ℚ) : Prop where
 save : 1 ≤ a * «Y» * η
 budget : 2*E*V*«Y» ≤ W*a
 rate : Rate E (W/(V*(top «Y» c)^2)) (a*top «Y» c) (109/100)
structure Bill (I : Finset ι) (weight m f : ι → ℚ) (E V y «Y» c : ℚ) : Prop where
 degree : «Y» ≤ y
 quad:∀i∈I,m i*(m i-1)≤f i
 low : y/«Y» < c → ∀ i ∈ I, m i ≤ 1
 alt : ∀ i ∈ I, PolarCap «Y» c y (m i) ∨ E*(m i-1) ≤ f i
 bezout:(∑i∈I,weight i*f i)≤E*V*y^2
theorem Bill.bound (B : Bill I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : Rate E (W/(V*«Y»^2)) (a*«Y») c) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 let t := W/(V*«Y»^2)
 let z := y/«Y»
 have ht:0<t:=by unfold t;positivity
 have hz:1≤z:=(one_le_div hY).mpr B.degree
 by_cases hlow:z<c
 · have hunit:1≤a*y:=by
    have hc:=one_le_mul_of_one_le_of_one_le H.one hz
    have hzy : a*«Y»*z = a*y := by unfold z; field_simp
    rwa[hzy] at hc
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 obtain⟨d,hd,hs⟩:=H.support he ht hz (le_of_not_gt hlow)
 have hlocal:∀i∈I,d*(weight i*m i-weight i*(a*y)) ≤
   t*(weight i*f i)-weight i*(E*z^2):=by
  intro i hi
  have h:=mul_le_mul_of_nonneg_left (hs _ _ (B.quad i hi) ((B.alt i hi).imp_left And.left)) (hw i hi)
  have heq : a*«Y»*z = a*y := by unfold z; field_simp
  rw[←heq]
  change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
  linarith only[h]
 have hsum:=sum_le_sum hlocal
 simp only[←mul_sum,sum_sub_distrib, ←sum_mul] at hsum
 have he':0<E:=by linarith
 have hbez:t*(∑i∈I,weight i*f i)≤(∑i∈I,weight i)*(E*z^2):=by
  calc
   _≤t*(E*V*y^2):=mul_le_mul_of_nonneg_left B.bezout ht.le
   _=W*(E*z^2):=by unfold t z;field_simp
   _≤_:=mul_le_mul_of_nonneg_right hm (by positivity)
 exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)
structure Boost(E t A c η:ℚ):Prop where
 one:9/10≤A
 save:1≤A*η
 mid:c^2≤t*(A*c-1)
 high:2*E≤t*A*(2*A-1)
 budget:2*E≤t*A
variable{η:ℚ}
theorem Boost.middle(H:Boost E t A c η)(he:3≤E)(ht:0<t)
  (hl:c≤z)(hu:z≤2):z^2≤t*(A*z-1):=by
 have h4:4≤t*(2*A-1):=by
  have h₁:=mul_nonneg ht.le (show 0≤4*A-3 by linarith only[H.one])
  linarith only[h₁,H.budget,he]
 rcases le_total (z+c) (t*A) with h|h
 · linarith only[mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h),H.mid]
 · have hh:t*A≤z+2:=by linarith only[hl,hu,h]
   linarith only[mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]
theorem Boost.large(H:Boost E t A c η)(ht:0<t)(hz:2≤z):
  E*z^2≤t*(A*z*(A*z-1)):=by
 have ha:0<A:=by linarith only[H.one]
 have hz₀:0≤z:=by linarith only[hz]
 have h₁:=mul_le_mul_of_nonneg_right H.high (sq_nonneg z)
 have h₂:=mul_nonneg (sub_nonneg.mpr hz) (show 0≤t*A*z by positivity)
 linarith only[h₁,h₂]
theorem Boost.support(H:Boost E t A c η)(he₀:3≤E)(ht:0<t)
  (hz₀:c≤z):
  ∃d:ℚ,0<d∧ ∀m f:ℚ,m*(m-1)≤f→((m≤z∧(z<2→m≤1))∨E*(m-1)≤f) →
   d*(m-A*z)≤t*f-E*z^2:=by
 have he:1<E:=by linarith
 by_cases hsmall:z<2
 · have hh:=H.middle he₀ ht hz₀ hsmall.le
   refine⟨t*E,mul_pos ht (by linarith),?_⟩
   intro m f hq hm
   have hfm:E*(m-1)≤f:=by
    rcases hm with hm|hm
    · have h₀:0≤E-m:=by linarith only[hm.2 hsmall,he]
      linarith only[mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
    exact hm
   linarith only[mul_le_mul_of_nonneg_left hh (show 0≤E by linarith),
    mul_le_mul_of_nonneg_left hfm ht.le]
 have htwo:=le_of_not_gt hsmall
 have hA:0<2*A*z-1:=by
  linarith only[mul_le_mul htwo H.one (by norm_num:(0:ℚ)≤9/10) (by linarith only[htwo]:0≤z)]
 refine⟨t*(2*A*z-1),mul_pos ht hA, ?_⟩
 intro m f hq _
 have h:=mul_nonneg ht.le (sq_nonneg (m-A*z))
 linarith only[H.large ht htwo,mul_le_mul_of_nonneg_left hq ht.le,h]
theorem Bill.boost (B : Bill I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : Boost E (W/(V*«Y»^2)) (a*«Y») c η)
  (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 let t := W/(V*«Y»^2)
 let z := y/«Y»
 have ht:0<t:=by unfold t;positivity
 have ha : 0 < a := pos_of_mul_pos_left (by linarith only [H.one] : 0 < a*«Y») hY.le
 have hy:=hY.trans_le B.degree
 by_cases hs:z<η∧z<c
 · apply(cap hs.1 hs.2).trans
   have hp : 2*E*V*«Y» ≤ W*a := by
    have hh:=H.budget
    change 2*E ≤ W/(V*«Y»^2)*(a*«Y») at hh
    field_simp at hh
    linarith only[hh]
   exact(mul_le_mul_of_nonneg_right hp hy.le).trans (by
    rw[mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity))
 by_cases hlow:z<c
 · have hunit:1≤a*y:=by
    have hc:=H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt (fun h=>hs ⟨h,hlow⟩))
     (show 0 ≤ a*«Y» by positivity))
    have hzy : a*«Y»*z = a*y := by unfold z; field_simp
    rwa[hzy] at hc
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 obtain⟨d,hd,hs'⟩:=H.support he ht (le_of_not_gt hlow)
 have hlocal:∀i∈I,d*(weight i*m i-weight i*(a*y)) ≤
   t*(weight i*f i)-weight i*(E*z^2):=by
  intro i hi
  have h:=mul_le_mul_of_nonneg_left (hs' _ _ (B.quad i hi) ((B.alt i hi).imp_left And.left)) (hw i hi)
  have heq : a*«Y»*z = a*y := by unfold z; field_simp
  rw[←heq]
  change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
  linarith only[h]
 have hsum:=sum_le_sum hlocal
 simp only[←mul_sum,sum_sub_distrib, ←sum_mul] at hsum
 have he':0<E:=by linarith
 have hbez:t*(∑i∈I,weight i*f i)≤(∑i∈I,weight i)*(E*z^2):=by
  calc
   _≤t*(E*V*y^2):=mul_le_mul_of_nonneg_left B.bezout ht.le
   _=W*(E*z^2):=by unfold t z;field_simp
   _≤_:=mul_le_mul_of_nonneg_right hm (by positivity)
 exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)
theorem Bill.tilt (B : Bill I weight m f E V y «Y» c)
  (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W) (ha : 0 < a)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (H : Tilt E W V a «Y» c η)
  (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
  (∑i∈I,weight i*m i)≤(∑i∈I,weight i)*(a*y):=by
 have hy:=hY.trans_le B.degree
 by_cases hlow : y/«Y» < c
 · by_cases hs : y/«Y» < η
   · apply(cap hs hlow).trans
     exact(mul_le_mul_of_nonneg_right H.budget hy.le).trans (by
      rw[mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity))
   have hunit:1≤a*y:=by
    have hu:=H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hs)
     (show 0 ≤ a*«Y» by positivity))
    rwa [show a*«Y»*(y/«Y») = a*y by field_simp] at hu
   rw[sum_mul]
   exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left
    ((B.low hlow i hi).trans hunit) (hw i hi)
 have hu : 0 < top «Y» c := pos_of_mul_pos_right
  (lt_of_lt_of_le zero_lt_one H.rate.one) ha.le
 have hu₀ : 109/100 ≤ y / top «Y» c := by
  rw[le_div_iff₀ hu,top]
  linarith only[(le_div_iff₀ hY).mp (le_of_not_gt hlow)]
 have B' : Bill I weight m f E V y (top «Y» c) (109/100) := by
  refine⟨(one_le_div hu).mp (by linarith only[hu₀]),B.quad,?_,?_,B.bezout⟩
  · exact fun h=>False.elim ((not_lt.mpr hu₀) h)
  intro i hi
  apply(B.alt i hi).imp_left
  intro h
  have hc:=h.2 (le_of_not_gt hlow)
  refine⟨hc,fun _=> ?_⟩
  rwa [show top (top «Y» c) (109/100) = top «Y» c by unfold top; ring]
 exact B'.bound he hV hu hW hw hm H.rate
end Iris71.Gap
end
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Transverse
open Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical Pointwise
variable{w:(Fin 5 →₀ ℕ)→ℕ}{i:Fin 5}{F H:R}
theorem derivBound(hw:∀a b,w (a+b)=w a+w b)(F:R)(i:Fin 5):
  wt w (pderiv i F)≤wt w F:=by
 refine Finset.sup_le fun d hd=> ?_
 have ht:w (d+Finsupp.single i 1)≤wt w F:=Finset.le_sup (f:=w) (support_partial hd)
 rw[hw] at ht
 omega
theorem product(hw:∀a b,w (a+b)=w a+w b)(F H:R):
  wt w (F*H)≤wt w F+wt w H:=by
 refine Finset.sup_le fun d hd=> ?_
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul F H hd)
 rw[hw]
 exact Nat.add_le_add (Finset.le_sup (f:=w) ha) (Finset.le_sup (f:=w) hb)
theorem difference(w:(Fin 5 →₀ ℕ)→ℕ)(F H:R):
  wt w (F-H)≤ max (wt w F) (wt w H):=by
 refine Finset.sup_le fun d hd=> ?_
 by_cases hd₁:d∈F.support
 · exact(Finset.le_sup (f:=w) hd₁).trans (le_max_left ..)
 have hd₂:d∈H.support:=by
  rw[mem_support_iff] at hd hd₁ ⊢
  rw[coeff_sub,not_ne_iff.mp hd₁,zero_sub] at hd
  exact neg_ne_zero.mp hd
 exact(Finset.le_sup (f:=w) hd₂).trans (le_max_right ..)
theorem jetBound(h:wt (jetF slots) F≤1):
  wt (jetF slots) (pderiv 2 F)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine Finset.sup_le fun d hd=> ?_
 have ht:=(Finset.le_sup (f:=jetF slots) (support_partial hd)).trans h
 rw[jetF_add,show jetF slots (Finsupp.single 2 1)=1 by
  change (Finsupp.single (2:Fin 5) (1:ℕ)) 0+(Finsupp.single (2:Fin 5) 1) 1+(Finsupp.single (2:Fin 5) 1) 2=1
  simp[Finsupp.single_apply]] at ht
 omega
theorem top(h:wt (jetF slots) F≤1):degreeOf 2 F≤1:=by
 apply degreeOf_le_iff.mpr
 intro d hd
 exact(Nat.le_add_left _ _).trans ((Finset.le_sup (f:=jetF slots) hd).trans h)
theorem zeroTop(h:wt (jetF slots) F≤1)(hp:pderiv 2 F=0):
  degreeOf 2 F=0:=by
 by_contra hn
 have ht:=top h
 have hz:degreeOf 2 F=1:=by omega
 suffices hne:pderiv 2 F≠0 from hne hp
 apply pderiv_ne_zero_of_natCast_ne_zero
 rw[hz]
 norm_num
theorem planeIdx(h:wt (jetF slots) F≤1)(hp:degreeOf 2 F=0):
  wt (idxF slots) F≤1:=by
 refine Finset.sup_le fun d hd=> ?_
 have hj:=(Finset.le_sup (f:=jetF slots) hd).trans h
 have hk:=degreeOf_le_iff.mp hp.le d hd
 change d 0+d 1+d 2≤1 at hj
 change d 1+2*d 2≤1
 omega
/-- This minor eliminates the only occurrence of the second jet coordinate. -/
def minor(F H:R):=pderiv 2 F*H-pderiv 2 H*F
theorem detBound(h:wt (jetF slots) F≤1)(h':wt (jetF slots) H≤1):
  wt (jetF slots) (minor F H)≤1:=by
 apply(difference _ _ _).trans
 apply max_le
 · refine(product (jetF_add slots) _ _).trans ?_
   rwa[jetBound h,zero_add]
 · refine(product (jetF_add slots) _ _).trans ?_
   rwa[jetBound h',zero_add]
theorem minorFree(h:wt (jetF slots) F≤1)(h':wt (jetF slots) H≤1):
  degreeOf 2 (minor F H)=0:=by
 apply zeroTop (detBound h h')
 have aux (G:R) (hg:wt (jetF slots) G≤1):pderiv 2 (pderiv 2 G)=0:=by
  apply pderiv_eq_zero_of_notMem_vars
  intro hu
  apply mem_vars_iff_degreeOf_ne_zero.mp hu
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  exact(Nat.le_add_left _ _).trans ((Finset.le_sup (f:=jetF slots) hd).trans (jetBound hg).le)
 rw[minor,map_sub,pderiv_mul,pderiv_mul,aux F h,aux H h']
 ring
theorem minorNe(hf:Prime F)(h₂:pderiv 2 F≠0)(hi:pderiv i F≠0):
  minor F (pderiv i F)≠0:=by
 intro he
 have hh:F∣pderiv 2 F*pderiv i F:=by
  rw[sub_eq_zero.mp he]
  exact dvd_mul_left ..
 rcases hf.dvd_or_dvd hh with ha|ha
 · exact(partial_smaller h₂).not_ge (totalDegree_le_of_dvd_of_isDomain ha h₂)
 · exact(partial_smaller hi).not_ge (totalDegree_le_of_dvd_of_isDomain ha hi)
theorem minorSeed(F:R)(i:Fin 5)(j:Fin 2):
  wt (seedF slots j) (minor F (pderiv i F))≤2*wt (seedF slots j) F:=by
 rw[two_mul]
 have hw:=seedF_add slots j
 apply(difference _ _ _).trans
 apply max_le
 · exact(product hw _ _).trans (Nat.add_le_add (derivBound hw ..) (derivBound hw ..))
 · exact(product hw _ _).trans
    (Nat.add_le_add ((derivBound hw ..).trans (derivBound hw ..)) le_rfl)
theorem minorMem{P:Ideal R}(hf:F∈P)(hg:H∈P):minor F H∈P:=
 P.sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hf)
end Iris71.Geo.Transverse
end
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
noncomputable section
namespace Iris71.Geo
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
open Transverse
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Lens
variable(l₀:Lens τ ι ν)
/-- The part of the magnitude contributed by the parameter exponents is
subadditive on the eliminated minor. -/
def Thin:Prop:=
 ∀f:R, ∀i:Fin 5,
  l₀.magnitude (minor f (pderiv i f))≤l₀.coeff*intrinsic (minor f (pderiv i f)) +
   2*(l₀.magnitude f-l₀.coeff*intrinsic f)
theorem base_thin:baseLens.Thin:=by
 intro f i
 change intrinsic _≤1*intrinsic _+2*(intrinsic f-1*intrinsic f)
 simp
theorem pane_thin(p:Pane):p.lens.Thin:=by
 intro f i
 let j:=p.o (.inl 0)
 let C₀:ℚ:=4*((rest p.o limits 0:ℚ)+1)
 have hd:(wt (seedF slots j) (minor f (pderiv i f)):ℚ)≤2*(wt (seedF slots j) f:ℚ):=
  by exact_mod_cast minorSeed f i j
 have hs:0<C₀:=by unfold C₀;positivity
 change p.rate _≤3/4*intrinsic _+2*(p.rate f-3/4*intrinsic f)
 unfold Pane.rate
 rw[add_sub_cancel_left]
 apply add_le_add_right
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ hs.le
 linarith only[hd]
theorem linear_jet(h₂:degreeOf 2 F≠0)(hsmall:intrinsic F<(109/100)*topRate):
  wt (jetF slots) F≤1:=by
 have h₂':=Nat.pos_of_ne_zero h₂
 have hh:2≤wt (idxF slots) F:=by
  obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
   (show F.support.Nonempty from by
    by_contra h
    rw[Finset.not_nonempty_iff_eq_empty] at h
    simp[MvPolynomial.degreeOf_eq_sup,h] at h₂) (fun d=>d 2)
  rw[MvPolynomial.degreeOf_eq_sup,he] at h₂'
  refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
  change 2≤d 1+2*d 2
  omega
 by_contra! he
 have h₁:(2:ℚ)≤wt (jetF slots) F:=by exact_mod_cast Nat.succ_le_of_lt he
 have h₃:(2:ℚ)≤wt (idxF slots) F:=by exact_mod_cast hh
 rw[intrinsic,staticFee,area_formula,topRate,Dual.V] at hsmall
 linarith only[h₁,h₃,hsmall]
theorem eliminated(ht:l₀.Thin)(h₂:degreeOf 2 F≠0)
  (hs:l₀.magnitude F<109/100*(l₀.coeff*topRate))
  (i:Fin 5):l₀.magnitude (minor F (pderiv i F))<l₀.coeff*3:=by
 have hd:intrinsic F<109/100*topRate:=by
  apply lt_of_mul_lt_mul_left _ l₀.positive.le
  linarith only[l₀.rel F,hs]
 have hj:=linear_jet h₂ hd
 have hx:=(derivBound (jetF_add slots) F i).trans hj
 let H:=minor F (pderiv i F)
 have hs₁:(wt (jetF slots) H:ℚ)≤1:=by exact_mod_cast detBound hj hx
 have hs₂:(wt (idxF slots) H:ℚ)≤1:=by
  exact_mod_cast planeIdx (detBound hj hx) (minorFree hj hx)
 have hc:intrinsic H≤9/4:=by
  rw[intrinsic,staticFee,area_formula,Dual.V]
  linarith only[hs₁,hs₂]
 have h₀:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F from by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤topRate by unfold topRate;norm_num)).trans (high_factor F)
 have hh:=mul_le_mul_of_nonneg_left h₀ l₀.positive.le
 have hb:=mul_le_mul_of_nonneg_left hc l₀.positive.le
 have hv:=ht F i
 unfold topRate at hs hh
 unfold H at hb
 linarith only[hh,hb,hv,hs,l₀.positive]
theorem simple(ht:l₀.Thin)(hQ:l₀.coeff*3≤Q.Y)
  (h:l₀.Screen Q P)(q:Weigh N G C)(hp:Parent P axis)
  (hf:Prime F)(hb:SmallFactor F)(hm:¬ Fixed F)
  (hs:l₀.magnitude F<109/100*(l₀.coeff*topRate)):van N P F≤C:=by
 by_contra! hv
 have hF:=(van_pos N hp.prime hf.ne_zero).mp ((Nat.zero_le _).trans_lt hv)
 obtain⟨i,hi,hw⟩:=moving_deriv q hb hm
 have hH:=(van_pos N hp.prime hi).mp
  ((Nat.sub_pos_of_lt (hw.trans_lt hv)).trans_le (van_partial N hp.prime hf.ne_zero hi))
 obtain⟨f,d,hf',hl⟩:=h
 by_cases h₂:degreeOf 2 F=0
 · have hg:=(hf'.test F h₂).mp hF
   have hd:=(hf'.test _ (Nat.eq_zero_of_le_zero ((deriv_degree 2 i F).trans h₂.le))).mp hH
   have hh:=((hf.irreducible.dvd_iff.mp hg).resolve_left hf'.irreducible.not_isUnit).dvd.trans hd
   exact(partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hh hi)
 have hcost:=l₀.eliminated ht h₂ hs i
 have hjet:wt (jetF slots) F≤1:=by
  apply linear_jet h₂
  apply lt_of_mul_lt_mul_left _ l₀.positive.le
  linarith only[l₀.rel F,hs]
 have hdeg:=minorFree hjet ((derivBound (jetF_add slots) F i).trans hjet)
 have hdiv:=(hf'.test _ hdeg).mp (minorMem hF hH)
 exact(hcost.trans_le hQ).not_ge (hl.trans (l₀.dvd hdiv (minorNe hf (small_deriv hb h₂) hi)))
theorem axis_integral(hm:l₀.Compatible Q E)(h:l₀.Screen Q P)
  (q:Weigh N G C)(hp:Parent P true)(hf:Prime F)(hs:SmallFactor F):
  (van N P F:ℚ)/C≤l₀.magnitude F/Q.Y ∧
   (l₀.magnitude F/Q.Y<2→(van N P F:ℚ)/C≤1):=by
 by_cases ht:F∈P
 · have hc:=l₀.floor hm h hf.ne_zero ht
   obtain⟨f,d,hf',_⟩:=h
   obtain⟨i,hi⟩:=factor_deriv hs hf
   have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
   have hu:=Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
    hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
   have hb:(van N P F:ℚ)/C≤((max (degreeOf 2 F) 1:ℕ):ℚ):=by
    apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
    rw[mul_comm]
    exact_mod_cast hu
   refine⟨hb.trans ?_,?_⟩
   · rw[le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
     exact max_le hc.2 hc.1
   intro hsmall
   have hd₂:(degreeOf 2 F:ℚ)<2:=by
    apply lt_of_mul_lt_mul_left _ Q.degree.le
    linarith only[hc.2,(div_lt_iff₀ Q.degree).mp hsmall]
   have hd₁:degreeOf 2 F<2:=by exact_mod_cast hd₂
   exact hb.trans (by exact_mod_cast (show max (degreeOf 2 F) 1≤1 by omega))
 rw[Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
 exact⟨div_nonneg (l₀.cost_nonneg _) Q.degree.le,fun _=>zero_le_one⟩
theorem axis_tilt(hm:l₀.Compatible Q E)(h:l₀.Screen Q P)
  (q:Weigh N G C)(hp:Parent P true)(hf:Prime F)(hs:SmallFactor F):
  Gap.PolarCap Q.Y (109/100*(l₀.coeff*topRate)/Q.Y) (l₀.magnitude F)
   ((van N P F:ℚ)/C):=by
 refine⟨l₀.axis_integral hm h q hp hf hs,?_⟩
 intro hcut
 have hY:=Q.degree
 have hc:0<l₀.coeff*topRate:=hY.trans_le hm.threshold
 have hu₀:l₀.coeff*topRate≤l₀.magnitude F:=by
  have hm':=(div_le_div_iff_of_pos_right hY).mp hcut
  linarith only[hc,hm']
 rw[show Gap.top Q.Y (109/100*(l₀.coeff*topRate)/Q.Y)=l₀.coeff*topRate by
  unfold Gap.top;field_simp<;>ring]
 have hmul:l₀.coeff*topRate*degreeOf 2 F≤l₀.magnitude F:=by
  rw[mul_assoc]
  exact(mul_le_mul_of_nonneg_left (high_factor F) l₀.positive.le).trans (l₀.rel F)
 obtain⟨f,d,hf',_⟩:=h
 obtain⟨i,hi⟩:=factor_deriv hs hf
 have hd:jetPlaces.card=dim P:=by rw[hp.size];decide
 have hu:=Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
  hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
 have hb:(van N P F:ℚ)/C≤((max (degreeOf 2 F) 1:ℕ):ℚ):=by
  apply(div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
  rw[mul_comm]
  exact_mod_cast hu
 refine⟨hb.trans ?_,?_⟩
 · rw[le_div_iff₀ hc,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ hc.le,mul_one]
   exact max_le hmul hu₀
 intro hsmall
 have hd₂:(degreeOf 2 F:ℚ)<2:=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hmul,(div_lt_iff₀ hc).mp hsmall]
 have hd₁:degreeOf 2 F<2:=by exact_mod_cast hd₂
 exact hb.trans (by exact_mod_cast (show max (degreeOf 2 F) 1≤1 by omega))
end Lens
end Iris71.Geo
end
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
namespace Iris71
def SectionAt(d:ℕ)(R v z a T:ℚ):Prop:=
 ∃L:ℕ→ℚ,L 0=R∧L 672=0 ∧
  ∀i<672,L i≤L (i+1)∨ ∃x y:ℚ,
   0<x∧x≤(1-(i:ℚ)/672)∧0≤y ∧
   L i≤L (i+1)+(d:ℚ)*(103/69200)*(x*y^(d-2)) ∧
   (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2≤T^2*x*(x-y)
def SectionLine(d:ℕ)(a T c:ℚ):Prop:=
 0<c∧ ∀x y g:ℚ,0<x→0≤y→0≤g→ g^2≤x*(x-y) →
  (c^(d-1))*(x*y^(d-2))≤(a*x-T*g)^(d-1)∧0≤a*x-T*g
end Iris71
section
set_option maxHeartbeats 1000000
namespace Iris71.SectionAt
variable{d:ℕ}{a T c D R v z r:ℚ}
private theorem power_step(hd:GoodDim d){w δ:ℚ}(hw:0≤w)(hδ:0≤δ):
  w^d+(d:ℚ)*δ*w^(d-1)≤(w+δ)^d:=by
 rcases hd with rfl|rfl
 · norm_num
   linarith only[show 0≤3*w*δ^2+δ^3 by positivity]
 · norm_num
   linarith only[show 0≤6*w^2*δ^2+4*w*δ^3+δ^4 by positivity]
private theorem line_step(hc:SectionLine d a T c)(hT:0<T){x y t:ℚ}
  (hx:0<x)(hy:0≤y)
  (hp:(max 0 (v-z-a*(t-x)))^2≤T^2*x*(x-y)):
  0≤a*t-(v-z)∧c^(d-1)*(x*y^(d-2))≤(a*t-(v-z))^(d-1):=by
 let g:=(max 0 (v-z-a*(t-x)))/T
 have hg:0≤g:=div_nonneg (le_max_left ..) hT.le
 have hsq:g^2≤x*(x-y):=by
  rw[show g=max 0 (v-z-a*(t-x))/T from rfl,div_pow]
  apply(div_le_iff₀ (sq_pos_of_pos hT)).mpr
  linarith only[hp]
 obtain⟨hb,hn⟩:=hc.2 x y g hx hy hg hsq
 have hu:a*x-T*g≤a*t-(v-z):=by
  rw[show T*g=max 0 (v-z-a*(t-x)) from mul_div_cancel₀ _ hT.ne']
  linarith only[le_max_right (0:ℚ) (v-z-a*(t-x))]
 exact⟨hn.trans hu,hb.trans (pow_le_pow_left₀ hn hu _)⟩
private theorem area_bound(h:SectionAt d R v z a T)(hd:GoodDim d)
  (ha:0<a)(hT:0<T)(hc:SectionLine d a T c):
  a*c^(d-1)*R≤(672*103/69200:ℚ)*(max 0 ((673/672)*a-(v-z)))^d:=by
 obtain⟨L,h₀,h₁,hstep⟩:=h
 let t (i:ℕ):ℚ:=1-(i:ℚ)/672
 let u (i:ℕ):=max 0 (a*t i-(v-z)+a/672)
 have hpos:0<a*c^(d-1):=mul_pos ha (pow_pos hc.1 _)
 have next (i:ℕ):u (i+1)=max 0 (a*t i-(v-z)):=by
  unfold u t
  congr 1
  push_cast
  ring
 have bound (i:ℕ) (hi:i≤672):
   a*c^(d-1)*L i≤(672*103/69200:ℚ)*(u i)^d:=by
  induction hi using Nat.decreasingInduction with
  | self=>
   rw[h₁,mul_zero]
   exact mul_nonneg (by norm_num) (pow_nonneg (le_max_left ..) _)
  | of_succ i hi ih=>
   rw[next] at ih
   rcases hstep i hi with hl|⟨x,y,hx,_,hy,hl,hp⟩
   · refine(mul_le_mul_of_nonneg_left hl hpos.le).trans (ih.trans ?_)
     apply mul_le_mul_of_nonneg_left _ (by norm_num)
     exact pow_le_pow_left₀ (le_max_left ..)
      (max_le_max le_rfl (le_add_of_nonneg_right (by positivity))) _
   obtain⟨hw,hb⟩:=line_step (t:=t i) hc hT hx hy hp
   rw[max_eq_right hw] at ih
   unfold u
   rw[max_eq_right (add_nonneg hw (show 0≤a/672 by positivity))]
   have h₁:=mul_le_mul_of_nonneg_left hl hpos.le
   have h₂:=mul_le_mul_of_nonneg_left hb (show 0≤a*(d:ℚ) by positivity)
   have h₃:=power_step hd hw (show 0≤a/672 by positivity)
   linarith only[ih,h₁,h₂,h₃]
 have hu:u 0=max 0 ((673/672)*a-(v-z)):=by
  unfold u t
  congr 1
  push_cast
  ring
 have hfin:=bound 0 (by decide)
 rwa[h₀,hu] at hfin
theorem height_le(h:SectionAt d R v z a T)(hd:GoodDim d)
  (ha:0<a)(hT:0<T)(hD:0≤D)(hc:SectionLine d a T c)
  (fit:(672*103/69200:ℚ)*D^d≤a*c^(d-1))(hr:0≤r)
  (ht:r^d≤R)(hR:0<R):v≤z+(673/672)*a-D*r:=by
 have n:d≠0:=by rcases hd with rfl|rfl<;>decide
 have b:=area_bound h hd ha hT hc
 have hu:0<(673/672)*a-(v-z):=by
  by_contra! h'
  rw[max_eq_left h',zero_pow n,mul_zero] at b
  exact(not_lt_of_ge b) (mul_pos (mul_pos ha (pow_pos hc.1 _)) hR)
 rw[max_eq_right hu.le] at b
 have hv:D*r≤(673/672)*a-(v-z):=by
  apply le_of_pow_le_pow_left₀ n hu.le
  apply le_of_mul_le_mul_left _ (show(0:ℚ)<672*103/69200 by norm_num)
  rw[mul_pow,←mul_assoc]
  exact(mul_le_mul fit ht (pow_nonneg hr _) (mul_pos ha (pow_pos hc.1 _)).le).trans b
 linarith only[hv]
theorem height(h:SectionAt d R v z a T)(hd:GoodDim d)
  (ha:0<a)(hT:0<T)(hD:0≤D)(hc:SectionLine d a T c)
  (fit:(672*103/69200:ℚ)*D^d≤a*c^(d-1))(hr:0≤r)
  (ht:r^d<R):v≤z+(673/672)*a-D*r:=
 h.height_le hd ha hT hD hc fit hr ht.le ((pow_nonneg hr _).trans_lt ht)
end Iris71.SectionAt
end
namespace Iris71
structure SharpRate(P:Motion) (cut:ℚ) (W a T:ℚ):Prop where
 heavy:3≤P.E
 weight:0<W
 coefficient:0<a
 scale:0<T
 second:P.E*P.V≤T^2*W
 moving:Gap.Rate P.E (W/(P.V*P.Y^2)) (a*P.Y) cut ∨
  Gap.Boost P.E (W/(P.V*P.Y^2)) (a*P.Y) cut P.gain ∨
  Gap.Tilt P.E W P.V a P.Y cut P.gain
 fixed:StaticRate P.C P.L P.A P.f W a
namespace Motion
variable{ι κ:Type*}
def SharpFactor(P:Motion)(cut:ℚ)(I:Finset ι)(weight N order:ι→ℚ)(y:ℚ):Prop:=
 (0≤y∧ ∀i∈I,order i≤0) ∨
 (∃cost,Gap.Bill I weight order cost P.E P.V y P.Y cut ∧
  (y/P.Y<P.gain→y/P.Y<cut→(∑i∈I,weight i*order i)≤2*P.E*P.V*P.Y*y)) ∨
 (∃J⊆I, ∃D:ℚ,0≤D ∧
  (D<P.L→(∑i∈J,N i)≤P.A*D^3) ∧
  P.E*D≤P.C*y∧(∑i∈I,weight i*order i)≤P.E * ∑i∈J,weight i)
def SharpLayer(κ:Type*)(P:Motion)(cut r₁ r₂:ℚ)(I:Finset ι)(weight t N:ι→ℚ)(R v:ℚ):Prop:=
 Profile P.dim R r₁ r₂ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.SharpFactor cut I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤1-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
def ScaledLayer(ρ:ℚ)(κ:Type*)(P:Motion)(cut r₁ r₂:ℚ)(I:Finset ι)(weight t N:ι→ℚ)(R v:ℚ):Prop:=
 Profile P.dim R r₁ r₂∧r₁≤ρ ∧
 ∃(K:Finset κ) (mult y:κ→ℚ) (order:κ→ι→ℚ),
  (∀j∈K,0≤ mult j∧P.SharpFactor cut I weight N (order j) (y j)) ∧
  (∑j∈K,mult j*y j)≤ρ-r₁ ∧
  (∑i∈I,weight i*(max 0 (v-t i - ∑j∈K,mult j*order j i))^2)
   ≤ P.E*P.V*(r₁^2-r₂)
variable{cut r₁ r₂:ℚ}{P:Motion}{I:Finset ι}{weight t N order:ι→ℚ}{y W a T:ℚ}
theorem SharpFactor.bound(F:P.SharpFactor cut I weight N order y)(H:SharpRate P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (∑i∈I,weight i*order i)≤(∑i∈I,weight i)*(a*y):=by
 rcases F with ⟨hy,ho⟩|⟨cost,hc,hcap⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
 · exact(sum_nonpos fun i hi=>mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
    (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
 · rcases H.moving with old|new|tilt
   · exact hc.bound H.heavy P.volume P.degree H.weight hw hm old
   · exact hc.boost H.heavy P.volume P.degree H.weight hw hm new hcap
   · exact hc.tilt H.heavy P.volume P.degree H.weight H.coefficient hw hm tilt hcap
 · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only[P.heavy])
    hD H.weight hm hw hJ (fun i hi=>hprice i (hJ hi)) hc hd ho
theorem sum_sharp_order{K:Finset κ}{mult deg:κ→ℚ}{ord:κ→ι→ℚ}
  {x:ℚ}(H:SharpRate P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i)
  (hfactor:∀j∈K,0≤ mult j∧P.SharpFactor cut I weight N (ord j) (deg j))
  (hdegree:(∑j∈K,mult j*deg j)≤x):
  (∑i∈I,weight i * ∑j∈K,mult j*ord j i) ≤
   (∑i∈I,weight i)*(a*x):=by
 calc
  _= ∑j∈K,mult j * ∑i∈I,weight i*ord j i:=by
   simp only[mul_sum]
   rw[sum_comm]
   exact sum_congr rfl (fun j _=>sum_congr rfl (fun i _=>by ring))
  _≤ ∑j∈K,mult j*((∑i∈I,weight i)*(a*deg j)):=
   sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
    ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
  _=(∑i∈I,weight i)*(a * ∑j∈K,mult j*deg j):=by
   rw[mul_sum K,mul_sum K]
   exact sum_congr rfl (fun j _=>by ring)
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) (H.weight.le.trans hm)
theorem SharpLayer.moving{R v:ℚ}(F:SharpLayer κ P cut r₁ r₂ I weight t N R v)
  (H:SharpRate P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(1-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let loss:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(1-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=sum_sharp_order H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+loss i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,mean_mul hM]
  exact add_le_add_right hStatic _
 have hJ:=two_cut_jensen (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,loss] at hJ
 have ht:=hp.pos
 have hcost:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
 apply le_of_mul_le_mul_left _ hM
 unfold z at hcost
 rw[←sub_sub] at hcost
 exact(hcost.trans hT').trans_eq (by ring)
theorem ScaledLayer.moving{ρ:ℚ}{R v:ℚ}(F:ScaledLayer ρ κ P cut r₁ r₂ I weight t N R v)
  (H:SharpRate P cut W a T)
  (hw:∀i∈I,0≤weight i)(hm:W≤ ∑i∈I,weight i)
  (hprice:∀i∈I,P.f*weight i≤N i):
  (max 0 (v-mean I weight t-a*(ρ-r₁)))^2≤T^2*(r₁^2-r₂):=by
 obtain⟨hp,_,K,mult,deg,ord,hfactor,hdegree,hbill⟩:=F
 let loss:=fun i=> ∑j∈K,mult j*ord j i
 let z:=mean I weight t+a*(ρ-r₁)
 have hM:=H.weight.trans_le hm
 have hStatic:=sum_sharp_order H hw hm hprice hfactor hdegree
 have hz:(∑i∈I,weight i*(t i+loss i))≤(∑i∈I,weight i)*z:=by
  unfold z
  simp only[mul_add,sum_add_distrib,mean_mul hM]
  exact add_le_add_right hStatic _
 have hJ:=two_cut_jensen (v:=v) (d:=v) le_rfl hw hz
 simp only[←sq, ←sub_sub,loss] at hJ
 have ht:=hp.pos
 have hcost:=hJ.trans hbill
 have hT:=H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
 have hT':=mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
 apply le_of_mul_le_mul_left _ hM
 unfold z at hcost
 rw[←sub_sub] at hcost
 exact(hcost.trans hT').trans_eq (by ring)
end Motion
end Iris71
end
noncomputable section
namespace Atlas71.Multi
section
open Finset Iris71
open scoped Classical
variable{ι:Type}{U:Finset ι}{W b cost a val:ι→ℚ}
variable {G V D C y H «Y» : ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
theorem factor_sharp{cut:ℚ}(hG:0<G)(hV:0<V)(hD:0<D)(hC:0<C)
  (hv:∀i∈U,charge G V D C (W i)*b i≤val i)
  (ha:∀i∈U,0≤a i)
  (ht:D*(∑i∈U,a i*val i)≤y^2)
  (hd : «Y» ≤ normalized y D)
  (hq:∀i∈U,cost i*(cost i-C)≤a i*b i)
  (low : normalized y D / «Y» < cut → ∀ i ∈ U, cost i / C ≤ 1)
  (hl : ∀ i ∈ U, Gap.PolarCap «Y» cut (normalized y D) (cost i / C) ∨
   (G*C)*(cost i-C)≤a i*b i):
  Gap.Bill U W (fun i=>cost i/C) (fun i=>a i*b i/C^2)
   G V (normalized y D) «Y» cut := by
 refine⟨hd,?_,low,?_,cost_normal hG hV hD hC hv ha ht⟩
 · intro i hi
   rw[le_div_iff₀ (sq_pos_of_pos hC)]
   refine(le_of_eq ?_).trans (hq i hi)
   field_simp
 · intro i hi
   exact(hl i hi).imp_right fun h=>(le_div_iff₀ (sq_pos_of_pos hC)).mpr
    ((le_of_eq (by field_simp)).trans h)
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
variable[Fintype τ][Infinite F]{κ:Type} [Fintype κ]
variable{E:(Fin 3 ⊕ κ) ≃ τ}{D:Submodule F (MvPolynomial τ F)}
variable{ι:Type}{U:Finset ι}{J':ι→Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable{d:ℕ→ℕ}{R v:ℚ}{lim:κ→ℕ}
variable{cut:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
theorem Targets.moving_sharp(p:ℕ)[IsAlgClosed K][Fact p.Prime][CharP K p]
  (h:Targets N π J' U P n C D (d 0) W m)
  {V₀:Submodule K A}(q:Stage D (enlarge (liftSystem F π V₀)) ⊥ (n+2) d)(hi:IndexTwo D n)
  (hd:Fintype.card σ=n+2+r)
  (hc:∀i∈U,dim ((J' i).comap π)=n+r)
  {j:σ}(hf:f≠0)(hf':pderiv j f≠0)(hw:N.w j=C)
  (hy:NZ (Ideal.span {π f}) (π (pderiv j f)))
  (hx:π (pderiv j f)∈envelope E (π f))
  (hz:P.Y≤rate E D n (d 0) (π f))
  (low:rate E D n (d 0) (π f)/P.Y<cut→ ∀i∈U,orders N π J' C f i≤1)
  (cap:rate E D n (d 0) (π f)/P.Y<P.gain→ rate E D n (d 0) (π f)/P.Y<cut →
   (∑i∈U,W i*orders N π J' C f i)≤2*P.E*P.V*P.Y*rate E D n (d 0) (π f))
  (hl:∀i∈U,Iris71.Gap.PolarCap P.Y cut (rate E D n (d 0) (π f)) (orders N π J' C f i) ∨
   (Touch N π (J' i) C∧(m i:ℚ)=P.E*C*C)):
  P.SharpFactor cut U W count (orders N π J' C f) (rate E D n (d 0) (π f)):=by
 let B₀:=envelope E (π f)
 have hB:Good B₀:=envelope_good E _
 obtain⟨S,hS,hs⟩:=pair_total q.good hB q.dim_le
  ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
 have hm:=hi _ hB
 have hv:=q.dim_deg.2
 rw[deg,q.dim_deg.1] at hv
 rw[hv] at hm
 have hD:(0:ℚ)<d 0:=Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
 have h₁:(d 0:ℚ)*(∑i∈U,copies S (J' i)*deg (J' i) D) ≤
   price E D (n+1) (π f)^2:=
  (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
 refine Or.inr (Or.inl ⟨_,factor_sharp
  (cost:=fun i=>van N ((J' i).comap π) f)
  (b:=fun i=>m i) (a:=fun i=>copies S (J' i)) (val:=fun i=>deg (J' i) D)
  (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
  h.weight (fun i _=>copies_nonneg _ _) h₁ hz ?_ low ?_,cap⟩)
 · intro i hq
   have ht:=(h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
   rw[hw] at ht
   exact partial_cost ht
 · intro i hq
   rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
   · exact Or.inl ha
   right
   have hh:=light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
    (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
    (by rw[hc i hq,hd];omega) (by rw[hc i hq,h.dim_eq i hq])
   rw[hw] at hh
   rw[he]
   have hE:=P.heavy
   refine(mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
   ring
theorem layer_sharp(p:LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
  (hh:Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hf:∀f:A,Prime f→(∀x∈enlarge (liftSystem F π (N.V t)),π f∣x) →
   P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))):
  P.SharpLayer ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
 let D:=paddedBox E F lim
 have hD:Good D:=p.stage.good
 have hd:=p.stage.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.heavy
 have hV:=P.volume
 have hi:IndexTwo D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated E (m:=14448) (D:=88024) (by decide)
  p.stage p.pos p.sub hi
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=make_factors E N hh.direct hD hd hg'
 refine⟨p.profile hh.size hr,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (price_dvd E hD hd hx hy)
   exact price_normal (q:=fun i=>price E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=paid_squares hD hh.dim_eq hh.distinct hh.probe
    (fun i h=>charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
   exact square_normal hg hV h₀ hc hh.nonneg
    (fun i h=>cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
private theorem section_profile{V₀:Submodule F B}
  (p:LayerData E lim V₀ (n+2) R d)
  (hd:P.dim=n+2)(h:0<R):Iris71.Profile P.dim R (ratio d 1) (ratio d 2):=by
 rw[hd]
 have he:=P.good
 unfold Iris71.GoodDim at he
 rcases he with he|he
 · have hn:n=1:=by omega
   subst n
   exact p.three.profile h
 · have hn:n=2:=by omega
   subst n
   exact p.four.profile h
set_option maxHeartbeats 5600000 in
theorem section_layer{V:Submodule K A}{ρ₀:ℚ}(p:LayerData E lim (liftSystem F π V) (n+2) R d)
  (hh:Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
  (hr:0<R)(ht:t≤N.T)(hv:v≤t/((C:ℚ)*88024))
  (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
  (hg₀:g≠0)(hsub:V≤discount (N.V t) g)
  (hout:∀i∈U,g∉(J' i).comap π)
  (hρ:0≤ρ₀)
  (hfit:∀x∈enlarge (liftSystem F π V),
   (wt (jetF E) x:ℚ)≤ρ₀*88024∧(wt (idxF E) x:ℚ)≤ρ₀*28896 ∧
   ∀i,(wt (seedF E i) x:ℚ)≤ρ₀*((lim i:ℚ)+1))
  (hf:∀f:A,Prime f→(∀x∈enlarge (liftSystem F π V),π f∣x) →
   P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))):
  P.ScaledLayer ρ₀ ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
 let D:=paddedBox E F lim
 have hD:Good D:=p.stage.good
 have hd:=p.stage.dim_le
 have h₀:(0:ℚ)<d 0:=Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hh.positive
 have hg:0<P.E:=lt_trans zero_lt_one P.heavy
 have hV:=P.volume
 have hi:IndexTwo D n:=p.second
 obtain⟨x,hx,hdiv,hprice,S,hS,hfee⟩:=separated_scaled E p.stage p.pos p.sub hi hρ
  (fun f h=>(hfit f h).1) (fun f h=>(hfit f h).2.1) (fun f h=>(hfit f h).2.2)
 have ht₁:ratio d 1≤ρ₀:=by
  apply(div_le_iff₀ h₀).mpr
  exact(le_add_of_nonneg_left (price_nonneg E hD hd x)).trans hprice
 obtain⟨g,y,hg',he,hy⟩:=hh.direct.clear hx
 obtain⟨k,q,hq,hm,ho⟩:=make_factors E N hh.direct hD hd hg'
 refine⟨section_profile (P:=P) p hh.size hr,ht₁,range k,fun _=>1/88024,
  fun i=>rate E D n (d 0) (π (q i)),fun i=>orders N π J' C (q i),?_,?_,?_⟩
 · intro i h
   obtain⟨hq₁,hq₂⟩:=hq i (mem_range.mp h)
   exact⟨by norm_num,hf _ hq₁ (fun a ha=>(map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
 · have h:=hm.trans (price_dvd E hD hd hx hy)
   exact price_normal_scaled (q:=fun i=>price E D (n+1) (π (q i))) h₀
    ((add_le_add h le_rfl).trans hprice)
 · have h:=section_paid_squares (V:=V) hD hh.dim_eq hh.distinct hh.probe
    (fun i h=>charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he hg₀ hsub hout
   exact square_normal hg hV h₀ hc hh.nonneg
    (fun i h=>cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
    (fun _ _=>le_max_left _ _) h hfee
end
end Atlas71.Multi
end
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable{ι κ:Type}{I J:Finset ι}{P:Motion}
variable{w N t:ι→ℚ}{x y v R:ℚ}
variable{cut r₁ r₂:ℚ}
set_option maxHeartbeats 1250000
theorem SharpFactor.inclusion{a:J→ℚ}
  (h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.SharpFactor cut J.attach (fun i=>w i) (fun i=>N i) a y):
  P.SharpFactor cut I w N (liftZero J a) y:=by
 rcases ha with ⟨hy,hm⟩|⟨f,hf,hcap⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
 · left
   refine⟨hy,?_⟩
   intro i hi
   unfold liftZero
   split
   next hj=>exact hm ⟨i,hj⟩ (mem_attach ..)
   exact le_rfl
 · right;left
   refine⟨liftZero J f,⟨hf.degree,?_,?_,?_,?_⟩,?_⟩
   · intro i hi
     by_cases hj:i∈J
     · simp only[liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
     simp[liftZero,hj]
   · intro hc i hi
     by_cases hj:i∈J
     · simp only[liftZero,dif_pos hj];exact hf.low hc ⟨i,hj⟩ (mem_attach ..)
     simp[liftZero,hj]
   · intro i hi
     by_cases hj:i∈J
     · simp only[liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
     right
     simp only[liftZero,dif_neg hj]
     linarith only[P.heavy]
   · rw[sum_lift h hw]
     simp only[liftZero_eq];exact hf.bezout
   · intro hg hc
     rw[sum_lift h hw]
     simp only[liftZero_eq];exact hcap hg hc
 right;right
 refine⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
 · intro i hi
   obtain⟨j,_,rfl⟩:=mem_image.mp hi
   exact h j.property
 · rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)]
   exact h₁
 rw[sum_lift h hw,sum_image (fun _ _ _ _ he=>Subtype.ext he)]
 simp only[liftZero_eq];exact h₃
theorem SharpLayer.inclusion(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.SharpLayer κ cut r₁ r₂ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.SharpLayer κ cut r₁ r₂ I w t N R v:=by
 obtain⟨hp,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,S,m,y,fun j=>liftZero J (a j),
  fun j hj=>⟨(hf j hj).1,SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[sum_lift h hw]
 simp only[liftZero_eq]
 exact hs
theorem ScaledLayer.inclusion{ρ:ℚ}(h:J⊆I)(hw:∀i∈I,i∉J→w i=0)
  (ha:P.ScaledLayer ρ κ cut r₁ r₂ J.attach (fun i=>w i) (fun i=>t i) (fun i=>N i) R v):
  P.ScaledLayer ρ κ cut r₁ r₂ I w t N R v:=by
 obtain⟨hp,hρ,S,m,y,a,hf,hz,hs⟩:=ha
 refine⟨hp,hρ,S,m,y,fun j=>liftZero J (a j),
  fun j hj=>⟨(hf j hj).1,SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
 rw[sum_lift h hw]
 simp only[liftZero_eq]
 exact hs
end Iris71.Motion
end
noncomputable section
namespace Iris71.Geo
section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
def cutoff(Q:Motion):=109/100*(l₀.coeff*topRate)/Q.Y
def Rebates(Q:Motion)(U₀:Finset κ)(M:κ→Ideal R)(w:κ→ℚ):Prop:=
 ∀F:R,Prime F→ ¬ Fixed F→ SmallFactor F →
  Q.Y≤l₀.magnitude F→l₀.magnitude F/Q.Y<Q.gain →
  l₀.magnitude F/Q.Y<l₀.cutoff Q →
  ∀I⊆U₀,(∀i∈I,F∈M i∧w i≠0) →
  (∑i∈I,w i)≤2*Q.E*Q.V*Q.Y^2
theorem rebate_free(h:Q.gain≤1):l₀.Rebates Q U₀ M w:=by
 intro F _ _ _ hy hs
 exact((one_le_div Q.degree).mpr hy).not_gt (hs.trans_le h) |>.elim
theorem rebate_lift{I:Finset κ}(hr:l₀.Rebates Q U₀ M w)(hi:I⊆U₀):
  l₀.Rebates Q I.attach (fun k=>M k) (fun k=>w k):=by
 intro F hf hm hb hy hs hc S _ hS
 have H:S.image Subtype.val⊆U₀:=by
  intro x hx
  obtain⟨j,_,rfl⟩:=mem_image.mp hx
  exact hi j.property
 have HH:=hr F hf hm hb hy hs hc (S.image Subtype.val) H (by
  intro x hx
  obtain⟨j,hj,rfl⟩:=mem_image.mp hx
  exact hS j hj)
 rw[sum_image (fun _ _ _ _ he=>Subtype.ext he)] at HH
 exact HH
theorem rebate_sum(hr:l₀.Rebates Q U₀ M w)(hf:Prime F)
  (hm:¬ Fixed F)(hb:SmallFactor F)
  (hy:Q.Y≤l₀.magnitude F)(hs:l₀.magnitude F/Q.Y<Q.gain)
  (hc:l₀.magnitude F/Q.Y<l₀.cutoff Q)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)
  (ho:∀i∈U₀,Multi.orders N l₀.π (fun i=>l₀.image (M i)) C F i≤1):
  (∑i∈U₀,w i*Multi.orders N l₀.π (fun i=>l₀.image (M i)) C F i) ≤
   2*Q.E*Q.V*Q.Y*l₀.magnitude F:=by
 classical
 let I:=U₀.filter (fun i=>F∈M i∧w i≠0)
 have hv:=hr F hf hm hb hy hs hc I (filter_subset _ _) (fun i hi=>(mem_filter.mp hi).2)
 have hE:=lt_trans zero_lt_one Q.heavy
 have hV:=Q.volume
 have hY:=Q.degree
 refine le_trans (b:=∑i∈I,w i) ?_ (hv.trans ?_)
 · rw[show I=U₀.filter (fun i=>F∈M i∧w i≠0) from rfl,Finset.sum_filter]
   apply sum_le_sum
   intro i hi
   split
   · exact mul_le_of_le_one_right (hw i hi) (ho i hi)
   next h=>
    by_cases hz:w i=0
    · simp[hz]
    have out:F∉M i:=fun ht=>h ⟨ht,hz⟩
    rw[Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
     (mt (van_pos N (hp i).prime hf.ne_zero).mp out),Nat.cast_zero,zero_div,mul_zero]
 · rw[sq,←mul_assoc]
   exact mul_le_mul_of_nonneg_left hy (by positivity)
theorem fixed_sharp(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hp:∀i,Parent (M i) (ax i))(hw:∀i∈U₀,0≤w i)(hc:Invoices Q U₀ M count)
  (hf:Prime F)(hh:Fixed F)(hb:SmallFactor F):
  Q.SharpFactor (l₀.cutoff Q) U₀ w count (orders N l₀.π (fun i=>l₀.image (M i)) C F) (l₀.magnitude F):=by
 let I:=U₀.filter (fun i=>F∈M i)
 refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
  fun ht=>hc F hf hh hb ht I (filter_subset _ _) (fun i h=>(mem_filter.mp h).2),
  l₀.static_bound hm F,?_⟩)
 rw[mul_sum,show I=U₀.filter (fun i=>F∈M i) from rfl,Finset.sum_filter]
 apply sum_le_sum
 intro i hi
 rw[Multi.orders,l₀.center (hp i)]
 split
 · rw[mul_comm Q.E]
   refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
   rw[hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),←hs.ratio]
   exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
 next he=>
  rw[Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
   Nat.cast_zero,zero_div,mul_zero]
theorem per_sharp(hthin:l₀.Thin)(hY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (hbox:N.V j₀≤boxSpace slots Ω 88021 28892 limits)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.Screen Q (M i))
  (hd:Targets N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>normal2 (ax i) G C))
  (hr:l₀.Rebates Q U₀ M w)(hc:Invoices Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (liftSystem Fν l₀.π (N.V j₀)),l₀.π F∣f):
  Q.SharpFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.magnitude F:=by
  rw[l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   obtain⟨g,hg,hg',hg''⟩:=incident_factor l₀.e (l₀.layer_ne p) hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:SmallFactor F:=factorBox hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.fixed_sharp q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=moving_deriv q hb h
   have hy:=incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.moving_sharp (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
    (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   · intro hsml k hk
     rw[he,cutoff] at hsml
     rw[Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   · intro hg hsml
     rw[he] at hg hsml ⊢
     apply l₀.rebate_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
     intro k hk
     unfold cutoff at hsml
     rw[Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[Multi.orders,l₀.center hpk,he]
    exact l₀.axis_tilt hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.touching q hpk,?_⟩
    simp[normal2,hs.ratio,hm.heavy]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.cost_nonneg _,?_⟩
 intro i hi
 rw[Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem per_scaled{V':System}(hthin:l₀.Thin)(hY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
  (hbox:V'≤boxSpace slots Ω 88021 28892 limits)
  (hp:∀i,Parent (M i) (ax i))(hl:∀i∈U₀,l₀.Screen Q (M i))
  (hd:Targets N l₀.π (fun i=>l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
   (fun i=>normal2 (ax i) G C))
  (hr:l₀.Rebates Q U₀ M w)(hc:Invoices Q U₀ M count)(hf:Prime F)
  (hdiv:∀f∈enlarge (liftSystem Fν l₀.π V'),l₀.π F∣f):
  Q.SharpFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i=>l₀.image (M i)) C F)
   (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)):=by
 have he:rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)=l₀.magnitude F:=by
  rw[p.volume];exact l₀.price_eq hf.ne_zero
 by_cases ht:∃i∈U₀,F∈M i
 · obtain⟨i,hi,hh⟩:=ht
   have hu:l₀.π F∈l₀.image (M i):=by
    rw[←Ideal.mem_comap,l₀.center (hp i)]
    exact hh
   have hV':V'≠ ⊥ := by
    intro he
    have h:liftSystem Fν l₀.π V'= ⊥ := by simp[liftSystem,he]
    apply p.pos
    rw[h]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
   obtain⟨g,hg,hg',hg''⟩:=incident_factor l₀.e hV' hf
    (l₀.prime (hp i)).ne_top hu hdiv
   have hb:SmallFactor F:=factorBox hg'' hg' (hbox hg)
   by_cases h:Fixed F
   · rw[he]
     exact l₀.fixed_sharp q hs hm hp hd.nonneg hc hf h hb
   obtain⟨j,hj,hw⟩:=moving_deriv q hb h
   have hy:=incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
   have hdim:Fintype.card (Fin 5)=l₀.n+2+Fintype.card ν:=by
    have:=l₀.add;rw[Fintype.card_fin];omega
   refine hd.moving_sharp (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
    (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
   · intro i' _
     rw[l₀.center (hp i'),(hp i').size,l₀.add]
   · rw[he]
     exact(l₀.floor hm (hl i hi) hf.ne_zero hh).1
   · intro hsml k hk
     rw[he,cutoff] at hsml
     rw[Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   · intro hg hsml
     rw[he] at hg hsml ⊢
     apply l₀.rebate_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
     intro k hk
     unfold cutoff at hsml
     rw[Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
     exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
      ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
   intro k hk
   have hpk:=hp k
   cases hh':ax k with
   | true=>
    rw[hh'] at hpk
    left
    rw[Multi.orders,l₀.center hpk,he]
    exact l₀.axis_tilt hm (hl k hk) q hpk hf hb
   | false=>
    rw[hh'] at hpk
    right
    refine⟨l₀.touching q hpk,?_⟩
    simp[normal2,hs.ratio,hm.heavy]
 push Not at ht
 left
 rw[he]
 refine⟨l₀.cost_nonneg _,?_⟩
 intro i hi
 rw[Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
  (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem layer_tight(hthin:l₀.Thin)(hY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:N.V j₀≤boxSpace slots Ω 88021 28892 limits)
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.bill E (ax i) (M i))
  (hl:∀i∈U₀,l₀.Screen Q (M i))(hr:l₀.Rebates Q U₀ M w)(hc:Invoices Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 rw[←l₀.volume_eq p] at h
 exact layer_sharp p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  (fun _=>l₀.per_sharp hthin hY q hs hm p hbox hp hl h.some hr hc)
theorem section_tight{V':System}{ρ₀:ℚ}{Z₀:R}(hthin:l₀.Thin)(hY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
  (ht:j₀≤N.T)(hx:0<x)(hbox:V'≤boxSpace slots Ω 88021 28892 limits)
  (hg₀:Z₀≠0)(hsub:V'≤discount (N.V j₀) Z₀)
  (hout:∀i∈U₀,Z₀∉M i)
  (hρ:0≤ρ₀)
  (hfit:∀f∈enlarge (liftSystem Fν l₀.π V'),
   (wt (jetF l₀.u) f:ℚ)≤ρ₀*88024∧(wt (idxF l₀.u) f:ℚ)≤ρ₀*28896 ∧
   ∀i,(wt (seedF l₀.u i) f:ℚ)≤ρ₀*((l₀.lim i:ℚ)+1))
  (hn:Set.InjOn M U₀)(hp:∀i,Parent (M i) (ax i))
  (hw:∀i∈U₀,w i=l₀.bill E (ax i) (M i))
  (hl:∀i∈U₀,l₀.Screen Q (M i))(hr:l₀.Rebates Q U₀ M w)(hc:Invoices Q U₀ M count)
  (hz:∀i∈U₀,age N C (M i)≤t i):
  Q.ScaledLayer ρ₀ ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀/unitC C):=by
 have h:=l₀.targets q hs hm hn hp hw
 have hvol:d₀ 0=l₀.W:=p.volume
 rw[←hvol] at h
 exact section_layer p h.some hx ht le_rfl
  (by intro i hi;rw[l₀.center (hp i)];exact hz i hi)
  hg₀ hsub (by intro i hi;rw[l₀.center (hp i)];exact hout i hi) hρ hfit
  (fun _=>l₀.per_scaled hthin hY q hs hm p hbox hp hl h.some hr hc)
end Lens
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
variable{τ ι ν:Type} [Fintype τ][Fintype ι][Fintype ν]
variable{Q:Motion}
set_option maxHeartbeats 2000000
namespace Lens
variable(l₀:Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance:Infinite (Param Ω ν):=Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{j₀:ℕ}{d₀:ℕ→ℕ}
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height nb6S weight_jet weight_idx weight_seed)
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))
def Coherent(l:Lens τ ι ν):=
 ∃o:(ι ⊕ ν) ≃ Fin 2,Aligned slots l.u l.e o∧l.lim=rest o CapA
def localMass(U₁:System):=6*(finrank Ω U₁:ℚ)/CapD
private theorem exposed_section
  {d:ℕ→ℕ}{U₁ U₂:System}(o:(ι ⊕ ν) ≃ Fin 2)
  (hlim:l₀.lim=rest o CapA)
  (p:LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
  (hd:69200*(l₀.n+1).factorial*finrank Ω U₁ ≤
     69200*(l₀.n+1).factorial*finrank Ω U₂ +
     103*(∏i,(gone o CapA i+1))*d (l₀.n+1)):
  localMass U₁≤localMass U₂+((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1):=by
 have hs:6*d 0*(∏i,(gone o CapA i+1)) =
  ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏i,(CapA i+1))):=by
  rw[p.volume,hlim,prod_split o CapA,
   show(l₀.n+2).factorial=(l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
  ring
 have zz:=rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
  (Finset.prod_pos fun _ _=>Nat.succ_pos _)
 change localMass U₁≤localMass U₂+((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
 rw[Nat.cast_add,Nat.cast_one]
 simpa only[localMass,ratio,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using zz
theorem section_bound (hco : l₀.Coherent)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 CapA) (hjt : j₀ ≤ N.T)
    (hx : 0 < x) (hrank : x ≤ localMass (N.V j₀))
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) (hr : l₀.Rebates Q U₀ M w)
    {W a₀ T : ℚ} {I : Finset κ} (rate : SharpRate Q (l₀.cutoff Q) W a₀ T)
    (hI : I ⊆ U₀) (hw₀ : W ≤ ∑ i ∈ I, w i) :
    SectionAt (l₀.n+2) x (j₀ / unitC C) (mean I w t) a₀ T := by
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  obtain ⟨o,hA,hlim⟩ := hco
  have hhlim : ∀ i, CapA i + 1 = 3120000 ∨ CapA i + 1 = 276800 := by
    intro i;fin_cases i <;> decide
  let r : τ → ℕ := fun x => Sum.elim (fun i : Fin 3 => ![88,43,0] i)
    (fun j => if CapA (o (.inl j))+1 = 3120000 then 4643 else 412) (l₀.u.symm x)
  have rx (i : Fin 3) : r (xSlot l₀.u i) = ![88,43,0] i := by simp [r,xSlot]
  have rs (i : ι) : r (seedSlot l₀.u i) =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by simp [r,seedSlot]
  obtain ⟨s,j,c,pair,mults,hg,hout,weights⟩ := choose_sections l₀.e r (J.image M)
    (by intro p h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact (hp' ⟨k,hk⟩).1.prime)
  let g : R := ∏ i ∈ s, Koala29.Sections.factor (l₀.e (.inl (j i))) (c i)
  have gj : wt (jetF slots) g = 131 := by
    unfold g
    rw [weights _ (jetF_add slots), weight_jet hA r, rx, rx, rx];rfl
  have gi : wt (idxF slots) g = 43 := by
    unfold g
    rw [weights _ (idxF_add slots), weight_idx hA r, rx, rx];rfl
  have gs (i : ι) : wt (seedF slots (o (.inl i))) g =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by
    unfold g
    rw [weights _ (seedF_add slots _), weight_seed hA r i]
    exact rs i
  let V := fun k : ℕ => discount (N.V j₀) (g^k)
  let L := fun k : ℕ => if k = 0 then x else localMass (V k)
  refine ⟨L,if_pos rfl,?_,?_⟩
  · have hzero : V 672 = ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
    change localMass (V 672) = 0
    rw [hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
  intro k hk
  by_cases h : L k ≤ L (k+1)
  · exact Or.inl h
  right
  have hL : L k ≤ localMass (V k) := by
    by_cases he : k = 0
    · subst k
      have hz : V 0 = N.V j₀ := by
        ext f
        change g^0*f ∈ N.V j₀ ↔ f ∈ N.V j₀
        simp
      simpa only [L,if_pos rfl,hz] using hrank
    simp [L,he]
  have hN : L (k+1) = localMass (V (k+1)) := by simp [L]
  have hM : 0 < localMass (V k) := by
    apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
    rw [hN]
    unfold localMass
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨hv,_,hfit⟩ := hA.box_scaled hhlim hg gj gi gs hbox hk.le
  letI := (box_good slots Ω 88021 28892 CapA).2
  letI : Module.Finite Ω (V k) := Submodule.finiteDimensional_of_le hv
  let _ : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  obtain ⟨d,hd⟩ := hA.data MonomialOrder.lex l₀.card hv hM le_rfl
  have discountAB (a b : ℕ) (h₁ : a*(88+43+0) ≤ b*88024)
      (h₂ : a*(43+2*0) ≤ b*28896)
      (h₃ : ∀ i, a*(if CapA (o (.inl i))+1 = 3120000 then 4643 else 412) ≤ b*(CapA (o (.inl i))+1)) :
      a*(l₀.n+1).factorial * finrank Ω (V k) ≤
        a*(l₀.n+1).factorial * finrank Ω (discount (V k) g) +
        b*(∏ i, (gone o CapA i + 1)) * d (l₀.n+1) := by
    have hab := Koala29.Sections.balanced l₀.u (rest o CapA) s j
      (fun i => algebraMap Ω Fν (c i)) (a:=a) (b:=b)
      (by rw [mults,mults,mults,rx,rx,rx];exact h₁)
      (by rw [mults,mults,rx,rx];exact h₂)
      (by intro i;rw [mults,rs];exact h₃ i)
    exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
      (V:=V k) (H:=paddedBox l₀.u Fν (rest o CapA)) (d:=d)
      MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
  have dh := discountAB 69200 103 (by decide) (by decide)
    (by intro i;rcases hhlim (o (.inl i)) with hi|hi <;> rw [hi] <;> decide)
  have hnext : discount (V k) g = V (k+1) := by
    ext f
    change g^k*(g*f) ∈ N.V j₀ ↔ g^(k+1)*f ∈ N.V j₀
    rw [pow_succ,mul_assoc]
  change 69200 * (l₀.n+1).factorial * finrank Ω (V k) ≤
    69200 * (l₀.n+1).factorial * finrank Ω (discount (V k) g) +
    103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1) at dh
  rw [hnext] at dh
  have p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (V k))
      (l₀.n+2) (localMass (V k)) d := by rw [hlim]; exact hd
  have step := l₀.exposed_section o hlim p dh
  have inside : V k ≤ boxSpace slots Ω 88021 28892 limits := by
    intro f hf
    obtain ⟨ha,hb,he⟩ := (box_mem slots).mp (hv hf)
    refine (box_mem slots).mpr ⟨ha,hb,fun n => (he n).trans ?_⟩
    fin_cases n <;> decide
  have hpw (i : J) : g^k ∉ M i := fun z =>
    hout (M i) (mem_image_of_mem M i.property) ((hp' i).1.prime.mem_of_pow_mem k z)
  have scaled : Q.ScaledLayer (1-(k:ℚ)/672) ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2)
      I w t count (localMass (V k)) (j₀ / unitC C) := by
    apply Motion.ScaledLayer.inclusion hj' (fun i hi hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
    exact l₀.section_tight (M:=fun i : J => M i) (ax:=fun i => ax i)
      thin minY q hs hm p hjt hM inside (pow_ne_zero k hg) le_rfl
      (fun i _ => hpw i)
      (by have hkk : (k:ℚ) < 672 := by exact_mod_cast hk
          linarith only [hkk])
      (by rw [hlim];exact hfit)
      (fun i _ m _ he => Subtype.ext (hn i (hU i.property) (hne i)
        m (hU m.property) (hne m) he))
      (fun i => (hp' i).1) (fun i _ => (hp' i).2.1) (fun i _ => (hp' i).2.2.1)
      (l₀.rebate_lift hr hU) (hc.lift hU) (fun i _ => (hp' i).2.2.2)
  have hz := scaled.moving rate (fun i hi => hw i (hI hi)) hw₀ (fun i hi => hprice i (hI hi))
  have hkx := scaled.1.pos
  have hd' := Q.good
  rw [hm.size] at hd'
  unfold GoodDim at hd'
  have hpr := prev_le (n:=l₀.n+2) (q:=ratio d) hd' hkx (p.hodge 1 (by omega))
  refine ⟨ratio d 1, ratio d 2 / ratio d 1, hkx, scaled.2.1,
    div_nonneg scaled.1.nonneg hkx.le, ?_, price_height hkx hz⟩
  rw [hN]
  exact hL.trans (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpr (by positivity))))
def Witness(l:Lens τ ι ν)(N:Net Ω (Fin 5))(C j:ℕ)(u a₀ T:ℚ):=
 ∃targets:Finset (Ideal R),(∀p∈targets,p.IsPrime) ∧
 ∀{V:System} {d:ℕ→ℕ} {x ρ:ℚ} {g:R},
  0<x→0≤ρ→ g≠0 →
  V≤discount (N.V j) g→V≤boxSpace slots Ω 88021 28892 CapA →
  (∀i∈targets,g∉i) →
  LayerData l.u l.lim (liftSystem Fν l.π V) (l.n+2) x d →
  (∀f∈enlarge (liftSystem Fν l.π V),
   (wt (jetF l.u) f:ℚ)≤ρ*88024∧(wt (idxF l.u) f:ℚ)≤ρ*28896 ∧
   ∀i,(wt (seedF l.u i) f:ℚ)≤ρ*((l.lim i:ℚ)+1)) →
  ratio d 1≤ρ ∧
   (max 0 (j/unitC C-u-a₀*(ρ-ratio d 1)))^2≤T^2*((ratio d 1)^2-ratio d 2)
theorem witness_make
  (thin:l₀.Thin)(minY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)
  (hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hjt:j₀≤N.T)
  (hw:∀i∈U₀,0≤w i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.bill E (ax i) (M i) ∧
   l₀.Screen Q (M i)∧age N C (M i)≤t i)
  (hc:Invoices Q U₀ M count)(hr:l₀.Rebates Q U₀ M w)
  {W a₀ T:ℚ}{I:Finset κ}(rate:SharpRate Q (l₀.cutoff Q) W a₀ T)
  (hI:I⊆U₀)(hw₀:W≤ ∑i∈I,w i):
  l₀.Witness N C j₀ (mean I w t) a₀ T:=by
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 refine⟨J.image M,?_,?_⟩
 · intro p h
   obtain⟨k,hk,rfl⟩:=mem_image.mp h
   exact(hp' ⟨k,hk⟩).1.prime
 intro V d x ρ g hM hρ hg hsub hv hout p hfit
 have inside:V≤boxSpace slots Ω 88021 28892 limits:=by
  intro f hf
  obtain⟨ha,hb,he⟩:=(box_mem slots).mp (hv hf)
  refine(box_mem slots).mpr ⟨ha,hb,fun n=>(he n).trans ?_⟩
  fin_cases n<;>decide
 have scaled:Q.ScaledLayer ρ ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2)
   I w t count x (j₀/unitC C):=by
  apply Motion.ScaledLayer.inclusion hj' (fun i hi hn=>by
   by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
  exact l₀.section_tight (M:=fun i:J=>M i) (ax:=fun i=>ax i)
   thin minY q hs hm p hjt hM inside hg hsub
   (fun i _=>hout (M i) (mem_image_of_mem M i.property)) hρ hfit
   (fun i _ m _ he=>Subtype.ext (hn i (hU i.property) (hne i)
    m (hU m.property) (hne m) he))
   (fun i=>(hp' i).1) (fun i _=>(hp' i).2.1) (fun i _=>(hp' i).2.2.1)
   (l₀.rebate_lift hr hU) (hc.lift hU) (fun i _=>(hp' i).2.2.2)
 exact⟨scaled.2.1,scaled.moving rate
  (fun i hi=>hw i (hI hi)) hw₀ (fun i hi=>hprice i (hI hi))⟩
structure TightSource(l₀:Lens τ ι ν) (N:Net Ω (Fin 5)) (C:ℕ) (Q:Motion)
  {μ:ℚ}(rows:Layers μ){κ:Type}(U₀:Finset κ)(w t count:κ→ℚ):Prop where
 nonneg:∀i∈U₀,0≤w i
 time:∀i∈U₀,0≤t i
 price:∀i∈U₀,Q.f*w i≤count i
 layer:∀I⊆U₀,0<(∑i∈I,w i)→ ∀i<rows.n,0<rows.R i →
  ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T→(j:ℚ)/unitC C=rows.level i →
   LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
    Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)
 sectioned:l₀.Coherent →
  (∀j,N.V j≤boxSpace slots Ω 88021 28892 CapA) →
  (∀i<rows.n,0<rows.R i→ ∃j:ℕ,j≤N.T∧(j:ℚ)/unitC C=rows.level i ∧
   rows.R i≤localMass (N.V j)) →
  ∀{W a T:ℚ} {I:Finset κ},SharpRate Q (l₀.cutoff Q) W a T →
   I⊆U₀→ W≤ ∑i∈I,w i→ ∀i<rows.n,0<rows.R i →
   SectionAt (l₀.n+2) (rows.R i) (rows.level i) (mean I w t) a T
 witness:∀{W a T:ℚ} {I:Finset κ},SharpRate Q (l₀.cutoff Q) W a T →
  I⊆U₀→ W≤ ∑i∈I,w i→ ∀j,j≤N.T →
  l₀.Witness N C j (mean I w t) a T
theorem source_tight(thin:l₀.Thin)(minY:l₀.coeff*3≤Q.Y)(q:Weigh N G C)(hs:ScaleEq G C E)(hm:l₀.Compatible Q E)
  (hbox:∀j,N.V j≤boxSpace slots Ω 88021 28892 limits)
  (hw:∀i∈U₀,0≤w i)(ht:∀i∈U₀,0≤t i)
  (hprice:∀i∈U₀,Q.f*w i≤count i)
  (hn:∀i∈U₀,w i≠0→ ∀j∈U₀,w j≠0→M i=M j→i=j)
  (hp:∀i∈U₀,w i≠0→ Parent (M i) (ax i)∧w i=l₀.bill E (ax i) (M i) ∧
   l₀.Screen Q (M i)∧age N C (M i)≤t i)
  (hc:Invoices Q U₀ M count)(hr:l₀.Rebates Q U₀ M w):l₀.TightSource N C Q rows U₀ w t count:=by
 refine⟨hw,ht,hprice,?_,?_,?_⟩
 intro I hI _ i hi hR
 intro j d hj he hd
 let J:=I.filter (fun k=>w k≠0)
 have hj':J⊆I:=filter_subset _ _
 have hU:=hj'.trans hI
 have hne (k:J):w k≠0:=(mem_filter.mp k.property).2
 have hp' (k:J):=hp k (hU k.property) (hne k)
 rw[←he]
 apply Motion.SharpLayer.inclusion hj' (fun k hk hn=>by
  by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
 exact l₀.layer_tight (M:=fun k:J=>M k) (ax:=fun k=>ax k) thin minY q hs hm hd hj hR (hbox j)
  (fun k _ i _ h=>Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
  (fun k=>(hp' k).1) (fun k _=>(hp' k).2.1) (fun k _=>(hp' k).2.2.1)
  (l₀.rebate_lift hr hU) (hc.lift hU) (fun k _=>(hp' k).2.2.2)
 intro hco hb hl W a T I rate hI hw₀ i hi hR
 obtain⟨j,hj,he,hj'⟩:=hl i hi hR
 rw[←he]
 exact l₀.section_bound hco thin minY q hs hm (hb j) hj hR hj'
  hw hprice hn hp hc hr rate hI hw₀
 intro W a T I rate hI hw₀ j hj
 exact l₀.witness_make thin minY q hs hm hj hw hprice hn hp hc hr rate hI hw₀
end Lens
end
end Iris71.Geo
end
namespace Iris71.Certificate
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
structure DualRate where
 d:ℕ
 y:ℕ
 second:ℕ
 quad:ℕ
 u:ℕ
 v:ℕ
 m:ℕ
 b:ℕ
 cross:ℕ
 base:ℕ
 static:ℕ
 gain:ℕ
structure DualRate.Valid(C:DualRate) (P:Motion) (S:ℕ) (cut:ℚ):Prop where
 den:0<C.d
 volume:P.E*P.V≤rat C.d C.second
 degree:rat C.d C.y≤P.Y
 quadratic:P.E^2*P.V≤rat C.d C.quad*(P.E-1)
 heavy:3≤P.E
 positive:0<cut
 intercept:P.E≤rat S C.u*P.Y*(P.E+1)
 slope:2*P.E*P.V*P.Y^2≤rat (S*S) C.v*P.Y*(P.E+1)
 intercept':1≤rat S C.m*P.Y*cut
 slope':P.V*P.Y^2*cut^2≤rat (S*S) C.b*P.Y*cut
 transition:P.E≤rat C.d C.cross*(P.E-1)
 limit:P.C≤rat C.d C.base*P.L
 length:0≤P.L
 cubic:P.A*P.C^3≤P.f*rat C.d C.static
 save:rat 1000 C.gain≤P.gain
 ceiling:2*P.E*P.V*P.Y≤2*rat C.d C.second*rat C.d (C.y+1)
 tilt:1001≤C.gain→ P.E≤103/100*rat S C.m*(cut*P.Y*(100/109))*(P.E+1)
 tilt':1001≤C.gain→2*P.E*P.V*(cut*P.Y*(100/109))^2 ≤
  174/100*rat (S*S) C.b*(cut*P.Y*(100/109))*(P.E+1)
-- [ag1 esp_quinticrows_nat: dualRate]
private theorem dr_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem dr_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
def DualRate.check(C:DualRate)(S W a T:ℕ):Bool:=
 let s2:=Nat.mul S S
 let s3:=Nat.mul s2 S
 let a2:=Nat.mul a a
 let wcd:=Nat.mul W C.d
 let aw:=Nat.mul a W
 let ay:=Nat.mul a C.y
 Nat.ble 1 W && Nat.ble 1 a && Nat.ble 1 T &&
 Nat.ble (Nat.mul C.second s3) (Nat.mul (Nat.mul T T) wcd) &&
 ((Nat.ble (Nat.mul S C.d) ay &&
  Nat.ble (Nat.mul C.quad s3) (Nat.mul wcd a2) &&
  ((Nat.ble (Nat.add (Nat.mul C.u W) C.v) aw &&
   Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw) ||
   Nat.ble (Nat.mul C.cross S) ay)) ||
  (Nat.ble (9*S*C.d) (10*a*C.y) &&
  Nat.ble (1000*S*C.d) (a*C.y*C.gain) &&
  Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
  Nat.ble (2*C.second*S^3*C.y+W*a*S*C.d^2) (2*W*a^2*C.y*C.d) &&
  Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2)) ||
  (Nat.ble 1001 C.gain &&
  Nat.ble (1000*S*C.d) (a*C.y*C.gain) &&
  Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2) &&
  Nat.ble (109*C.m) (100*a) &&
  Nat.ble (103*C.m*W+174*C.b) (100*a*W) &&
  Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
  Nat.ble (C.quad*S^3) (W*a^2*C.d))) &&
 Nat.ble (Nat.mul C.base S) (Nat.mul a C.d) &&
 Nat.ble (Nat.mul C.static (Nat.mul s3 S)) (Nat.mul (Nat.mul a2 a) wcd)
variable{C:DualRate}{S W a T:ℕ}{P:Motion}{cut:ℚ}
theorem slope_bound{u v:ℕ}(hS:0<S)(h:u*W+v≤a*W):
  rat S u*rat S W+rat (S*S) v≤rat S a*rat S W:=by
 have hs:(0:ℚ)<S:=by exact_mod_cast hS
 have hv:=Nat.cast_le (α:=ℚ) |>.mpr h
 unfold rat
 push_cast at hv ⊢
 field_simp
 linarith only[hv]
private theorem DualRate.check_boost(hS:0<S)(HC:C.Valid P S cut)
  (hW:0<W)(ha:0<a)
  (h:9*S*C.d≤10*a*C.y∧1000*S*C.d≤a*C.y*C.gain ∧
   C.m*W+C.b≤a*W ∧
   2*C.second*S^3*C.y+W*a*S*C.d^2≤2*W*a^2*C.y*C.d ∧
   2*C.second*(C.y+1)*S^2≤W*a*C.d^2):
  Gap.Boost P.E (rat S W/(P.V*P.Y^2)) (rat S a*P.Y) cut P.gain:=by
 obtain⟨ho,hs,hm,hx,hb⟩:=h
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have hy:=P.degree
 have hv:=P.volume
 have hA:=rat_pos hS ha
 have hW':=rat_pos hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 have one:(9:ℚ)/10≤rat S a*rat C.d C.y:=by
  unfold rat
  field_simp
  have hh:=Nat.cast_le (α:=ℚ) |>.mpr ho
  push_cast at hh
  linarith only[hh]
 refine⟨one.trans hy₀, ?_, ?_, ?_, ?_⟩
 · calc
    1≤rat S a*rat C.d C.y*rat 1000 C.gain:=by
     unfold rat
     field_simp
     have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
     push_cast at hh ⊢
     linarith only[hh]
    _≤_:=mul_le_mul hy₀ HC.save (by unfold rat;positivity) (mul_nonneg hA.le hy.le)
 · have hc:=HC.positive
   have hu:=slope_bound hS hm
   have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
   have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
   field_simp
   linarith only[h₀,h₁,HC.slope']
 · have hx':2*rat C.d C.second*rat C.d C.y+rat S W*rat S a ≤
     2*rat S W*rat S a^2*rat C.d C.y:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hx
    push_cast at hh
    linarith only[hh]
   have hCy:0<rat C.d C.y:=by
    by_contra! hn
    linarith only[one,mul_nonpos_of_nonneg_of_nonpos hA.le hn]
   have h₁:2*P.E*P.V*rat C.d C.y+rat S W*rat S a ≤
     2*rat S W*rat S a^2*rat C.d C.y:=by
    linarith only[hx',mul_le_mul_of_nonneg_right HC.volume hCy.le]
   have hbase:2*P.E*P.V≤2*rat S W*rat S a^2:=by
    apply le_of_mul_le_mul_right _ hCy
    linarith only[h₁,mul_nonneg hW'.le hA.le]
   have step:=mul_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr HC.degree)
   have hY:2*P.E*P.V*P.Y+rat S W*rat S a≤2*rat S W*rat S a^2*P.Y:=by
    linarith only[step,h₁]
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (show 0<P.V*P.Y^2 by positivity)]
   linarith only[mul_le_mul_of_nonneg_right hY hy.le]
 · have hb':2*rat C.d C.second*rat C.d (C.y+1)≤rat S W*rat S a:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hb
    push_cast at hh ⊢
    linarith only[hh]
   have hY:2*P.E*P.V*P.Y≤rat S W*rat S a:=by
    exact le_trans (by linarith only[HC.ceiling]) hb'
   rw[div_mul_eq_mul_div,le_div_iff₀ (show 0<P.V*P.Y^2 by positivity)]
   linarith only[mul_le_mul_of_nonneg_right hY hy.le]
private theorem DualRate.check_tilt(hS:0<S)(HC:C.Valid P S cut)
  (hW:0<W)(ha:0<a)
  (h:1001≤C.gain∧1000*S*C.d≤a*C.y*C.gain ∧
   2*C.second*(C.y+1)*S^2≤W*a*C.d^2∧109*C.m≤100*a ∧
   103*C.m*W+174*C.b≤100*a*W∧C.m*W+C.b≤a*W ∧
   C.quad*S^3≤W*a^2*C.d):
  Gap.Tilt P.E (rat S W) P.V (rat S a) P.Y cut P.gain:=by
 obtain⟨hen,hs,hb,ho,hl,hm,hq⟩:=h
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have hy:=P.degree
 have hv:=P.volume
 have hE:=lt_trans zero_lt_one P.heavy
 have hA:=rat_pos hS ha
 have hW':=rat_pos hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 have hc:=HC.positive
 let U:=Gap.top P.Y cut
 have hU:0<U:=by unfold U Gap.top;positivity
 refine⟨?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
 · calc
    1≤rat S a*rat C.d C.y*rat 1000 C.gain:=by
     unfold rat
     field_simp
     have hh:=Nat.cast_le (α:=ℚ) |>.mpr hs
     push_cast at hh ⊢
     linarith only[hh]
    _≤_:=mul_le_mul hy₀ HC.save (by unfold rat;positivity) (mul_nonneg hA.le hy.le)
 · apply HC.ceiling.trans
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hb
   push_cast at hh ⊢
   linarith only[hh]
 · have hu:109*rat S C.m≤100*rat S a:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr ho
    push_cast at hh
    linarith only[hh]
   unfold Gap.top
   linarith only[HC.intercept',mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)]
 · have h₁:rat C.d C.quad≤rat S W*rat S a^2:=by
    unfold rat
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq
    push_cast at hh
    linarith only[hh]
   have hh:=HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr P.heavy.le))
   calc
    P.E^2≤rat S W*rat S a^2*(P.E-1)/P.V:=(le_div_iff₀ hv).mpr hh
    _=rat S W/(P.V*U^2)*(rat S a*U)^2*(P.E-1):=by field_simp
 · have hu:103*rat S C.m*rat S W+174*rat (S*S) C.b ≤
     100*rat S a*rat S W:=by
    unfold rat
    push_cast
    field_simp
    have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
    push_cast at hh
    linarith only[hh]
   have h₁:P.E≤103/100*rat S C.m*U*(P.E+1):=HC.tilt hen
   have h₂:2*P.E*P.V*U^2≤174/100*rat (S*S) C.b*U*(P.E+1):=HC.tilt' hen
   have h₀:=mul_le_mul_of_nonneg_right h₁ hW'.le
   have h₃:=mul_le_mul_of_nonneg_right hu (show 0≤U*(P.E+1) by positivity)
   change P.E*(rat S W/(P.V*U^2)+2) ≤
    rat S W/(P.V*U^2)*(rat S a*U)*(P.E+1)
   field_simp
   linarith only[h₀,h₂,h₃]
 · have hu:=slope_bound hS hm
   have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
   have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
   unfold Gap.top
   field_simp
   linarith only[h₀,h₁,HC.slope']
theorem DualRate.check.sound(hS:0<S)(HC:C.Valid P S cut)
  (h:C.check S W a T=true):SharpRate P cut (rat S W) (rat S a) (rat S T):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hd:0<(C.d:ℚ):=by exact_mod_cast HC.den
 have he:=sub_pos.mpr P.heavy
 have hy:=P.degree
 have hv:=P.volume
 unfold DualRate.check at h
 dsimp only at h
 simp only[Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,dr_add,dr_mul,and_assoc] at h
 obtain⟨hW1,ha1,hT1,hq0,hcase,hb,hc0⟩:=h
 have hW:0<W:=by omega
 have ha:0<a:=by omega
 have hT:0<T:=by omega
 have hq:C.second*S^3≤T^2*W*C.d:=by
  rw[show C.second*S^3=C.second*(S*S*S) by ring,
    show T^2*W*C.d=T*T*(W*C.d) by ring];exact hq0
 have hc:C.static*S^4≤a^3*W*C.d:=by
  rw[show C.static*S^4=C.static*(S*S*S*S) by ring,
    show a^3*W*C.d=a*a*a*(W*C.d) by ring];exact hc0
 have hA:=rat_pos hS ha
 have hW':=rat_pos hS hW
 have hy₀:=mul_le_mul_of_nonneg_left HC.degree hA.le
 refine⟨HC.heavy,hW',hA,rat_pos hS hT,HC.volume.trans ?_, ?_,⟨?_,?_⟩⟩
 · unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq
   push_cast at hh
   linarith only[hh]
 · rcases hcase with (⟨hy',hq'0,hl⟩|boost)|tilt
   · left
     have hq':C.quad*S^3≤W*a^2*C.d:=by
      rw[show C.quad*S^3=C.quad*(S*S*S) by ring,
        show W*a^2*C.d=W*C.d*(a*a) by ring];exact hq'0
     refine⟨?_,?_,?_⟩
     · apply le_trans _ hy₀
       unfold rat
       field_simp
       have hh:=Nat.cast_le (α:=ℚ) |>.mpr hy'
       push_cast at hh
       linarith only[hh]
     · have h₁:rat C.d C.quad≤rat S W*rat S a^2:=by
        unfold rat
        field_simp
        have hh:=Nat.cast_le (α:=ℚ) |>.mpr hq'
        push_cast at hh
        linarith only[hh]
       have hh:=HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
       calc
        P.E^2≤rat S W*rat S a^2*(P.E-1)/P.V:=(le_div_iff₀ hv).mpr hh
        _=_:=by field_simp
     · rcases hl with hl|hl
       · left
         have hE:0<P.E:=lt_trans zero_lt_one P.heavy
         have hc:=HC.positive
         constructor
         · have hu:=slope_bound hS hl.1
           have h₀:=mul_le_mul_of_nonneg_right HC.intercept hW'.le
           have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*(P.E+1) by positivity)
           field_simp
           linarith only[h₀,h₁,HC.slope]
         have hu:=slope_bound hS hl.2
         have h₀:=mul_le_mul_of_nonneg_right HC.intercept' hW'.le
         have h₁:=mul_le_mul_of_nonneg_right hu (show 0≤P.Y*cut by positivity)
         field_simp
         linarith only[h₀,h₁,HC.slope']
       · right
         have h₁:rat C.d C.cross≤rat S a*rat C.d C.y:=by
          unfold rat
          field_simp
          have hh:=Nat.cast_le (α:=ℚ) |>.mpr hl
          push_cast at hh
          linarith only[hh]
         exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
   · exact Or.inr (Or.inl (DualRate.check_boost hS HC hW ha boost))
   · exact Or.inr (Or.inr (DualRate.check_tilt hS HC hW ha tilt))
 · have h₁:rat C.d C.base≤rat S a:=by
    exact(div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
   exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
 · apply HC.cubic.trans
   rw[mul_assoc]
   apply mul_le_mul_of_nonneg_left _ P.rate.le
   unfold rat
   field_simp
   have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc
   push_cast at hh
   linarith only[hh]
end Iris71.Certificate
namespace Iris71.Certificate.Interval
def mg0:Motion:=
 ⟨3,(15959/1000),(179983597752/1332089297027),(95307986/24914673),(359044779565521/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg0:DualRate:=⟨1000000000000000000000,3825375753476676173915,2156280545857391139494,2300426581411732414946,24599787,9727676534956444,22587668,5981749139843208,1069589422407794015310,196025504168853739954,424589783367142790636,1000⟩
theorem okg0:dg0.Valid mg0 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg0,mg0,rat]
def mh0:Motion:=
 ⟨4,(15959/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh0:DualRate:=⟨1000000000000000000000,2948533260194212332748,2156280545857391139494,2300426581411732414946,31915335,7497924297152249,30116891,4486311854882406,1069589422407794015310,261367338891804986606,996470338668761958221,1000⟩
theorem okh0:dh0.Valid mh0 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh0,mh0,rat]
def mg1:Motion:=
 ⟨3,(8187/500),(179983597752/1332089297027),(95307986/24914673),(368381428698906/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg1:DualRate:=⟨1000000000000000000000,3825375753476676173915,2212352757558050160917,2356254979332347686669,24636606,9742236211465211,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292,1000⟩
theorem okg1:dg1.Valid mg1 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg1,mg1,rat]
def mh1:Motion:=
 ⟨4,(8187/500),(179983597752/1332089297027),(3389035031273/1149396914400),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh1:DualRate:=⟨1000000000000000000000,2948533260194212332748,2212352757558050160917,2356254979332347686669,31963104,7509146643193616,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166,1000⟩
theorem okh1:dh1.Valid mh1 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh1,mh1,rat]
def mg2:Motion:=
 ⟨3,(4371/250),(179983597752/1332089297027),(95307986/24914673),(393354152886996/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg2:DualRate:=⟨1000000000000000000000,3825375753476676173915,2362329034636921278458,2505639458965780856137,24726961,9777966036392601,22587668,5981749139843208,1060664887163309876244,214757184966992843497,558309360331308065293,1000⟩
theorem okg2:dg2.Valid mg2 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg2,mg2,rat]
def mh2:Motion:=
 ⟨4,(4371/250),(179983597752/1332089297027),(3389035031273/1149396914400),(524472203849328/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh2:DualRate:=⟨1000000000000000000000,2948533260194212332748,2362329034636921278458,2505639458965780856137,32080329,7536686572332231,30116891,4486311854882406,1060664887163309876244,286342913289323791329,1310296995276997292949,1000⟩
theorem okh2:dh2.Valid mh2 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh2,mh2,rat]
def mg3:Motion:=
 ⟨3,(3219/200),(179983597752/1332089297027),(95307986/24914673),(72420900145461/33302232425675),11,(1296325184012949/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg3:DualRate:=⟨1000000000000000000000,3825375753476676173915,2174656017643631204346,2318720675983719392775,24612050,9732525770162146,22587668,5981749139843208,1066247101689301093078,197696001603966473123,444390142107779017281,1000⟩
theorem okg3:dg3.Valid mg3 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg3,mg3,rat]
def mh3:Motion:=
 ⟨4,(3219/200),(179983597752/1332089297027),(3389035031273/1149396914400),(96561200193948/33302232425675),11,(1296325184012949/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh3:DualRate:=⟨1000000000000000000000,2948533260194212332748,2174656017643631204346,2318720675983719392775,31931245,7501662003514172,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1042939827462334327317,1000⟩
theorem okh3:dh3.Valid mh3 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh3,mh3,rat]
def mg4:Motion:=
 ⟨3,(10751/1000),(179983597752/1332089297027),(95307986/24914673),(241875457428969/166511162128375),11,(1562513268373993/1000000000000000000),(3/100),Or.inl rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg4:DualRate:=⟨1000000000000000000000,3825375753476676173915,1452608067454903950166,1601578231279630024432,23916628,9457529879238536,22587668,5981749139843208,1102553584247769459543,132055278859536722743,159642240630982224819,1000⟩
theorem okg4:dg4.Valid mg4 100000000 (1002473/866200):=by
 constructor<;>norm_num[dg4,mg4,rat]
def mh4:Motion:=
 ⟨4,(10751/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(322500609905292/166511162128375),11,(1562513268373993/1000000000000000000),(303/10000),Or.inr rfl,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh4:DualRate:=⟨1000000000000000000000,2948533260194212332748,1452608067454903950166,1601578231279630024432,31029017,7289699941991699,30116891,4486311854882406,1102553584247769459543,176073705146048963657,374664591139818936135,1000⟩
theorem okh4:dh4.Valid mh4 100000000 (346855658/308010091):=by
 constructor<;>norm_num[dh4,mh4,rat]
end Iris71.Certificate.Interval
end
