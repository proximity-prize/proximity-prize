import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ProximityPrize.SubmissionLower.Sky022
set_option linter.all false

set_option Elab.async false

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
theorem nb14[Fintype σ](A:ν→ℕ)(s:Finset ι)(j:ι→σ)(c:ι→K)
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
