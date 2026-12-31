import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Sections
section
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
end
section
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

end
end Koala29.Sections
end
