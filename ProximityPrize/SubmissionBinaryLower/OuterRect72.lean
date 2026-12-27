import ProximityPrize.SubmissionBinaryLower.OuterWidth72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial B6401ContactKerD B6402SeedCoordinates B6402MixedDegree
open scoped BigOperators Classical
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "P" => ContactPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
abbrev Rect (K:Type) (M N:ℕ) := Fin M → Fin N → K
def scan (M N:ℕ):B→ₗ[K]Rect K M N where
 toFun:=fun p i j=>(p.coeff (2*i.val)).coeff j.val
 map_add':=by intros;ext;simp
 map_smul':=by intros;ext;simp
def writeRect (M N:ℕ) : Rect K M N→ₗ[K]B where
 toFun:=fun v=>∑ i:Fin M,monomial (2*i.val) (((degreeLTEquiv K N).symm (v i)).val)
 map_add':=by intros;simp[Finset.sum_add_distrib]
 map_smul':=by intros;simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Submodule.coe_smul_of_tower,Finset.smul_sum,smul_monomial]
theorem coeff_write {M N:ℕ} (v:Rect K M N) (i:Fin M):
 (writeRect M N v).coeff (2*i.val)=((degreeLTEquiv K N).symm (v i)).val:=by
 simp only[writeRect,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 rw[Finset.sum_eq_single i,coeff_monomial_same]
 ·intro j _ ji;rw[coeff_monomial,Finsupp.single_eq_of_ne (by omega)]
 simp
theorem no_write {M N:ℕ} (v:Rect K M N) (k:ℕ) (h:∀ i:Fin M,k≠2*i.val):
 (writeRect M N v).coeff k=0:=by
 simp only[writeRect,LinearMap.coe_mk,AddHom.coe_mk,finsetSum_coeff]
 apply Finset.sum_eq_zero;intro i _
 rw[coeff_monomial,Finsupp.single_eq_of_ne (h i)]
theorem read_write {M N:ℕ} (v:Rect K M N):scan M N (writeRect M N v)=v:=by
 ext i j
 change ((writeRect M N v).coeff (2*i.val)).coeff j.val=_
 rw[coeff_write]
 exact congrFun ((degreeLTEquiv K N).apply_symm_apply (v i)) j
theorem derivative_write {M N:ℕ} (v:Rect K M N):derivative (writeRect M N v)=0:=by
 apply Polynomial.ext;intro k
 rw[coeff_derivative,coeff_zero]
 by_cases e:∃i:Fin M,k+1=2*i.val
 ·obtain ⟨i,hi⟩:=e;rw[←Nat.cast_add_one,hi,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,mul_zero]
 rw[no_write v _ (not_exists.mp e),zero_mul]
theorem box_write {M N:ℕ} (v:Rect K M N) (i:ℕ) (hi:(writeRect M N v).coeff i≠0):
 i<2*M ∧ ((writeRect M N v).coeff i).natDegree<N:=by
 obtain ⟨j,rfl⟩:∃j:Fin M,i=2*j.val:=by
  by_contra! e;exact hi (no_write v _ e)
 rw[coeff_write] at hi ⊢
 exact ⟨by omega,(natDegree_lt_iff_degree_lt hi).mpr (mem_degreeLT.mp ((degreeLTEquiv K N).symm (v j)).property)⟩
theorem scan_ext {p q:B} {M N:ℕ}
 (hp:∀i,p.coeff i≠0→i<2*M∧(p.coeff i).natDegree<N)
 (hq:∀i,q.coeff i≠0→i<2*M∧(q.coeff i).natDegree<N)
 (s:scan M N p=scan M N q) (dp:derivative p=0) (dq:derivative q=0):p=q:=by
 apply Polynomial.ext;intro i
 rcases Nat.even_or_odd i with ⟨i,rfl⟩|⟨i,rfl⟩
 ·rw[←two_mul]
  apply Polynomial.ext;intro j
  by_cases e:i<M ∧ j<N
  ·exact congrFun (congrFun s ⟨i,e.1⟩) ⟨j,e.2⟩
  have u (p:B) (h:∀k,p.coeff k≠0→k<2*M∧(p.coeff k).natDegree<N):
    (p.coeff (2*i)).coeff j=0:=by
   by_contra hn
   have g:=le_natDegree_of_ne_zero hn
   have l:=h (2*i) (by intro he;rw[he,coeff_zero] at hn;exact hn rfl)
   omega
  rw[u p hp,u q hq]
 ·have u (p:B) (h:derivative p=0):p.coeff (2*i+1)=0:=by
   have t:=coeff_derivative p (2*i)
   rw[h,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero (R:=A)),zero_mul,zero_add,mul_one] at t
   exact t.symm
  rw[u p dp,u q dq]
end
end ProximityPrize.SubmissionBinaryLower.Outer72
