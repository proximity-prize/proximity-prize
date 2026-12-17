import ProximityPrize.SubmissionLower.Proof05Accounting
/-! An outside point cannot lie on a factor of the head. All other
point factors can be put in a single delay inequality with the head
itself to decrease the budget for exceptional deletions. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
namespace Koala6979.Solve12
noncomputable section
open Finset
open Join03
open Part28 (mass supportSize)
open K1_13 (Row)
open P1 (K)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical
variable {w:Word} {s:Messages} {Γ:Finset K} {R:Row 4} {U S:Finset Jets}

def units97 (n:ℕ):ℕ:=
  ((81*101794^5)/(10*131^3)-n*(mass-14*supportSize))/(mass-89*supportSize)

def refund97 (n:ℕ):ℕ:=
  1500000000000000*114/63 - 1500000000000000*units97 n/63

theorem joint97 (H:Head w) (hp:Point Γ s R) (hs:RadicalFactors (Part21.generic R) S)
    (sub:U⊆S) (miss:∀ f∈U,¬ f ∣ H.product) :
    (∑ f∈U,Proof05.deletionCap w f) + refund97 (ν H.product) ≤ Part27.delBudget:=by
  let c:=H.product
  have nc:c∉U:=fun hc=>miss c hc (dvd_refl _)
  let d:Jets→ℕ:=fun f=>if f=c then 14 else delay w f
  have hnon:∀ f∈insert c U,f≠0:=by
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact H.ne
    exact (hs.1 f (sub hf)).ne_zero
  have hrel:∀ f∈insert c U,∀ g∈insert c U,f≠g → IsRelPrime f g:=by
    intro f hf g hg hne
    rcases mem_insert.mp hf with h|hf
    · subst f
      have hgu: g∈U:=(mem_insert.mp hg).resolve_left (Ne.symm hne)
      exact ((hs.1 g (sub hgu)).isRelPrime_iff_not_dvd.mpr (miss g hgu)).symm
    rcases mem_insert.mp hg with h|hg
    · subst g
      exact (hs.1 f (sub hf)).isRelPrime_iff_not_dvd.mpr (miss f hf)
    exact hs.2.1 _ (sub hf) _ (sub hg) hne
  have hdelay:∀ f∈insert c U,DelayLE w f (d f):=by
    intro f _
    unfold d
    split
    · rename_i h; subst f; exact H.early
    exact delay_spec w f
  have hm:=delay_budget (w:=w) (insert c U) d hnon hrel hdelay
  unfold Part28.DelayBudget at hm
  rw [sum_insert nc,show d c=14 from if_pos rfl] at hm
  let V:=U.filter (fun f=>delay w f≤89)
  have vs:V⊆U:=filter_subset _ _
  have cost:(∑ f∈V,Part27.adjust95 (ν f) (delay w f)) ≤ units97 (ν c):=by
    unfold units97
    apply (Nat.le_div_iff_mul_le (by decide : 0 < mass-89*supportSize)).mpr
    apply Nat.le_sub_of_add_le'
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10*131^3)).mpr
    rw [mul_comm _ (10*131^3)]
    refine le_trans ?_ hm
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset vs (f:=fun f=>ν f*(mass-d f*supportSize)))
    apply sum_le_sum
    intro f hf
    have hne:f≠c:=fun he=>nc (he ▸ vs hf)
    rw [show d f = delay w f from if_neg hne]
    exact Part27.adjust95_bound _ (mem_filter.mp hf).2
  have base:(∑ f∈U,Proof05.baseCap f) ≤ 15134706942148760:=by
    obtain ⟨hb,hj⟩:=Proof05.factor_caps hp hs
    have hu:=(sum_le_sum_of_subset sub (f:=fun f=>(shape4 f).b)).trans hb
    have hv:=(sum_le_sum_of_subset sub (f:=fun f=>(shape4 f).j)).trans hj
    have h:=sum_le_sum (s:=U) fun f _=>Proof05.base_rate f
    rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_sum] at h
    have part:=Nat.mul_le_mul_left 286230000000000 (Nat.add_le_add hu (Nat.mul_le_mul_left 36 hv))
    change _ ≤ 286230000000000*(386+36*167)/121
    exact (Nat.le_div_iff_mul_le (by decide : 0<121)).mpr (by rw [Nat.mul_comm]; exact h.trans part)
  have extra:(∑ f∈V,Proof05.plus95 w f) ≤ 1500000000000000*units97 (ν c)/63:=by
    apply (Nat.le_div_iff_mul_le (by decide : 0<63)).mpr
    refine le_trans ?_ (Nat.mul_le_mul_left _ cost)
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun f _=>Nat.div_mul_le_self _ _
  have bill:(∑ f∈U,Proof05.deletionCap w f)=
      (∑ f∈U,Proof05.baseCap f)+(∑ f∈V,Proof05.plus95 w f):=by
    simp only [Proof05.deletionCap,V,sum_filter,sum_add_distrib]
  rw [bill]
  have low:units97 (ν c) ≤ 114:=by
    unfold units97
    exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (by decide)
  have he:(1500000000000000*units97 (ν c))/63 ≤ 2714285714285714:=
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ low)).trans (by decide)
  change _ + refund97 (ν c) ≤ 17862973120818575
  unfold refund97
  omega
end
end Koala6979.Solve12
