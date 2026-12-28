import ProximityPrize.SubmissionLower.Sky049
import ProximityPrize.SubmissionLower.RevisedSky066
import ProximityPrize.SubmissionLower.Sky056
import ProximityPrize.SubmissionLower.RevisedSky083
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedScreen
set_option autoImplicit false
/- QuoinMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit (p : ℚ) :=
  if p ≤ μ then ρ*(p-μ) else if p ≤ Λ then ρ*(p-μ)/(1-p) else p-μ
def debit (p : ℚ) := η₀ * max (p - Λ) 0
def loss (p : ℚ) := max (μ-p) 0
theorem average {p : ℚ} (hl : 0 ≤ p) (hp : p ≤ 1) :
    ρ*(p-μ) ≤ (1-p)*credit p + p*debit p := by
  unfold credit debit
  split_ifs with h h'
  · rw [max_eq_right (by linarith : p-Λ ≤ 0)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : p-Λ ≤ 0),mul_div_cancel₀ _ (by linarith : 1-p ≠ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ p-Λ)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-Λ) (by linarith : 0 ≤ η₀*p-(p-μ))]
theorem credit_low {p : ℚ} (h : p ≤ μ) : credit p = -ρ * loss p := by
  rw [credit,ite_eq_left h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
  ring
theorem credit_bound (p : ℚ) : credit p ≤ p-μ+Λ*loss p := by
  by_cases h : p ≤ μ
  · rw [credit_low h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
    linarith
  rw [loss,max_eq_right (by linarith : μ-p ≤ 0),mul_zero,add_zero,credit,ite_eq_right h]
  split_ifs with h'
  · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-μ) (by linarith : 0 ≤ Λ-p)]
  · exact le_rfl
theorem credit_l {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : p ≤ t) :
    (1-t)*credit p ≤ ρ*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t)
      (by linarith : ρ*(p-μ) ≤ 0)
    linarith
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    linarith
  · linarith
theorem credit_r {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : t ≤ p) :
    (1-t)*credit p ≤ α₀*(p-μ)-(Λ-μ)*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have : p = μ := by linarith
    have : t = μ := by linarith
    subst p t
    norm_num
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Λ-p) (by linarith : 0 ≤ p-t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t-μ) (by linarith : 0 ≤ p-Λ)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 801/10000)
    (hl : 0 ≤ l) (hl' : l ≤ 156/1000)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-450/N₀)^2+ε₀) :
    r+u < 404/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 156/1000)
    (hv : (136981/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+203/1000*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 801/10000) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((136981/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+203/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (136981/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def frac (s : Finset ι) : ℚ := s.card / N₀
def part (s : Finset ι) (f : ι → ℚ) : ℚ := (∑ i ∈ s, f i) / N₀
theorem frac_nonneg (s : Finset ι) : 0 ≤ frac s := by unfold frac; positivity
theorem frac_sdiff (h : s ⊆ b) : frac (b \ s) = frac b - frac s := by
  unfold frac
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff (h : s ⊆ b) (f : ι → ℚ) : part (b \ s) f = part b f - part s f := by
  unfold part
  rw [sum_sdiff_eq_sub h,sub_div]
theorem part_const (s : Finset ι) (q : ℚ) : part s (fun _ => q) = frac s * q := by
  unfold part frac
  rw [sum_const,nsmul_eq_mul]
  ring
theorem part_add (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i + g i) = part s f + part s g := by
  unfold part
  rw [sum_add_distrib,add_div]
theorem part_sub (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i - g i) = part s f - part s g := by
  unfold part
  rw [sum_sub_distrib,sub_div]
theorem part_mul (s : Finset ι) (q : ℚ) (f : ι → ℚ) :
    part s (fun i => q * f i) = q * part s f := by
  unfold part
  rw [← mul_sum,mul_div_assoc]
theorem part_mono (h : ∀ i ∈ s, f i ≤ g i) : part s f ≤ part s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset (h : s ⊆ b) (hf : ∀ i ∈ b, 0 ≤ f i) : part s f ≤ part b f :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _ => hf i hi) (by norm_num)
theorem part_pos (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ part s f :=
  div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr (h : ∀ i ∈ s, f i = g i) : part s f = part s g := by
  unfold part
  rw [sum_congr rfl h]
theorem pick_bottom (p : ι → ℚ) {k : ℕ} (hk : 0 < k) (h : k ≤ b.card) :
    ∃ s ⊆ b, s.card = k ∧ ∃ t : ℚ, (∀ i ∈ s, p i ≤ t) ∧ (∀ i ∈ b \ s, t ≤ p i) := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image (b.powersetCard k) (fun r => ∑ i ∈ r, p i)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hs,hk'⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p (card_pos.mp (by omega))
  refine ⟨s,hs,hk',p j,hmax,fun i hi => ?_⟩
  obtain ⟨hib,his⟩ := mem_sdiff.mp hi
  have hi' : i ∉ s.erase j := fun ht => his (mem_of_mem_erase ht)
  have ht : insert i (s.erase j) ∈ b.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
    rw [card_insert_of_notMem hi',card_erase_of_mem hj]
    omega
  specialize hmin _ ht
  rw [sum_insert hi'] at hmin
  linarith [sum_erase_add s p hj]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 229/1000) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 156/1000 ∧ η₀ * part b f ≤ part s f := by
  by_cases hb : b.card = 0
  · rw [card_eq_zero.mp hb] at *
    exact ⟨∅,Subset.rfl,by norm_num [frac],by simp [part]⟩
  let k := (681*b.card + 999)/1000
  have hk : 0 < k := by unfold k; omega
  obtain ⟨s,hs,hc,t,hs',ho'⟩ := pick_bottom (fun i => -f i) hk (b := b) (by unfold k; omega)
  have hs1 : 681*b.card ≤ 1000*s.card := by unfold k at hc; omega
  have hs2 : 1000*s.card ≤ 681*b.card + 999 := by unfold k at hc; omega
  have hs3 : 681*(b.card : ℚ) ≤ 1000*s.card := by exact_mod_cast hs1
  have hs4 : 1000*(s.card : ℚ) ≤ 681*b.card + 999 := by exact_mod_cast hs2
  have hq : η₀ * frac b ≤ frac s := by unfold frac; linarith
  refine ⟨s,hs,by unfold frac at *; linarith,?_⟩
  let r := max (-t) 0
  have h1 : part s (fun _ => r) ≤ part s f := part_mono fun i hi =>
    max_le (by linarith [hs' i hi]) (hf i (hs hi))
  have h2 : part (b \ s) f ≤ part (b \ s) (fun _ => r) := part_mono fun i hi =>
    le_max_of_le_left (by linarith [ho' i hi])
  rw [part_const] at h1
  rw [part_const,part_sdiff hs,frac_sdiff hs] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _ : 0 ≤ r)]
def hot (p : ι → ℚ) (b : Finset ι) := b.filter fun i => Λ < p i
theorem remove_hot (h : frac (hot p b) ≤ 229/1000) :
    ∃ s ⊆ b, frac s ≤ 156/1000 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
  let f (i : ι) := p i - Λ
  have hh : ∀ i ∈ hot p b, 0 ≤ f i :=
    fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le
  obtain ⟨s,hs,hs',hf⟩ := pick_top h hh
  refine ⟨s,hs.trans (filter_subset _ _),hs',?_⟩
  have he : part (hot p b) f = part b (fun i => max (p i-Λ) 0) := by
    unfold part hot f
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs with h'
    · exact (max_eq_left (by linarith : 0 ≤ p i - Λ)).symm
    · exact (max_eq_right (by linarith : p i - Λ ≤ 0)).symm
  rw [he] at hf
  unfold f at hf
  rw [part_sub,part_const] at hf
  unfold debit
  rw [part_mul]
  linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (136981/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 801/10000) (hy : 0 ≤ y) (hr' : r < 404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 156/1000) :
    part b (fun i => credit (p i)) ≤ r+203/1000*x := by
  let L i := loss (p i)
  let C i := credit (p i)
  have h1 : part s (fun _ => μ-t) ≤ part s L :=
    part_mono fun i hi => le_max_of_le_left (by linarith [hl i hi])
  have h2 : part (b \ s) L ≤ part (b \ s) (fun _ => μ-t) :=
    part_mono fun i hi => max_le (by linarith [hh i hi]) (by linarith)
  rw [part_const,hc] at h1
  rw [part_const,ho] at h2
  have he : part s C = part s (fun i => -ρ * L i) :=
    part_congr fun i hi => credit_low ((hl i hi).trans ht)
  rw [part_mul] at he
  have hg : part (b \ s) C ≤ part (b \ s) (fun i => p i-μ+Λ*L i) :=
    part_mono fun i _ => credit_bound _
  rw [part_add,hr,part_mul,part_sdiff hs C] at hg
  apply extra_low (a := part b L) (v := part (b \ s) L) hx
    (part_pos fun _ _ => le_max_right _ _) ha
  · linarith only [part_sdiff hs L, h2,mul_le_mul_of_nonneg_left h1
      (by linarith : 0 ≤ γ₀+x),congrArg (fun q => (γ₀+x)*q) (part_sdiff hs L)]
  · change part b C ≤ _
    linarith only [he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit (ht : μ ≤ t) :
    part b (fun i => credit (p i)) ≤ r+203/1000*x := by
  have hm : part (b \ s) (fun _ => t-μ) ≤ part (b \ s) (fun i => p i-μ) :=
    part_mono fun i hi => sub_le_sub (hh i hi) le_rfl
  rw [part_const,ho,hr] at hm
  have h := threshold_small hx hy hr' hm
  have h1 : part s (fun i => (1-t)*credit (p i)) ≤ part s (fun _ => ρ*(t-μ)) :=
    part_mono fun i hi => credit_l ht h (hl i hi)
  have h2 : part (b \ s) (fun i => (1-t)*credit (p i)) ≤
      part (b \ s) (fun i => α₀*(p i-μ)-(Λ-μ)*(t-μ)) :=
    part_mono fun i hi => credit_r ht h (hh i hi)
  rw [part_mul,part_const,hc] at h1
  rw [part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
  apply extra_high hx hx' hy hr' ht hm
  linarith only [h1,h2]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 136981 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-450/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178353 ≤ b.card) (hmax : b.card ≤ 199337)
    (ha : part w (fun i => loss (p i)) ≤ 156/1000)
    (hh : frac (hot p w) ≤ 229/1000)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 136981) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (136981/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178353 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 801/10000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 199337 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 156/1000)
      (u : ℚ) (hu : Λ*frac d+u ≤ part d p) :
      r+u < 404/1000*x-y+2*κ₀*frac d*x := by
    have hm := htest s hs hs' _ (sdiff_subset (t := d))
    rw [frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
    rw [part_sdiff hs] at hr
    apply test_bound hx hx' (frac_nonneg _) hd'
    rw [show μ-x = frac (w \ b) by unfold x; ring, show μ-y = part w p by unfold y; ring]
    linarith only [hm,hr,hu]
  have hr' : r < 404/1000*x-y := by
    have hr0 := he ∅ (empty_subset _) (by norm_num [frac]) 0 (by simp [part,frac])
    simpa [frac] using hr0
  have hc' : part b (fun i => credit (p i)) ≤ r+203/1000*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 229/1000 := by
    apply le_trans _ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨d,hd,hd',hu⟩ := remove_hot hhot
  have hr2 := he d hd hd' _ hu
  change part b _ + part (w \ b) _ < Λ*x-y
  linarith only [hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 47888/100000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-47888/100000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 47888/100000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 156/1000 ∧ frac (hot p w) ≤ 229/1000 := by
  constructor
  · have h : part w (fun i => (8/10)*loss (p i)) ≤ part w (fun i => (p i-(μ+1/5))^2) := by
      apply part_mono
      intro i _
      unfold loss
      rcases le_total 0 (μ-p i) with hi|hi
      · rw [max_eq_left hi]
        linarith only [sq_nonneg (p i - μ + 1/5)]
      · rw [max_eq_right hi,mul_zero]
        exact sq_nonneg _
    rw [part_mul] at h
    linarith only [hy,h,second hw h2 (μ+1/5)]
  · have h : part (hot p w) (fun _ => (Λ-21/100)^2) ≤ part w (fun i => (p i-21/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (21/100)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/20000
  mass : ∑ z ∈ c, wt z = 1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const (a : ℚ) : d.expect (fun _ => a) = a := by
  rw [expect,← sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
  simp only [expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
  simp only [expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
  rw [expect,expect,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem mono (h : ∀ z ∈ c, f z ≤ g z) : d.expect f ≤ d.expect g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict (h : ∀ z ∈ c, f z < g z) : d.expect f < d.expect g := by
  have he : ∃ z ∈ c, 0 < d.wt z := by
    by_contra! hn
    have : (∑ z ∈ c, d.wt z) ≤ 0 := sum_nonpos hn
    linarith [d.mass]
  obtain ⟨z,hz,hp⟩ := he
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
    ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
    d.expect (fun z => part s (F z)) = part s (fun i => d.expect (fun z => F z i)) := by
  unfold part expect
  simp only [div_eq_mul_inv,←mul_assoc,mul_sum]
  rw [←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss (i : ι) := d.expect (fun z => if i ∈ b z then 0 else 1)
theorem domain (i : ι) : 0 ≤ d.miss b i ∧ d.miss b i ≤ 1 := by
  unfold miss
  constructor
  · conv_lhs => rw [← d.const 0]
    apply d.mono
    intro z _
    split <;> simp
  · conv_rhs => rw [← d.const 1]
    apply d.mono
    intro z _
    split <;> simp
theorem missing (s : Finset ι) (f : ι → ℚ) :
    d.expect (fun z => part (s \ b z) f) = part s (fun i => d.miss b i * f i) := by
  let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
  have he (z : «Z») : part (s \ b z) f = part s (F z) := by
    have he' : s \ b z = s.filter (fun i => i ∉ b z) := by ext; simp
    unfold part F
    rw [he',sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b z <;> simp [h]
  simp_rw [he]
  rw [d.exchange]
  apply part_congr
  intro i _
  unfold F miss
  rw [d.mul,mul_comm]
theorem count (s : Finset ι) :
    d.expect (fun z => frac (s \ b z)) = part s (d.miss b) := by
  simpa only [part_const,mul_one] using d.missing b s (fun _ => 1)
theorem hitting (s : Finset ι) (h : ∀ z ∈ c, b z ⊆ s) (f : ι → ℚ) :
    d.expect (fun z => part (b z) f) = part s (fun i => (1-d.miss b i)*f i) := by
  have he : d.expect (fun z => part (b z) f) =
      d.expect (fun z => part s f-part (s \ b z) f) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [part_sdiff (h i hi)]
    ring
  rw [he,d.sub,d.const,d.missing,←part_sub]
  apply part_congr
  intro i _
  ring
end Law
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178353 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 199337
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 136531
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83791 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83791 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    47888/100000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (125613/262144)-(if y = z then (125613/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 125613 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (125613 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (125613/262144) else 0) = d.wt z * ((125613/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 47888/100000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 47888/100000) ≤
      d.expect (fun z => frac (w \ b z)+part (b z) (d.miss b)) :=
    d.mono fun _ hz => h.row d hz
  rw [d.const,d.add,d.count,d.hitting b w h.contained,← part_add] at he
  apply he.trans
  apply part_mono
  intro i _
  exact le_of_eq (by ring)
end Codes
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible (h : Codes c w b) (d : Law c) (test : ∀ z ∈ c, Pass w (b z) (d.miss b)) : False := by
  obtain ⟨ha,hh⟩ := moments h.size (h.mean d) (h.union_bound d)
  have he : d.expect (fun z => score w (b z) (d.miss b)) <
      d.expect (fun z => Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))) :=
    d.strict fun z hz => label_bound h.size (h.contained z hz) (h.many z hz)
      (h.few z hz) ha hh (h.mean d) (test z hz)
  unfold score at he
  rw [d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
    d.count,←part_add] at he
  have hl : part w (fun i => ρ*(d.miss b i-μ)) ≤
      part w (fun i => (1-d.miss b i)*credit (d.miss b i) + d.miss b i*debit (d.miss b i)) :=
    part_mono fun i _ => average (d.domain b i).1 (d.domain b i).2
  rw [part_mul,part_sub,part_const,show frac w = 1 by norm_num [frac,h.size]] at hl
  linarith only [he,hl]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83791 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178353 / 262144 : ℚ)
local notation "γ₀" => (178353 / 262144 - 136981 / 262144 : ℚ)
local notation "κ₀" => (49897 / 100000 : ℚ)
local notation "η₀" => (178353 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 136981 ≤ T.card → (T \ b z).card = e →
      d.expect (fun y => ((e - (T \ b y).card : ℕ) : ℚ))/N₀ ≤ κ₀ * ((e : ℚ)/N₀-450/N₀)^2 + ε₀) :
    False := by
  apply impossible h d
  intro z hz s hs hc m hm
  have hd : Disjoint s m := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hm hj)).2 (hs hi)
  have ht : s ∪ m ⊆ w := union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
  have hm' : (s ∪ m) \ b z = m := by
    ext i
    rw [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi|hi,hh⟩
      · exact (hh (hs hi)).elim
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
  refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw [card_union_of_disjoint hd,hc];omega)
    (by rw [hm']))
  have hu := d.mono (f := fun y => (m.card : ℚ) - ((s ∪ m) \ b y).card)
    (g := fun y => ((m.card - ((s ∪ m) \ b y).card : ℕ) : ℚ)) (by
      intro y _
      by_cases hi : ((s ∪ m) \ b y).card ≤ m.card
      · rw [Nat.cast_sub hi]
      · exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
  rw [d.sub,d.const] at hu
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  have he' := d.count b (s ∪ m)
  unfold frac at he'
  simp only [div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
  have hpart : part (s ∪ m) (d.miss b) = part s (d.miss b) + part m (d.miss b) := by
    unfold part
    rw [sum_union hd,add_div]
  rw [sub_div,←hpart,←he']
  unfold frac
  exact le_of_eq (by ring)
end Koala73.Quoin72
end
end

/- QuoinForce71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72
namespace Weights
variable (W : Weights c j w P L)
def law_quoin72 (hp : 0 < W.total) (ha : ∀ z ∈ c, 20000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_quoin72 (hp : 0 < W.total) (ha : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_quoin72 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_quoin72 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 83791) (ht : 262689*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 450)*n)+1) :
    u/262144 ≤ 49897/100000 * ((q : ℚ)/262144-450/262144)^2 + 1/81000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 450)*n) ≤ 4*(83791*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 450)*(n : ℚ)) ≤
      4*(83791*(10*(a : ℚ)))+ ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ)*(2*a) := by exact_mod_cast hh
  have lower : ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ) ≤ ((q:ℚ)-450)^2 := by
    rcases le_total q 450 with h|h
    · rw [min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
      exact sq_nonneg _
    · rw [min_eq_right h,Nat.cast_sub h,pow_two]
      norm_num
  have lm := mul_le_mul_of_nonneg_right lower (by positivity : (0:ℚ) ≤ 2*a)
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg ((q : ℚ)-450))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_quoin72 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 262689*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136531 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136531, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin72 hp ha'
  apply Quoin72.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
  have hq : e ≤ 83791 := by
    have hsmall : T \ A z ⊆ S \ A z := by
      intro x hx
      exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hbound := card_le_card hsmall
    rw [he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
    have hmany := h.many z hz
    omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_quoin72 ha hm hn hq htot hd (W.expect_cut_quoin72 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end

/- QuoinScreen72 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 136531)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 136531 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 136531) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 199337 := by
  by_cases h : ∃ y ∈ t, 199337 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (136531+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def slot71 (l : ℕ) : Slots71 := some ⟨min l 136531,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
end Koala73.Slices.Orbit.QuoinScreen72
end
end
end AgMerge_RevisedScreen

section AgMerge_RevisedRuling
set_option autoImplicit false
/- IrisRulingScreen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen72
def Agreement (g : Decoders) (s : K) (t : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (U V : Polynomial K) (F : Decoders) (a : ℕ),
    Chord r g t U V F a s ∧ (∀ z ∈ t, 178353 ≤ (marks r (g z)).card) ∧
    a + h = U.natDegree
def embed : Polynomial K →+* Ω :=
  (algebraMap BaseField Ω).comp ((algebraMap (Polynomial K1_14.L) BaseField).comp
    (Polynomial.mapRingHom (algebraMap K K1_14.L)))
theorem embed_injective : Function.Injective embed :=
  (algebraMap BaseField Ω).injective.comp ((IsFractionRing.injective _ _).comp
    (Polynomial.map_injective _ (algebraMap K K1_14.L).injective))
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
abbrev embedK : K →+* Ω := embed.comp Polynomial.C
def offset (i : I) : Ω := embedK (P1.node i) - embed Polynomial.X
theorem offset_inj : Function.Injective offset :=
  fun _ _ he ↦ P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem offset_ne (i : I) : offset i ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ Polynomial.X_ne_C _ (embed_injective h.symm))
def Reads (x : K → σ → Ω) (g : Decoders) (u : Finset K)
    (B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) (d : ℕ) :=
  ∀ z ∈ u, ∀ l ≤ d, eval (x z) (G l) = eval (x z) B ^ l * embed (Polynomial.hasseDeriv l (g z))
theorem Reads.test (q : Reads x g u B G d) (hz : z ∈ u) (hd : (g z).natDegree ≤ d) (i : I) :
    eval (x z) (tests d offset (embedK ∘ r) B G i) =
      eval (x z) B ^ d * embedK (Polynomial.eval (P1.node i) (g z) - r i) := by
  have hh := congrArg embed (read_taylor (g z) (P1.node i) d hd)
  simp only [map_sum,map_mul,map_pow,map_sub] at hh
  rw [tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
  congr 1
  · change _ = _ * embed _
    rw [hh,Finset.mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hj := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [map_mul,eval_C,map_mul,map_pow,q z hz l hj,←mul_assoc _ _ (embed _)]
    let b := eval (x z) B
    have ht : b^(d-l)*b^l = b^d := by rw [←pow_add,Nat.sub_add_cancel hj]
    rw [ht]
    unfold offset embedK
    simp only [RingHom.comp_apply]
    ring
  · rw [mul_comm]
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ}
theorem Reads.screen (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136531, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 262700 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136531 := by omega
  obtain ⟨y,hy⟩ := except_one71 H.toPacket hcap
  let c := u.filter fun z => z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have h : Koala73.Quoin72.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (mem_filter.mp hz).2,
      fun z hz z' hz' hne => pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v 10 (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  let D := W.trim hu
  have ht : 262689*(↑(1 : ℕ) : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) (hv y) (hL y) (by
      intro z hz hu'
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,hne⟩)
      rw [map_sub,eval_X,eval_C,hzy,sub_self])
    change W.total - ((↑(10 : ℕ) : ℚ)+1) ≤ D.total at hq
    norm_num at hq ⊢
    linarith only [hw,hq]
  have ha (z : K) (hz : z ∈ c) : 20000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    norm_num at he ht
    linarith only [he,ht]
  refine D.contradiction_quoin72 h (by decide) (by decide) (by decide) ht ha
    offset (embedK ∘ r) offset_inj (fun i _ => offset_ne i)
    (fun z hz => hb _ (hu hz)) (fun q hq z hz => hon _ hq _ (hu hz)) ?_ hB hG
  intro z hz i _
  rw [hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
    map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingTariff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen72
variable {g : Decoders} {t u : Finset K} {h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B U : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ} {μ : K → ℚ} {b : ℚ}
def Allowance (u : Finset K) (x : K → σ → Ω) (v : σ → ℕ) (P : Ideal (MvPolynomial σ Ω))
    (μ : K → ℚ) (b : ℚ) : Prop :=
  ∀ {f : MvPolynomial σ Ω} {n : ℕ}, f ∉ P → WeightCap v n f →
    ∀ t : K → ℕ, (∀ z ∈ u, t z ≤ 262144) → (∀ z ∈ u, f ∈ thick (x z) (t z)) →
      4 * (∑ z ∈ u, μ z*t z) ≤ (n : ℚ)*b
theorem Reads.tariff (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136531, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65675*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 262700/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65675*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screen hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (262700:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 262700 = ∑ z ∈ u, 262700/M*μ z
  rw [← Finset.mul_sum]
  exact (div_mul_cancel₀ _ hM.ne').symm
abbrev Sensors := Option Slots71
def ticket : Sensors → ℕ
  | none => 4
  | some i => width71 10 2 i
def inputs (U B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) : Sensors → MvPolynomial σ Ω
  | none => U
  | some none => B
  | some (some i) => G i.val
theorem input_slot {l : ℕ} (hl : l ≤ 136531) :
    inputs U B G (some (slot71 l)) = G l := by
  simp only [slot71,inputs,min_eq_left hl]
theorem Reads.recover (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65675*b := by
  refine Reads.tariff (B := MvPolynomial.X (some none)) (G := fun l => MvPolynomial.X (some (slot71 l)))
    hg hd hs ?_ ?_ (WeightCap.var (w := ticket) (some none))
    (fun l _ => (WeightCap.var (w := ticket) _).mono (price_slot71 10 2 l)) ?_
    none (by decide) ?_ hm hn ha
  · intro z hz l hl
    simp only [eval_X,input_slot hl]
    exact hc z hz _ hl
  · intro z hz
    rw [eval_X]
    exact hb z hz
  · intro f hf z hz
    rw [← mapped_eval (F := inputs U B G) (x := x z) (fun _ => rfl),←aeval_eq_eval]
    exact hon z hz _ hf
  · intro z he
    rw [Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
    exact hv _ he
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingLadder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {n h : ℕ} {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω} {t u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)} {s : K} {g : Decoders}
def Fits (D : Submodule Ω A) (U B : A) (G : ℕ → A) : Prop :=
  ∀ {f : MvPolynomial Sensors Ω} {k : ℕ}, WeightCap ticket k f →
    (aeval (R:=Ω) (inputs U B G) f)^4 ∈ D^k
structure Ladder (P : Ideal A) (D : Submodule Ω A) (B : A) (G : ℕ → A) : Prop where
  good : Good D
  moves : ∀ J : Ideal A, J.IsPrime → P ≤ J → 0 < dim J →
    ∃ U : A, (∀ y : Ω, U - C y ∉ J) ∧ Fits D U B G
theorem thick_four {f : A} {y : σ → Ω} (h : f ∈ thick y n) : f^4 ∈ thick y (4*n) := by
  rw [thick_eq_pow,mul_comm,pow_mul,←thick_eq_pow]
  exact Ideal.pow_mem_pow h _
theorem Ladder.mass_bound (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65675^n * mixed J (List.replicate n D) := by
  induction n generalizing J u with
  | zero =>
    rw [pow_zero,one_mul,List.replicate_zero]
    exact mass_zero hp hdim hi
  | succ n ih =>
    obtain ⟨U,hv,hfit⟩ := q.moves J hp hle (by omega)
    let m z := (probe (x z)).mass (n+1) J
    let v := u.filter (fun z => x z ∈ zeroLocus Ω J)
    have hu : v ⊆ u := filter_subset _ _
    have hon : ∀ z ∈ v, x z ∈ zeroLocus Ω J := fun _ hz => (mem_filter.mp hz).2
    have he : mass x u (n+1) J = ∑ z ∈ v, m z := by
      symm
      refine Finset.sum_subset hu ?_
      intro z hz hn
      exact probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    have hm : ∀ z ∈ v, 0 ≤ m z := fun _ _ => JetTest.nonneg _ hdim.le
    have hl : ProperList (List.replicate n D) := ProperList.replicate q.good n
    have hpos : 0 ≤ 65675^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136531 := fun z hz => hc z (hu hz)
    rw [he,List.replicate_succ,pow_succ',mul_assoc]
    refine hc'.recover hg hd (hu.trans hs) (fun z hz => hb z (hu hz)) hon hv hm hpos ?_
    intro f k hf hf' τ _ hτ
    let a := aeval (R:=Ω) (inputs U B G) f
    have ha : a ∉ J := hf
    have ha' : a^4 ∉ J := fun h => ha (hp.mem_of_pow_mem 4 h)
    have hτ' : ∀ z ∈ v, a^4 ∈ thick (x z) (4*τ z) :=
      fun z hz => thick_four (mapped_thick (F:=inputs U B G) (fun _ => rfl) (hτ z hz))
    have H := mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
      (fun J' hp' hj' hd' => ih (u:=v) (J:=J') (hu.trans hs) hc'
        (fun z hz => hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
      (by positivity) (fun z => 4*τ z) hτ'
    refine le_trans (le_of_eq ?_) H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [m];push_cast;ring
theorem Ladder.total (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65675^n * mixed J (List.replicate n D) := by
  refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n J := Finset.sum_le_sum (fun z hz => probe_lower hp hdim (hon z hz))
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open scoped Classical
variable {σ ι α : Type}
local notation "A" => MvPolynomial σ Ω
variable {P : Ideal (MvPolynomial σ Ω)} {B U f q : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {c : Ω} {d w i j k : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
def spanCost : Sensors → ℕ
  | none => 2
  | some none => 1
  | some (some i) => 5+i.val
theorem ticket_eq (i : Sensors) : ticket i = 2*spanCost i := by
  rcases i with _|(_|i)
  · rfl
  · rfl
  · simp only [ticket,Koala73.Slices.Orbit.QuoinScreen72.width71,spanCost];omega
variable [Fintype σ]
theorem fits_box (hw : w ≤ d) (hU : U ∈ tile E d w a 2)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136531, G l ∈ tile E d w a (5+l)) :
    Fits (tile E d w a 2) U B G := by
  have hh : ∀ i, inputs U B G i ∈ tile E d w a (spanCost i) := by
    rintro (_|(_|i))
    · exact hU
    · exact hB
    · exact hG i.val (Nat.le_of_lt_succ i.isLt)
  intro f k hf
  have hs := tile_subst ticket_eq hh (hf.pow 2)
  rw [map_pow] at hs
  have ht := tile_mul hs hs
  rw [← pow_add] at ht
  rw [tile,box_power_eq E (Nat.mul_le_mul_left 2 hw)]
  simp only [tile,add_mul] at ht
  simpa only [←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end Iris71.Geo.Ruling.Tuned
end
end
end AgMerge_RevisedRuling

section AgMerge_RevisedCheap
set_option autoImplicit false
/- AtlasQuillSeries71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (chain)
def den (M : Raw) := M ^ 2
def force (M N : Raw) := M * N
def loss (M N : Raw) := 2*(M*pderivX M -
  N * pderiv 0 M)
def turn (M N F : Raw) := den M * pderivX F - force M N * pderiv 0 F
def num (M N : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn M N (num M N i) - (i:Raw)*loss M N*num M N i)
theorem regular (M N : Raw) : turn M N (den M) = den M * loss M N := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0) (F : Raw) :
    eval x (turn M N F) = eval x (den M)*dX (eval x F) := by
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem succ_ne (h : i+1 ≤ 136531) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0)
    (hy : x 0 = ι y) (hb : eval x (den M) ≠ 0) (hi : i ≤ 136531) :
    eval x (num M N i) = eval x (den M) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss M N) = dX (eval x (den M)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (u_bound x_bound pair_bound)
variable {d : ℕ} {a : Fin 2 → ℕ}
theorem den_bound (h : Bound M d 0 a) :
    Bound (den M) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound h h
theorem loss_bound (h : Bound M d 0 a) (k : Bound N d 0 a) :
    Bound (loss M N) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound h (x_bound h)).sub
    (pair_bound k (u_bound h))).two_mul
theorem num_bound (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num M N n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force M N) (2*d) 0 (fun i => 2*a i) :=
      pair_bound h k
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound M d 0 a) :
    includeRaw (den M) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num M N n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h k hd n)
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good coord_moves panel_coord pair short short_zero short_eval)
variable {d a : ℕ}
variable {U B : R} {G : ℕ → R}
theorem descend_fit (q : Fits (tile slots (2*d) 0
    (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2) U B G) :
    Fits (panel d a) (down U) (down B) (fun i => down (G i)) := by
  intro f k hf
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : down.comp (aeval (R:=Ω) (inputs U B G)) =
      aeval (R:=Ω) (inputs (down U) (down B) (fun i => down (G i))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases i with _|(_|i) <;> rfl
  change _ ∈ (D.map down.toLinearMap)^k
  rw [←he,AlgHom.comp_apply,←Submodule.map_pow]
  exact ⟨_,q hf,map_pow down _ _⟩
theorem ladder (h : Bound M d 0 ![a,0]) (k : Bound N d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den M)))
      (fun i => down (includeRaw (num M N i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h k hd i))
theorem senses (hz : ∀ z ∈ Γ, eval (short g s z) N + eval (short g s z) M * dX (short g s z 0) = 0)
    (hb : ∀ z ∈ Γ, eval (Still.pair g s z) (down (includeRaw (den M))) ≠ 0) :
    Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i => down (includeRaw (num M N i))) 136531 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost :
    mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325] ≤ 52000 := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hp := panel_good 5 325
  have hc := cube_good Ω ![4*325,4*5]
  refine (mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
  rw [mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
    (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
  refine (mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
  rw [Radial.mixed_cube]
  norm_num
theorem cost (pk : Agreement g s Γ h) (hh : h ≤ 5460) (hs : Δ ⊆ Γ)
    (hm : Bound M 5 0 ![325,0]) (hn : Bound N 5 0 ![325,0])
    (hz : ∀ z ∈ Δ, eval (short g 0 z) N + eval (short g 0 z) M * dX (short g 0 z 0) = 0)
    (hb : ∀ z ∈ Δ, eval (short g 0 z) M ≠ 0) :
    Δ.card ≤ 224400000000000 := by
  have hd : ∀ z ∈ Δ, eval (Still.pair g 0 z) (down (includeRaw (den M))) ≠ 0 := by
    intro z he
    rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
    exact pow_ne_zero _ (hb z he)
  have h₁ := (ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
    hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
    (by simp) (fun z _ => by simp)
  change (Δ.card:ℚ) ≤ 65675^2 * mixed ⊥ [panel 5 325,panel 5 325] at h₁
  have hu : (Δ.card:ℚ) ≤ 224400000000000 := by linarith only [h₁,panel_cost]
  exact_mod_cast hu
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def bring (G : Law) : Raw :=
  rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw (G : Law) : includeRaw (bring G) = Slope.embed G := by
  rw [bring,includeRaw,map_rename,MvPolynomial.map_map]
  rfl
theorem bring_eval (g : Decoders) (z : K) (G : Law) :
    eval (physicalPoint g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  have h : Slope.moveSeeds 0 = 0 := by
    funext i
    fin_cases i <;> simp [Slope.moveSeeds,Quartz71.seed]
  apply (algebraMap BaseField Ω).injective
  rw [←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
    aeval_eq_eval,eval_map,←eval₂_comp]
  rfl
theorem bring_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (bring G) = degreeOf i G := by
  rw [bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free (G : Law) : degreeOf 2 (bring G) = 0 := by
  unfold bring
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem bring_bound (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) :
    Bound (bring G) 5 0 ![325,0] := by
  apply bound_iff.mpr
  intro e he
  have h₀ : e 0 ≤ 5 := (le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
  have h₁ : e 1 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
  have h₂ : e 2 ≤ 0 := (le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
  have h₃ : e 3 ≤ 325 := (le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
  have h₄ : e 4 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem bring_at (x : Fin 5 → BaseField) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval ![x 0,0,0,x 3,0] (bring G) = eval x (bring G) := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have h := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (h ((bring_degree G 1).trans hv)).elim
  · exact (h (bring_free G)).elim
  · rfl
  · exact (h ((bring_degree G 3).trans hb)).elim
theorem bring_short (g : Decoders) (z : K) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval (short g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  rw [←bring_eval]
  exact bring_at (physicalPoint g 0 z) hv hb
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSlope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def slopeQ (G : Law) := pderiv 1 G
def biasQ (G : Law) := G - v 1 * slopeQ G
theorem slope_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (slopeQ G) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne (hv : degreeOf 1 G = 1) : slopeQ G ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem slope_cap (j : Fin 4) (G : Law) : degreeOf j (slopeQ G) ≤ degreeOf j G :=
  degreeOf_pderiv_le ..
theorem bias_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (biasQ G) = 0 := by
  have he : degreeOf 1 (biasQ G) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
    rw [slope_low hv,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (biasQ G) = 1 by omega)
  rw [slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slopeQ]
theorem bias_cap (hj : j ≠ 1) (G : Law) : degreeOf j (biasQ G) ≤ degreeOf j G := by
  refine (degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_of_ne hj,zero_add]
  exact degreeOf_pderiv_le ..
theorem speed (g : Decoders) (z : K) :
    dX (short g 0 z 0) = Slope.coeffEquiv (Quartz72.point g z 1) := by
  apply (algebraMap BaseField Ω).injective
  have h₁ := congrFun (Slope.embed_at g 0 z) 1
  change point g 0 z 1 = Slope.coeffIn (Quartz72.point g z 1 - 0) at h₁
  rw [sub_zero] at h₁
  change algebraMap BaseField Ω (dX (ι (liftPoly (g z)))) = Slope.coeffIn (Quartz72.point g z 1)
  rw [dX_algebraMap]
  exact h₁
theorem solve (hv : degreeOf 1 G = 1) (hb : degreeOf 3 G = 0)
    (hz : eval (Quartz72.point g z) G = 0) :
    eval (short g 0 z) (bring (biasQ G)) + eval (short g 0 z) (bring (slopeQ G)) *
      dX (short g 0 z 0) = 0 := by
  rw [bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
      ((bias_cap (show (3:Fin 4) ≠ 1 by decide) G).trans hb.le)),
    bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
    speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
  ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem capture (hv : degreeOf 1 G = 1) :
    ∃ H : Law, H ∣ G ∧ Irreducible H ∧ degreeOf 1 H = 1 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hv
  | h₂ c hc =>
    obtain ⟨q,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hc
    rw [he,degreeOf_C] at hv
    contradiction
  | h₃ f q hf hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hf] at hv
    by_cases he : degreeOf 1 q = 1
    · exact ⟨q,dvd_mul_right ..,hq.irreducible,he⟩
    obtain ⟨H,hd,hi,hv⟩ := ih (by omega)
    exact ⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar (q : Input r g Γ B₁ V₁ J a s) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7) (hc : Counts g Δ G) :
    Δ.card ≤ 550000000000 := by
  have he : Quartz72.seedDegree G ≤ 14914945356 := by
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  have ht := q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
  omega
theorem active (q : Input r g Γ B₁ V₁ J a s) (pk : Agreement g s Γ h) (hh : h ≤ 5460)
    (hs : Δ ⊆ Γ) (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 1)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) (hc : Counts g Δ G) :
    Δ.card ≤ 225000000000000 := by
  let A := Δ.filter (fun z => eval (Quartz72.point g z) (slopeQ G) = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) (slopeQ G) = 0)
  have hm : degreeOf 3 (slopeQ G) = 0 := Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
  have ht : A.card ≤ 550000000000 :=
    scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
      ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz => (mem_filter.mp hz).2)
  have hU : U.card ≤ 224400000000000 := by
    refine cost pk hh ((filter_subset ..).trans hs)
      (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
      (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
        (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
      (fun z hz => solve hv hb (hc z (mem_filter.mp hz).1)) ?_
    intro z hz
    rw [bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
    exact (mem_filter.mp hz).2
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
end AgMerge_RevisedCheap

section AgMerge_RevisedQuartzFinish
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/- QuartzQuartic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem pick (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Round.Covered (C₀.facts R) false ∨
      C₀.Exceptional R ∧ Round.Covered (C₀.facts R) true := by
  have hc := C₀.condition R
  by_cases h₀ : Ordinary C₀ R
  · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
  by_cases h₁ : Balanced C₀
  · left
    apply Round.cover_balanced hc
    simpa only [facts,profile,Profile.balanced,Balanced] using h₁
  by_cases h₂ : CubicBound C₀ R
  · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
  by_cases h₃ : SecondBound C₀
  · left
    apply Round.cover_second hc
    simpa only [facts,profile,Profile.second,SecondBound] using h₃
  have ht := ((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
  right
  refine ⟨⟨h₀,h₁,h₂,h₃⟩, Round.cover_thirdBound hc ?_⟩
  simpa only [facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved : Adjust.Approved h E := by
  intro C hs R
  rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (by simp [hb]) hp hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (fun _ => he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.wide_quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 450000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+(degreeOf 2 H+100)) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+30100) :=
  (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz72
end
end
end AgMerge_RevisedQuartzFinish

set_option autoImplicit false
/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
/-- Any nonconstant slope occupies at least one unit of the total degree. -/
theorem slope_degree (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (Quartz72.jet_index he)

theorem quartic_rest (q : Input r g Γ B₁ V₁ J a s)
    (pk : Agreement g s Γ h) (hh : h ≤ 5460) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hx₅ : jetDegree G ≤ 5) (hz₀ : 4 < jetDegree G → degreeOf 3 G = 0)
    (hv : degreeOf 1 G ≤ 1) (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7)
    (hc : Counts g Δ G) (b : ℕ) (hb₀ : 4 ≤ b) (hd : degreeOf 3 G ≤ b) :
    Δ.card ≤ 392000*(Soft.Twist.p*b+30100)+296000000000 := by
  by_cases hl : degreeOf 1 G = 0
  · have hu := scalar q hs hn ((Quartz72.degree0_jetDegree G).trans hx₅) hl ha hb hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  by_cases hg0 : degreeOf 3 G = 0
  · have hu := active q pk hh hs ((Quartz72.degree0_jetDegree G).trans hx₅)
      (show degreeOf 1 G = 1 by omega) ha hg0 hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  have hx : jetDegree G ≤ 4 := le_of_not_gt (fun h => hg0 (hz₀ h))
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb hd
  let A := Δ.filter (fun z => eval (Quartz72.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) W = 0)
  have hA : A.card ≤ 296000000000 := by
    have h₃ := slope_degree H
    have hE : Quartz72.seedDegree W ≤ 14914945356 := by
      unfold Quartz72.seedDegree Soft.Twist.p
      omega
    have h₀ := q.value_small ((filter_subset ..).trans hs) hw
      ((Quartz72.degree0_jetDegree W).trans (show jetDegree W ≤ 3 by omega))
      (by omega) (by unfold Soft.Twist.p;omega) hE (by decide) (by decide)
      (fun _ hz => (mem_filter.mp hz).2) (Γ:=A)
    omega
  have hc' : Counts g U H := by
    intro z hz
    have hz' := hc z (mem_filter.mp hz).1
    rw [map_mul] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (mem_filter.mp hz).2
  have hT : U.card ≤ 392000*(Soft.Twist.p*b+30100) := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · refine (active q pk hh hsub ((Quartz72.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans ?_
      unfold Soft.Twist.p
      omega
    exact q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg) (by omega) hc'
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_narrow (hn : F ≠ 0) (hs : Slim F)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · change Quartz71.jetDegree (offset (moveSeeds w₀) G) ≤ _
    rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  change eval (Quartz71.point g z) (offset (moveSeeds w₀) G) = 0
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end


section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical

def movingFee (F : R) : ℚ :=
  444/100*staticFee slots F + 635/10000*wt (seedF slots 1) F

theorem movingFee_nonneg (F : R) : 0 ≤ movingFee F :=
  add_nonneg (mul_nonneg (by norm_num) (area_pos _ _)) (by positivity)

def fourBill (b : ℕ) := 392000*(Soft.Twist.p*b+30100)+296000000000

structure Available (F : R) (pay loss : ℚ) : Prop where
  nonneg : 0 ≤ pay
  tiny : 617000000000000 ≤ loss
  fourth : (fourBill 4 : ℚ) ≤ pay*(2055/1000)+loss
  fifth : (fourBill 5 : ℚ) ≤ pay*(2373/1000)+loss
  sixth : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 6 ≤ wt (seedF slots 1) F → (fourBill 6 : ℚ) ≤ pay*(2435/1000)+loss
  seventh : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 7 ≤ wt (seedF slots 1) F → (fourBill 7 : ℚ) ≤ pay*(2499/1000)+loss

theorem Available.bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R} {pay loss : ℚ} (h : Available F pay loss)
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ) (hn : F ≠ 0)
    (ht : Slim F) (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_narrow hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  have small : Δ.card ≤ 617000000000000 → (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : Quartz72.seedDegree q ≤ 72500000000 := by unfold Quartz72.seedDegree Soft.Twist.p;omega
    have h₁ := u.value_small hs hq ((Quartz72.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    apply small
    omega
  by_cases h3 : wt (jetF slots) F ≤ 3
  · apply small
    refine (u.general_cubic hs (E := 63921230000) (by decide) hq
      (hu.trans_lt (by decide)) (hx.trans h3) (hy.trans ht.y) ?_ hc).trans (by decide)
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  obtain ⟨hx',hb',ha',hz'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have pk : Ruling.Tuned.Agreement g w Γ (B.natDegree-a) :=
    ⟨r,B,V,J,a,u.toChord,u.hits,by have := u.lower;omega⟩
  have t := Ruling.Tuned.Quill.quartic_rest u pk (by have := u.upper;omega) hs hq (hx.trans hx')
    (fun h => Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
    (hy.trans ht.y) (ha.trans ha') (hb.trans hb') hc
  have payAt (b : ℕ) (s : ℚ) (hl : 4 ≤ b) (hd : degreeOf 3 q ≤ b)
      (hp : (fourBill b:ℚ) ≤ pay*s+loss) (hf : s ≤ movingFee F) :
      (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    have ht : Δ.card ≤ fourBill b := t b hl hd
    exact (Nat.cast_le.mpr ht).trans (hp.trans
      (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
  by_cases h₇ : 7 ≤ wt (seedF slots 1) F
  · apply payAt 7 _ (by decide) (by omega) (h.seventh (by omega) (by omega) h₇)
    have hi : (7:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₇
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₆ : 6 ≤ wt (seedF slots 1) F
  · apply payAt 6 _ (by decide) (by omega) (h.sixth (by omega) (by omega) h₆)
    have hi : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₆
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₅ : 5 ≤ wt (seedF slots 1) F
  · apply payAt 5 _ (by decide) (by omega) h.fifth
    have hi : (5:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₅
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  apply payAt 4 _ (by decide) (by omega) h.fourth
  rw [movingFee,staticFee,area_formula]
  linarith only [hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
end Iris71.Geo.DivisorBox
end
end
