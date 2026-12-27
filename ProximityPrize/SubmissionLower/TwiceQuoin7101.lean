import ProximityPrize.SubmissionLower.TwiceSky044
import ProximityPrize.SubmissionLower.Tarn7101
set_option linter.all false

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.HillLough
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Window Inlet7101
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem missing_test {T : Finset ι} {x : σ → k} {e : ℕ}
    (hv : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (ht : e+450+d ≤ T.card) (hb : eval x B ≠ 0)
    (H : Finset ι) (he : ∀ i ∈ T, eval x (tests d v r B G i) = 0 ↔ i ∈ H) :
    (mat d e (min e 450) T v r B G).det ∈ thick x (e - (T \ H).card) ∧
    ((T \ H).card = e → eval x (mat d e (min e 450) T v r B G).det ≠ 0) := by
  have he' : T.filter (fun i => eval x (tests d v r B G i) ≠ 0) = T \ H := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    exact and_congr_right fun hi => not_congr (he i hi)
  constructor
  · by_cases heq : (T \ H).card ≤ e
    · apply local_order hv hn (min_le_left ..) (by omega) hb
      rw [he']
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact in_thick.mpr fun _ h => by omega
  · intro heq
    have hs := congrArg (eval x)
      (Inlet7101.scale (e:=e) (k:=min e 450) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
    rw [map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
    intro h
    rw [h,mul_zero] at hs
    refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
    rw [←heq,←he']
    congr 1
    exact filter_congr fun i hi => by simp [twist,pow_ne_zero _ (hn i hi)]
theorem test_weight (v r : ι → k) (hv : Function.Injective v)
    (hn : ∀ i ∈ S, v i ≠ 0) (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    {T : Finset ι} (ht : T ⊆ S)
    {e : ℕ} (hsize : e+450+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
    ∃ g : R, g ∉ P ∧ WeightCap w (e*m+spanCost (e-min e 450)*n) g ∧
      ∀ y ∈ c, g ∈ thick (j y) (e - (T \ A y).card) := by
  have hi (y : «Z») (hy : y ∈ c) :=
    missing_test hv (fun i h => hn i (ht h)) hsize (hb y hy)
      (A y) (v := v) (r := r) (G := G) (fun i h => he y hy i (ht h))
  exact ⟨_,fun hh => (hi z hz).2 hmiss (hon _ hh z hz),Inlet7101.price (min_le_left ..) hc hg,fun y hy => (hi y hy).1⟩
end Koala73.Geometry.HillLough
end
end

/- QuoinMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 80/1000)
    (hl : 0 ≤ l) (hl' : l ≤ 156/1000)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-450/N₀)^2+ε₀) :
    r+u < 404/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 156/1000)
    (hv : (136954/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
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
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 80/1000) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((136954/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+203/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (136954/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (136954/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 80/1000) (hy : 0 ≤ y) (hr' : r < 404/1000*x-y)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 136954 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-450/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178363 ≤ b.card) (hmax : b.card ≤ 199324)
    (ha : part w (fun i => loss (p i)) ≤ 156/1000)
    (hh : frac (hot p w) ≤ 229/1000)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 136954) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (136954/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178363 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 80/1000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 199324 by exact_mod_cast hmax]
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/2000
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178363 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 199324
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 136504
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83781 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83781 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    47888/100000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (125640/262144)-(if y = z then (125640/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 125640 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (125640 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (125640/262144) else 0) = d.wt z * ((125640/262144)) := by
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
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
end Koala73.HillQuoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.HillQuoin71
open Finset
open scoped Classical
local notation "μ" => (83781 / 262144 : ℚ)
local notation "ρ" => (234 / 1000 : ℚ)
local notation "Λ" => (766 / 1000 : ℚ)
local notation "α₀" => (178363 / 262144 : ℚ)
local notation "γ₀" => (178363 / 262144 - 136954 / 262144 : ℚ)
local notation "κ₀" => (49945 / 100000 : ℚ)
local notation "η₀" => (178363 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 136954 ≤ T.card → (T \ b z).card = e →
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
end Koala73.HillQuoin71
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
open HillQuoin71
namespace Weights
variable (W : Weights c j w P L)
def law_hill_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 2000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_hill_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 2000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_hill_quoin71 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_hill_quoin71 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 83781) (ht : 262433*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 450)*n)+1) :
    u/262144 ≤ 49945/100000 * ((q : ℚ)/262144-450/262144)^2 + 1/81000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 450)*n) ≤ 4*(83781*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 450)*(n : ℚ)) ≤
      4*(83781*(10*(a : ℚ)))+ ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ)*(2*a) := by exact_mod_cast hh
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
open HillQuoin71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_hill_quoin71 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 262433*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 2000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136504 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136504, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_hill_quoin71 hp ha'
  apply HillQuoin71.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := HillLough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
  have hq : e ≤ 83781 := by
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
  exact fit_hill_quoin71 ha hm hn hq htot hd (W.expect_cut_hill_quoin71 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end

/- HillQuoinScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.HillQuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 136504)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 136504 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 136504) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 199324 := by
  by_cases h : ∃ y ∈ t, 199324 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
end Koala73.Slices.Orbit.HillQuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.HillQuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.HillQuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.HillQuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.HillQuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.HillQuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (136504+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def slot71 (l : ℕ) : Slots71 := some ⟨min l 136504,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.HillQuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.HillQuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
end Koala73.Slices.Orbit.HillQuoinScreen71
end
end
