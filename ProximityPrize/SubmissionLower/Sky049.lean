import ProximityPrize.SubmissionLower.Tarn7101
import ProximityPrize.SubmissionLower.Sky046
set_option Elab.async false
set_option linter.all false

section
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Lough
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
end Koala73.Geometry.Lough
end
end

/- QuoinMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin71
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
end Koala73.Quoin71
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
open Quoin71
namespace Weights
variable (W : Weights c j w P L)
def law_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 2000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_quoin71 (hp : 0 < W.total) (ha : ∀ z ∈ c, 2000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_quoin71 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_quoin71 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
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
open Quoin71 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_quoin71 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 262433*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 2000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136504 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136504, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin71 hp ha'
  apply Quoin71.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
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
  exact fit_quoin71 ha hm hn hq htot hd (W.expect_cut_quoin71 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end

/- QuoinScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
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
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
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
end Koala73.Slices.Orbit.QuoinScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
end Koala73.Slices.Orbit.QuoinScreen71
end
end
end

section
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 803/10000)
    (hl : 0 ≤ l) (hl' : l ≤ 154/1000)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-450/N₀)^2+ε₀) :
    r+u < 404/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 154/1000)
    (hv : (137026/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+202/1000*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 803/10000) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((137026/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+202/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (137026/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 226/1000) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 154/1000 ∧ η₀ * part b f ≤ part s f := by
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
theorem remove_hot (h : frac (hot p b) ≤ 226/1000) :
    ∃ s ⊆ b, frac s ≤ 154/1000 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (137026/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 803/10000) (hy : 0 ≤ y) (hr' : r < 404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 154/1000) :
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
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
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 137026 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-450/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178315 ≤ b.card) (hmax : b.card ≤ 199360)
    (ha : part w (fun i => loss (p i)) ≤ 154/1000)
    (hh : frac (hot p w) ≤ 226/1000)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 137026) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (137026/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178315 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 803/10000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 199360 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 154/1000)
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
  have hc' : part b (fun i => credit (p i)) ≤ r+202/1000*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 226/1000 := by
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 47897/100000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-47897/100000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 47897/100000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 154/1000 ∧ frac (hot p w) ≤ 226/1000 := by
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
  · have h : part (hot p w) (fun _ => (Λ-19/100)^2) ≤ part w (fun i => (p i-19/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (19/100)]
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178315 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 199360
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 136576
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83829 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83829 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    47897/100000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (125568/262144)-(if y = z then (125568/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 125568 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (125568 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (125568/262144) else 0) = d.wt z * ((125568/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 47897/100000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 47897/100000) ≤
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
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
local notation "μ" => (83829 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178315 / 262144 : ℚ)
local notation "γ₀" => (178315 / 262144 - 137026 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263340 : ℚ)
local notation "η₀" => (178315 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 137026 ≤ T.card → (T \ b z).card = e →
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
    (hq : q ≤ 83829) (ht : 263340*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 450)*n)+1) :
    u/262144 ≤ 131072 / 263340 * ((q : ℚ)/262144-450/262144)^2 + 1/81000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 450)*n) ≤ 4*(83829*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 450)*(n : ℚ)) ≤
      4*(83829*(10*(a : ℚ)))+ ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ)*(2*a) := by exact_mod_cast hh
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
    (htot : 263340*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136576 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136576, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin72 hp ha'
  apply Quoin72.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
  have hq : e ≤ 83829 := by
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
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 136576)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 136576 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 136576) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 199360 := by
  by_cases h : ∃ y ∈ t, 199360 < (marks r (g y)).card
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
abbrev Slots71 := Option (Fin (136576+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def slot71 (l : ℕ) : Slots71 := some ⟨min l 136576,Nat.lt_succ_of_le (min_le_right _ _)⟩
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGrades71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {family : Family}
def reclass (ρ : Entry) (f : Family) : Entry := {ρ with family := f}
structure Grades (P : Ideal R) (ρ : Entry) : Prop where
  H : ρ.H ≤ 1500
  J : ρ.J ≤ 1500
  full : Classified .full P → ρ.G ≤ 413 ∧ ρ.H ≤ 525 ∧ ρ.J ≤ 525
  front : Classified .front P → ρ.H ≤ 525
  back : Classified .back P → ρ.J ≤ 525
  weak : Classified .weak P → ρ.G ≤ 831
def Invoice (Q : Motion) (P : Ideal R) (x : ℚ) : Prop :=
  0 ≤ Q.A ∧ ∀ F : R, Prime F → Fixed F → SmallFactor F → staticFee slots F < Q.L → F ∈ P →
    x ≤ Q.A * staticFee slots F ^ 3
theorem Invoice.singleton {Q : Motion} (h : Invoice Q P x) (hx : 0 ≤ x) :
    Lens.Invoices Q (univ (α:=Unit)) (fun _ => P) (fun _ => x) := by
  intro F hf hh hb ht I hi he
  by_cases h₁ : () ∈ I
  · apply le_trans (sum_le_sum_of_subset_of_nonneg hi (f:=fun _ => x) (by intros;exact hx))
    simpa using h.2 F hf hh hb ht (he () h₁)
  have hi' : I = ∅ := eq_empty_iff_forall_notMem.mpr (by rintro ⟨⟩;exact h₁)
  rw [hi',sum_empty]
  exact mul_nonneg h.1 (pow_nonneg (area_pos ..) _)
theorem Stated.one (h : Stated N C E s P axis ρ) :
    Board N C E s (univ (α:=Unit)) (fun _ => P) (fun _ => axis) (fun _ => ρ) :=
  ⟨fun _ _ => h,fun _ _ _ _ _ => Subsingleton.elim ..⟩
theorem Stated.ceilings (h : Stated N C E (val p.gap) P axis ρ)
    (ss : Survey N G C E p tab) (hd : Designed p) (hc : Invoice p.G P ρ.N) :
    (ρ.family.strongG → ρ.G ≤ 413) ∧ (ρ.family.strongH → ρ.H ≤ 525) ∧
      (ρ.family.strongJ → ρ.J ≤ 525) ∧ (ρ.family.useG → ρ.G ≤ 831) := by
  have r := ss.recipe
  have hs := hc.singleton h.basic.samples
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro hf
    have hh := h.one.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun _ _ => h.basic.degree) (fun _ _ => h.degree)
      (fun _ _ => h.priceG r.fg) (fun _ _ => h.kind.sG r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongG hh (fun _ _ => h.basic.endTime)
  · intro hf
    have hh := h.one.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun _ _ => h.basic.height) (fun _ _ => h.height)
      (fun _ _ => h.priceH r.fh) (fun _ _ => h.kind.sH r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongH hh (fun _ _ => h.basic.endTime)
  · intro hf
    have hh := h.one.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun _ _ => h.basic.reverse) (fun _ _ => h.reverse)
      (fun _ _ => h.priceJ r.fh) (fun _ _ => h.kind.sJ r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongH hh (fun _ _ => h.basic.endTime)
  intro hf
  have hh := h.one.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
    (fun _ _ => h.basic.degree) (fun _ _ => h.degree)
    (fun _ _ => h.priceG r.fg') (fun _ _ => h.kind.g r)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.weakG hh (fun _ _ => h.basic.endTime) (fun _ _ => h.basic.time)
theorem Stated.changed (h : Stated N C E s P axis ρ) (hp : P ≠ ⊥)
    (he : smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N)
    (hk : Classified family P) : Stated N C E s P axis (reclass ρ family) :=
  ⟨⟨h.basic.time,h.basic.endTime,h.basic.samples,h.basic.charge,h.basic.degree,h.basic.height,
    h.basic.reverse⟩,fun hn => (hp hn).elim,h.parent,h.early,h.degree,h.height,h.reverse,h.front,fun _ => he,hk⟩
theorem Stated.grades (h : Stated N C E (val p.gap) P axis ρ)
    (ss : Survey N G C E p tab) (hd : Designed p) (hc : Invoice p.G P ρ.N)
    (hp : P ≠ ⊥) (he : smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N) : Grades P ρ := by
  have hh := fun f hf => (h.changed (family:=f) hp he hf).ceilings ss hd hc
  refine ⟨?_,?_,fun h' => ⟨(hh .full h').1 rfl,(hh .full h').2.1 rfl,(hh .full h').2.2.1 rfl⟩,
    fun h' => (hh .front h').2.1 rfl,fun h' => (hh .back h').2.2.1 rfl,
    fun h' => (hh .weak h').2.2.2 rfl⟩
  · rw [h.height hp]
    exact ss.peak hd firstPane ss.left (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
  rw [h.reverse hp]
  exact ss.peak hd secondPane ss.right (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
end Iris71.Geo
end
end

/- AtlasHost71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Dual (Charged Active Frame Allocation Sheet Curve)
variable {ι : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
structure Host (c : Phase) (E : ℚ) (P : Ideal R) (axis : Bool) (ρ : Entry)
    (g : Decoders) (w₀ : K) (Γ Γ' : Finset K) (h : ℕ)
    {ι κ : Type} (I : Finset ι) (D : Finset κ) (sh : ι → Sheet) (cv : κ → Curve) : Prop where
  parent : Parent P axis
  packet : Packet g w₀ Γ h
  tuning : Tuning c h
  frame : Frame c E
  price : c.L ≤ 72936
  high : E ≤ Dual.E₁
  labels : On g w₀ P Γ'
  sample : Γ' ⊆ Γ
  number : ρ.N*Census.scale ≤ Γ'.card
  charged : Charged c ρ
  degree : ρ.G = multiplier axis E * degreeG P
  height : ρ.H = firstPane.actual E axis P
  reverse : ρ.J = secondPane.actual E axis P
  grades : Grades P ρ
  alloc : Allocation c E ρ I D sh cv
  panels : ∀ i ∈ I, val 820000 < ρ.t → ∃ J Γ₀, ∃ q : Surface J,
    Panel J c g w₀ Γ₀ ∧ sh i = surfaceSheet J q.size.le Γ₀.card ∧ P ≤ J ∧
    ∀ r, Active ρ r → surfaceN J*r ≤ ρ.G
def Outcome (c : Phase) (D₁ : Catalog) (P : Ideal R) (ρ : Entry) : Prop :=
  ∃ f, Classified f P ∧ Dual.Local c D₁ (reclass ρ f)
theorem Host.plain (q : Host c E P axis ρ g w₀ Γ Γ' h I D sh cv) :
    c.Plain ρ := q.alloc.plain q.frame
theorem Host.linkedG (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeG P = ρ.G := by rw [q.degree];exact (one_mul _).symm
theorem Host.linkedI (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeI P = 4*Dual.B*(ρ.H-ρ.G/2) := by
  rw [q.height,←q.linkedG]
  change degreeI P = 4*Dual.B*(1*(degreeG P/2+degreeI P/(4*Dual.B))-degreeG P/2)
  have := Dual.B_pos
  field_simp
  ring
theorem Host.linkedJ (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeJ P = 4*Dual.A*(ρ.J-ρ.G/2) := by
  rw [q.reverse,←q.linkedG]
  change degreeJ P = 4*Dual.A*(1*(degreeG P/2+degreeJ P/(4*Dual.A))-degreeG P/2)
  have := Dual.A_pos
  field_simp
  ring
theorem Host.budget (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv)
    (hd : dim (planeIdeal P) = 3) : LinkedBudget P ρ := by
  refine ⟨q.parent.prime,q.parent.size,q.parent.seeds,hd,q.linkedG,?_,?_,
    q.grades.J.trans (by norm_num),q.charged.front⟩
  · rw [q.linkedI]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
      (mul_pos (by norm_num) Dual.B_pos).le
  rw [q.linkedJ]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
    (mul_pos (by norm_num) Dual.A_pos).le
end Iris71.Geo
end
end

/- IrisGeoHost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {axis : Bool}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem debit_le (hz : Charged c z) :
    Flow.curveLoss z.G + (z.I/Link.c θ)^2 ≤ debit z := by
  have h₀ := Census.p_pos
  have hi := hz.I_nn
  have hj := hz.R_nn
  have ha := Dual.slope.ap
  have h₁ := hz.degree
  have h₂ := hz.height
  have h₃ := hz.reverse
  unfold debit Flow.curveLoss
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
theorem Host.refresh (q : Host c E Z₀ axis z g s t Γ h I D sh cv) (f : Family) :
    Host c E Z₀ axis (reclass z f) g s t Γ h I D sh cv := by
  have b := q.charged
  refine ⟨q.parent,q.packet,q.tuning,q.frame,q.price,q.high,q.labels,q.sample,q.number,
    ⟨⟨b.time,b.endTime,b.samples,b.charge,b.degree,b.height,b.reverse⟩,
      b.inside,b.front,b.reverseHalf,b.limit⟩,q.degree,q.height,q.reverse,?_,?_,q.panels⟩
  · exact ⟨q.grades.H,q.grades.J,q.grades.full,q.grades.front,q.grades.back,q.grades.weak⟩
  exact ⟨q.alloc.cart,q.alloc.curve,q.alloc.samples,q.alloc.charge⟩
theorem Host.linked_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) : z.G ≤ 3400 := by
  linarith only [q.charged.front,q.grades.H]
theorem Host.direct_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) :
    degreeI Z₀ ≤ 19000 ∧ degreeJ Z₀ ≤ 247000 := by
  rw [q.linkedI,q.linkedJ]
  norm_num [Dual.A,Dual.B]
  exact ⟨by linarith only [q.grades.H,q.charged.degree],by linarith only [q.grades.J,q.charged.degree]⟩
theorem Host.direct_width (q : Host c E Z₀ false z g s t Γ h I D sh cv) (p : PlaneLaw Z₀ F d) :
    planeX F ≤ 2000 := by
  by_cases hx : 11 ≤ planeX F
  · have hg := (q.grades.full (p.full (.inr (.inr hx)))).1
    have hu := Flow.depth_global p q.parent.size (q.linkedG.le.trans hg)
    exact_mod_cast ((Flow.depth_width q.parent.size p).trans hu).trans
      (show (413:ℚ)/θ ≤ 2000 by norm_num [θ])
  omega
theorem Host.reverse_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) (p : PlaneLaw Z₀ F d) :
    (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000 := by
  have hx : (planeX F:ℚ) ≤ 2000 := by exact_mod_cast q.direct_width p
  exact (mul_le_mul hx q.direct_limit.2
    (q.charged.R_nn.trans_eq (show z.R = degreeJ Z₀ from q.linkedJ.symm)) (by norm_num)).trans
      (by norm_num)
theorem Host.active_height (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) :
    0 < degreeI Z₀ := by
  have h₁ : 0 < (2*θ-θ^2) := by norm_num [θ]
  have h₂ : (0:ℚ) < d := by exact_mod_cast p.pos
  have h₃ : (0:ℚ) < planeB F := by exact_mod_cast hb
  exact (mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerI q.parent.prime q.parent.size hv)
theorem Host.linked_min (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (p : PlaneLaw Z₀ F d) (hx : 1 ≤ planeX F) : val 15000000 ≤ z.G := by
  have hu := (Flow.depth_width q.parent.size p).trans
    (Flow.depth_global p q.parent.size q.linkedG.le)
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  norm_num [θ] at hu
  norm_num [val,unit,Certificate.rat]
  linarith only [hx',hu]
end Iris71.Geo
end
end

/- IrisGeoHostDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F Q N D₀ : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {family : Family} {top ρ : ℕ}
theorem Host.trial (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d)
    (hx : 1 ≤ planeX F) (hb : 1 ≤ planeB F) (hn : ParentProbe Z₀ F) :
    ∃ Γ', Trial c z Z₀ F d Γ' := by
  obtain ⟨f,a,b,hf⟩ := jet_law q.parent
  obtain ⟨Γ',hs,hr,he⟩ := clear_samples q.parent hf (last_positive hf p hb)
    (q.active_height hv p hb) q.direct_limit.1 q.packet q.tuning q.sample
  have hh := debit_le q.charged
  have hi : degreeI Z₀ = z.I := q.linkedI
  have hj : degreeJ Z₀ = z.R := q.linkedJ
  rw [hi] at he
  have hJ : degreeJ Z₀ ≤ 300000 := q.direct_limit.2.trans (by norm_num)
  have ha : planeA F < p7000 := by
    exact_mod_cast (((q.budget hv).narrow p).1.trans_lt
      (show (1000000:ℚ) < p7000 by norm_num [p7000]))
  refine ⟨Γ',q.parent,hv,p,hx,hb,q.linkedG,hi,hj,hj.ge.trans hJ,.inr ?_,?_⟩
  · linarith only [hd,he,hh]
  intro k u l fare
  exact graph_paid p q.parent hv hx ha hb q.linkedG q.linked_limit hJ (q.reverse_limit p) hn
    q.packet q.tuning q.frame (hs.trans q.sample) (fun _ hm => q.labels _ (hs hm)) hr fare
theorem Host.linked_panel (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal Z₀) = 3) (i : ι) (hi : i ∈ I) (ht : val 820000 < z.t) :
    ∃ J Γ', ∃ b : LinkedPanel Z₀ J c g s Γ' z, sh i = surfaceSheet J b.panel.size.le Γ'.card := by
  obtain ⟨J,Γ',_,p,he,hl,ha⟩ := q.panels i hi ht
  exact ⟨J,Γ',⟨q.budget hv,p,hl,ht,ha⟩,he⟩
theorem LinkedPanel.probe_zero (b : LinkedPanel Z₀ J c g s Γ z) (p : PlaneLaw Z₀ F d)
    (a : Probe Z₀ F Q N D₀) : ∀ v ∈ Γ, MvPolynomial.aeval (point g s v) Q = 0 :=
  fun v hv => a.eval p.free _ _ _ (b.panel.samples v hv _ (b.incident p.mem))
theorem Host.direct_high (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F)
    (hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F)
    (hn : ParentProbe Z₀ F) : Outcome c A₀ Z₀ z := by
  have hy := p.xy
  have hx : 1 ≤ planeX F := by omega
  obtain ⟨_,b⟩ := q.trial hd hv p hx hb hn
  have hu := q.refresh .full
  have hm := q.linked_min p hx
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨.full,p.full hw,.linked hu.charged hm
    (hu.alloc.link_proper hu.frame hu.charged hp rfl (b.proper (by omega)) ?_)⟩
  intro i hi ht
  obtain ⟨J,Γ',a,he⟩ := hu.linked_panel hv i hi ht
  rw [he]
  by_cases hy' : planeY F = 0
  · have hs : (11:ℚ) ≤ planeX F := by exact_mod_cast (show 11 ≤ planeX F by omega)
    have hg := (depth_width q.parent.size p).trans (depth_global p q.parent.size q.linkedG.le)
    norm_num [θ] at hg
    apply a.value p hy'
    change 1 ≤ z.G
    linarith only [hg,hs]
  obtain ⟨Q,N,D₀,H,hQ⟩ := hn (Nat.pos_of_ne_zero hy')
  exact a.high p H.polar hQ (a.probe_zero p H) (by omega)
theorem Host.direct_low (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F)
    (hx : planeX F ≤ 6) (hy : planeY F = 1) (hn : ParentProbe Z₀ F)
    (hf : Classified family Z₀) (he : LowCase family top ρ)
    (ht : z.N ≤ val top) (hr : val ρ*Dual.A*z.I ≤ Dual.B*z.R) : Outcome c A₀ Z₀ z := by
  have h₁ := hy.ge.trans p.xy
  obtain ⟨_,b⟩ := q.trial hd hv p h₁ hb hn
  have hu := q.refresh family
  have hm := q.linked_min p h₁
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨family,hf,.linked hu.charged hm
    (hu.alloc.link_low hu.frame hu.charged hp he (b.low hx hy.le) ht hr ?_)⟩
  intro i hi ht'
  obtain ⟨J,Γ',a,hh⟩ := hu.linked_panel hv i hi ht'
  rw [hh]
  obtain ⟨Q,N,D₀,H,hQ⟩ := hn hy.ge
  exact a.low p H.polar hQ (a.probe_zero p H) hy hx
end Iris71.Geo
end
end

/- IrisRulingGerm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Filter
open scoped Classical
variable {σ L : Type} [Field L]
local notation "A" => MvPolynomial σ L
variable {x : σ → L} {P : Ideal (MvPolynomial σ L)} {g : MvPolynomial σ L} {t n : ℕ}
theorem center_prime (x : σ → L) : (thick x 1).IsPrime := by
  have he : thick x 1 = RingHom.ker (aeval x : A →ₐ[L] L) := by
    ext f;rw [thick_one,RingHom.mem_ker]
  rw [he]
  exact RingHom.ker_isPrime _
theorem point_chart (x : σ → L) :
    ChartAt (RingHom.id A) (around x).toRingHom (thick x 1) where
  cover f := ⟨f,1,by simp only [Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp⟩
  atPoint f := by rw [thick_at_zero]; rfl
theorem point_chart_ideal (x : σ → L) (P : Ideal A) :
    chartIdeal (RingHom.id A) (around x).toRingHom P = P.map (around x) := by
  rw [chartIdeal,Ideal.comap_id]; rfl
theorem point_chart_center (x : σ → L) :
    (thick x 1).map (around x) = thick 0 1 := by
  rw [thick_at_zero]
  exact Ideal.map_comap_of_surjective (around x) (fun f => ⟨_,around_around x f⟩) _
theorem tangent_center_le :
    thick (0 : σ → L) 1 ≤ tangent (thick 0 1) := by
  rw [thick_at_zero,pow_one,idealOfVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  intro n
  rw [homogeneousComponent_of_mem (show MvPolynomial.X i ∈ homogeneousSubmodule σ L 1 from isHomogeneous_X _ _)]
  split
  · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩)
  · exact Ideal.zero_mem _
variable [Finite σ]
def probe (x : σ → L) : JetTest σ L :=
  (point_chart x).test (center_prime x) 0 (by
    rw [point_chart_ideal,point_chart_center]
    exact (dim_anti tangent_center_le).trans ((point_dimension σ L).le.trans (Nat.zero_le _)))
theorem probe_order (h : g ∈ thick x t) : (probe x).order g t :=
  ⟨g,1,by simp only [Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp,by rw [thick_at_zero];exact h⟩
theorem probe_mass (x : σ → L) (n : ℕ) (P : Ideal A) :
    (probe x).mass n P = cost (tangent (P.map (around x))) n := by
  rw [← point_chart_ideal];rfl
theorem probe_away (hx : x ∉ zeroLocus L P) : (probe x).mass n P = 0 := by
  apply JetTest.away
  intro he
  refine hx (fun g hg => ?_)
  exact thick_one.mp (show g ∈ thick x 1 from he hg)
variable [Infinite L]
theorem probe_lower (hp : P.IsPrime) (hd : dim P = n) (hx : x ∈ zeroLocus L P) :
    1 ≤ (probe x).mass n P := by
  have hm : P.map (around x) ≤ thick 0 1 := by
    rw [← point_chart_center x]
    exact Ideal.map_mono (fun g hg => thick_one.mpr (hx g hg))
  have hp' : (P.map (around x)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective (fun f => ⟨_,around_around x f⟩) ?_
    intro f hf
    rw [(map_eq_zero_iff _ (around_injective x)).mp (RingHom.mem_ker.mp hf)]
    exact P.zero_mem
  have he : dim (tangent (P.map (around x))) = n := by
    apply le_antisymm
    · rw [← point_chart_ideal,← hd]
      exact (probe x).dimension P
    · rw [← hd,← shift_dim x P]
      exact tangent_dim_lower hp' hm
  have hq := affineDegree_pos (local_nz hm)
  rw [probe_mass,← he,cost_at_dim,← ordinary_deg]
  rw [← ordinary_deg] at hq
  unfold deg mixed at *
  exact_mod_cast Int.add_one_le_iff.mpr (show (0:ℤ) < _ by exact_mod_cast hq)
omit [Infinite L] in
theorem probe_origin_le :
    cost (tangent (thick (0 : σ → L) 1)) 0 ≤ 1 := by
  let J := thick (0 : σ → L) 1
  let I := tangent J
  have hI : dim I = 0 :=
    Nat.eq_zero_of_le_zero ((dim_anti tangent_center_le).trans (point_dimension σ L).le)
  have hf := natDegree_affineHilbertPolynomial_eq_zero_iff.mp hI
  have hs : Function.Surjective (Algebra.linearMap L (A ⧸ I)) := by
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨aeval (0:σ → L) f,?_⟩
    change Ideal.Quotient.mk I (C _) = Ideal.Quotient.mk I f
    rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    apply tangent_center_le
    rw [thick_one,map_sub,aeval_C]; exact sub_self _
  have hm := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_self] at hm
  change cost I 0 ≤ _
  rw [cost,affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
  simpa using (show (↑(Module.finrank L (A ⧸ I)):ℚ) ≤ 1 by exact_mod_cast hm)
omit [Infinite L] in
theorem probe_upper (hp : P.IsPrime) (hd : dim P = 0) : (probe x).mass 0 P ≤ 1 := by
  by_cases hx : x ∈ zeroLocus L P
  · have hm : P ≤ thick x 1 := fun g hg => thick_one.mpr (hx g hg)
    have he : P = thick x 1 := hm.eq_or_lt.resolve_right (fun h => by
      have hp₀ : (thick x 1).IsPrime := center_prime x
      have hz := dim_strict hp h hp₀.ne_top
      omega)
    rw [probe_mass,he,point_chart_center]
    exact probe_origin_le
  · rw [probe_away hx];exact zero_le_one
end Iris71.Geo.Ruling
end
end

/- IrisRulingScreen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen71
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
theorem Reads.screen (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136504, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 262444 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg,_⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136504 := by omega
  obtain ⟨y,hy⟩ := except_one71 H.toPacket hcap
  let c := u.filter fun z => z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have h : Koala73.Quoin71.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (mem_filter.mp hz).2,
      fun z hz z' hz' hne => pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v 10 (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  let D := W.trim hu
  have ht : 262433*(↑(1 : ℕ) : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) (hv y) (hL y) (by
      intro z hz hu'
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,hne⟩)
      rw [map_sub,eval_X,eval_C,hzy,sub_self])
    change W.total - ((↑(10 : ℕ) : ℚ)+1) ≤ D.total at hq
    norm_num at hq ⊢
    linarith only [hw,hq]
  have ha (z : K) (hz : z ∈ c) : 2000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    norm_num at he ht
    linarith only [he,ht]
  refine D.contradiction_quoin71 h (by decide) (by decide) (by decide) ht ha
    offset (embedK ∘ r) offset_inj (fun i _ => offset_ne i)
    (fun z hz => hb _ (hu hz)) (fun q hq z hz => hon _ hq _ (hu hz)) ?_ hB hG
  intro z hz i _
  rw [hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
    map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end Iris71.Geo.Ruling
end
end

/- IrisRulingTariff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen71
variable {g : Decoders} {t u : Finset K} {h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B U : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ} {μ : K → ℚ} {b : ℚ}
def Allowance (u : Finset K) (x : K → σ → Ω) (v : σ → ℕ) (P : Ideal (MvPolynomial σ Ω))
    (μ : K → ℚ) (b : ℚ) : Prop :=
  ∀ {f : MvPolynomial σ Ω} {n : ℕ}, f ∉ P → WeightCap v n f →
    ∀ t : K → ℕ, (∀ z ∈ u, t z ≤ 262144) → (∀ z ∈ u, f ∈ thick (x z) (t z)) →
      4 * (∑ z ∈ u, μ z*t z) ≤ (n : ℚ)*b
theorem Reads.tariff (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136504, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65611*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 262444/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65611*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screen hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (262444:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 262444 = ∑ z ∈ u, 262444/M*μ z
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
theorem input_slot {l : ℕ} (hl : l ≤ 136504) :
    inputs U B G (some (slot71 l)) = G l := by
  simp only [slot71,inputs,min_eq_left hl]
theorem Reads.recover (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65611*b := by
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
end Iris71.Geo.Ruling
end
end

/- IrisRulingMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {t n d : ℕ} {g : MvPolynomial σ Ω} {b : ℚ} {u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)}
variable {l : List (Submodule Ω (MvPolynomial σ Ω))}
def mass (x : K → σ → Ω) (u : Finset K) (n : ℕ) (P : Ideal A) : ℚ :=
  ∑ z ∈ u, (probe (x z)).mass n P
theorem mass_zero (hp : P.IsPrime) (hd : dim P = 0) (hi : Set.InjOn x ↑u) :
    mass x u 0 P ≤ mixed P [] := by
  have hn : 1 ≤ mixed P [] := by
    have hh := affineDegree_pos hp.ne_top
    rw [←ordinary_deg,deg,hd,List.replicate_zero,mixed] at hh
    unfold mixed
    exact_mod_cast Int.add_one_le_iff.mpr (show (0:ℤ) < _ by exact_mod_cast hh)
  apply le_trans _ hn
  by_cases he : ∃ z ∈ u, x z ∈ zeroLocus Ω P
  · obtain ⟨z,hz,h⟩ := he
    rw [mass,Finset.sum_eq_single_of_mem z hz]
    · exact probe_upper hp hd
    intro y hy hyz
    apply probe_away
    intro h'
    have hl : P ≤ thick (x z) 1 := fun f hf => thick_one.mpr (h f hf)
    have ha : P = thick (x z) 1 := hl.eq_or_lt.resolve_right fun he =>
      (show ¬ dim (thick (x z) 1) < dim P by omega)
        (dim_strict hp he (center_prime _).ne_top)
    apply hyz
    apply hi hy hz
    ext i
    have hu : MvPolynomial.X i - C (x z i) ∈ P := by
      rw [ha,thick_one,map_sub,aeval_X,aeval_C];exact sub_self _
    have hm := h' _ hu
    rw [map_sub,aeval_X,aeval_C] at hm
    exact sub_eq_zero.mp hm
  · push Not at he
    unfold mass
    rw [Finset.sum_eq_zero (fun z hz => probe_away (he z hz))]
    exact zero_le_one
theorem mass_charge (hp : P.IsPrime) (hd : dim P = n+1)
    (hl : ProperList l) (hlen : l.length = n) (hD : Good D)
    (hg : g ∉ P) (hQ : g ∈ D^d)
    (ha : ∀ J : Ideal A, J.IsPrime → P ≤ J → dim J = n →
      mass x u n J ≤ b * mixed J l) (hb : 0 ≤ b)
    (τ : K → ℕ) (hτ : ∀ z ∈ u, g ∈ thick (x z) (τ z)) :
    ∑ z ∈ u, (probe (x z)).mass (n+1) P * τ z ≤ (d : ℚ)*(b * mixed P (D::l)) := by
  obtain ⟨L,H⟩ := proper_cut hp hg hd
  have hh : ∑ z ∈ u, (L.map ((probe (x z)).mass n)).sum ≤
      b * (L.map (fun J => mixed J l)).sum := by
    have hj : ∀ J ∈ L, J.IsPrime ∧ P ≤ J ∧ dim J = n :=
      fun J h => ⟨(H.has J h).1,(H.has J h).2.1,(H.has J h).2.2.2⟩
    clear H
    induction L with
    | nil => simp
    | cons J L ih =>
      obtain ⟨hp',hle,hj'⟩ := hj J (List.mem_cons_self ..)
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
      exact add_le_add (ha J hp' hle hj') (ih (fun _ h => hj _ (List.mem_cons_of_mem _ h)))
  have hh' := H.globals _ _ hl hlen (hD.pow d) hQ
  rw [mixed_pow hl (by omega) hD] at hh'
  rw [mul_left_comm]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_comm]
  exact H.germs _ _ (probe_order (hτ z hz))
end Iris71.Geo.Ruling
end
end

/- IrisRulingLadder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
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
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65611^n * mixed J (List.replicate n D) := by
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
    have hpos : 0 ≤ 65611^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136504 := fun z hz => hc z (hu hz)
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
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65611^n * mixed J (List.replicate n D) := by
  refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n J := Finset.sum_le_sum (fun z hz => probe_lower hp hdim (hon z hz))
end Iris71.Geo.Ruling
end
end

/- IrisRulingTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open scoped Classical
variable {σ ι α : Type}
local notation "A" => MvPolynomial σ Ω
variable {P : Ideal (MvPolynomial σ Ω)} {B U f q : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {c : Ω} {d w i j k : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
def tile (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) (n : ℕ) : Submodule Ω A :=
  boxSpace E Ω (n*d) (n*w) (fun i => n*a i)
theorem tile_le (h : i ≤ j) : tile E d w a i ≤ tile E d w a j :=
  box_incl E (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h) (fun _ => Nat.mul_le_mul_right _ h)
theorem tile_mul (hf : f ∈ tile E d w a i) (hq : q ∈ tile E d w a j) :
    f*q ∈ tile E d w a (i+j) := by
  simp only [tile,add_mul]
  exact box_mul E hf hq
theorem tile_pow (hf : f ∈ tile E d w a i) (j : ℕ) : f^j ∈ tile E d w a (j*i) := by
  induction j with
  | zero => rw [pow_zero];exact box_one _
  | succ j ih => rw [pow_succ,Nat.succ_mul];exact tile_mul ih hf
theorem tile_prod {F : α → A} {b : α → ℕ} (S : Finset α) (hf : ∀ t, F t ∈ tile E d w a (b t)) :
    ∏ t ∈ S, F t ∈ tile E d w a (∑ t ∈ S, b t) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact box_one _
  | @insert t S ht ih => rw [prod_insert ht,sum_insert ht];exact tile_mul (hf t) ih
theorem tile_subst [Fintype α] {F : α → A} {b v : α → ℕ}
    (h : ∀ t, v t = 2*b t) (hf : ∀ t, F t ∈ tile E d w a (b t))
    {p : MvPolynomial α Ω} (hp : WeightCap v (2*k) p) :
    aeval (R:=Ω) F p ∈ tile E d w a k := by
  rw [as_sum p,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hv := hp m hm
  have he : Finsupp.weight v m = 2*(∑ i, m i*b i) := by
    rw [Finsupp.weight_eq_sum,mul_sum]
    exact sum_congr rfl fun i _ => by rw [h,smul_eq_mul];ring
  rw [he] at hv
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),←Algebra.smul_def]
  apply Submodule.smul_mem
  exact tile_le (Nat.le_of_mul_le_mul_left hv (by decide))
    (tile_prod univ (fun i => tile_pow (hf i) _))
def spanCost : Sensors → ℕ
  | none => 2
  | some none => 1
  | some (some i) => 5+i.val
theorem ticket_eq (i : Sensors) : ticket i = 2*spanCost i := by
  rcases i with _|(_|i)
  · rfl
  · rfl
  · simp only [ticket,Koala73.Slices.Orbit.QuoinScreen71.width71,spanCost];omega
variable [Fintype σ]
theorem fits_box (hw : w ≤ d) (hU : U ∈ tile E d w a 2)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l)) :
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
end Iris71.Geo.Ruling
end
end

/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
def Coverage (P : Ideal A) (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i : σ, MvPolynomial.X i ∈ tile E d w a 2 ∨ ∃ c : Ω, MvPolynomial.X i - C c ∈ P
theorem Coverage.ladder (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l)) :
    Ladder P (tile E d w a 2) B G := by
  refine ⟨box_good ..,?_⟩
  intro J hp hj hd
  by_contra! h'
  have h : ∀ i : σ, ∃ c : Ω, MvPolynomial.X i - C c ∈ J := by
    intro i
    rcases q i with h|⟨c,hc⟩
    · by_contra! hn
      exact h' _ hn (fits_box hw h hB hG)
    · exact ⟨c,hj hc⟩
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem Coverage.price (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l))
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65611^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates (hw : 1 ≤ w) (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, MvPolynomial.X (seedSlot E i) - C c ∈ P) :
    Coverage P E d w a := by
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|i
  · left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inl.injEq,reduceCtorEq,ite_false]
    fin_cases i <;> norm_num <;> omega
  · rcases ha i with h|h
    case inr => exact Or.inr h
    left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inr.injEq,reduceCtorEq,ite_false]
    refine ⟨by omega,by omega,?_⟩
    intro j
    split_ifs with h'
    · subst j;omega
    · omega
end Iris71.Geo.Ruling
end
end

/- IrisRulingMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
structure Motor where
  B : Raw
  force : Raw
  loss : Raw
namespace Motor
def turn (M : Motor) (f : Raw) : Raw := M.B * move f - M.force * pderiv 2 f
def num (M : Motor) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (M.turn (M.num i) - (i:Raw)*M.loss*M.num i)
def Regular (M : Motor) := M.turn M.B = M.B*M.loss
def Exact (M : Motor) (x : Fin 5 → BaseField) :=
  ∀ f, eval x (M.turn f) = eval x M.B*dX (eval x f)
variable (M : Motor) {i : ℕ} {f : Raw} {y : Polynomial L} {c : L} {n : ℕ}
theorem turn_mul (f g : Raw) : M.turn (f*g) = M.turn f*g + f*M.turn g := by
  simp only [turn,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem turn_sub (f g : Raw) : M.turn (f-g) = M.turn f-M.turn g := by
  simp only [turn,move,drift,Flow.slope,pderivX_sub,map_sub]
  ring
theorem turn_pow (f : Raw) (i : ℕ) :
    M.turn (f^i) = (i:Raw) * f^(i-1) * M.turn f := by
  induction i with
  | zero =>
    have hh := M.turn_mul 1 1
    simp only [one_mul,mul_one] at hh
    rw [pow_zero,show M.turn 1 = 0 from by linear_combination -hh]
    norm_num
  | succ i ih =>
    rw [pow_succ,M.turn_mul,ih]
    cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ]
      rw [pow_succ f j]
      ring
theorem turn_coords
    (he : eval (coords y c n) M.force + eval (coords y c n) M.B * dX (coords y c n 2) = 0) :
    M.Exact (coords y c n) := by
  intro f
  rw [turn,map_sub,map_mul,map_mul,dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ * (_ + (eval (coords y c n) (pderiv 0 f)*dX (coords y c n 0) +
    (eval (coords y c n) (pderiv 1 f)*dX (coords y c n 1) +
     eval (coords y c n) (pderiv 2 f)*dX (coords y c n 2) +
     eval (coords y c n) (pderiv 3 f)*dX (coords y c n 3) +
     eval (coords y c n) (pderiv 4 f)*dX (coords y c n 4))))
  rw [phys0,phys1,phys3,phys4]
  simp only [move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
  linear_combination -eval (coords y c n) (pderiv 2 f)*he
theorem hasse_step (i : ℕ) (y : Polynomial L) :
    dX (ι (Polynomial.hasseDeriv i y)) = (↑(i+1:ℕ) : BaseField)*ι (Polynomial.hasseDeriv (i+1) y) := by
  have hh := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R:=L) 1 i) y
  rw [LinearMap.comp_apply,Polynomial.hasseDeriv_one,LinearMap.smul_apply,Nat.choose_one_right,
    add_comm 1 i,nsmul_eq_mul] at hh
  rw [dX_algebraMap,hh,map_mul,map_natCast]
theorem succ_ne (h : i+1 ≤ 136504) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct {x : Fin 5 → BaseField} (hx : x 0 = ι y) (hM : M.Regular)
    (he : M.Exact x) (hb : eval x M.B ≠ 0) (hi : i ≤ 136504) :
    eval x (M.num i) = eval x M.B ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x M.loss = dX (eval x M.B) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,←show M.turn M.B = _ from hM,he]
  induction i with
  | zero => rw [num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,hasse_step]
    apply mul_left_cancel₀ (succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Motor
end Iris71.Geo.Ruling
end
end

/- IrisRulingImplicit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
def implicitMotor (H : Raw) : Motor := {
  B := (pderiv 2 H)^2
  force := pderiv 2 H * move H
  loss := 2*(pderiv 2 H * move (pderiv 2 H) - move H * pderiv 2 (pderiv 2 H)) }
def activeMotor (H : Raw) : Motor := {
  B := Flow.slope H
  force := move (move H)
  loss := move (Flow.slope H) }
variable {H : Raw} {g : Decoders} {y : Polynomial L} {c : L} {n : ℕ} {s z : K} {Γ : Finset K}
theorem implicit_regular (H : Raw) : (implicitMotor H).Regular := by
  simp only [Motor.Regular,Motor.turn,implicitMotor,sq,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem active_regular (h : degreeOf 2 H = 0) : (activeMotor H).Regular := by
  have he : pderiv 2 (pderiv 1 H) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm
      (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans h.le)))
  simp only [Motor.Regular,Motor.turn,activeMotor,Flow.slope,two_mul,map_add,he]
  ring
theorem move_total (H : Raw) :
    eval (coords y c n) (move H) + eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) =
    dX (eval (coords y c n) H) := by
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ + (eval (coords y c n) (pderiv 0 H)*dX (coords y c n 0) +
    (eval (coords y c n) (pderiv 1 H)*dX (coords y c n 1) +
     eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) +
     eval (coords y c n) (pderiv 3 H)*dX (coords y c n 3) +
     eval (coords y c n) (pderiv 4 H)*dX (coords y c n 4)))
  rw [phys0,phys1,phys3,phys4]
  simp only [move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
  ring
theorem implicit_exact (hz : eval (coords y c n) H = 0) :
    (implicitMotor H).Exact (coords y c n) := by
  apply Motor.turn_coords
  have he := move_total (y:=y) (c:=c) (n:=n) H
  rw [hz,dX_zero] at he
  simp only [implicitMotor,map_mul,map_pow]
  linear_combination eval (coords y c n) (pderiv 2 H)*he
theorem active_slope (hw : degreeOf 2 H = 0) : pderiv 2 (move H) = Flow.slope H := by
  have hm : degreeOf 2 (pderivX H) = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp hw.le _ (support_pderivX_subset H h))
  have ha (F : Raw) (hf : degreeOf 2 F = 0) : pderiv 2 F = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hf)
  have h₁ (i : Fin 5) : pderiv 2 (pderiv i H) = 0 :=
    ha _ (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans hw.le))
  simp only [move,drift,Flow.slope,two_mul,map_add,ha _ hm,Derivation.leibniz,smul_eq_mul,h₁,
    pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 5) ≠ 2)]
  ring
theorem active_exact (hw : degreeOf 2 H = 0) (hz : eval (coords y c n) H = 0) :
    (activeMotor H).Exact (coords y c n) := by
  apply Motor.turn_coords
  have he := move_total (y:=y) (c:=c) (n:=n) (move H)
  rw [coords_eval H hw,hz,dX_zero,dX_zero,active_slope hw] at he
  exact he
theorem Motor.sample (M : Motor) (hm : M.Regular)
    (he : M.Exact (physicalPoint g s z))
    (hb : eval (point g s z) (includeRaw M.B) ≠ 0) {i : ℕ} (hi : i ≤ 136504) :
    eval (point g s z) (includeRaw (M.num i)) = eval (point g s z) (includeRaw M.B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  rw [←aeval_eq_eval,raw_eval] at hb
  rw [←aeval_eq_eval,raw_eval,raw_eval]
  have hn : eval (physicalPoint g s z) M.B ≠ 0 := fun h => hb (by rw [h,map_zero])
  rw [M.correct (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem implicit_reads (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0) :
    Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
      (fun i => includeRaw ((implicitMotor H).num i)) 136504 := by
  intro z hm i hi
  refine Motor.sample _ (implicit_regular _) ?_ (hb z hm) hi
  apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
  have he := hz z hm
  rw [raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  exact he
end Iris71.Geo.Ruling
end
end

/- IrisRulingRates -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable {F G H : Raw} {d w m n : ℕ} {a b : Fin 2 → ℕ}
def Bound (F : Raw) (d w : ℕ) (a : Fin 2 → ℕ) : Prop :=
  F ∈ boxSpace slots BaseField d w a
theorem bound_iff : Bound F d w a ↔
    ∀ e ∈ F.support, e 0+e 1+e 2 ≤ d ∧ e 1+2*e 2 ≤ w ∧ e 3 ≤ a 0 ∧ e 4 ≤ a 1 := by
  rw [Bound,boxSpace,mem_restrictSupport_iff]
  constructor
  · exact fun h _ he => ⟨(h he).1,(h he).2.1,(h he).2.2 0,(h he).2.2 1⟩
  intro h e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h e he
  exact ⟨h₁,h₂,fun i => by fin_cases i <;> first | exact h₃ | exact h₄⟩
theorem bound_raw : Bound F d w a ↔ includeRaw F ∈ boxSpace slots Ω d w a := by
  rw [Bound,boxSpace,boxSpace,mem_restrictSupport_iff,mem_restrictSupport_iff,raw_support]
theorem Bound.mono (h : Bound F d w a) (hd : d ≤ m) (hw : w ≤ n) (ha : ∀ i, a i ≤ b i) :
    Bound F m n b := box_incl slots hd hw ha h
theorem Bound.mono_idx (h : Bound F d w a) (hw : w ≤ n) : Bound F d n a :=
  h.mono le_rfl hw (fun _ => le_rfl)
theorem Bound.mul (h : Bound F d w a) (h' : Bound G m n b) :
    Bound (F*G) (d+m) (w+n) (fun i => a i + b i) := box_mul slots h h'
theorem Bound.add (h : Bound F d w a) (h' : Bound G d w a) :
    Bound (F+G) d w a := (boxSpace ..).add_mem h h'
theorem Bound.sub (h : Bound F d w a) (h' : Bound G d w a) :
    Bound (F-G) d w a := (boxSpace ..).sub_mem h h'
theorem Bound.const_mul (h : Bound F d w a) (c : BaseField) :
    Bound (C c*F) d w a := by
  rw [←smul_eq_C_mul];exact (boxSpace ..).smul_mem _ h
theorem Bound.nat_mul (h : Bound F d w a) (k : ℕ) : Bound ((k:Raw)*F) d w a := by
  simpa using h.const_mul k
theorem Bound.two_mul (h : Bound F d w a) : Bound (2*F) d w a := by
  rw [_root_.two_mul];exact h.add h
theorem Bound.third (h : Bound F d w a) : Bound (pderiv 2 F) d (w-2) a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem Bound.second (h : Bound F d w a) : Bound (pderiv 1 F) d (w-1) a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem Bound.hop (h : Bound F d w a) (i j : Fin 5)
    (hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) : Bound (v j * pderiv i F) d (w+1) a := by
  apply bound_iff.mpr
  intro e he
  rw [support_X_mul] at he
  obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp he
  have hh := bound_iff.mp h _ (support_partial hm)
  change (Finsupp.single j (1:ℕ)+m) 0 + (Finsupp.single j (1:ℕ)+m) 1 +
    (Finsupp.single j (1:ℕ)+m) 2 ≤ d ∧ (Finsupp.single j (1:ℕ)+m) 1 +
    2*(Finsupp.single j (1:ℕ)+m) 2 ≤ w+1 ∧ (Finsupp.single j (1:ℕ)+m) 3 ≤ a 0 ∧
    (Finsupp.single j (1:ℕ)+m) 4 ≤ a 1
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hh ⊢ <;> omega
theorem Bound.move (h : Bound F d w a) : Bound (Flow.move F) d (w+1) a := by
  have he : Bound (pderivX F) d w a :=
    bound_iff.mpr fun _ he => bound_iff.mp h _ (support_pderivX_subset F he)
  rw [Flow.move,drift,Flow.slope,mul_left_comm (v 2) 2]
  exact ((he.mono_idx (Nat.le_succ _)).add (h.hop _ _ (.inl ⟨rfl,rfl⟩))).add
    (h.hop _ _ (.inr ⟨rfl,rfl⟩)).two_mul
end Iris71.Geo.Ruling
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingSpeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open MvPolynomial Finset Flow Atlas71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w m n : ℕ} {a b : Fin 2 → ℕ} {M : Motor}
structure Speed (M : Motor) (d w : ℕ) (a : Fin 2 → ℕ) : Prop where
  positive : 1 ≤ w
  range : w ≤ d
  denominator : Bound M.B d (w-1) a
  force : Bound M.force d (w+2) a
  loss : Bound M.loss d w a
theorem Speed.num (q : Speed M d w a) (i : ℕ) :
    Bound (M.num i) ((5+i)*d) ((5+i)*w) (fun j => (5+i)*a j) := by
  have h₀ := q.positive
  have h₁ := q.range
  induction i with
  | zero =>
    rw [Motor.num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have h₂ : 2 ≤ (5+i)*w := by rw [add_mul];omega
    rw [Motor.num,Motor.turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact (q.denominator.mul ih.move).mono (by omega) (by omega)
          (fun j => by omega)
      exact (q.force.mul ih.third).mono (by omega) (by omega)
        (fun j => by omega)
    exact ((q.loss.nat_mul i).mul ih).mono (by omega) (by omega)
      (fun j => by omega)
theorem Speed.tile_B (q : Speed M d w a) : includeRaw M.B ∈ tile slots d w a 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (q.denominator.mono_idx (Nat.sub_le ..))
theorem Speed.tile_G (q : Speed M d w a) (i : ℕ) :
    includeRaw (M.num i) ∈ tile slots d w a (5+i) := bound_raw.mp (q.num i)
theorem implicit_speed (h : Bound H d w a) (hw : 1 ≤ w) (hd : w ≤ d) :
    Speed (implicitMotor H) (2*d) (2*w) (fun i => 2*a i) := by
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · simp only [implicitMotor,sq]
    exact (h.third.mul h.third).mono (by omega) (by omega) (fun i => by omega)
  · exact (h.third.mul h.move).mono (by omega) (by omega) (fun i => by omega)
  apply Bound.two_mul
  exact Bound.sub
    ((h.third.mul h.third.move).mono (by omega) (by omega) (fun i => by omega))
    ((h.move.mul h.third.third).mono (by omega) (by omega) (fun i => by omega))
theorem active_speed (h : Bound H d w a) (hw : 1 ≤ w) (hd : w ≤ d) :
    Speed (activeMotor H) d w a := by
  refine ⟨hw,hd,h.second.two_mul,h.move.move,?_⟩
  exact h.second.two_mul.move.mono_idx (by omega)
end Iris71.Geo.Ruling
end
end

/- IrisRulingPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {a : Fin 2 → ℕ} {M : Motor}
variable {P : Ideal R} {g : Decoders} {s : K} {t Γ : Finset K}
theorem Speed.price (q : Speed M d w a) (hp : P.IsPrime) (hn : dim P = n)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hon : On g s P Γ)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n * mixed P (List.replicate n (tile slots d w a 2)) :=
  (Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).price q.range
    q.tile_B (fun i _ => q.tile_G i) hg hh hs hc hb (point_injective g s).injOn
    hp le_rfl hn hon
theorem implicit_sep (z : K) :
    eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 ↔
      aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0 := by
  simp only [implicitMotor,map_pow,includeRaw,pderiv_map,aeval_eq_eval,ne_eq,
    pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)]
theorem implicit_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w a) (hp : P.IsPrime) (hn : dim P = n)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hon : On g s P Γ)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n *
      mixed P (List.replicate n (tile slots (2*d) (2*w) (fun i => 2*a i) 2)) := by
  have ha' : ∀ i, 0 < 2*a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P := by
    intro i
    rcases ha i with h|h
    · exact .inl (by omega)
    · exact .inr h
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  exact (implicit_speed (bound_raw.mpr hF) hw hd).price hp hn ha' hg hh hs hon
    (implicit_reads hz he) he
end Iris71.Geo.Ruling
end
end

/- IrisRulingJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
def jets (g : Decoders) (s z : K) : Fin 3 → Ω := point g s z ∘ xSlot slots
theorem jets_inj (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) : Set.InjOn (jets g s) ↑Γ := by
  obtain ⟨r,B,V,F,a,q,_⟩ := hg
  intro x hx y hy he
  apply q.inj (hs hx) (hs hy)
  exact embed_injective (congrFun he 0)
theorem jets_eval (g : Decoders) (s z : K) (F : JetRing) :
    eval (jets g s z) F = eval (point g s z) (fromJet F) :=
  (eval_rename _ _ _).symm
theorem pull_jet (hf : F ∈ tile slots d w ![0,0] n) :
    ∃ f : JetRing, f ∈ tile threeSlots d w (fun _ => 0) n ∧ fromJet f = F := by
  have hh : (fun i => n * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [tile,hh,←carry_box] at hf
  obtain ⟨f,hm,he⟩ := hf
  exact ⟨f,by simp only [tile,mul_zero];exact hm,he⟩
theorem Speed.jet_price (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
  obtain ⟨A,hA,ha⟩ := pull_jet q.tile_B
  choose G hG hg' using fun i => pull_jet (q.tile_G i)
  have he : Coverage J threeSlots d w (fun _ => 0) :=
    Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i => Fin.elim0 i)
  refine he.price q.range hA (fun i _ => hG i) hg hh hs ?_ ?_
    (jets_inj hg hs) hp le_rfl hn hon
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact hb z hz
theorem static_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact hq.jet_price hp hn hg hh hs hon (implicit_reads hz he) he
end Iris71.Geo.Ruling
end
end

/- IrisRulingGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open Atlas71.Multi (deriv_degree)
local notation "v" => MvPolynomial.X
variable {H : Raw} {d : ℕ} {P : Ideal R} {F R₀ D N Q : R}
theorem freeW_add (h : degreeOf 2 F = 0) (h' : degreeOf 2 Q = 0) :
    degreeOf 2 (F+Q) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le h.le h'.le))
theorem freeW_mul (h : degreeOf 2 F = 0) (h' : degreeOf 2 Q = 0) :
    degreeOf 2 (F*Q) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h,h']))
theorem freeW_pow (h : degreeOf 2 F = 0) (n : ℕ) :
    degreeOf 2 (F^n) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by simp [h]))
theorem clear_W (hq : Q = N + v 2*D) (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0) (F : R) :
    ∃ (n : ℕ) (q f : R), degreeOf 2 f = 0 ∧ F*D^n = q*Q+f := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,C c,degreeOf_C ..,by simp⟩
  | add g h hg hh =>
    obtain ⟨m,q,f,hf,he⟩ := hg
    obtain ⟨n,r,k,hk,hv⟩ := hh
    refine ⟨m+n,q*D^n+r*D^m,f*D^n+k*D^m,
      freeW_add (freeW_mul hf (freeW_pow hd _)) (freeW_mul hk (freeW_pow hd _)),?_⟩
    rw [pow_add]
    linear_combination D^n * he + D^m * hv
  | mul_X g i hg =>
    obtain ⟨m,q,f,hf,he⟩ := hg
    by_cases hi : i = 2
    · subst i
      refine ⟨m+1,q*v 2*D+f,-(f*N),by rw [degreeOf_neg];exact freeW_mul hf hn,?_⟩
      rw [pow_succ]
      linear_combination v 2*D * he - f*hq
    refine ⟨m,q*v i,f*v i,freeW_mul hf (degreeOf_X_of_ne (Ne.symm hi)),?_⟩
    linear_combination v i * he
structure Graph (P : Ideal R) (H : Raw) : Prop where
  prime : P.IsPrime
  free : degreeOf 2 H = 0
  test : ∀ f : R, degreeOf 2 f = 0 → (f ∈ P ↔ includeRaw H ∣ f)
  live : includeRaw (Flow.slope H) ∉ P
  law : includeRaw (move H) ∈ P
theorem graph_of_plane (hp : P.IsPrime) (q : PlaneLaw P F d) (l : Lift F H)
    (hy : 0 < planeY F) (hl : planeY F < p7000)
    (he : F ∣ includeRaw H) (hz : includeRaw (move H) ∈ P) : Graph P H := by
  obtain ⟨a,ha,hα⟩ := l.proportional he
  obtain ⟨hw,hn⟩ := l.regular hy hl q.free he
  refine ⟨hp,(l.fits q.free).free,?_,fun h => hn ((q.test _ hw).mp h),hz⟩
  intro f hf
  rw [q.test f hf,hα]
  refine ⟨fun h => dvd_trans ?_ h,fun h => dvd_trans (dvd_mul_left ..) h⟩
  exact ⟨C a⁻¹,by rw [mul_right_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]⟩
theorem Graph.main (q : Graph P H) : includeRaw H ∈ P :=
  (q.test _ ((raw_var _ _).trans q.free)).mpr dvd_rfl
theorem Graph.eliminate (q : Graph P H) (hf : F ∈ P) :
    ∃ (n : ℕ) (A B : R), F*includeRaw (Flow.slope H ^ n) =
      A*includeRaw (move H)+B*includeRaw H := by
  have h₀ : degreeOf 2 (pderivX H) = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp q.free.le _ (support_pderivX_subset H h))
  have h₁ (i : Fin 5) : degreeOf 2 (pderiv i H) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ H).trans q.free.le)
  have hD : degreeOf 2 (includeRaw (Flow.slope H)) = 0 := by
    rw [raw_var,Flow.slope,two_mul]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le (h₁ 1).le (h₁ 1).le))
  have hN : degreeOf 2 (includeRaw (drift H)) = 0 := by
    rw [drift,map_add,map_mul,show includeRaw (v 1) = v 1 from map_X ..]
    exact freeW_add ((raw_var ..).trans h₀)
      (freeW_mul (degreeOf_X_of_ne (by decide)) ((raw_var ..).trans (h₁ 0)))
  have hQ : includeRaw (move H) = includeRaw (drift H) + v 2*includeRaw (Flow.slope H) := by
    rw [move,map_add,map_mul,show includeRaw (v 2) = v 2 from map_X ..]
  obtain ⟨n,A,f,hw,he⟩ := clear_W hQ hD hN F
  have hm : f ∈ P := by
    apply (P.add_mem_iff_right (P.mul_mem_left A q.law)).mp
    rw [←he];exact P.mul_mem_right _ hf
  obtain ⟨B,hB⟩ := (q.test _ hw).mp hm
  exact ⟨n,A,B,by rw [map_pow,he,hB,mul_comm _ B]⟩
end Iris71.Geo.Ruling
end
end

/- IrisRulingTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow
variable {H f g : Raw} {P : Ideal R} {F : R} {M : Motor}
theorem Motor.turn_add (M : Motor) (f g : Raw) : M.turn (f+g) = M.turn f+M.turn g := by
  simp only [Motor.turn,move,drift,Flow.slope,pderivX_add,map_add]
  ring
theorem Graph.decompose (q : Graph P H) (hf : F ∈ P) (l : Ω →ₗ[BaseField] BaseField) :
    ∃ (n : ℕ) (A B : Raw), extract l F * (Flow.slope H)^n = A*move H+B*H := by
  obtain ⟨n,A,B,he⟩ := q.eliminate hf
  have hh := congrArg (extract l) he
  rw [extract_add,extract_mul,extract_mul,extract_mul] at hh
  exact ⟨n,_,_,hh⟩
theorem Graph.contract (q : Graph P H) (hf : F ∈ P) (l : Lift F f) : includeRaw f ∈ P := by
  obtain ⟨L,rfl⟩ := l.source
  obtain ⟨n,A,B,he⟩ := q.decompose hf L
  have hm : includeRaw (extract L F) * includeRaw (Flow.slope H)^n ∈ P := by
    rw [←map_pow,←map_mul,he,map_add,map_mul,map_mul]
    exact P.add_mem (P.mul_mem_left _ q.law) (P.mul_mem_left _ q.main)
  exact (q.prime.mem_or_mem hm).resolve_right fun h => q.live (q.prime.mem_of_pow_mem n h)
theorem unit_projection : ∃ l : Ω →ₗ[BaseField] BaseField, l 1 = 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (one_ne_zero : (1:Ω) ≠ 0)
  exact ⟨(l 1)⁻¹ • l,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hl]⟩
theorem Graph.raw_decompose (q : Graph P H) (hf : includeRaw f ∈ P) :
    ∃ (n : ℕ) (A B : Raw), f * (Flow.slope H)^n = A*move H+B*H := by
  obtain ⟨l,hl⟩ := unit_projection
  have he : extract l (includeRaw f) = f := by
    have hh := extract_mul l (C 1) f
    rw [extract_C,hl,map_one,map_one,one_mul,one_mul] at hh
    exact hh
  rw [←he]
  exact q.decompose hf l
theorem Graph.tangent (q : Graph P H) (hf : f ∈ P.comap includeRaw) :
    (activeMotor H).turn f ∈ P.comap includeRaw := by
  let J := P.comap includeRaw
  have hp := q.prime.comap includeRaw
  have hm : H ∈ J := q.main
  have hq : move H ∈ J := q.law
  have h₁ : (activeMotor H).turn H ∈ J := by
    have hw : pderiv 2 H = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h q.free)
    rw [Motor.turn,hw,mul_zero,sub_zero];exact J.mul_mem_left _ hq
  have h₂ : (activeMotor H).turn (move H) = 0 := by
    simp only [Motor.turn,activeMotor,active_slope q.free];ring
  obtain ⟨n,A,B,he⟩ := q.raw_decompose (f:=f) hf
  have hh : (activeMotor H).turn (f * (Flow.slope H)^n) ∈ J := by
    rw [he,Motor.turn_add,Motor.turn_mul,Motor.turn_mul,h₂,mul_zero,add_zero]
    exact J.add_mem (J.mul_mem_left _ hq)
      (J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ h₁))
  rw [Motor.turn_mul] at hh
  have h₃ := (J.add_mem_iff_left (J.mul_mem_right _ hf)).mp hh
  exact (hp.mem_or_mem h₃).resolve_right fun h => q.live (hp.mem_of_pow_mem n h)
end Iris71.Geo.Ruling
end
end

/- IrisRulingTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow
variable {H f g : Raw} {P : Ideal R} {F : R} {M N : Motor} {J : Ideal Raw}
structure Along (J : Ideal Raw) (M N : Motor) : Prop where
  prime : J.IsPrime
  left : M.Regular
  right : N.Regular
  tangent : ∀ {f : Raw}, f ∈ J → M.turn f ∈ J
  live : N.B ∉ J
  pair : ∀ v, N.B * M.turn v - M.B * N.turn v ∈ J
theorem Along.denom (q : Along J M N) : M.turn N.B - M.B*N.loss ∈ J := by
  have h := q.pair N.B
  rw [show N.turn N.B = _ from q.right,mul_left_comm M.B] at h
  refine (q.prime.mem_or_mem ?_).resolve_left q.live
  rw [mul_sub]
  exact h
def gap (M N : Motor) (i : ℕ) : Raw := N.B^i * M.num i - M.B^i * N.num i
theorem gap_step (h : M.Regular) (i : ℕ) :
    gap M N (i+1) = C (↑(i+1:ℕ):BaseField)⁻¹ *
      (N.B * M.turn (gap M N i) -
        (i:Raw)*(N.B*M.loss + M.B*N.loss)*gap M N i +
        M.B^i*(N.B*M.turn (N.num i) - M.B*N.turn (N.num i)) -
        (i:Raw)*N.B^i*M.num i*(M.turn N.B-M.B*N.loss)) := by
  rw [gap,gap,Motor.turn_sub,Motor.turn_mul,Motor.turn_mul,Motor.turn_pow,Motor.turn_pow,
    show M.turn M.B = _ from h,Motor.num,Motor.num]
  cases i with
  | zero => simp;ring
  | succ i =>
    simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
    ring
theorem Along.gaps (q : Along J M N) (i : ℕ) : gap M N i ∈ J := by
  induction i with
  | zero => simp [gap,Motor.num]
  | succ i ih =>
    rw [gap_step q.left]
    apply J.mul_mem_left
    exact J.sub_mem (J.add_mem (J.sub_mem (J.mul_mem_left _ (q.tangent ih)) (J.mul_mem_left _ ih))
      (J.mul_mem_left _ (q.pair _))) (J.mul_mem_left _ q.denom)
theorem Graph.along (q : Graph P H) (hf : includeRaw f ∈ P)
    (hb : includeRaw (pderiv 2 f) ∉ P) :
    Along (P.comap includeRaw) (activeMotor H) (implicitMotor f) := by
  let J := P.comap includeRaw
  have hp := q.prime.comap includeRaw
  refine ⟨hp,active_regular q.free,implicit_regular _,fun h => q.tangent h,
    fun h => hb (hp.mem_of_pow_mem 2 h),?_⟩
  intro v
  have hh : (activeMotor H).turn f ∈ J := q.tangent hf
  have he := J.mul_mem_left (pderiv 2 f * pderiv 2 v) hh
  convert he using 1
  simp only [implicitMotor,Motor.turn]
  ring
theorem Graph.recover (q : Graph P H) (hf : includeRaw f ∈ P)
    (hb : includeRaw (pderiv 2 f) ∉ P) {x : Fin 5 → Ω} (hx : x ∈ zeroLocus Ω P)
    (hi : eval x (includeRaw (implicitMotor f).B) ≠ 0) (n : ℕ) (v : Ω)
    (h : eval x (includeRaw ((implicitMotor f).num n)) =
      eval x (includeRaw (implicitMotor f).B)^n * v) :
    eval x (includeRaw ((activeMotor H).num n)) = eval x (includeRaw (activeMotor H).B)^n * v := by
  have he := hx _ (show includeRaw (gap (activeMotor H) (implicitMotor f) n) ∈ P from
    (q.along hf hb).gaps n)
  rw [aeval_eq_eval,gap] at he
  simp only [map_sub,map_mul,map_pow,h] at he
  exact mul_left_cancel₀ (pow_ne_zero n hi) ((sub_eq_zero.mp he).trans (mul_left_comm ..))
end Iris71.Geo.Ruling
end
end

/- IrisRulingMoved -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H f : Raw} {d w n h : ℕ} {a : Fin 2 → ℕ} {M : Motor}
variable {P J : Ideal R} {g : Decoders} {s : K} {t Γ Λ : Finset K} {x : K → Fin 5 → Ω}
def Agrees (x : K → Fin 5 → Ω) (g : Decoders) (s : K) (Γ : Finset K) : Prop :=
  ∀ z ∈ Γ, x z ∘ xSlot slots = jets g s z
theorem Agrees.inj (e : Agrees x g s Γ) (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) :
    Set.InjOn x ↑Γ := by
  intro z hz y hy he
  apply jets_inj hg hs hz hy
  rw [←e z hz,←e y hy,he]
theorem Agrees.static (e : Agrees x g s Γ) {F : R} {i : ℕ}
    (ha : F ∈ tile slots d w ![0,0] i) (z : K) (hz : z ∈ Γ) :
    eval (x z) F = eval (point g s z) F := by
  obtain ⟨b,_,rfl⟩ := pull_jet ha
  rw [fromJet,eval_rename,e z hz]
  exact jets_eval g s z b
structure BaseReading (f : Raw) (P : Ideal R) (d w : ℕ) : Prop where
  speed : Speed (implicitMotor f) d w ![0,0]
  main : includeRaw f ∈ P
  live : includeRaw (pderiv 2 f) ∉ P
structure Shifted (f : Raw) (P : Ideal R) (x : K → Fin 5 → Ω) (g : Decoders) (s : K)
    (Γ : Finset K) : Prop where
  agrees : Agrees x g s Γ
  on : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P
  static : ∀ z ∈ Γ, aeval (point g s z) (includeRaw f) = 0
  sep : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw f)) ≠ 0
theorem Shifted.weaken (q : Shifted f P x g s Γ) (hl : Λ ⊆ Γ) : Shifted f P x g s Λ :=
  ⟨fun z hz => q.agrees z (hl hz),fun z hz => q.on z (hl hz),
    fun z hz => q.static z (hl hz),fun z hz => q.sep z (hl hz)⟩
theorem Shifted.live (q : Shifted f P x g s Γ) (r : BaseReading f P d w) (z : K) (hz : z ∈ Γ) :
    eval (x z) (includeRaw (implicitMotor f).B) ≠ 0 := by
  rw [q.agrees.static r.speed.tile_B z hz]
  exact (implicit_sep _).mpr (q.sep z hz)
theorem Shifted.reads (q : Shifted f P x g s Γ) (r : BaseReading f P d w) :
    Reads x g Γ (includeRaw (implicitMotor f).B)
      (fun i => includeRaw ((implicitMotor f).num i)) 136504 := by
  have he := implicit_reads q.static (fun z hz => (implicit_sep _).mpr (q.sep z hz))
  intro z hz i hi
  rw [q.agrees.static (r.speed.tile_G i) z hz,q.agrees.static r.speed.tile_B z hz]
  exact he z hz i hi
theorem Shifted.active (q : Shifted f P x g s Γ) (r : BaseReading f P d w) (p : Graph P H) :
    Reads x g Γ (includeRaw (activeMotor H).B)
      (fun i => includeRaw ((activeMotor H).num i)) 136504 :=
  fun z hz i hi => p.recover r.main r.live (q.on z hz) (q.live r z hz) i _
    (q.reads r z hz i hi)
theorem Speed.mass (q : Speed M d w a)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ J)
    (hp : J.IsPrime) (hn : dim J = n)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hi : Set.InjOn x ↑Γ)
    (hc : Reads x g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (x z) (includeRaw M.B) ≠ 0) :
    mass x Γ n J ≤ 65611^n * mixed J (List.replicate n (tile slots d w a 2)) :=
  ((Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).ladder q.range
    q.tile_B (fun i _ => q.tile_G i)).mass_bound hg hh hs hc hb hi hp le_rfl hn
end Iris71.Geo.Ruling
end
end

/- IrisRulingCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {L : List (Ideal (MvPolynomial σ Ω))} {u : Finset K}
variable {t n d : ℕ} {g : MvPolynomial σ Ω} {b : ℚ}
variable {D : Submodule Ω (MvPolynomial σ Ω)}
variable {l : List (Submodule Ω (MvPolynomial σ Ω))}
theorem mass_card (hp : P.IsPrime) (hd : dim P = n) (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P) :
    (u.card : ℚ) ≤ mass x u n P := by
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n P := Finset.sum_le_sum (fun z hx => probe_lower hp hd (hz z hx))
theorem mass_cut (H : Divisor P g n L) (hl : ProperList l) (hlen : l.length = n)
    (hD : Good D) (hQ : g ∈ D)
    (ha : ∀ J ∈ L, mass x u n J ≤ b * mixed J l) (hb : 0 ≤ b)
    (hτ : ∀ z ∈ u, g ∈ thick (x z) t) :
    (t:ℚ) * mass x u (n+1) P ≤ b * mixed P (D::l) := by
  have hh : ∑ z ∈ u, (L.map ((probe (x z)).mass n)).sum ≤
      b * (L.map (fun J => mixed J l)).sum := by
    clear H
    induction L with
    | nil => simp
    | cons J L ih =>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
      exact add_le_add (ha J (List.mem_cons_self ..)) (ih (fun _ h => ha _ (List.mem_cons_of_mem _ h)))
  have hh' := H.globals _ _ hl hlen hD hQ
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
  rw [mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun z hz => H.germs _ _ (probe_order (hτ z hz))
theorem mass_subdivide (P : Ideal A) (x : K → σ → Ω) (u : Finset K) (n : ℕ) (p : K → Prop) :
    mass x u n P = mass x (u.filter p) n P + mass x (u.filter (fun z => ¬p z)) n P :=
  (Finset.sum_filter_add_sum_filter_not u p _).symm
theorem mass_filter (P : Ideal A) (x : K → σ → Ω) (u : Finset K) (n : ℕ) :
    mass x u n P = mass x (u.filter fun z => x z ∈ zeroLocus Ω P) n P :=
  (Finset.sum_subset (filter_subset _ _) (fun z hz hn =>
    probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩)))).symm
theorem mass_curve (hp : P.IsPrime) (hd : dim P = 1) (hi : Set.InjOn x ↑u)
    (hD : Good D) (hQ : g ∈ D) (hg : g ∉ P)
    (hz : ∀ z ∈ u, aeval (x z) g = 0) : mass x u 1 P ≤ mixed P [D] := by
  obtain ⟨L,H⟩ := proper_cut (n:=0) hp hg hd
  have he := mass_cut H (l:=[]) (by simp [ProperList]) rfl hD hQ (b:=1)
    (fun J hj => by rw [one_mul];exact mass_zero (H.has J hj).1 (H.has J hj).2.2.2 hi)
    zero_le_one (fun z hz' => thick_one.mpr (hz z hz'))
  simpa using he
end Iris71.Geo.Ruling
end
end

/- IrisRulingSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {u : Finset K} {x : K → Fin 5 → Ω}
variable {g : R} {D E : System} {c : Ω}
theorem slicing_mem (c : Ω) : v 3 - C c ∈ S := by
  apply S.sub_mem
  · rw [S_varied,varied]
    exact Submodule.subset_span (by simp)
  exact Submodule.one_le.mpr S_good.1 (Submodule.mem_one.mpr ⟨c,rfl⟩)
theorem choose_slice (L : List (Ideal R)) :
    ∃ bad : Finset Ω, ∀ c ∉ bad, ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J := by
  let pick (J : Ideal R) := if h : ∃ a : Ω, v 3-C a ∈ J then h.choose else 0
  refine ⟨L.toFinset.image pick,?_⟩
  intro c hc J hj hp hv
  have he : ∃ a : Ω, v 3-C a ∈ J := ⟨c,hv⟩
  have hh : v 3-C (pick J) ∈ J := by
    unfold pick;rw [dif_pos he];exact he.choose_spec
  have hz : C (pick J-c) ∈ J := by
    rw [map_sub]
    convert J.sub_mem hv hh using 1
    ring
  have hu : pick J = c := by
    by_contra hn
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hn)).map _))
  exact hc (Finset.mem_image.mpr ⟨J,List.mem_toFinset.mpr hj,hu⟩)
theorem slice_thick (hs : ∀ z ∈ u, x z 3 = c) (z : K) (hz : z ∈ u) :
    v 3-C c ∈ thick (x z) 1 := by
  rw [thick_one,map_sub,aeval_X,aeval_C,hs z hz];exact sub_self _
theorem slice_main (hp : Parent P false) (hD : Good D) (hs : ∀ z ∈ u, x z 3 = c)
    (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 2 → mass x u 2 J ≤ 65611^2 * mixed J [D,D]) :
    (u.card:ℚ) ≤ 65611^2 * mixed P [S,D,D] := by
  obtain ⟨L,H⟩ := proper_cut (n:=2) hp.prime (seed_first hp.seeds c) hp.size
  have hl : ProperList [D,D] := by simpa [ProperList] using hD
  have hh := mass_cut H hl rfl S_good (slicing_mem c)
    (fun J hj => h J (H.has J hj).1 (H.has J hj).2.2.2) (by norm_num) (slice_thick hs)
  rw [Nat.cast_one,one_mul] at hh
  exact (mass_card hp.prime hp.size hz).trans hh
theorem slice_error (hp : Parent P false) (hD : Good D) (hE : Good E)
    (hs : ∀ z ∈ u, x z 3 = c) (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (H : Divisor P (g^2) 2 L) (hq : g^2 ∈ D) (hg : ∀ z ∈ u, eval (x z) g = 0)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 1 → mass x u 1 J ≤ 65611 * mixed J [E]) :
    2*(u.card:ℚ) ≤ 65611 * mixed P [D,S,E] := by
  have hl : ProperList [E] := by simpa [ProperList] using hE
  have hh : ∀ J ∈ L, mass x u 2 J ≤ 65611 * mixed J [S,E] := by
    intro J hj
    obtain ⟨hj',_,_,hd⟩ := H.has J hj
    obtain ⟨L',H'⟩ := proper_cut (n:=1) hj' (he J hj hj') hd
    have ht := mass_cut H' hl rfl S_good (slicing_mem c)
      (fun J' hj => h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by norm_num) (slice_thick hs)
    simpa only [Nat.cast_one,one_mul] using ht
  have hτ (z : K) (hz : z ∈ u) : g^2 ∈ thick (x z) 2 := by
    rw [thick_eq_pow]
    exact Ideal.pow_mem_pow (thick_one.mpr (by rw [aeval_eq_eval];exact hg z hz)) _
  have hu := mass_cut H (hl.cons S_good) rfl hD hq hh (by norm_num) hτ
  rw [Nat.cast_ofNat] at hu
  exact (mul_le_mul_of_nonneg_left (mass_card hp.prime hp.size hz) (by norm_num)).trans hu
end Iris71.Geo.Ruling
end
end

/- IrisRulingCore -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {Γ t : Finset K} {x : K → Fin 5 → Ω}
variable {g : Koala73.Slices.Decoders} {s : K} {d w a b h k l : ℕ}
variable {H f : Raw} {M : Motor} {c : Ω} {e : Fin 2 → ℕ}
theorem Speed.weaken (q : Speed M d w ![0,0]) : Speed M d w ![1,1] := by
  have ha : ∀ i, (![0,0] : Fin 2 → ℕ) i ≤ (![1,1]: Fin 2 → ℕ) i := by
    intro i;fin_cases i <;> decide
  exact ⟨q.positive,q.range,q.denominator.mono le_rfl le_rfl ha,
    q.force.mono le_rfl le_rfl ha,q.loss.mono le_rfl le_rfl ha⟩
theorem Speed.square (q : Speed M d w e) : includeRaw M.B^2 ∈ tile slots d w e 2 := by
  rw [sq];exact tile_mul q.tile_B q.tile_B
theorem Shifted.main (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] := by
  apply slice_main hp (box_good ..) hx q.on
  intro J hj hd
  exact b₀.mass (fun i => .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs) (q.active r p) hn
theorem Shifted.error (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (b₀ : Speed (activeMotor H) k l e)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) = 0) :
    2*(Γ.card:ℚ) ≤ 65611 * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2] := by
  apply slice_error hp (box_good ..) (box_good ..) hx q.on hL b₀.square hn he
  intro J hj hd
  have ha : ∀ i, 0 < (![1,1]: Fin 2 → ℕ) i := by intro i;fin_cases i <;> decide
  have hc := r.speed.weaken.mass (fun i => .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs)
    (q.reads r) (q.live r)
  rw [pow_one] at hc;exact hc
def Core (P : Ideal R) (d w k l : ℕ) (e : Fin 2 → ℕ) :=
  65611^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] +
    65611/2 * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]
theorem Shifted.core (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J) :
    (Γ.card:ℚ) ≤ Core P d w k l e := by
  let u z := eval (x z) (includeRaw (Flow.slope H)) = 0
  let Λ := Γ.filter u
  let Λ' := Γ.filter fun z => ¬u z
  have hl : Λ ⊆ Γ := filter_subset _ _
  have hl' : Λ' ⊆ Γ := filter_subset _ _
  have h₁ := (q.weaken hl').main hp r p b₀ ha hg hh (hl'.trans hs)
    (fun z hz => hx z (hl' hz)) (fun _ hz => (mem_filter.mp hz).2)
  have h₂ := (q.weaken hl).error hp r b₀ hg hh (hl.trans hs)
    (fun z hz => hx z (hl hz)) hL he (fun _ hz => (mem_filter.mp hz).2)
  have hc : (Λ.card:ℚ) + Λ'.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not u
  unfold Core
  linarith only [hc,h₁,h₂]
end Iris71.Geo.Ruling
end
end

/- AtlasLast71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
def roll (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq (f : A) : roll k n f = finSuccEquiv k n (rename (finRotate (n+1)) f) := rfl
theorem shift_rotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem roll_degree (f : A) : (roll k n f).natDegree = degreeOf (Fin.last n) f := by
  rw [roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
    (finRotate (n+1)).injective]
theorem roll_rename (f : B) : roll k n (rename Fin.castSucc f) = Polynomial.C f := by
  let h : B →ₐ[k] Polynomial B := (roll k n).toAlgHom.comp (rename Fin.castSucc)
  let h' : B →ₐ[k] Polynomial B := Polynomial.CAlgHom
  have he : h = h' := by
    ext i : 1
    change roll k n (rename Fin.castSucc (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i)
    rw [roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
  exact AlgHom.congr_fun he f
theorem roll_eval (x : Fin n → k) (y : k) (f : A) :
    eval (Fin.snoc (α:=fun _ => k) x y) f =
      Polynomial.eval y (Polynomial.map (eval x) (roll k n f)) := by
  rw [roll_eq,←eval_eq_eval_mv_eval',eval_rename,Fin.snoc_eq_cons_rotate]
  rfl
theorem roll_support {d : Fin n →₀ ℕ}
    (h : d ∈ ((roll k n F).coeff i).support) :
    ∃ m ∈ F.support, ∀ j : Fin n, d j = m j.castSucc := by
  rw [roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
    (finRotate (n+1)).injective] at h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  refine ⟨m,hm,fun j => ?_⟩
  have hv := Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
  rw [he,shift_rotate,Finsupp.cons_succ] at hv
  exact hv
end Atlas71.Last
end
end

/- AtlasLastResult71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
theorem ideal_root [IsAlgClosed k] {I : Ideal (Polynomial k)} (h : (1:Polynomial k) ∉ I) :
    ∃ y : k, ∀ f ∈ I, Polynomial.eval y f = 0 := by
  let D := Submodule.IsPrincipal.generator I
  have hs : Ideal.span {D} = I := Ideal.span_singleton_generator I
  have hd : D.degree ≠ 0 := by
    intro he
    have hn : D ≠ 0 := fun he' => by simp [he'] at he
    have hd := Polynomial.eq_C_of_natDegree_eq_zero
      (show D.natDegree = 0 by rw [Polynomial.natDegree,he];rfl)
    have hc : D.coeff 0 ≠ 0 := fun hz => hn (by rw [hd,hz,map_zero])
    have hu : IsUnit D := by exact hd.symm ▸ (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
    exact h (by rw [←hs,Ideal.mem_span_singleton];exact hu.dvd)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root D hd
  refine ⟨y,?_⟩
  intro f hf
  rw [←hs,Ideal.mem_span_singleton] at hf
  obtain ⟨g,rfl⟩ := hf
  rw [Polynomial.eval_mul,hy.eq_zero,zero_mul]
theorem eliminate (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F) {G : A} (h : G ∈ P) :
    (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
      P.comap (rename Fin.castSucc : B →ₐ[k] A) := by
  have hn : (roll k n F).natDegree ≠ 0 := by rw [roll_degree];exact hg.ne'
  obtain ⟨p,q,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
    le_rfl le_rfl (.inl hn)
  rw [←roll_rename] at he
  have he' := congrArg (roll k n).symm he
  rw [map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply] at he'
  rw [Ideal.mem_comap,←he']
  exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
theorem lift_point [IsAlgClosed k] {x : Fin n → k}
    (hx : ∀ f : B, rename Fin.castSucc f ∈ P → eval x f = 0)
    (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F)
    (hc : eval x (roll k n F).leadingCoeff ≠ 0) :
    ∃ y : k, ∀ f ∈ P, eval (Fin.snoc (α:=fun _ => k) x y) f = 0 := by
  let φ := (Polynomial.mapRingHom (eval x)).comp (roll k n).toRingEquiv.toRingHom
  have hs : Function.Surjective φ :=
    (Polynomial.map_surjective _ (show Function.Surjective (eval x)
      from fun c => ⟨MvPolynomial.C c,eval_C _⟩)).comp (roll k n).surjective
  have hn : (1:Polynomial k) ∉ P.map φ := by
    intro h
    obtain ⟨G,hG,he⟩ := (Ideal.mem_map_iff_of_surjective φ hs).mp h
    have hr := hx _ (eliminate hf hg hG)
    change Polynomial.map (eval x) (roll k n G) = 1 at he
    rw [←Polynomial.resultant_map_map,he,←Polynomial.C_1,Polynomial.resultant_C_right,
      Polynomial.coeff_map,one_pow,mul_one] at hr
    exact pow_ne_zero _ hc hr
  obtain ⟨y,hy⟩ := ideal_root hn
  refine ⟨y,fun f h => ?_⟩
  rw [roll_eval]
  exact hy (φ f) (Ideal.mem_map_of_mem φ h)
end Atlas71.Last
end
end

/- AtlasLastImage71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
def thinMap : Fin 3 → Fin 4 := ![0,1,3]
theorem thinMap_inj : Function.Injective thinMap := by
  intro i j he;fin_cases i <;> fin_cases j <;> simp [thinMap] at *
theorem PlaneLaw.thin (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) :
    (P.comap appendT).comap (rename thinMap : JetRing →ₐ[Ω] FourJet) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  let v : Fin 3 → Fin 5 := Fin.castSucc ∘ thinMap
  let G : R := rename v f
  have h : G ∈ P := by
    change rename Fin.castSucc (rename thinMap f) ∈ P at hf
    rwa [MvPolynomial.rename_rename] at hf
  have he (i : Fin 5) (hi : ∀ j, v j ≠ i) : degreeOf i G = 0 := by
    by_contra hn
    obtain ⟨j,_,hj⟩ := mem_vars_rename v f (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j hj
  have hw := he 2 (by intro j;fin_cases j <;> decide)
  have ht := he 4 (by intro j;fin_cases j <;> decide)
  have hz : G = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := (q.test G hw).mp h
    rw [hg] at hn ht
    rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
    unfold planeB at hb
    omega
  rw [Ideal.mem_bot]
  exact MvPolynomial.rename_injective v (Fin.castSucc_injective 4 |>.comp thinMap_inj)
    (hz.trans (map_zero _).symm)
theorem PlaneLaw.proj_dim (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) :
    dim (P.comap appendT) = 3 := by
  have hu := dim_pullback appendT hp.prime
  have hl := dim_pullback (rename thinMap : JetRing →ₐ[Ω] FourJet) (hp.prime.comap appendT)
  rw [q.thin hb,dim_zero_ideal,Fintype.card_fin] at hl
  exact le_antisymm (hu.trans hp.size.le) hl
theorem nested_cast (f : JetRing) : appendT (appendS f) = fromJet f := by
  rw [MvPolynomial.rename_rename]
  have he : (Fin.castSucc ∘ Fin.castSucc : Fin 3 → Fin 5) = xSlot slots := by
    funext i;fin_cases i <;> rfl
  rw [he]
theorem PlaneLaw.cylinder (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hξ : ∀ f ∈ P, aeval ξ f = 0) (hδ : ∀ i : Fin 3, δ i.castSucc = ξ (xSlot slots i))
    (g : FourJet) (hg : appendT g ∈ P) : eval δ g = 0 := by
  obtain ⟨u,a,b,hu⟩ := jet_law hp
  obtain ⟨v,hv,he⟩ := prime_view hp.prime (Fin.castSucc_injective 4)
    (show dim (P.comap appendT)+1 = Fintype.card (Fin 4) by rw [q.proj_dim hp hb,Fintype.card_fin])
  have h₀ (w : FourJet) (hw : appendT w ∈ P) : v ∣ w := by
    have ht : w ∈ P.comap appendT := hw
    rw [he,Ideal.mem_span_singleton] at ht
    exact ht
  have hv' : appendT v ∣ fromJet u := by
    rw [←nested_cast]
    exact map_dvd _ (h₀ _ (by rw [nested_cast];exact hu.mem))
  have hh : fromJet u ∣ appendT g :=
    ((hu.prime.irreducible.dvd_iff.mp hv').resolve_left hv.not_isUnit).dvd.trans
      (map_dvd appendT (h₀ g hg))
  have hi' : appendS u ∣ g := by
    obtain ⟨t,ht⟩ := hh
    rw [←nested_cast] at ht
    have hx := congrArg (roll Ω 4) ht
    rw [map_mul,roll_rename,roll_rename] at hx
    have hm := congrArg (Polynomial.eval 0) hx
    rw [Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C] at hm
    exact ⟨_,hm⟩
  have hx := hξ _ hu.mem
  rw [fromJet,MvPolynomial.aeval_rename,← show δ ∘ Fin.castSucc = ξ ∘ xSlot slots from funext hδ] at hx
  obtain ⟨t,ht⟩ := hi'
  rw [ht,map_mul,MvPolynomial.eval_rename]
  change eval (δ ∘ Fin.castSucc) u = 0 at hx
  rw [hx,zero_mul]
end Iris71.Geo
end
end

/- AtlasLastTop71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
def topT (F : R) : FourJet := (roll Ω 4 F).leadingCoeff
def topS (F : R) : JetRing := (roll Ω 3 (topT F)).leadingCoeff
theorem topS_mem {m : Fin 3 →₀ ℕ} (h : m ∈ (topS F).support) :
    ∃ y ∈ F.support, ∀ i : Fin 3, m i = y (xSlot slots i) := by
  obtain ⟨w,hw,he⟩ := roll_support (F:=topT F) (i:=(roll Ω 3 (topT F)).natDegree) h
  obtain ⟨y,hy,hq⟩ := roll_support (F:=F) (i:=(roll Ω 4 F).natDegree) hw
  refine ⟨y,hy,fun i => (he i).trans ?_⟩
  have hh : i.castSucc.castSucc = xSlot slots i := by fin_cases i <;> rfl
  rw [← hh,hq]
theorem topS_clean (q : PlaneLaw P F d) :
    fromJet (topS F) ≠ 0 ∧ degreeOf 2 (fromJet (topS F)) = 0 ∧
    planeX (fromJet (topS F)) ≤ planeX F := by
  have hx : topT F ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 4).injective).mpr q.prime.ne_zero)
  have hy : topS F ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 3).injective).mpr hx)
  have hi : Function.Injective fromJet := MvPolynomial.rename_injective _ jet_inj
  refine ⟨(map_ne_zero_iff _ hi).mpr hy,?_,?_⟩
  · change degreeOf (xSlot slots 2) (fromJet (topS F)) = 0
    rw [fromJet,MvPolynomial.degreeOf_rename_of_injective jet_inj]
    apply Nat.eq_zero_of_le_zero
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨y,hy',h⟩ := topS_mem hm
    rw [h]
    exact MvPolynomial.degreeOf_le_iff.mp q.free.le _ hy'
  unfold planeX wt fromJet
  rw [MvPolynomial.support_rename_of_injective jet_inj]
  apply Finset.sup_le
  intro m hm
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
  obtain ⟨y,hy',he⟩ := topS_mem hx'
  apply le_trans _ (Finset.le_sup (f:=jetF slots) hy')
  simp only [jetF,Finsupp.mapDomain_apply_of_injective jet_inj,he,le_refl]
def jetAt (ξ : Fin 5 → Ω) : Fin 3 → Ω := ξ ∘ xSlot slots
def toSeed (ξ : Fin 5 → Ω) (a : Ω) : Fin 4 → Ω :=
  Fin.snoc (α:=fun _ => Ω) (jetAt ξ) a
def topPoly (F : R) (ξ : Fin 5 → Ω) :=
  Polynomial.map (eval (jetAt ξ)) (roll Ω 3 (topT F))
theorem topPoly_ne (h : aeval ξ (fromJet (topS F)) ≠ 0) : topPoly F ξ ≠ 0 := by
  intro he
  have hh := congrArg (fun f : Polynomial Ω => f.coeff (roll Ω 3 (topT F)).natDegree) he
  simp only [topPoly,Polynomial.coeff_map,Polynomial.coeff_zero] at hh
  rw [fromJet,MvPolynomial.aeval_rename] at h
  exact h hh
theorem PlaneLaw.free_choice (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hξ : ∀ f ∈ P, aeval ξ f = 0) (hv : Polynomial.eval v₀ (topPoly F ξ) ≠ 0) :
    ∃ y : Ω, ![ξ 0,ξ 1,ξ 2,v₀,y] ∈ MvPolynomial.zeroLocus Ω P := by
  let δ := toSeed ξ v₀
  have hh := q.cylinder hp hb hξ (δ:=δ) (by
    intro i
    exact Fin.snoc_castSucc _ _ _)
  have hc : eval δ (roll Ω 4 F).leadingCoeff ≠ 0 := by
    change eval (toSeed ξ v₀) (topT F) ≠ 0
    rw [toSeed,roll_eval]
    exact hv
  obtain ⟨y,hy⟩ := lift_point (n:=4) hh q.mem hb hc
  refine ⟨y,?_⟩
  have he : ![ξ 0,ξ 1,ξ 2,v₀,y] = Fin.snoc (α:=fun _ => Ω) δ y := by
    funext i
    fin_cases i <;> rfl
  rw [he,MvPolynomial.mem_zeroLocus_iff]
  exact hy
end Iris71.Geo
end
end

/- AtlasFixedLift71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
theorem fixed_lift (hp : Parent P false) (_hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hs : Γ' ⊆ Γ) (hz : On g w₀ P Γ') (bad : Finset Ω) :
    ∃ a : Ω, a ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ' ∧ Γ'.card ≤ Λ.card + 546500*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
        MvPolynomial.zeroLocus Ω P := by
  by_cases hd : planeX F < p7000
  · let H := fromJet (topS F)
    let ok := fun z => aeval (point g w₀ z) H ≠ 0
    let Λ := Γ'.filter ok
    let holes : Finset Ω := Λ.biUnion fun z => (topPoly F (point g w₀ z)).roots.toFinset
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (bad ∪ holes)
    refine ⟨a,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
    · obtain ⟨hn,hw,hx⟩ := topS_clean q
      have hc := static_plane_count pk ht
        (show Γ'.filter (fun z => ¬ok z) ⊆ Γ from (filter_subset ..).trans hs)
        hn hw (fixed_jet _) (hx.trans_lt hd) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
      have hl : (Γ'.filter fun z => ¬ok z).card ≤ 546500*(planeX F)^2 := by
        exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
      exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
    intro z h
    obtain ⟨hu,hm⟩ := mem_filter.mp h
    refine q.free_choice hp hb (hz z hu) ?_
    intro he
    have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g w₀ z) hm)).mpr he
    exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a,ha,∅,empty_subset _,?_,fun z hz => (notMem_empty z hz).elim⟩
  have hl : p7000 ≤ planeX F := le_of_not_gt hd
  have hh := card_le_card hs
  obtain ⟨_,_,_,_,_,_,_,_,hΓ,_⟩ := pk
  rw [←hΓ] at hh
  rw [card_empty,zero_add]
  exact hh.trans (le_trans (by decide : 250500000000000000 ≤ 546500*p7000^2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)))
end Iris71.Geo
end
end

/- IrisRulingLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H f : Raw} {c : Dual.Phase}
def pins (F : R) : Fin 2 → ℕ := ![planeA F+1,planeB F]
theorem graph_speed (q : PlaneLaw P F j) (l : Lift F H) (hy : 1 ≤ planeY F) :
    Speed (activeMotor H) (planeX F) (planeY F) (pins F) := by
  apply active_speed _ hy q.xy
  apply bound_iff.mpr
  intro m hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := l.fits q.free _ hm
  change _ ∧ _ ∧ m 3 ≤ planeA F+1 ∧ m 4 ≤ planeB F
  omega
theorem regular_graph (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (r : BaseReading f P d w)
    (hg : Geo.Packet g s t h) (ht : Tuning c h)
    (hs : Γ ⊆ t) (hz : On g s P Γ)
    (he : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw f)) ≠ 0) :
    (Γ.card:ℚ) ≤ Core P d w (planeX F) (planeY F) (pins F) + 546500*(planeX F:ℚ)^2 := by
  have hn : includeRaw (Flow.slope H)^2 ∉ P := fun h => p.live (hp.prime.mem_of_pow_mem 2 h)
  obtain ⟨L,hL⟩ := proper_cut (n:=2) hp.prime hn hp.size
  obtain ⟨bad,hbad⟩ := choose_slice L
  obtain ⟨a,ha,Λ,hl,hc,hx⟩ := fixed_lift hp hd q hb hg ht hs hz bad
  choose! b hb' using hx
  let x (z : K) := ![point g s z 0,point g s z 1,point g s z 2,a,b z]
  have hq : Shifted f P x g s Λ := by
    refine ⟨?_,hb',fun z hm => hz z (hl hm) _ r.main,fun z hm => he z (hl hm)⟩
    intro z hm
    ext i
    fin_cases i <;> rfl
  have hu : ∀ i, 0 < pins F i := by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  have hl' := hq.core hp r p (graph_speed q l hy) hu hg ht.high (hl.trans hs)
    (c:=a) (fun _ _ => rfl) hL (hbad a ha)
  refine le_trans ?_ (add_le_add hl' (le_refl _))
  exact_mod_cast hc
end Iris71.Geo.Ruling
end
end

/- IrisRulingHigher -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
def stage (d w : ℕ) := tile threeSlots (2*d) (2*w) (fun _ => 0) 2
theorem stage_good (d w : ℕ) : Good (stage d w) := box_good ..
def partials (f : JetRing) : ℕ → JetRing
  | 0 => f
  | i+1 => pderiv 2 (partials f i)
def visible (f : JetRing) (y : Fin 3 → Ω) := ∃ i, aeval y (partials f i) ≠ 0
theorem partials_from (f : JetRing) (i : ℕ) :
    pderiv 2 (fromJet (partials f i)) = fromJet (partials f (i+1)) :=
  pderiv_rename jet_inj 2 (partials f i)
theorem partials_raw (hf : includeRaw H = fromJet f) (hq : Bound H d w ![0,0]) (i : ℕ) :
    ∃ U : Raw, includeRaw U = fromJet (partials f i) ∧ Bound U d w ![0,0] := by
  induction i with
  | zero => exact ⟨H,hf,hq⟩
  | succ i ih =>
    obtain ⟨U,hu,hb⟩ := ih
    refine ⟨pderiv 2 U,?_,hb.third.mono_idx (Nat.sub_le ..)⟩
    rw [←partials_from,←hu,includeRaw,pderiv_map]
theorem partials_mem (hf : includeRaw H = fromJet f) (hq : Bound H d w ![0,0]) (i : ℕ) :
    partials f i ∈ stage d w := by
  obtain ⟨U,hu,hb⟩ := partials_raw hf hq i
  have ht := bound_raw.mp hb
  rw [hu,fromJet_mem] at ht
  exact box_incl threeSlots (by omega) (by omega) (fun i => Fin.elim0 i) ht
theorem partials_eval (g : Decoders) (s z : K) (f : JetRing) :
    aeval (point g s z) (fromJet f) = aeval (jets g s z) f := by
  rw [aeval_eq_eval,aeval_eq_eval,jets_eval]
theorem jet_mass (hw : 1 ≤ w) (hd : w ≤ d) (hF : Bound H d w ![0,0])
    (hp : J.IsPrime) (hn : dim J = 1) (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    mass (jets g s) Γ 1 J ≤ 65611 * mixed J [stage d w] := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hc := implicit_reads hz he
  have hq := implicit_speed hF hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  obtain ⟨A,hA,ha⟩ := pull_jet hq.tile_B
  choose G hG hg' using fun i => pull_jet (hq.tile_G i)
  have hh' : Coverage J threeSlots (2*d) (2*w) (fun _ => 0) :=
    Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i => Fin.elim0 i)
  have hu := hh'.ladder hq.range hA (fun i _ => hG i)
  rw [←pow_one (65611:ℚ)]
  refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact he z hz
end Iris71.Geo.Ruling
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w h : ℕ} {J : Ideal JetRing}
variable {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
theorem first_partial (hf : f ∈ J) {y : Fin 3 → Ω} (hy : y ∈ zeroLocus Ω J)
    (hv : visible f y) : ∃ i, partials f i ∈ J ∧ partials f (i+1) ∉ J := by
  by_contra! hn
  have he (i : ℕ) : partials f i ∈ J := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hn i ih
  obtain ⟨i,hi⟩ := hv
  exact hi (hy _ (he i))
theorem visible_curve (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 1) (hm : f ∈ J)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hv : ∀ z ∈ Γ, visible f (jets g s z)) :
    mass (jets g s) Γ 1 J ≤ 65612 * mixed J [stage d w] := by
  let U := Γ.filter fun z => jets g s z ∈ zeroLocus Ω J
  have hu : U ⊆ Γ := filter_subset _ _
  have hu' (z : K) (hz : z ∈ U) : jets g s z ∈ zeroLocus Ω J := (mem_filter.mp hz).2
  rw [mass_filter]
  change mass _ U _ _ ≤ _
  have hd' : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,mass,sum_empty]
    exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
  obtain ⟨i,hi,hi'⟩ := first_partial hm (hu' z hz) (hv z (hu hz))
  let p z := aeval (jets g s z) (partials f (i+1)) = 0
  let V := U.filter p
  let W := U.filter fun z => ¬p z
  have h₀ : V ⊆ U := filter_subset _ _
  have h₁ : W ⊆ U := filter_subset _ _
  have h₂ : mass (jets g s) V 1 J ≤ mixed J [stage d w] :=
    mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
      (partials_mem hf hq (i+1)) hi' (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨F,hF,hb⟩ := partials_raw hf hq i
  have h₃ : mass (jets g s) W 1 J ≤ 65611 * mixed J [stage d w] := by
    refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
    · intro z hz
      rw [hF,partials_eval];exact hu' z (h₁ hz) _ hi
    intro z hz
    rw [hF,partials_from,partials_eval];exact (mem_filter.mp hz).2
  rw [mass_subdivide J _ U 1 p]
  change mass (jets g s) V 1 J + mass (jets g s) W 1 J ≤ _
  linarith only [h₂,h₃]
theorem visible_singular (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2) (hm : f ∈ J)
    (hu : pderiv 2 f ∉ J) (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hv : ∀ z ∈ Γ, visible f (jets g s z))
    (he : ∀ z ∈ Γ, aeval (jets g s z) (pderiv 2 f) = 0) :
    (Γ.card:ℚ) ≤ 65612 / 4 * mixed J [stage d w,stage d w] := by
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hp hu hn
  have hl : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  have hc : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65612 * mixed I [stage d w] := by
    intro I hi
    obtain ⟨hi',hj,_,hd'⟩ := hL.has I hi
    exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
  obtain ⟨H₁,he₁,hb₁⟩ := partials_raw hf hq 1
  have h₁ := bound_raw.mp hb₁
  rw [he₁,fromJet_mem] at h₁
  have ha := box_good Atlas71.Physical.threeSlots Ω d w (fun _ => 0)
  have hi : (boxSpace Atlas71.Physical.threeSlots Ω d w (fun _ => 0))^4 ≤ stage d w := by
    unfold stage tile
    rw [show 2*(2*d) = 4*d by omega,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow Atlas71.Physical.threeSlots h
  have hu' := mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
  rw [mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
  have ht := mass_cut hL hl rfl ha h₁ hc (by norm_num)
    (fun z hz => thick_one.mpr (he z hz))
  rw [Nat.cast_one,one_mul] at ht
  linarith only [hu',ht,mass_card hp hn hz]
end Iris71.Geo.Ruling
end
end

/- IrisRulingInvisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {a b : Ω}
theorem ridge_degree (a b : Ω) (f : JetRing) :
    (ridgeEval a b f).natDegree ≤ f.totalDegree := by
  apply le_trans _ (degreeOf_le_totalDegree f 2)
  conv => lhs; rw [as_sum f,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [ridgeEval,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  change (Polynomial.C _ * (Polynomial.C a ^ m 0 * Polynomial.C b ^ m 1 *
    Polynomial.X ^ m 2)).natDegree ≤ _
  rw [←map_pow,←map_pow,←map_mul]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  exact degreeOf_le_iff.mp le_rfl _ hm
theorem ridge_at (y : Fin 3 → Ω) (f : JetRing) :
    Polynomial.aeval (y 2) (ridgeEval (y 0) (y 1) f) = aeval y f := by
  have hh : (Polynomial.aeval (y 2)).comp (ridgeEval (y 0) (y 1)) = aeval y := by
    ext i
    rw [AlgHom.comp_apply,ridgeEval,aeval_X,aeval_X]
    fin_cases i <;> simp
  exact DFunLike.congr_fun hh _
theorem invisible_zero (hn : ¬ visible f y) (hd : f.totalDegree < p7000) :
    ridgeEval (y 0) (y 1) f = 0 := by
  suffices ∀ i, ridgeEval (y 0) (y 1) (partials f i) = 0 from this 0
  intro i
  have hu : ∀ j, aeval y (partials f j) = 0 := not_exists_not.mp hn
  have hd' (j : ℕ) : (partials f j).totalDegree ≤ f.totalDegree := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [partials]
      by_cases h : pderiv 2 (partials f j) = 0
      · rw [h,totalDegree_zero];exact Nat.zero_le _
      exact (partial_smaller h).le.trans ih
  induction hi : (ridgeEval (y 0) (y 1) (partials f i)).natDegree using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let p := ridgeEval (y 0) (y 1) (partials f i)
    have hp : p.natDegree = n := hi
    by_cases he : n = 0
    · have h₀ := (ridge_at y (partials f i)).trans (hu i)
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),Polynomial.aeval_C] at h₀
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),show (ridgeEval (y 0) (y 1) (partials f i)).coeff 0 = 0 from h₀,map_zero]
    have hh := Polynomial.natDegree_derivative_lt (hp.trans_ne he)
    have hz : p.derivative = 0 := by
      rw [show p.derivative = ridgeEval (y 0) (y 1) (partials f (i+1)) from
        (ridge_deriv ..).symm]
      exact ih _ (by rw [partials,ridge_deriv];exact hh.trans_eq hp) _ rfl
    have hs : n < p7000 := hp.symm.trans_lt ((ridge_degree ..).trans_lt ((hd' i).trans_lt hd))
    have hc := Polynomial.coeff_derivative p (n-1)
    rw [hz,Polynomial.coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,show n-1+1=n by omega] at hc
    rw [←hp,Polynomial.coeff_natDegree] at hc
    exact Polynomial.leadingCoeff_eq_zero.mp
      ((mul_eq_zero.mp hc.symm).resolve_right (nat_ne (by omega) (hp.trans_lt hs)))
end Iris71.Geo.Ruling
end
end

/- IrisRulingVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {h : ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
def vertical (y : Fin 3 → Ω) := RingHom.ker (ridgeEval (y 0) (y 1))
theorem vertical_prime (y : Fin 3 → Ω) : (vertical y).IsPrime := RingHom.ker_isPrime _
theorem vertical_pos (y : Fin 3 → Ω) : 0 < dim (vertical y) := by
  let q (c : Ω) : Fin 3 → Ω := ![y 0,y 1,c]
  have hi : Function.Injective q := fun _ _ h => congrFun h 2
  have hs : Set.range q ⊆ zeroLocus Ω (vertical y) := by
    rintro _ ⟨c,rfl⟩ f hf
    rw [←ridge_at]
    change Polynomial.aeval c (ridgeEval (y 0) (y 1) f) = 0
    rw [show ridgeEval (y 0) (y 1) f = 0 from hf,map_zero]
  exact Nat.pos_of_ne_zero (fun he => (Set.infinite_range_of_injective hi).mono hs
    ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mpr he))
theorem vertical_anchor {z : Fin 3 → Ω} (h : vertical y = vertical z) : y 0 = z 0 := by
  have hh : v 0 - C (y 0) ∈ vertical y := by
    rw [vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C];exact sub_self _
  rw [h,vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C] at hh
  exact Polynomial.C_injective (sub_eq_zero.mp hh).symm
theorem vertical_member (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000) (hv : ¬visible f y)
    {L : List (Ideal JetRing)} (hl : Divisor J (pderiv 2 f) 1 L) : vertical y ∈ L := by
  have hz := invisible_zero hv hd
  have h₀ : J ≤ vertical y := by
    rw [he];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  have h₁ : pderiv 2 f ∈ vertical y := by
    rw [vertical,RingHom.mem_ker,ridge_deriv,hz,map_zero]
  have h₂ := dim_strict hp (lt_of_le_not_ge h₀ (fun h => hu (h h₁))) (vertical_prime y).ne_top
  have h₃ := vertical_pos y
  exact hl.full _ (vertical_prime y) h₀ h₁ (by omega)
theorem invisible_count (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000)
    (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) (hv : ∀ z ∈ Γ, ¬visible f (jets g s z)) :
    (Γ.card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨L,hl⟩ := proper_cut (n:=1) hp hu hn
  have hi : Γ.card ≤ L.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => vertical (jets g s z))
    · exact fun z hz => List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
    obtain ⟨r,A,B,F,a,q,_⟩ := hg
    intro z hz z' hz' h
    exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
  have hv' : ProperList [std] := by simpa [ProperList] using standard_good (Fin 3) Ω
  have hs' : (L.length:ℚ) ≤ (L.map (fun I => mixed I [std])).sum := by
    have hh := hl.has
    clear hi hl
    induction L with
    | nil => simp
    | cons I L ih =>
      obtain ⟨hI,_,_,hd'⟩ := hh I (List.mem_cons_self ..)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [jet_line_pos hI hd',ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree]
    exact (partial_smaller (fun h => hu (h.symm ▸ J.zero_mem))).le
  have ht := hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
  have hf : f ≠ 0 := fun h => hu (by rw [h,map_zero];exact J.zero_mem)
  have h₁ := ordinary_deg J
  rw [deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
    affineDegree_span_singleton hf] at h₁
  rw [mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
  exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end Iris71.Geo.Ruling
end
end

/- IrisRulingSingular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
theorem singular_price (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2)
    (he : J = Ideal.span {f}) (hu : pderiv 2 f ∉ J) (hc : f.totalDegree < p7000)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (h₀ : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0) :
    (Γ.card:ℚ) ≤ 65612 / 4 * mixed J [stage d w,stage d w] + (f.totalDegree:ℚ)^2 := by
  let p z := visible f (jets g s z)
  let U := Γ.filter p
  let W := Γ.filter fun z => ¬p z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hF : f ∈ J := by rw [he];exact Ideal.mem_span_singleton_self _
  have hu' : ∀ z ∈ U, aeval (jets g s z) (pderiv 2 f) = 0 := by
    intro z hz
    have hm := h₀ z (hU hz)
    rw [hf,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval] at hm
    exact hm
  have h₁ := visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
    (fun z h => hz z (hU h)) (fun z h => (mem_filter.mp h).2) hu'
  have h₂ := invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h => (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  exact_mod_cast (card_filter_add_card_filter_not p).symm
end Iris71.Geo.Ruling
end
end

/- IrisRulingVolume -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open scoped Classical
variable {d w : ℕ} {f : JetRing}
local notation "botJ" => (⊥ : Ideal JetRing)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem stage_box (d w : ℕ) : stage d w = boxSpace threeSlots Ω (4*d) (2*(2*w)) zeroS := by
  rw [stage,tile,show 2*(2*d) = 4*d by omega]
theorem stage_ample (hw : 1 ≤ w) (hd : w ≤ d) : Ample (stage d w) := by
  rw [stage_box]
  exact ample_coords (box_one threeSlots)
    (box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega))
theorem stage_volume (hw : 1 ≤ w) (hd : w ≤ d) :
    mixed botJ [stage d w,stage d w,stage d w] = 96*(w:ℚ)^2*(2*d-w)/2 := by
  have hx : dim botJ ≤ 3 := by simp
  have hh := pure_symbol botJ (stage_good d w) (stage_ample hw hd) hx
  have hv := (VolumeLaw.box (D:=4*d) (m:=2*w) zeroS (fun i => Fin.elim0 i)
    (by omega) (by omega)).lead
  simp only [Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
  have he : (fun i => col botJ ((stage d w)^i)) =
      fun i : ℕ => (((i*(2*w)+1)^2 * (i*(4*d-2*w)+1) : ℕ) : ℤ) := by
    funext i
    have := ((stage_good d w).pow i).2
    rw [col_bot,stage_box,boxSpace_rank threeSlots Ω (m:=2*w) (by omega)]
    simp
  rw [he] at hh
  change (symbol botJ (List.replicate 3 (stage d w)):ℚ) = _
  rw [← hv.unique hh,Int.cast_natCast]
  norm_num [Nat.cast_sub (show 2*w ≤ 4*d by omega),Nat.factorial]
  ring
theorem stage_cut (hw : 1 ≤ w) (hd : w ≤ d) (hf : f ≠ 0)
    (he : f ∈ boxSpace threeSlots Ω d w zeroS) :
    mixed (Ideal.span {f}) [stage d w,stage d w] ≤ 12*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botJ ≤ 2+1 := by simp
  have hd' : 2*(2*w) ≤ 4*d := by omega
  have hs := box_sharp threeSlots hd' zeroS hf
  rw [←stage_box] at hs
  have hq := hs.symbol (stage_ample hw hd) (stage_good d w) (envelope_good threeSlots f) hx
  have hu : (envelope threeSlots f)^4 ≤ stage d w := by
    rw [stage_box,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 4 h)
  have hl := ProperList.replicate (stage_good d w) 2
  have hm := mixed_mono hl hx ((envelope_good threeSlots f).pow 4) (stage_good d w) hu
  rw [mixed_pow hl hx (envelope_good threeSlots f) 4] at hm
  have ha := stage_volume hw hd
  change mixed botJ (List.replicate 3 (stage d w)) = _ at ha
  change _ ≤ mixed botJ (List.replicate 3 (stage d w)) at hm
  rw [ha,mixed,hq] at hm
  change (symbol (Ideal.span {f}) (List.replicate 2 (stage d w)):ℚ) ≤ _
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm]
end Iris71.Geo.Ruling
end
end

/- IrisRulingBalance -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open Iris71.Link Iris71.Plane
open scoped Classical
variable {d w i j : ℕ} {f : JetRing} {P : Ideal R} {x y I : ℚ}
theorem stage_arithmetic (h : Index x y) (hi : Link.jet θ x y ≤ I) :
    12*y^2*(2*max x y-y) ≤ 16*I^3/V^2 := by
  have hv := V_pos
  have ha := h.jet_nn Dual.slope
  have hr : 16*Link.jet θ x y^3/V^2 ≤ 16*I^3/V^2 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hi _) (by norm_num)) (sq_nonneg _)
  apply le_trans _ hr
  rcases le_total x y with he|he
  · rw [max_eq_right he]
    have hh := h.jet_ge Dual.slope
    have hn := mul_nonneg Dual.slope.ap.le h.pos
    have hm := pow_le_pow_left₀ hn hh 3
    have hp := pow_nonneg h.pos 3
    norm_num [V,θ,a] at hm ⊢
    linarith only [hm,hp]
  · rw [max_eq_left he]
    have hn := h.pos
    have hx := add_nonneg (div_nonneg (sub_nonneg.mpr h.cap)
      (show 0 ≤ 2-θ by norm_num [θ])) (div_nonneg (mul_nonneg (show (0:ℚ) ≤ 8 by norm_num) hn) θ_pos.le)
    have hu := mul_nonneg (sq_nonneg ((2*x-y)/(2-θ) - y/θ)) hx
    norm_num [V,θ,Link.jet,c,a] at hu ⊢
    linarith only [hu]
def depth (f : JetRing) := wt (idxF threeSlots) f
theorem depth_limit (f : JetRing) : depth f ≤ 2*f.totalDegree := by
  rw [←jet_width f,planeX,jet_weight]
  apply Finset.sup_le
  intro m hm
  have hh : m 0 + m 1 + m 2 ≤ wt (jetF threeSlots) f := Finset.le_sup (f:=jetF threeSlots) hm
  change m 1 + 2*m 2 ≤ _
  omega
theorem depth_live (h : 0 < degreeOf 2 f) : 1 ≤ depth f := by
  rw [degreeOf_eq_sup] at h
  obtain hu|hu := f.support.eq_empty_or_nonempty
  · simp [hu] at h
  obtain ⟨m,hm,he⟩ := f.support.exists_mem_eq_sup hu (fun m => m 2)
  rw [he] at h
  have hx : m 1 + 2*m 2 ≤ depth f := Finset.le_sup (f:=idxF threeSlots) hm
  omega
theorem depth_index (f : JetRing) : Index f.totalDegree (depth f) :=
  ⟨by positivity,by exact_mod_cast depth_limit f⟩
theorem depth_mem (f : JetRing) : f ∈ boxSpace threeSlots Ω
    (max f.totalDegree (depth f)) (depth f) (fun _ => 0) := by
  rw [box_mem,←jet_weight,←show wt (jetF slots) (fromJet f) = _ from jet_width f]
  exact ⟨le_max_left ..,le_rfl,fun i => Fin.elim0 i⟩
theorem depth_fee (f : JetRing) :
    staticFee slots (fromJet f) = Link.jet θ f.totalDegree (depth f) := by
  rw [staticFee,area_formula,jet_index_weight,←jet_width f,planeX]
  norm_num [depth,Link.jet,θ,c,a]
  ring
theorem depth_le (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    Link.jet θ f.totalDegree (depth f) ≤ degreeI P := by
  have hp : 0 < i := by
    by_contra! hb
    rw [q.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  rw [q.degreeI_eq,depth_fee]
  exact le_mul_of_one_le_left ((depth_index f).jet_nn Dual.slope) (by exact_mod_cast hp)
theorem depth_stage (q : JetLaw P f i j) (hi : 0 < degreeI P) (hw : 1 ≤ depth f) :
    mixed (jetIdeal P) [stage (max f.totalDegree (depth f)) (depth f),
      stage (max f.totalDegree (depth f)) (depth f)] ≤ 16*degreeI P^3/V^2 := by
  rw [q.equation]
  apply (stage_cut hw (le_max_right ..) (by intro h;apply q.prime.ne_zero;rw [h,fromJet,map_zero]) (depth_mem f)).trans
  rw [Nat.cast_max]
  exact stage_arithmetic (depth_index f) (depth_le q hi)
end Iris71.Geo.Ruling
end
end

/- IrisRulingPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool}
local notation "U" => axisU
local notation "M" => frame 2 2
def pair (P : Ideal R) (D E : System) := mixed P [D,E,S]
theorem pair_flip (hd : dim P = 3) (hD : Good D) (hE : Good E) :
    pair P D E = pair P E D := three_swap hd hD hE S_good
theorem pair_nn (hd : dim P = 3) (hD : Good D) (hE : Good E) :
    0 ≤ pair P D E := mixed_nonneg (((proper1 S_good).cons hE).cons hD) hd.le
theorem pair_zero (hp : Parent P axis) (Q : R) :
    pair P (varied Ω Q) (varied Ω Q) = 0 := by
  let π : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := aeval ![Q,MvPolynomial.X 3]
  let L i := varied Ω (MvPolynomial.X i : MvPolynomial (Fin 2) Ω)
  have hL (i) : Good (L i) := varied_good _
  have hv (i) : carry π (L i) = varied Ω (![Q,MvPolynomial.X 3] i) := by
    unfold carry L varied
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
    rw [show π (MvPolynomial.X i) = _ from aeval_X ![Q,MvPolynomial.X 3] i]
  have ht : dim (P.comap π) ≤ 2 := by
    apply (dim_anti (bot_le : ⊥ ≤ P.comap π)).trans
    rw [dim_zero_ideal,Fintype.card_fin]
  have he := projection_drop hp.prime π [L 0,L 0,L 1]
    (((show ProperList [L 1] by simpa [ProperList] using hL 1).cons (hL 0)).cons (hL 0))
    hp.size.le (by simp;omega)
  simp only [List.map_cons,List.map_nil,hv] at he
  rw [pair,S_varied]
  exact he
theorem pair_seed (hp : Parent P axis) (hE : Good E) :
    pair P S E = 0 := by
  have hh := graph_seed hp.prime hp.size (seed_first hp.seeds) hE
  rw [graphArea,add_eq_right] at hh
  rw [pair_flip hp.size S_good hE,pair]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num [p7000])
theorem pair_other (hd : dim P = 3) (hE : Good E) :
    pair P T E = mixed P [E,S,T] := rotate3 hd.le T_good hE S_good
theorem tile_box (d w : ℕ) (a : Fin 2 → ℕ) : tile slots d w a 2 =
    frame (2*d) (w*2) * S^(2*a 0) * T^(2*a 1) := by
  rw [tile,frame,S,T,seeds_pow,seeds_pow,← box_seed_add,← box_seed_add,mul_comm 2 w]
  congr 1
  funext i;fin_cases i
  · change 2*a 0 = 0+2*a 0*1+2*a 1*0
    ring
  · change 2*a 1 = 0+2*a 0*0+2*a 1*1
    ring
theorem pair_tile (hp : Parent P axis) (hE : Good E) (hw : w ≤ d) (a : Fin 2 → ℕ) :
    pair P (tile slots d w a 2) E =
    2*((d:ℚ)-w)*pair P U E + w*pair P M E + 2*a 1*pair P T E := by
  have h := (proper1 S_good).cons hE
  have hd : w*2 ≤ 2*d := by omega
  have hz := pair_seed hp hE
  unfold pair at *
  rw [tile_box,mixed_mul h hp.size.le ((frame_good ..).mul (S_good.pow _)) (T_good.pow _),
    mixed_mul h hp.size.le (frame_good ..) (S_good.pow _),mixed_pow h hp.size.le S_good,
    mixed_pow h hp.size.le T_good,jet_mixed_gen h hp.size.le _ _ hd,hz,Nat.cast_sub hd]
  push_cast
  ring
theorem pair_jet (hd : dim P = 3) (hE : Good E) :
    pair P «Y» E = 59128*pair P U E+14448*pair P M E :=
  jet_mixed ((proper1 S_good).cons hE) hd.le
theorem pair_order (hd : dim P = 3) (hE : Good E) : 2*pair P U E ≤ pair P M E := by
  have h := (proper1 S_good).cons hE
  exact (mul_le_mul_of_nonneg_left (mixed_mono h hd.le axisU_good (frame_good 1 1)
    (axisU_in.trans (frame_order le_rfl (by decide)))) (by norm_num)).trans (jet_index h hd.le)
end Iris71.Geo.Ruling
end
end

/- IrisRulingCross -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {x y d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool} {F : R}
variable {k l : ℚ}
theorem tile_major (hp : Parent P axis) (hE : Good E) (hw : w ≤ d)
    (hu : (d:ℚ) ≤ k) (hv : (w:ℚ) ≤ θ*k) (a : Fin 2 → ℕ) :
    pair P (tile slots d w a 2) E ≤
    2*k/88024*pair P «Y» E + 2*a 1*pair P T E := by
  rw [pair_tile hp hE hw,pair_jet hp.size hE]
  have h₁ := mul_le_mul_of_nonneg_right hu (pair_nn hp.size axisU_good hE)
  have h₂ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (pair_order hp.size hE))
  unfold θ at h₂
  linarith only [h₁,h₂]
theorem tile_cross (hp : Parent P axis) (hw : w ≤ d)
    (hu : (d:ℚ) ≤ k) (hv : (w:ℚ) ≤ θ*k)
    (hy : y ≤ x) (h₁ : (x:ℚ) ≤ l) (h₂ : (y:ℚ) ≤ θ*l) (a : Fin 2 → ℕ) :
    mixed P [tile slots d w a 2,S,tile slots x y ![1,1] 2] ≤
      4*k*l*degreeI P + 4*(k + a 1*l)*degreeG P := by
  have hD : Good (tile slots d w a 2) := box_good ..
  have hE : Good (tile slots x y ![1,1] 2) := box_good ..
  rw [three_swap hp.size hD S_good hE,rotate3 hp.size.le S_good hD hE]
  have hk := (Nat.cast_nonneg _).trans hu
  apply (tile_major hp hE hw hu hv a).trans
  rw [pair_flip hp.size jet_good hE,pair_flip hp.size T_good hE]
  have hA := tile_major hp jet_good hy h₁ h₂ ![1,1]
  have hB := tile_major hp T_good hy h₁ h₂ ![1,1]
  rw [pair_other hp.size jet_good] at hA
  rw [pair_flip hp.size jet_good T_good,pair_other hp.size jet_good,
    show pair P T T = 0 by rw [T_varied];exact pair_zero hp _] at hB
  apply (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity))).trans
  simp only [pair,degreeI,degreeG,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_one]
  exact le_of_eq (by ring)
end Iris71.Geo.Ruling
end
end

/- IrisRulingShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool} {F : R}
local notation "U" => axisU
local notation "M" => frame 2 2
def changeX (P : Ideal R) := pair P M U
def changeY (P : Ideal R) := pair P M M/2 - changeX P
theorem changeX_nn (hd : dim P = 3) : 0 ≤ changeX P :=
  pair_nn hd (frame_good ..) axisU_good
theorem changeY_nn (hd : dim P = 3) : 0 ≤ changeY P := by
  have h := pair_order hd (frame_good 2 2)
  rw [pair_flip hd axisU_good (frame_good ..)] at h
  unfold changeY changeX
  linarith only [h]
theorem changeX_bound (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) : 2*(planeB F:ℚ) ≤ changeX P := by
  have h := jet_index ((proper1 S_good).cons axisU_good) hp.size.le
  rw [three_swap hp.size (frame_good 1 1) axisU_good S_good,
    (plane_widths hp.prime hp.size hv).1,q.first] at h
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (show (1:ℚ) ≤ d by exact_mod_cast q.pos)) (by norm_num)).trans h
theorem changeI (hp : Parent P axis) :
    degreeI P = Link.c θ * changeY P + Plane.a θ * changeX P := by
  change pair P «Y» «Y» / 88024^2 = _
  rw [pair_jet hp.size jet_good,pair_flip hp.size axisU_good jet_good,
    pair_flip hp.size (frame_good 2 2) jet_good,pair_jet hp.size axisU_good,
    pair_jet hp.size (frame_good 2 2),pair_flip hp.size axisU_good (frame_good 2 2),
    show pair P U U = 0 from pair_zero hp _]
  unfold changeY changeX
  norm_num [Link.c,Plane.a,θ]
  ring
theorem pair_diagonal (hp : Parent P axis) (hw : w ≤ d) (a : Fin 2 → ℕ) :
    mixed P [S,tile slots d w a 2,tile slots d w a 2] / 4 =
    (w:ℚ)^2/2*changeY P + ((d:ℚ)*w-(w:ℚ)^2/2)*changeX P +
    2*a 1*(w*depthM P + ((d:ℚ)-w)*depthN P) := by
  have hD : Good (tile slots d w a 2) := box_good ..
  rw [rotate3 hp.size.le S_good hD hD]
  change pair P _ _ / 4 = _
  rw [pair_tile hp hD hw,pair_flip hp.size axisU_good hD,
    pair_flip hp.size (frame_good 2 2) hD,pair_flip hp.size T_good hD,
    pair_tile hp axisU_good hw,pair_tile hp (frame_good 2 2) hw,pair_tile hp T_good hw,
    pair_flip hp.size axisU_good (frame_good 2 2),pair_flip hp.size axisU_good T_good,
    pair_flip hp.size (frame_good 2 2) T_good,
    show pair P U U = 0 from pair_zero hp _,
    show pair P T T = 0 by rw [T_varied];exact pair_zero hp _,
    pair_other hp.size axisU_good,pair_other hp.size (frame_good 2 2)]
  unfold depthM depthN changeY changeX
  ring
end Iris71.Geo.Ruling
end
end

/- IrisRulingDiagonal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane
open scoped Classical
variable {P : Ideal R} {d : ℕ} {axis : Bool} {F : R} {x y b m n g x₁ y₁ : ℚ}
theorem diagonal_increase (hy : 0 ≤ y) (hx : y ≤ x) (hm : x ≤ m) (hn : y ≤ n)
    (ho : n ≤ m) (hb : 2*b ≤ x₁) (hX : 0 ≤ x₁) (hY : 0 ≤ y₁) :
    y^2/2*y₁ + (x*y-y^2/2)*x₁ + 2*b*(y*m+(x-y)*n) ≤ n^2/2*y₁ + 3*(m*n-n^2/2)*x₁ := by
  have hp := hy.trans hn
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hn 2) hY
  have he : x*y-y^2/2 ≤ m*n-n^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hy,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho),sq_nonneg (n-y)]
  have hu : y*m+(x-y)*n ≤ 2*m*n-n^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hp,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho)]
  have h₂ := mul_le_mul hb hu (add_nonneg (mul_nonneg hy (hp.trans ho))
    (mul_nonneg (sub_nonneg.mpr hx) hp)) hX
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right he hX]
theorem diagonal_payment (hn : 0 ≤ n) (ho : n ≤ m) (hg : fee θ m n = g)
    (hX : 0 ≤ x₁) (hY : 0 ≤ y₁) :
    n^2/2*y₁ + 3*(m*n-n^2/2)*x₁ ≤
      3/4 * (Link.c θ*y₁ + a θ*x₁) * (g/a θ)^2 := by
  have hs := area_square θ m n
  rw [hg,Plane.area] at hs
  have hl := Dual.slope.le_fee ho
  rw [hg] at hl
  have hn' : n^2/2 ≤ 3/4*Link.c θ*(g/a θ)^2 := by
    have hh := pow_le_pow_left₀ hn hl 2
    norm_num [Link.c,θ,a]
    linarith only [hh,sq_nonneg g]
  have hm : 3*(m*n-n^2/2) ≤ 3/4*a θ*(g/a θ)^2 := by
    norm_num [a,θ] at hs ⊢
    linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_right hn' hY,mul_le_mul_of_nonneg_right hm hX]
theorem diagonal (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) :
    mixed P [S,tile slots (planeX F) (planeY F) (pins F) 2,
      tile slots (planeX F) (planeY F) (pins F) 2] / 4 ≤
      3/4 * degreeI P * (degreeG P/a θ)^2 := by
  rw [pair_diagonal hp q.xy,changeI hp]
  have hx := changeX_nn hp.size
  have hy := changeY_nn hp.size
  have hn := depth_height q
  have ho := depth_order hp.size
  apply (diagonal_increase (Nat.cast_nonneg _) (Nat.cast_le.mpr q.xy)
    (depth_width hp.size q) hn ho (changeX_bound hp hv q) hx hy).trans
  exact diagonal_payment ((Nat.cast_nonneg _).trans hn) ho (graph_fee hp.size) hx hy
end Iris71.Geo.Ruling
end
end

/- IrisRulingLimits -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {axis : Bool}
def extent (f : JetRing) := max f.totalDegree (depth f)
theorem static_caps (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    ((2*extent f:ℕ):ℚ) ≤ 2*degreeI P/Link.c θ ∧
    ((2*depth f:ℕ):ℚ) ≤ θ*(2*degreeI P/Link.c θ) := by
  have hs := jet_size q hi
  have hw := ((depth_index f).jet_ge Dual.slope).trans (depth_le q hi)
  unfold extent
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
  have hc : (depth f:ℚ) ≤ degreeI P/Link.c θ := by
    norm_num [θ,a,Link.c] at hw ⊢
    linarith only [hw,hi]
  have hn := max_le hs hc
  refine ⟨by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hn (by norm_num),?_⟩
  norm_num [θ,a,Link.c] at hw ⊢
  linarith only [hw,hi]
theorem plane_caps (hd : dim P = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ degreeG P/θ ∧ (planeY F:ℚ) ≤ θ*(degreeG P/θ) := by
  have h := p.fee_le hd
  have hu := Dual.slope.le_fee (Nat.cast_le.mpr p.xy : (planeY F:ℚ) ≤ planeX F)
  rw [mul_div_cancel₀ _ θ_pos.ne']
  refine ⟨(le_div_iff₀ θ_pos).mpr ?_,hu.trans h⟩
  unfold Plane.fee at h
  linarith only [h,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
theorem plane_base (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) : 2*a θ*planeB F ≤ degreeI P := by
  have hl := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeB F))
    (show (1:ℚ) ≤ d by exact_mod_cast p.pos)
  apply (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) Dual.slope.ap.le)).trans
  rw [show 2*a θ = 2*θ-θ^2 by unfold a;ring]
  exact p.lowerI hp.prime hp.size hv
theorem ruling_cross (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    mixed P [tile slots (planeX F) (planeY F) (pins F) 2,S,
      tile slots (2*extent f) (2*depth f) ![1,1] 2] ≤
      8*degreeG P*degreeI P^2*(1/(θ*Link.c θ)+1/(2*a θ*Link.c θ))+
      4*degreeG P^2/θ := by
  obtain ⟨h₁,h₂⟩ := plane_caps hp.size p
  obtain ⟨h₃,h₄⟩ := static_caps q hi
  have h₅ : 2*depth f ≤ 2*extent f := Nat.mul_le_mul_left _ (le_max_right ..)
  apply (tile_cross hp p.xy h₁ h₂ h₅ h₃ h₄ (pins F)).trans
  have hb := plane_base hp hv p
  have hg : 0 ≤ degreeG P := ((Nat.cast_nonneg _).trans
    (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
  have hh := mul_le_mul_of_nonneg_right hb (mul_nonneg hi.le hg)
  rw [show pins F 1 = planeB F from rfl]
  norm_num [a,Link.c,θ] at hh ⊢
  linarith only [hh]
end Iris71.Geo.Ruling
end
end

/- IrisRulingBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane Iris71.Link
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {axis : Bool}
variable {g u : ℚ}
def graphPrice (g u : ℚ) :=
  inflate * (681/1000*(89/10)*Census.p*u*(g/a θ)^2 +
    400520*(u^3/V^2+u^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
theorem comparison (_hg : 0 ≤ g) (hu : 1/2 ≤ u) :
    65611^2*(4*(3/4*u*(g/a θ)^2)) +
    65611/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
    65612/4*(16*u^3/V^2) ≤ graphPrice g u := by
  have hi := (show (0:ℚ) ≤ 1/2 by norm_num).trans hu
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg g)
  have h₂ := mul_nonneg hi (sq_nonneg (u-g))
  have h₃ := mul_nonneg hi (sq_nonneg g)
  have h₄ := pow_nonneg hi 3
  norm_num [graphPrice,inflate,Census.p,a,c,V,θ]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg g]
theorem graph_price_limit (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (q : JetLaw P f i j) (hb : 1 ≤ planeB F) (hw : 1 ≤ depth f) :
    Core P (2*extent f) (2*depth f) (planeX F) (planeY F) (pins F) +
      65612/4 * mixed (jetIdeal P) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      graphPrice (degreeG P) (degreeI P) := by
  have h₀ := plane_base hp hv p
  have hu : 1/2 ≤ degreeI P := by
    have hl : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
    norm_num [a,θ] at h₀
    linarith only [hl,h₀]
  have hi : 0 < degreeI P := lt_of_lt_of_le (by norm_num) hu
  have hg : 0 ≤ degreeG P := ((Nat.cast_nonneg _).trans
    (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
  have hD := diagonal hp hv p
  have hC := ruling_cross hp hv p q hi
  have hS := depth_stage q hi hw
  unfold Core extent
  unfold extent at hC
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (show (0:ℚ) < 4 by norm_num)).mp hD) (by norm_num))
    (mul_le_mul_of_nonneg_left hC (by norm_num)))
    (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (comparison hg hu)
end Iris71.Geo.Ruling
end
end

/- IrisRulingDescent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow Iris71.Dual
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {H A : Raw}
theorem scalar_jet (q : JetLaw P f i j) {u : Ω} (hu : u ≠ 0) :
    JetLaw P (C u*f) i j := by
  refine ⟨?_,?_,q.first,q.second⟩
  · rw [map_mul,fromJet,rename_C]
    exact (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime q.prime
  rw [q.equation,Ideal.span_singleton_eq_span_singleton]
  exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)
theorem graph_jet_exists (hp : Parent P false) (p : Graph P H) :
    ∃ f i j A, JetLaw P f i j ∧ includeRaw A = fromJet f := by
  obtain ⟨f,i,j,q⟩ := jet_law hp
  obtain ⟨A,l⟩ := choose_lift q.prime.ne_zero
  have hm := p.contract q.mem l
  have hs (i : Fin 5) (h : degreeOf i (fromJet f) = 0) :
      degreeOf i (includeRaw A) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh := (q.test hp ⟨hs _ (fixed_jet f).1,hs _ (fixed_jet f).2⟩).mp hm
  obtain ⟨u,hu,he⟩ := l.proportional hh
  exact ⟨_,_,_,A,scalar_jet q hu,by rw [map_mul,fromJet,rename_C];exact he⟩
theorem static_bound (he : includeRaw A = fromJet f) : Bound A (extent f) (depth f) ![0,0] := by
  rw [bound_raw,he,fromJet_mem]
  exact depth_mem f
theorem static_live (q : JetLaw P f i j) (hi : 0 < degreeI P) (hl : degreeI P ≤ 19000) :
    f.totalDegree < p7000 := by
  have hh := jet_size q hi
  apply Nat.cast_lt (α:=ℚ) |>.mp
  exact hh.trans_lt ((div_le_div_of_nonneg_right hl (Link.c_pos Dual.slope).le).trans_lt
    (by norm_num [θ,Link.c,p7000]))
theorem static_reads (q : JetLaw P f i j) (he : includeRaw A = fromJet f)
    (hw : 1 ≤ depth f) (hu : pderiv 2 f ∉ jetIdeal P) :
    BaseReading A P (2*extent f) (2*depth f) := by
  have hx := implicit_speed (static_bound he) hw (show depth f ≤ extent f from le_max_right ..)
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hx
  refine ⟨hx,by rw [he];exact q.mem,?_⟩
  rw [show includeRaw (pderiv 2 A) = pderiv 2 (includeRaw A) by rw [includeRaw,pderiv_map],
    he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f]
  exact hu
end Iris71.Geo.Ruling
end
end

/- IrisRulingCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H : Raw} {c : Phase}
theorem graph_count (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (hi : 0 < degreeI P) (hl : degreeI P ≤ 19000)
    (hg : Geo.Packet g s t h) (ht : Tuning c h)
    (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ graphPrice (degreeG P) (degreeI P) +
      (Flow.curveLoss (degreeG P) + (degreeI P/Link.c θ)^2) := by
  obtain ⟨f,i,k,A,r,he⟩ := graph_jet_exists hp p
  have hx := last_positive r q hb
  have hw := depth_live hx
  have hc := static_live r hi hl
  have hu := (static_partial r hx hc).1
  have ha := static_reads r he hw hu
  let test z := aeval (point g s z) (pderiv 2 (includeRaw A)) = 0
  let U := Γ.filter test
  let V := Γ.filter (fun z => ¬test z)
  have hU : U ⊆ Γ := filter_subset _ _
  have hV : V ⊆ Γ := filter_subset _ _
  have hn : ∀ z ∈ U, jets g s z ∈ zeroLocus Ω (jetIdeal P) := by
    intro z h m hm
    rw [←partials_eval]
    exact hz z (hU h) _ hm
  have h₁ := singular_price (J:=jetIdeal P) hw (show depth f ≤ extent f from le_max_right ..) he (static_bound he)
    (hp.prime.comap fromJet) (show dim (jetIdeal P) = 2 from hp.jets)
    r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h => (mem_filter.mp h).2)
  have h₂ := regular_graph hp hd q hy hb p l ha hg ht (hV.trans hs)
    (fun _ h => hz _ (hV h)) (fun _ h => (mem_filter.mp h).2)
  have h₃ := graph_price_limit hp hd q r hb hw
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) (jet_size r hi) 2
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) (plane_caps hp.size q).1 2
  have h₆ : (Γ.card:ℚ) = U.card + (V.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not test).symm
  rw [Flow.curveLoss]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (planeX F:ℚ)]
end Iris71.Geo.Ruling
end
end

/- IrisRulingHigh -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
structure InGraph (P : Ideal R) (F : R) (H : Raw) : Prop where
  lift : Lift F H
  graph : Graph P H
  proportional : F ∣ includeRaw H
theorem PlaneLaw.branch (p : PlaneLaw P F d) (hp : P.IsPrime) (hl : planeY F < p7000) :
    ParentProbe P F ∨ ∃ H, InGraph P F H := by
  by_cases hy : 0 < planeY F
  · obtain ⟨H,l⟩ := choose_lift p.prime.ne_zero
    have hb := l.fits p.free
    by_cases hd : F ∣ includeRaw H
    · obtain ⟨hw,hn⟩ := l.regular hy hl p.free hd
      by_cases hz : includeRaw (move H) ∈ P
      · exact .inr ⟨H,l,graph_of_plane hp p l hy hl hd hz,hd⟩
      exact .inl (fun _ => ⟨_,_,_,
        ⟨hb.polar p.xy hy,fun _ hm => hn ((p.test _ hw).mp hm),H,l,.inr rfl⟩,hz⟩)
    have hw := (raw_var 2 H).trans hb.free
    exact .inl (fun _ => ⟨_,_,_,
      ⟨hb.direct p.xy hy,fun hm => (hd ((p.test _ hw).mp hm)).elim,H,l,.inl rfl⟩,
      fun hm => hd ((p.test _ hw).mp hm)⟩)
  exact .inl fun h => (hy h).elim
theorem Host.graph_high (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hy : 1 ≤ planeY F) (hf : Classified .full P) (u : InGraph P F H) :
    Outcome c A₀ P z := by
  have h₁ := Ruling.graph_count q.parent hv p hy hb u.graph u.lift (q.active_height hv p hb)
    q.direct_limit.1 q.packet q.tuning q.sample q.labels
  have hi : degreeI P = z.I := q.linkedI
  rw [q.linkedG,hi] at h₁
  have hh : GraphBill z := by
    change z.N*Census.scale ≤ graphPrice z.G z.I
    linarith only [hd,h₁,debit_le q.charged]
  have hu := q.refresh .full
  have hm := q.linked_min p (hy.trans p.xy)
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨.full,hf,.linked hu.charged hm (hu.alloc.link_graph hu.frame hu.charged hp rfl hh ?_)⟩
  intro i hi ht
  obtain ⟨J,Γ',b,he⟩ := hu.linked_panel hv i hi ht
  rw [he]
  exact b.invariant p ((u.lift.fits p.free).polar p.xy hy) u.graph.law u.graph.live
theorem Host.active_high (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F) :
    Outcome c A₀ P z := by
  by_cases hy : 0 < planeY F
  · rcases p.branch q.parent.prime ((p.xy.trans (q.direct_width p)).trans_lt (by decide)) with h|⟨H,u⟩
    · exact q.direct_high hd hv p hb hw h
    exact q.graph_high hd hv p hb hy (p.full hw) u
  exact q.direct_high hd hv p hb hw (fun h => (hy h).elim)
end Iris71.Geo
end
end

/- IrisPinAggregate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {L : List (Ideal R)} {l r : List System} {D : System} {k M : ℚ}
theorem list_split (L : List (Ideal R)) (l r : List System) (k : ℚ) :
    (L.map (fun J => k*mixed J l + mixed J r)).sum =
    k*(L.map (fun J => mixed J l)).sum + (L.map (fun J => mixed J r)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
    ring
theorem slice_list (hp : P.IsPrime) (hd : dim P = i+1) (hF : F ∉ P) (hL : Divisor P F i L)
    (hD : Good D) (hf : F ∈ D) (hl : ProperList l) (hl' : l.length = i)
    (hr : ProperList r) (hr' : r.length = i) (hk : 0 ≤ k) (hM : mixed P (D::l) ≤ M)
    (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P) (he : ∀ z ∈ Γ, aeval (x z) F = 0)
    (hh : ∀ J ∈ L, J.IsPrime → dim J = i → mixed J l ≤ M →
      ∀ Λ : Finset K, Λ ⊆ Γ → (∀ z ∈ Λ, x z ∈ zeroLocus Ω J) →
      (Λ.card:ℚ) ≤ k*mixed J l + mixed J r) :
    (Γ.card:ℚ) ≤ k*mixed P (D::l) + mixed P (D::r) := by
  have h₁ := hL.globals _ _ hl hl' hD hf
  have h₂ := hL.globals _ _ hr hr' hD hf
  let part := fun J : Ideal R => Γ.filter fun z => x z ∈ zeroLocus Ω J
  have hc (z) (h : z ∈ Γ) : ∃ J ∈ L, z ∈ part J := by
    let e := MvPolynomial.aeval (R:=Ω) (x z)
    obtain ⟨J,hJ,hu⟩ := div_hit hL hp hd hF (RingHom.ker_isPrime e)
      (fun _ h' => hz _ h _ h') (he _ h)
    exact ⟨J,hJ,mem_filter.mpr ⟨h,fun _ h' => hu h'⟩⟩
  have hu := list_count (price:=fun J => k*mixed J l + mixed J r) hc
    (by norm_num : (0:ℚ) ≤ 1) (by
    intro J hj
    obtain ⟨hp',_,_,hd'⟩ := hL.has J hj
    have hm : mixed J l ≤ M := (list_bound (f:=fun J => mixed J l) hj (by
      intro W hw
      exact mixed_nonneg hl ((hL.has W hw).2.2.2.trans hl'.symm).le)).trans (h₁.trans hM)
    rw [one_mul]
    exact hh J hj hp' hd' hm (part J) (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
  rw [one_mul,list_split] at hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hk) h₂)
end Iris71.Geo.Pin
end
end

/- IrisPinKernel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open scoped Classical
variable {σ : Raw →+* Ω} {Q : Raw}
def frozen (a : Fin 5 → BaseField) : Raw →ₐ[BaseField] Polynomial BaseField :=
  aeval (fun i => if i = 4 then Polynomial.X else Polynomial.C (a i))
def returnT : Polynomial BaseField →ₐ[BaseField] Raw :=
  Polynomial.aeval (MvPolynomial.X 4)
def plug (a : Fin 5 → BaseField) : Raw →ₐ[BaseField] Raw := returnT.comp (frozen a)
def Leibniz (D : Raw → Raw) : Prop :=
  (∀ f g, D (f+g) = D f+D g) ∧ (∀ f g, D (f*g) = D f*g+f*D g)
theorem root_transfer (a : Fin 5 → BaseField) (D E : Raw → Raw)
    (hd : Leibniz D) (he : Leibniz E)
    (hπ : ∀ f, σ (plug a f) = σ f)
    (hD : ∀ f, σ (D (plug a f)) = σ (D f))
    (hE : ∀ f, σ (E (plug a f)) = σ (E f))
    (h : σ Q = 0) (h₁ : σ (D Q) = 0) (h₂ : σ (E Q) ≠ 0) :
    ∀ f, σ f = 0 → σ (D f) = 0 := by
  let I := RingHom.ker (σ.comp returnT.toRingHom)
  let G := Submodule.IsPrincipal.generator I
  have hi : Ideal.span {G} = I := Ideal.span_singleton_generator I
  have hg : σ (returnT G) = 0 := show G ∈ I by rw [←hi];exact Ideal.mem_span_singleton_self _
  have hm (f : Raw) (hf : σ f = 0) : ∃ k, plug a f = returnT G*k := by
    have hu : frozen a f ∈ I := (hπ f).trans hf
    rw [←hi,Ideal.mem_span_singleton] at hu
    obtain ⟨z,hz⟩ := hu
    exact ⟨returnT z,by rw [plug,AlgHom.comp_apply,hz,map_mul]⟩
  obtain ⟨k,hk⟩ := hm Q h
  rw [←hD Q,hk,hd.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₁
  rw [←hE Q,hk,he.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₂
  have hc := (mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul h₂)
  intro f hf
  obtain ⟨v,hv⟩ := hm f hf
  rw [←hD f,hv,hd.2,map_add,map_mul,map_mul,hg,hc,zero_mul,zero_mul,add_zero]
theorem plug_const (a : Fin 5 → BaseField) (b : BaseField) : plug a (C b) = C b :=
  (plug a).commutes b
theorem plug_var (a : Fin 5 → BaseField) (i : Fin 5) :
    plug a (MvPolynomial.X i) = if i = 4 then MvPolynomial.X i else C (a i) := by
  rw [plug,AlgHom.comp_apply,frozen,aeval_X]
  split_ifs with h
  · rw [returnT,Polynomial.aeval_X,h]
  exact returnT.commutes _
theorem plug_preserves (a : Fin 5 → BaseField) {D : Raw → Raw}
    (hd : Leibniz D)
    (h₀ : ∀ i, i ≠ 4 → σ (C (a i)) = σ (MvPolynomial.X i))
    (h₁ : ∀ i, i ≠ 4 → σ (D (C (a i))) = σ (D (MvPolynomial.X i))) :
    ∀ f, σ (plug a f) = σ f ∧ σ (D (plug a f)) = σ (D f) := by
  have ht (i : Fin 5) : σ (plug a (MvPolynomial.X i)) = σ (MvPolynomial.X i) ∧
      σ (D (plug a (MvPolynomial.X i))) = σ (D (MvPolynomial.X i)) := by
    rw [plug_var]
    split_ifs with h
    · exact ⟨rfl,rfl⟩
    exact ⟨h₀ i h,h₁ i h⟩
  intro f
  induction f using MvPolynomial.induction_on with
  | C b => rw [plug_const];exact ⟨rfl,rfl⟩
  | add f g hf hg => simp only [map_add,hd.1,hf.1,hg.1,hf.2,hg.2,and_self]
  | mul_X f i hf => simp only [map_mul,hd.2,map_add,hf.1,hf.2,(ht i).1,(ht i).2,and_self]
end Iris71.Geo.Pin
end
end

/- IrisPinDerivative -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw}
local notation "ι" => algebraMap BaseField Ω
local notation "v" => MvPolynomial.X
def read (x : Fin 5 → Ω) : Raw →+* Ω := (eval x).comp includeRaw
def diff (a : Fin 5 → BaseField) (f : Raw) : Raw :=
  move f + C (dX (a 2))*pderiv 2 f
theorem read_C (x : Fin 5 → Ω) (b : BaseField) : read x (C b) = ι b := by
  rw [read,RingHom.comp_apply,includeRaw,map_C,eval_C]
theorem read_X (x : Fin 5 → Ω) (i : Fin 5) : read x (v i) = x i := by
  rw [read,RingHom.comp_apply,includeRaw,map_X,eval_X]
theorem diff_C (a : Fin 5 → BaseField) (b : BaseField) : diff a (C b) = C (dX b) := by
  simp only [diff,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero]
theorem diff_rule (a : Fin 5 → BaseField) : Leibniz (diff a) := by
  constructor
  · intro f g
    simp only [diff,move,drift,Flow.slope,pderivX_add,map_add]
    ring
  intro f g
  simp only [diff,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem last_rule : Leibniz (pderiv 4 : Raw → Raw) := by
  refine ⟨fun _ _ => map_add ..,?_⟩
  intro f g
  simp only [Derivation.leibniz,smul_eq_mul]
  ring
structure Input (x : Fin 5 → Ω) (a : Fin 5 → BaseField) : Prop where
  lift : ∀ i, i ≠ 4 → ι (a i) = x i
  zero : dX (a 0) = a 1
  one : dX (a 1) = 2*a 2
  three : dX (a 3) = 0
theorem Input.compatible (u : Input x a) (i : Fin 5) (h : i ≠ 4) :
    read x (diff a (C (a i))) = read x (diff a (v i)) := by
  rw [diff_C,read_C]
  have h₁ := u.lift 1 (by decide)
  have h₂ := u.lift 2 (by decide)
  fin_cases i <;> norm_num [diff,move,Flow.slope,drift,pderivX_X,pderiv_X,
    u.zero,u.one,u.three,read_C,read_X,h₁,h₂] at *
  rw [map_ofNat,map_ofNat,mul_comm]
theorem Input.stable (u : Input x a) (hw : degreeOf 2 H = 0)
    (hf : read x H = 0) (hm : read x (move H) = 0) (hl : read x (pderiv 4 H) ≠ 0) :
    ∀ f, read x f = 0 → read x ((activeMotor H).turn f) = 0 := by
  have hc (i : Fin 5) (h : i ≠ 4) : read x (C (a i)) = read x (v i) := by
    rw [read_C,read_X,u.lift i h]
  have h₀ := plug_preserves a (diff_rule a) hc u.compatible
  have h₁ := plug_preserves a last_rule hc (by
    intro i hi
    rw [pderiv_C,pderiv_X_of_ne hi])
  have hh : read x (diff a H) = 0 := by
    have ht : pderiv 2 H = 0 := pderiv_eq_zero_of_notMem_vars
      (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
    rw [diff,ht,mul_zero,add_zero,hm]
  have hs := root_transfer a _ _ (diff_rule a) last_rule
    (fun f => (h₀ f).1) (fun f => (h₀ f).2) (fun f => (h₁ f).2) hf hh hl
  have he := hs _ hm
  rw [diff,active_slope hw,map_add,map_mul] at he
  intro f h
  have hj := hs f h
  rw [diff,map_add,map_mul] at hj
  simp only [Motor.turn,activeMotor,map_sub,map_mul]
  linear_combination read x (Flow.slope H)*hj - read x (pderiv 2 f)*he
end Iris71.Geo.Pin
end
end

/- IrisPinMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem turn_C (M : Motor) (u : BaseField) : M.turn (C u) = M.B * C (dX u) := by
  simp only [Motor.turn,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero,sub_zero]
theorem sample (hx : x 0 = j (ι y)) (hr : M.Regular)
    (hs : ∀ f, read x f = 0 → read x (M.turn f) = 0) (hi : i ≤ 136504) :
    read x (M.num i) = read x M.B ^ i * j (ι (Polynomial.hasseDeriv i y)) := by
  induction i with
  | zero => rw [Motor.num,read_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    have hv := ih (by omega)
    have he := hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
      (by rw [map_sub,map_mul,map_pow,read_C,hv,sub_self])
    rw [M.turn_sub,M.turn_mul,M.turn_pow,show M.turn M.B = _ from hr,
      turn_C,Motor.hasse_step,map_sub,sub_eq_zero] at he
    rw [Motor.num,map_mul,read_C,map_sub,he]
    simp only [map_mul,map_add,map_pow,read_C,hv]
    have hv' : j (↑(i+1:ℕ):BaseField) ≠ 0 := fun h => Motor.succ_ne hi ((j).injective (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ hv'
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (Motor.succ_ne hi),map_one,one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
      ring
end Iris71.Geo.Pin
end
end

/- IrisPinSample -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
def origin (g : Decoders) (z : K) (u : BaseField) : Fin 5 → BaseField :=
  ![ι (liftPoly (g z)),ι (liftPoly (g z)).derivative,ι (Polynomial.hasseDeriv 2 (liftPoly (g z))),u,0]
def lifted (g : Decoders) (_s z : K) (u : BaseField) (b : Ω) :=
  ![j (origin g z u 0),j (origin g z u 1),j (origin g z u 2),j u,b]
theorem lift_input {u : BaseField} (hu : dX u = 0) (g : Decoders) (s z : K) (b : Ω) :
    Input (lifted g s z u b) (origin g z u) := by
  refine ⟨?_,dX_algebraMap (liftPoly (g z)),?_,hu⟩
  · intro i hi
    fin_cases i <;> first | contradiction | rfl
  change dX (ι (liftPoly (g z)).derivative) =
    2 * ι (Polynomial.hasseDeriv 2 (liftPoly (g z)))
  rw [dX_algebraMap,←two_mul_hasse2,map_mul,map_ofNat]
theorem lift_sample {u : BaseField} {b : Ω} {P : Ideal R}
    (p : Graph P H) (hu : dX u = 0)
    (hz : lifted g s z u b ∈ zeroLocus Ω P)
    (ht : read (lifted g s z u b) (pderiv 4 H) ≠ 0) (hi : i ≤ 136504) :
    eval (lifted g s z u b) (includeRaw ((activeMotor H).num i)) =
      eval (lifted g s z u b) (includeRaw (activeMotor H).B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  have hh (A : Raw) (h : includeRaw A ∈ P) : read (lifted g s z u b) A = 0 :=
    by rw [read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
  have hs := (lift_input hu g s z b).stable p.free (hh _ p.main) (hh _ p.law) ht
  have hr := sample (x:=lifted g s z u b) (y:=liftPoly (g z)) rfl (active_regular p.free) hs hi
  rw [liftPoly,Polynomial.hasseDeriv_map] at hr
  exact hr
end Iris71.Geo.Pin
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPinLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {g : Decoders} {s : K} {c : Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem constants_aux (p : ℕ) [CharP BaseField p] [ExpChar BaseField p] (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad := by
  let : Infinite BaseField := Infinite.of_injective (algebraMap (Polynomial L) BaseField)
    (IsFractionRing.injective _ _)
  let f : BaseField → Ω := fun b => j (b^p)
  have hi : Function.Injective f := (j).injective.comp (frobenius_inj BaseField p)
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (bad.preimage f hi.injOn)
  exact ⟨b^p,by rw [dX_pow,CharP.cast_eq_zero BaseField p,zero_mul,zero_mul],
    fun h => hb (mem_preimage.mpr h)⟩
theorem constants (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad := constants_aux p7000 bad
private theorem lifted_generic (g : Decoders) (s z : K) (u : BaseField) (b : Ω) (n : ℕ) :
    let y : Fin 5 → Ω := fun i => j (coords (liftPoly (g z)) (algebraMap K L (z-s)) n i)
    lifted g s z u b = ![y 0,y 1,y 2,j u,b] := rfl
theorem lifted_point (g : Decoders) (s z : K) (u : BaseField) (b : Ω) :
    lifted g s z u b = ![point g s z 0,point g s z 1,point g s z 2,j u,b] :=
    lifted_generic g s z u b p7000
theorem pin_above (hp : Parent P false) (q : PlaneLaw P F i)
    (hx : planeX F < p7000) (hb : 1 ≤ planeB F) (hg : Geo.Packet g s t h)
    (ht : Tuning c h) (hs : Γ ⊆ t) (hz : On g s P Γ) (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ ∧
      Γ.card ≤ Λ.card + 546500*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, lifted g s z u b ∈ zeroLocus Ω P := by
  let ok : K → Prop := fun z => aeval (point g s z) (fromJet (topS F)) ≠ 0
  let Λ := Γ.filter ok
  let holes := Λ.biUnion fun z => (topPoly F (point g s z)).roots.toFinset
  obtain ⟨u,hu,ha⟩ := constants (bad ∪ holes)
  refine ⟨u,hu,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
  · obtain ⟨hn,hw,hx'⟩ := topS_clean q
    have hc := static_plane_count hg ht
      (show Γ.filter (fun z => ¬ok z) ⊆ t from (filter_subset ..).trans hs)
      hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
    have hl : (Γ.filter fun z => ¬ok z).card ≤ 546500*(planeX F)^2 := by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
    exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
  intro z h
  obtain ⟨h',hm⟩ := mem_filter.mp h
  simp only [lifted_point]
  refine q.free_choice hp hb (hz z h') ?_
  intro he
  have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
  exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end Iris71.Geo.Pin
end
end

/- IrisPinCurve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
theorem pair_match (hx : Agrees x g s Γ) {z : K} (hz : z ∈ Γ) (f : PairRing) :
    aeval (point g s z) (fromPair f) = aeval (x z) (fromPair f) := by
  have he : x z ∘ pairVar = point g s z ∘ pairVar := by
    ext i
    fin_cases i
    · exact congrFun (hx z hz) 0
    exact congrFun (hx z hz) 1
  rw [fromPair,aeval_rename,aeval_rename,he]
theorem one_price (hp : P.IsPrime) (hd : dim P = 1) (hD : Good D) (ha : Ample D) :
    1 ≤ mixed P [D] := by
  have hh : 0 < deg P D := deg_positive hp.ne_top hD ha
  rw [deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
  have hcast : (0:ℤ) < symbol P [D] := by exact_mod_cast hh
  unfold mixed
  exact_mod_cast (show (1:ℤ) ≤ symbol P [D] by omega)
theorem curve_bound (hp : P.IsPrime) (hd : dim P = 1) (hD : Good D) (ha : Ample D)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hm : mixed P [B₁] ≤ M) (hM : M < p7000) :
    (Γ.card:ℚ) ≤ (546500*M)*mixed P [B₁] + mixed P [D] := by
  have h₀ := one_price hp hd hD ha
  have h₁ := mixed_nonneg (proper1 (frame_good 1 1)) hd.le
  by_cases hu : Nonconstant P 0
  · obtain ⟨f,hf,he,hl⟩ := pair_equation hp hd (Or.inl hu)
    have h₂ : planeX (fromPair f) < p7000 := Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
    have hh := static_plane_count hg ht hs hf (pair_excludes f 2 le_rfl)
      ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ h₂ (fun z h => by
        rw [pair_match hx h];exact hz z h _ he)
    apply hh.trans
    rw [mul_assoc 546500 M,sq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
      ((by norm_num : (0:ℚ) ≤ 1).trans h₀)
  obtain ⟨a,hv⟩ := not_forall_not.mp hu
  have he (z) (h : z ∈ Γ) : point g s z 0 = a := by
    have hh := hz z h _ hv
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
    exact (show x z 0 = point g s z 0 from congrFun (hx z h) 0).symm.trans hh
  obtain ⟨r,B,V,Y₀,b,q,_⟩ := hg
  have hc : Γ.card ≤ 1 := Finset.card_le_one.mpr fun z h y hy =>
    q.inj (hs h) (hs hy) (embed_injective ((he z h).trans (he y hy).symm))
  exact (show (Γ.card:ℚ) ≤ 1 by exact_mod_cast hc).trans
    (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end Iris71.Geo.Pin
end
end

/- IrisPinCuts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
theorem exceptional (hp : Parent P false) (hF : F ∉ P) (hL : Divisor P F 2 L)
    (hA : Good A) (hf : F ∈ A) (hD : Good D) (ha : Ample D) (hM : M < p7000)
    (hm : mixed P [A,S,B₁] ≤ M)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C u ∉ J)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hu : ∀ z ∈ Γ, x z 3 = u) (he : ∀ z ∈ Γ, aeval (x z) F = 0) :
    (Γ.card:ℚ) ≤ 546500*M^2 + mixed P [A,S,D] := by
  have hl := (proper1 (frame_good 1 1)).cons S_good
  have hr := (proper1 hD).cons S_good
  have hn := (mixed_nonneg (hl.cons hA) hp.size.le).trans hm
  have hb : 0 ≤ 546500 * M := mul_nonneg (by norm_num) hn
  refine le_trans ?_ (add_le_add (show 546500*M*mixed P [A,S,B₁] ≤ 546500*M^2 by
    rw [sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
  apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
  intro J hj hJ hd hm' Λ hs' hz'
  obtain ⟨K',hk'⟩ := proper_cut (n:=1) hJ (hk J hj hJ) hd
  have hv (z) (h : z ∈ Λ) : aeval (x z) (MvPolynomial.X 3-C u) = 0 := by
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
  apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
    (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
  intro W _ hw hd' hh Λ' hΛ' he'
  exact curve_bound hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
    (fun _ h => hx _ (hs' (hΛ' h))) he' hh hM
end Iris71.Geo.Pin
end
end

/- IrisPinWeights -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
def testBox (F : R) := slab (planeX F) (planeY F) (planeA F) (planeB F)
def screen (F : R) := tile slots (planeX F) (planeY F) (pins F) 2
theorem test_good (F : R) : Good (testBox F) := slab_good ..
theorem screen_good (F : R) : Good (screen F) := box_good ..
theorem screen_ample (q : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F) :
    Ample (screen F) := by
  have hx := hy.trans q.xy
  have hh : ∀ i, 0 < 2 * pins F i := by
    intro i
    fin_cases i
    · change 0 < 2 * (planeA F+1)
      omega
    change 0 < 2 * planeB F
    omega
  exact ample_coords (box_one slots) (box_X slots hh (by omega) (by omega))
theorem test_le (q : PlaneLaw P F d) : testBox F ≤ screen F := by
  have he := slab_budget q.xy (le_refl _) (planeA F) (planeB F)
  apply he.trans
  rw [screen,tile_box,budget,←mul_assoc]
  apply mul_le_mul' _ _
  · apply mul_le_mul' (frame_order (by omega) (by omega))
    exact pow_le_pow_right' (Submodule.one_le.mpr S_good.1) (show planeA F ≤ 2*pins F 0 by change _ ≤ 2*(planeA F+1);omega)
  exact pow_le_pow_right' (Submodule.one_le.mpr T_good.1) (show planeB F ≤ 2*pins F 1 by change _ ≤ 2*planeB F;omega)
theorem test_weight (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (hd : d = 1) :
    mixed P [testBox F,S,B₁] = 2*planeX F*(planeB F:ℚ) := by
  have hh : mixed P [S,B₁,S] = 0 := pair_seed hp (frame_good ..)
  have hu : mixed P [testBox F,S,B₁] = mixed P [testBox F,B₁,S] :=
    (rotate3 hp.size.le (test_good F) S_good (frame_good ..)).trans
      (three_swap hp.size S_good (frame_good ..) (test_good F) |>.trans
        (rotate3 hp.size.le (test_good F) (frame_good ..) S_good).symm)
  rw [hu,testBox,slab_mixed ((proper1 S_good).cons (frame_good 1 1)) hp.size.le q.xy,
    (plane_widths hp.prime hp.size hv).1,q.first,hh,
    rotate3 hp.size.le T_good (frame_good 1 1) S_good,q.total,hd,Nat.cast_one]
  ring
end Iris71.Geo.Pin
end
end

/- IrisPinPartial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
theorem test_partial (q : PlaneLaw P F d) (l : Lift F H) (i : Fin 5) :
    includeRaw (pderiv i H) ∈ testBox F := by
  refine Fits.occurs ?_
  intro m hm
  have hu := l.fits q.free _ (support_partial hm)
  simp only [Finsupp.add_apply] at hu
  omega
theorem test_slope (q : PlaneLaw P F d) (l : Lift F H) :
    includeRaw (Flow.slope H) ∈ testBox F := by
  rw [Flow.slope,two_mul,map_add]
  exact (testBox F).add_mem (test_partial q l 1) (test_partial q l 1)
theorem pure_last (q : PlaneLaw P F d) (v : InGraph P F H)
    (hb : 0 < planeB F) (hl : planeB F < p7000) : includeRaw (pderiv 4 H) ∉ P := by
  obtain ⟨a,ha,he⟩ := v.lift.proportional v.proportional
  have h₁ : degreeOf 4 (includeRaw H) = planeB F := by
    rw [he,degreeOf_mul_eq (by simpa using ha) q.prime.ne_zero,degreeOf_C,zero_add];rfl
  have h₀ : pderiv 4 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁];exact nat_ne hb hl)
  have hw : degreeOf 2 (pderiv 4 (includeRaw H)) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans ((raw_var 2 H).trans v.graph.free).le)
  rw [show includeRaw (pderiv 4 H) = pderiv 4 (includeRaw H) by rw [includeRaw,pderiv_map]]
  intro h
  have ht := (var_dvd 4 ((q.test _ hw).mp h) h₀).trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at ht
  exact (Nat.sub_lt hb (by decide : 0 < 1)).not_ge ht
theorem graph_one (hp : Parent P false) (q : PlaneLaw P F d)
    (v : InGraph P F H) (hy : 0 < planeY F) : d = 1 :=
  q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.live
end Iris71.Geo.Pin
end
end

/- IrisPinRates -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
theorem agrees (g : Decoders) (s : K) (r : BaseField) (b : K → Ω) (Γ : Finset K) :
    Agrees (fun z => lifted g s z r (b z)) g s Γ := by
  intro z hz
  simp only [lifted_point]
  ext i;fin_cases i <;> rfl
theorem main_rate (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : 0 < planeY F) (hb : 0 < planeB F) (hr : dX r = 0)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (h₀ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (pderiv 4 H) ≠ 0)
    (h₁ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (Flow.slope H) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^2*mixed P [S,screen F,screen F] := by
  have ha (i : Fin 2) : 0 < pins F i := by
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  apply slice_main hp (screen_good F) (c:=j r) (fun _ _ => rfl) hz
  intro J hJ hd
  exact (graph_speed q v.lift hy).mass (fun i => .inl (ha i)) hJ hd hg ht.high hs
    ((agrees g s r b Γ).inj hg hs) (fun z h i hi => lift_sample v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem exception_rate (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hQ : Q ∉ P) (hL : Divisor P Q 2 L) (hf : Q ∈ testBox F)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C (j r) ∉ J)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (he : ∀ z ∈ Γ, aeval (lifted g s z r (b z)) Q = 0) :
    (Γ.card:ℚ) ≤ 546500*(2*planeX F*(planeB F:ℚ))^2 + mixed P [S,screen F,screen F] := by
  have hD := screen_good F
  apply (exceptional hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
    (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
    (fun _ _ => rfl) he).trans
  rw [three_swap hp.size S_good hD hD]
  exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end Iris71.Geo.Pin
end
end

/- IrisPinPartition -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
def pinPrice (F : R) (P : Ideal R) :=
  (65611^2+2)*mixed P [S,screen F,screen F] + 2*546500*(2*planeX F*(planeB F:ℚ))^2
theorem slice_price (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ pinPrice F P + 546500*(planeX F:ℚ)^2 := by
  have hx := hy.trans_le q.xy
  have h' : 2*planeX F*planeB F < p7000 := by exact_mod_cast hM
  have hl := (Nat.le_mul_of_pos_left (planeB F) (show 0 < 2*planeX F by omega)).trans_lt h'
  have hl' := (Nat.le_mul_of_pos_right _ hb).trans_lt h'
  have hQ := pure_last q v hb hl
  obtain ⟨L₁,hL₁⟩ := proper_cut (n:=2) hp.prime hQ hp.size
  obtain ⟨L₂,hL₂⟩ := proper_cut (n:=2) hp.prime v.graph.live hp.size
  obtain ⟨bad,hbad⟩ := choose_slice (L₁++L₂)
  obtain ⟨u,hu,hu',Λ,hl₀,hc,hζ⟩ := pin_above hp q (by omega) hb hg ht hs hz bad
  choose! b hb' using hζ
  let p z := read (lifted g s z u (b z)) (pderiv 4 H) = 0
  let e z := read (lifted g s z u (b z)) (Flow.slope H) = 0
  let Λ' := Λ.filter fun z => ¬p z
  let E₁ := Λ.filter p
  let E₂ := Λ'.filter e
  let U := Λ'.filter fun z => ¬e z
  have ha : E₁ ⊆ Λ := filter_subset _ _
  have hk : Λ' ⊆ Λ := filter_subset _ _
  have ha' : E₂ ⊆ Λ' := filter_subset _ _
  have he : U ⊆ Λ' := filter_subset _ _
  have hs' := hl₀.trans hs
  have hh₁ := exception_rate hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
    (fun J hj => hbad (j u) hu' J (List.mem_append_left L₂ hj))
    hg ht (ha.trans hs') (b:=b) (fun z h => hb' z (ha h)) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hh₂ := exception_rate hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
    (fun J hj => hbad (j u) hu' J (List.mem_append_right L₁ hj))
    hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h => hb' z (hk (ha' h))) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hm := main_rate hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
    (fun z h => hb' z (hk (he h))) (fun _ h => (mem_filter.mp (he h)).2) (fun _ h => (mem_filter.mp h).2)
  have h₁ : (Λ.card:ℚ) = E₁.card + (Λ'.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not p).symm
  have h₂ : (Λ'.card:ℚ) = E₂.card + (U.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not e).symm
  have h₃ : (Γ.card:ℚ) ≤ Λ.card + 546500*(planeX F:ℚ)^2 := by exact_mod_cast hc
  unfold pinPrice
  linarith only [h₁,h₂,h₃,hh₁,hh₂,hm]
end Iris71.Geo.Pin
end
end

/- IrisPinClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.small_front (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ val 6000000*z.H) : Outcome c A₀ P z := by
  refine ⟨.base,.inl rfl,.small (.front rfl ?_) (q.refresh .base).plain⟩
  intro x _
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q.charged.height)
theorem Host.small_back (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ val 3030000*z.J) : Outcome c A₀ P z :=
  ⟨.base,.inl rfl,.small (.back rfl hu) (q.refresh .base).plain⟩
theorem Host.zero_charge (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ 0) : Outcome c A₀ P z :=
  q.small_front (hu.trans (mul_nonneg (val_nn _) q.charged.height))
theorem Host.middle_B (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    (planeB F:ℚ) ≤ 15907 := by
  by_cases hb : 18 ≤ planeB F
  · have hl := q.grades.front (p.front hy (.inl ⟨hy.trans p.xy,hb⟩))
    have hu := plane_base q.parent hv p
    rw [q.linkedI] at hu
    norm_num [Plane.a,θ,Dual.B] at hu
    linarith only [hu,hl,q.charged.degree]
  exact_mod_cast (show planeB F ≤ 15907 by omega)
namespace Pin
theorem G_cap_tight (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 297/100 := by
  have h₁ := q.invariant_price hp.prime hp.size hp.seeds
    ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hd := graph_one hp q v hy.ge
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  rw [q.exactG hp.size]
  norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
  linarith only [h₁,hx']
theorem G_cap (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 3 :=
  (G_cap_tight hp q v hy hx).trans (by norm_num)
theorem pin_cap (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) (hb : (planeB F:ℚ) ≤ 15907) :
    pinPrice F P ≤ 4200000000000*degreeI P := by
  have hG := G_cap_tight hp q v hy hx
  have h₁ := plane_base hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
  have hn : depthN P = 1 := by rw [depth_value q,graph_one hp q v hy.ge,hy]; norm_num
  have hm : depthM P ≤ 71/10 := by
    have he := graph_fee hp.size
    rw [hn] at he
    norm_num [Plane.fee,θ] at he
    linarith only [he,hG]
  have ht : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have h₂ := pair_diagonal hp q.xy (pins F)
  rw [hy,hn,show pins F 1 = planeB F from rfl] at h₂
  have hi := changeI hp
  have hX := changeX_nn hp.size
  have hY := changeY_nn hp.size
  have hbX := changeX_bound hp hv q
  have hw := mul_le_mul_of_nonneg_right ht hX
  have hmB := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have hxB := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have h₃ : (2*planeX F*(planeB F:ℚ))^2 ≤ 100*(15907*planeB F) := by
    have hu : 2*planeX F*(planeB F:ℚ) ≤ 10*planeB F := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show 2*planeX F ≤ 10 by omega)
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
  unfold pinPrice screen
  rw [hy]
  norm_num [Plane.a,Link.c,θ] at h₁ h₂ hi
  linarith only [h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Pin
end Iris71.Geo
end
end

/- IrisPinHost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.low_graph (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (hx : planeX F ≤ 5) (hy : planeY F = 1)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) : Outcome c A₀ P z := by
  have hu := q.middle_B hv p hy.ge
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have hl : 2*planeX F*(planeB F:ℚ) < p7000 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
      (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num [p7000])
  have hh := Pin.slice_price q.parent hv p v hy.ge hb hl q.packet q.tuning q.sample q.labels
  have hm := Pin.pin_cap q.parent hv p v hy hx hu
  rw [q.linkedI] at hm
  have h₁ := (plane_caps q.parent.size p).1
  rw [q.linkedG] at h₁
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have h₃ := (le_add_of_nonneg_right (sq_nonneg _)).trans (debit_le q.charged)
  unfold Flow.curveLoss at h₃
  apply q.small_front
  norm_num [Dual.B] at hm
  norm_num [val,unit,Certificate.rat]
  unfold Census.scale at hd
  linarith only [q.charged.height,q.charged.degree,hd,hm,h₂,h₃,hh,sq_nonneg (planeX F:ℚ)]
theorem Host.active_graph (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F) (v : InGraph P F H) :
    Outcome c A₀ P z := by
  by_cases hx : planeX F ≤ 5 ∧ planeY F = 1
  · exact q.low_graph hd hv p hx.1 hx.2 hb v
  exact q.graph_high hd hv p hb hy (p.full (by omega)) v
end Iris71.Geo
end
end

/- IrisRadialAPI -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def layers (g : Decoders) (w : K) (t : Finset K) (h A B i : ℕ) : System :=
  sections slots ![A-1,B-1] (marks5 g w t) (loadWeights (47294+h) (3*h)) (i+1)
def SupplyPrice : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  ((57937429/100000000:ℚ) - 95705696/(1000000*h) -
    (12956932/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
   ∑ i ∈ Finset.range (horizon h), (Module.finrank Ω (layers g w t h A B i) : ℚ)
def radius (h d m : ℕ) : ℚ := (9920+h)*d / ((129/1000)*p7000*m:ℚ)
def cost (x : ℚ) : ℚ := max (89/10) (4/(1-x)^2+(4001/1000)/(1-x))
def ValuePrice : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
  0 < m → radius h d m < 1 → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (radius h d m)*d*e + (e+(d:ℚ))*m
end Iris71.Geo.Radial
end
end

/- IrisScalarFold -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F : R} {n : ℕ}
def scalarSlots : Fin 2 → Fin 5 := ![3,0]
theorem scalar_inj : Function.Injective scalarSlots := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem scalar_pre (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hb : planeB F = 0) :
    ∃ f : MvPolynomial (Fin 2) Ω, rename scalarSlots f = F := by
  apply exists_rename_eq_of_vars_subset_range _ _ scalar_inj
  intro i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨1,rfl⟩
  · exact (hn hy).elim
  · exact (hn hw).elim
  · exact ⟨0,rfl⟩
  · exact (hn hb).elim
theorem scalar_fold (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (hy : planeY F = 0)
    (ha : planeA F < n) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧ degreeOf 0 f ≤ planeA F+n*planeB F ∧
      degreeOf 1 f ≤ planeX F ∧ ∀ y : Fin 5 → Ω, y 4 = y 3^n → aeval y F = 0 →
        f ∈ thick ![y 3,y 0] 1 := by
  obtain ⟨f,he⟩ := scalar_pre
    (Nat.eq_zero_of_le_zero ((put_degree (by decide : (2:Fin 5)<3) F n).trans hw.le))
    (Nat.eq_zero_of_le_zero ((put_degree (by decide : (1:Fin 5)<3) F n).trans hy.le))
    (put_free F n)
  refine ⟨f,fun hh => put_ne hf ha (he.symm.trans (by rw [hh,map_zero])),?_,?_,?_⟩
  · rw [← degreeOf_rename_of_injective scalar_inj,he]
    exact put_height _ _
  · rw [← degreeOf_rename_of_injective scalar_inj,he]
    apply le_trans (put_degree (by decide : scalarSlots 1 < 3) F n)
    apply degreeOf_le_iff.mpr
    intro m hm
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hm)
  intro y hv hz
  have hm : (MvPolynomial.X 3:R)^n-MvPolynomial.X 4 ∈ RingHom.ker (aeval y) := by
    rw [RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_X,hv,sub_self]
  have hu := (put_mem hm F).mpr hz
  rw [RingHom.mem_ker,← he,aeval_rename] at hu
  have hδ : y ∘ scalarSlots = ![y 3,y 0] := by
    funext i;fin_cases i <;> rfl
  rw [thick_one,← hδ]
  exact hu
end Iris71.Geo.Radial
end
end

/- IrisScalarCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F : R} {n h d m e : ℕ} {x y : ℚ} {g : Decoders} {s : K} {Γ t : Finset K}
theorem cost_mono (h : x ≤ y) (hy : y < 1) : cost x ≤ cost y := by
  have h₁ := sub_le_sub_left h (1:ℚ)
  apply max_le_max le_rfl
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) h₁ 2))
    (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) h₁)
theorem radius_le (hh : h ≤ 5433) (hd : d ≤ n*m) (hm : 0 < m) :
    radius h d m ≤ radius 5433 n 1 := by
  have h₁ : (9920+h:ℚ) ≤ 9920+5433 := by exact_mod_cast Nat.add_le_add_left hh 9920
  have h₂ : (d:ℚ) ≤ n*m := by exact_mod_cast hd
  have hp : (0:ℚ) < p7000 := by norm_num [p7000]
  have h₃ : (9920+h:ℚ) * d ≤ (9920+5433)*(n*m:ℚ) :=
    mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  unfold radius
  norm_num [p7000]
  field_simp
  linarith only [h₃]
theorem cost_short (hh : h ≤ 5433) (hd : d ≤ 451*m) (hm : 0 < m) :
    radius h d m < 1 ∧ cost (radius h d m) ≤ 10 := by
  have hx := radius_le hh hd hm
  have hy : radius 5433 451 1 < 1 := by norm_num [radius,p7000]
  exact ⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num [cost,radius,p7000])⟩
theorem cost_long (hh : h ≤ 5433) (hd : d ≤ 1500*m) (hm : 0 < m) :
    radius h d m < 1 ∧ cost (radius h d m) ≤ 14 := by
  have hx := radius_le hh hd hm
  have hy : radius 5433 1500 1 < 1 := by norm_num [radius,p7000]
  exact ⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num [cost,radius,p7000])⟩
theorem value_one (r : ValuePrice) (p : Packet g s t h) (hl : 980 ≤ h)
    (hh : h ≤ 5433) (ht : Γ ⊆ t)
    (hr : radius h d 1 < 1 ∧ cost (radius h d 1) ≤ x)
    (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (hy : planeY F = 0)
    (ha : planeA F < p7000) (hd : planeX F ≤ d)
    (he : planeA F+p7000*planeB F ≤ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ (x*d+1)*e+d := by
  obtain ⟨f,hf',h₁,h₂,h₃⟩ := scalar_fold hf hw hy ha
  have hc := r p hl hh ht zero_lt_one hr.1 hf' (h₁.trans he) (h₂.trans hd)
    (fun z hΓ => h₃ (point g s z) (seeds_eq g s z) (hz z hΓ))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  norm_num at hc
  linarith only [hu,hc]
end Iris71.Geo.Radial
end
end

/- IrisScalarSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem debit_linear (hz : Charged c z) :
    100000000*(z.G+z.H+z.J) ≤ debit z := by
  have h₀ := Census.p_pos
  have hi := hz.I_nn
  have hj := hz.R_nn
  have ha := Dual.slope.ap
  unfold debit
  exact le_add_of_nonneg_left (by positivity)
theorem Host.scalar_support (q : Host c E P axis z g s t Γ h I D sh cv)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ 4*z.G ∧ (planeA F:ℚ) ≤ 300*z.J ∧ (planeB F:ℚ) ≤ 23*z.H := by
  have h₁ := plane_base q.parent hv p
  have h₂ := (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F))
        (show (1:ℚ) ≤ d by exact_mod_cast p.pos))
    (show 0 ≤ 2*θ-θ^2 by norm_num [θ])).trans
      (p.lowerJ q.parent.prime q.parent.size hv)
  have h₃ := (plane_caps q.parent.size p).1
  have hg : 0 ≤ degreeG P := by simpa using (le_div_iff₀ θ_pos).mp ((Nat.cast_nonneg _).trans h₃)
  have hi : 0 ≤ degreeI P :=
    (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le) (Nat.cast_nonneg _)).trans h₁
  have hj : 0 ≤ degreeJ P :=
    (mul_nonneg (by norm_num [θ]) (Nat.cast_nonneg _)).trans h₂
  have h₄ : degreeG P ≤ z.G := (le_mul_of_one_le_left hg he).trans_eq q.degree.symm
  have h₅ : degreeG P/2+degreeI P/(4*Dual.B) ≤ z.H :=
    (le_mul_of_one_le_left (by have := Dual.B_pos; positivity) he).trans_eq q.height.symm
  have h₆ : degreeG P/2+degreeJ P/(4*Dual.A) ≤ z.J :=
    (le_mul_of_one_le_left (by have := Dual.A_pos; positivity) he).trans_eq q.reverse.symm
  norm_num [Dual.A,Dual.B,θ,Plane.a] at h₁ h₂ h₃ h₅ h₆
  exact ⟨by linarith only [h₃,h₄,hg],by linarith only [h₂,h₆,hg,hj],
    by linarith only [h₁,h₅,hg,hi]⟩
theorem Host.scalar_limit (q : Host c E P axis z g s t Γ h I D sh cv)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) : planeA F < p7000 := by
  have h₁ := (q.scalar_support he hv p).2.1
  have h₂ := q.grades.J
  exact_mod_cast ((h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_lt
    (show (300:ℚ)*1500 < p7000 by norm_num [p7000]))
end Iris71.Geo
end
end

/- IrisScalarPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.scalar_width (q : Host c E P axis z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) {r : ℚ} (he : r ≤ multiplier axis E) (hr : 0 ≤ r)
    (hx : 11 ≤ planeX F) : r*(planeX F:ℚ) ≤ 1259 := by
  have h₁ := (plane_caps q.parent.size p).1
  have h₂ := (q.grades.full (p.full (.inr (.inr hx)))).1
  rw [q.degree] at h₂
  have h₃ := (le_div_iff₀ θ_pos).mp h₁
  have h₄ := (mul_le_mul he h₃ (by have := θ_pos; positivity) (hr.trans he)).trans h₂
  norm_num [θ] at h₄
  linarith only [h₄]
theorem Host.scalar_short (q : Host c E P axis z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (hx : planeX F ≤ 90) (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  obtain ⟨hh,ha,hb⟩ := q.scalar_support he hv p
  have hu := Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
    (Radial.cost_short q.tuning.high (show planeX F ≤ 451*1 by omega) zero_lt_one)
    p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl le_rfl
    (fun _ hm => q.labels _ hm _ p.mem)
  have h₁ : 10*(planeX F:ℚ)+1 ≤ 901 := by exact_mod_cast (show 10*planeX F+1 ≤ 901 by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F+p7000*planeB F))
  apply q.small_front
  norm_num [Census.scale] at hd
  norm_num [p7000] at hu h₂
  norm_num [val,unit,Certificate.rat]
  linarith only [q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,hb,h₂,
    debit_linear q.charged]
theorem Host.scalar_single (q : Host c E P axis z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (hb : planeB F = 0) (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  obtain ⟨hh,ha,_⟩ := q.scalar_support he hv p
  have hx : planeX F ≤ 1500 := by
    by_cases hl : 11 ≤ planeX F
    · have hu := q.scalar_width p he zero_le_one hl
      rw [one_mul] at hu
      exact_mod_cast hu.trans (show (1259:ℚ) ≤ 1500 by norm_num)
    omega
  have hu := Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
    (Radial.cost_long q.tuning.high (show planeX F ≤ 1500*1 by omega) zero_lt_one)
    p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl
      (show planeA F+p7000*planeB F ≤ planeA F by rw [hb,mul_zero,add_zero])
    (fun _ hm => q.labels _ hm _ p.mem)
  have h₁ : 14*(planeX F:ℚ)+1 ≤ 21001 := by
    exact_mod_cast (show 14*planeX F+1 ≤ 21001 by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F))
  apply q.zero_charge
  norm_num [Census.scale] at hd
  linarith only [q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,h₂,
    debit_linear q.charged]
theorem Host.scalar_axis (q : Host c E P true z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (he : 14 ≤ E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  apply q.scalar_short hd (by change 1 ≤ E;linarith only [he]) hv p hy _ r
  by_cases hl : 11 ≤ planeX F
  · have hu := q.scalar_width p (r:=14) he (by norm_num) hl
    exact_mod_cast (show (planeX F:ℚ) ≤ 90 by linarith only [hu])
  omega
end Iris71.Geo
end
end

/- IrisSlopeLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F Q : R} {n h d m e : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
def det (F Q : R) := (pderiv 1 F) * Q - F * pderiv 1 Q
theorem det_ne (hf : Prime F) (hy : planeY F = 1) (hq : ¬ F ∣ Q) :
    det F Q ≠ 0 := by
  have hn : pderiv 1 F ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by change (planeY F:Ω) ≠ 0; rw [hy];simp)
  intro he
  have hh := (hf.dvd_or_dvd (show F ∣ pderiv 1 F * Q by
    rw [sub_eq_zero.mp he];exact dvd_mul_right ..)).resolve_right hq
  have h : degreeOf 1 F ≤ degreeOf 1 F - 1 :=
    (var_dvd 1 hh hn).trans (degreeOf_pderiv_le_sub_one _ _)
  change degreeOf 1 F = 1 at hy
  omega
theorem linear_slope (hy : planeY F ≤ 1) : degreeOf 1 (pderiv 1 F) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_eq_zero_of_le hy).le)
theorem det_free (hy : planeY F ≤ 1) (hq : planeY Q ≤ 1) :
    planeY (det F Q) = 0 := by
  have h₁ (f : R) (h : degreeOf 1 f = 0) : pderiv 1 f = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
  have he : pderiv 1 (det F Q) = 0 := by
    rw [det,map_sub,pderiv_mul,pderiv_mul,h₁ _ (linear_slope hy),h₁ _ (linear_slope hq)]
    simp
  have h₂ : degreeOf 1 (det F Q) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      ((degreeOf_mul_le ..).trans ?_))
    · rw [linear_slope hy,zero_add];exact hq
    rw [linear_slope hq,add_zero];exact hy
  by_contra hn
  change degreeOf 1 (det F Q) ≠ 0 at hn
  exact pderiv_ne_zero_of_natCast_ne_zero _ _ (by
    rw [show degreeOf 1 (det F Q) = 1 by omega];simp) he
theorem det_degree (i : Fin 5) :
    degreeOf i (det F Q) ≤ degreeOf i F + degreeOf i Q :=
  (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
    (Nat.add_le_add_right (deriv_degree ..) _)) ((degreeOf_mul_le ..).trans
    (Nat.add_le_add_left (deriv_degree ..) _)))
theorem slope_width :
    planeX (pderiv 1 F) ≤ planeX F - 1 := by
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff,coeff_pderiv] at ha
  have hh := Finset.le_sup (f:=jetF slots) (mem_support_iff.mpr (left_ne_zero_of_mul ha))
  rw [jetF_add] at hh
  have hi : jetF slots (Finsupp.single 1 1) = 1 := by
    change Finsupp.single 1 1 (0:Fin 5) + Finsupp.single 1 1 (1:Fin 5) +
      Finsupp.single 1 1 (2:Fin 5) = 1
    simp
  rw [hi] at hh
  exact Nat.le_sub_one_of_lt hh
theorem det_width {x : ℕ}
    (hf : planeX F ≤ x) (hg : planeX Q ≤ x) :
    planeX (det F Q) ≤ 2*x-1 := by
  have h₁ {A : R} (hb : planeX A ≤ x) : planeX (pderiv 1 A) ≤ x-1 :=
    slope_width.trans (Nat.sub_le_sub_right hb _)
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h|h
  · exact (Finset.le_sup (f:=jetF slots) h).trans
      ((wt_product (jetF_add slots) (h₁ hf) hg).trans (by omega))
  exact (Finset.le_sup (f:=jetF slots) h).trans
    ((wt_product (jetF_add slots) hf (h₁ hg)).trans (by omega))
end Iris71.Geo.Slope
end
end

/- IrisSlopePrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F Q : R} {n h d m e : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
variable {P : Ideal R} {c : Dual.Phase} {H : Raw} {x a b : ℕ}
theorem pair (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hw : degreeOf 2 Q = 0)
    (hv : planeY Q ≤ 1) (hq : ¬ F ∣ Q)
    (hx : planeX F ≤ x) (hu : planeX Q ≤ x) (hk : x ≤ 226)
    (ha : planeA F+planeA Q ≤ a) (hb : planeB F+planeB Q ≤ b) (hl : a < p7000)
    (hf : On g s P Γ) (hz : ∀ z ∈ Γ, aeval (point g s z) Q = 0) :
    (Γ.card:ℚ) ≤ (10*((2*x-1:ℕ):ℚ)+1)*(a+(p7000:ℚ)*b)+((2*x-1:ℕ):ℚ) := by
  have hA : planeA (det F Q) ≤ a := (det_degree 3).trans ha
  have hB : planeB (det F Q) ≤ b := (det_degree 4).trans hb
  have hW : degreeOf 2 (det F Q) = 0 :=
    Nat.eq_zero_of_le_zero ((det_degree 2).trans (by rw [q.free,hw]))
  have hY := det_free hy.le hv
  have hX := det_width hx hu
  have hn := det_ne q.prime hy hq
  have he := Nat.add_le_add hA (Nat.mul_le_mul_left p7000 hB)
  have hh' := Radial.value_one r p hh.low hh.high ht
    (Radial.cost_short hh.high (show 2*x-1 ≤ 451*1 by omega) zero_lt_one)
    hn hW hY (hA.trans_lt hl) hX he (fun z hΓ => by
      rw [det,map_sub,map_mul,map_mul,hz z hΓ,hf z hΓ _ q.mem,mul_zero,zero_mul,sub_self])
  push_cast at hh'
  exact hh'
theorem lost (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 6)
    (ha : planeA F ≤ 450000) (hb : planeB F ≤ 30)
    (hf : On g s P Γ) (l : Lift F H) (h₀ : ¬ F ∣ includeRaw H) :
    Γ.card ≤ 15000000000000 := by
  have hi (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hu : planeX (includeRaw H) ≤ planeX F := Finset.sup_mono l.small
  have hp := pair r p hh ht q hy (Nat.eq_zero_of_le_zero ((hi 2).trans q.free.le))
    ((hi 1).trans hy.le) h₀ hx (hu.trans hx) (by decide)
    ((Nat.add_le_add ha ((hi 3).trans ha)).trans (show 450000+450000 ≤ 900000 by decide))
    ((Nat.add_le_add hb ((hi 4).trans hb)).trans (show 30+30 ≤ 60 by decide)) (by decide)
    hf (fun z hz => by rw [raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero])
  exact_mod_cast hp.trans (show (10*((2*6-1:ℕ):ℚ)+1)*(900000+(p7000:ℚ)*60)+
    ((2*6-1:ℕ):ℚ) ≤ 15000000000000 by norm_num [p7000])
end Iris71.Geo.Slope
end
end
end
