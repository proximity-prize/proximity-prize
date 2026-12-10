import ProximityPrize.SubmissionLower.Left2276Base
import ProximityPrize.SubmissionLower.Left2276ExactAmb
import ProximityPrize.SubmissionLower.Z6970H2307LeadingBase
import ProximityPrize.SubmissionLower.Z6970H2307OrderPackedTools

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Dual-Bank Exact Order Bounds and Zero-Order Exclusions

Provides:
1. Bit-exact O(1) kernel evaluators `rem4Fast` (`= Height2307Cofactor.remaining`) and
   `rem12Fast` (`= Left2276Bank12072.remaining12`), backed by `Left2276ExactAmb`.
2. Monotone/antitone order bounds:
   - `avail4_ge_of_mass_lt`: proves `L ≤ l4 i` from `LayerBudget4` + `availMass4 q.b q.j x.b x.j (L - 1) < layerNeed4`.
   - `avail12_ge_of_mass_lt`: proves `L ≤ l12 i` from `LayerBudget12` + `availMass12Zero x.b x.j (L - 1) < layerNeed12`
     with zero `z` assumption (uncontracted Bank 12!).
3. All 7 Bank-4 zero-order exclusions `(29,3), (3,9), (27,4), (24,5), (21,6), (16,7), (10,8)`
   and `no_cut_shape_2276` characterizing every possible retained sum `r = shapeSum a z4`.
4. `order12_28_3_1`: proves `6 ≤ l12 i` for any factor of shape `(28, 3, 1)` directly from `LayerBudget12`.
-/

namespace Koala6974.Left2276Orders

open K1_13 (Shape InBox)
open K1_13_8 (Valid zeroShape)
open P3_6_8 (shapeSum shapeSum_empty shapeSum_valid_or_empty)
open Koala6974.Left2276Base (layerCount4 layerNeed4 LayerBudget4 layerCount12 layerNeed12 LayerBudget12)
open Koala6974.Left2276ExactAmb (ambCount4Exact ambCount4_eq_exact ambCount12Exact ambCount12_eq_exact)
open scoped BigOperators

/-! ### 1. Exact O(1) Remaining-Column Evaluators and Antitonicity -/

def rem4Fast (b j : ℕ) : ℕ :=
  if b ≤ 4024 ∧ j ≤ 1679 then (ambCount4Exact (4024 - b) (1679 - j) 500).toNat else 0

def rem12Fast (b j : ℕ) : ℕ :=
  if b ≤ 12072 ∧ j ≤ 5179 then (ambCount12Exact (12072 - b) (5179 - j) 1726).toNat else 0

theorem rem4Fast_eq (b j : ℕ) : rem4Fast b j = Height2307Cofactor.remaining b j := by
  unfold rem4Fast Height2307Cofactor.remaining
  split_ifs with h
  · have h1 := ambCount4_eq_exact (4024 - b) (1679 - j) 500
    rw [← h1]
    exact Int.toNat_natCast _
  · rfl

theorem rem12Fast_eq (b j : ℕ) : rem12Fast b j = Left2276Bank12072.remaining12 b j := by
  unfold rem12Fast Left2276Bank12072.remaining12
  split_ifs with h
  · have h1 := ambCount12_eq_exact (12072 - b) (5179 - j) 1726
    rw [← h1]
    exact Int.toNat_natCast _
  · rfl

theorem remaining4_anti {b b' j j' : ℕ} (hb : b ≤ b') (hj : j ≤ j') :
    Height2307Cofactor.remaining b' j' ≤ Height2307Cofactor.remaining b j :=
  Height2307Inventory.remaining_anti hb hj

theorem ambCount12_mono {b b' j j' t t' : ℕ} (hb : b ≤ b') (hj : j ≤ j') (ht : t ≤ t') :
    Left2276Bank12072.ambCount12 b j t ≤ Left2276Bank12072.ambCount12 b' j' t' := by
  unfold Left2276Bank12072.ambCount12
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  have hf := he.2
  unfold Left2276Bank12072.fitsBox12 at hf ⊢
  exact ⟨hf.1.trans hb, hf.2.1.trans hj, hf.2.2.trans ht⟩

theorem remaining12_anti {b b' j j' : ℕ} (hb : b ≤ b') (hj : j ≤ j') :
    Left2276Bank12072.remaining12 b' j' ≤ Left2276Bank12072.remaining12 b j := by
  unfold Left2276Bank12072.remaining12
  split_ifs with h1 h2
  · exact ambCount12_mono (Nat.sub_le_sub_left hb _) (Nat.sub_le_sub_left hj _) le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem rem4Fast_anti {b b' j j' : ℕ} (hb : b ≤ b') (hj : j ≤ j') :
    rem4Fast b' j' ≤ rem4Fast b j := by
  rw [rem4Fast_eq, rem4Fast_eq]
  exact remaining4_anti hb hj

theorem rem12Fast_anti {b b' j j' : ℕ} (hb : b ≤ b') (hj : j ≤ j') :
    rem12Fast b' j' ≤ rem12Fast b j := by
  rw [rem12Fast_eq, rem12Fast_eq]
  exact remaining12_anti hb hj

/-! ### 2. Bank-4 Available Mass Evaluator and Soundness -/

def availLoop4 (rb rj xb xj L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, k, acc =>
      let gap := k + 1 - L
      let term := rem4Fast ((k + 1) * rb + gap * xb) ((k + 1) * rj + gap * xj)
      availLoop4 rb rj xb xj L n (k + 1) (acc + term)

private theorem availLoop4_eq (rb rj xb xj L : ℕ) :
    ∀ (n k acc : ℕ),
      availLoop4 rb rj xb xj L n k acc =
        acc + ∑ m ∈ Finset.range n,
          rem4Fast ((k + m + 1) * rb + (k + m + 1 - L) * xb)
            ((k + m + 1) * rj + (k + m + 1 - L) * xj) := by
  intro n
  induction n with
  | zero => intro k acc; simp [availLoop4]
  | succ n ih =>
    intro k acc
    unfold availLoop4
    rw [ih (k + 1), Finset.sum_range_succ']
    have hcongr : (∑ m ∈ Finset.range n,
        rem4Fast ((k + 1 + m + 1) * rb + (k + 1 + m + 1 - L) * xb)
          ((k + 1 + m + 1) * rj + (k + 1 + m + 1 - L) * xj)) =
        ∑ m ∈ Finset.range n,
          rem4Fast ((k + (m + 1) + 1) * rb + (k + (m + 1) + 1 - L) * xb)
            ((k + (m + 1) + 1) * rj + (k + (m + 1) + 1 - L) * xj) := by
      apply Finset.sum_congr rfl
      intro m _
      have h1 : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
      rw [h1]
    rw [hcongr]
    simp only [Nat.add_zero]
    omega

def availLen4 (rb rj xb xj : ℕ) : ℕ :=
  if rb + xb = 0 then 1679 / (rj + xj)
  else min (4024 / (rb + xb)) (1679 / (rj + xj))

def availMass4 (rb rj xb xj L : ℕ) : ℕ :=
  if rj + xj = 0 then layerNeed4
  else if rb = 0 ∧ rj = 0 then
    L * 427286700047 + availLoop4 0 0 xb xj 0 (availLen4 0 0 xb xj) 0 0
  else
    availLoop4 rb rj xb xj L (L + availLen4 rb rj xb xj) 0 0

private theorem rem4Fast_0_0 : rem4Fast 0 0 = 427286700047 := by decide +kernel

private theorem availMass4_eq_sum {rb rj xb xj L : ℕ} (hj : 0 < rj + xj) :
    availMass4 rb rj xb xj L =
      ∑ k ∈ Finset.range (L + availLen4 rb rj xb xj),
        rem4Fast ((k + 1) * rb + (k + 1 - L) * xb) ((k + 1) * rj + (k + 1 - L) * xj) := by
  unfold availMass4
  have hne : rj + xj ≠ 0 := by omega
  rw [ite_eq_right hne]
  split_ifs with h0
  · obtain ⟨hrb, hrj⟩ := h0
    subst hrb; subst hrj
    rw [availLoop4_eq, Nat.zero_add, Finset.sum_range_add]
    have h1 : (∑ k ∈ Finset.range L,
        rem4Fast ((k + 1) * 0 + (k + 1 - L) * xb) ((k + 1) * 0 + (k + 1 - L) * xj)) =
        L * 427286700047 := by
      have hcongr : (∑ k ∈ Finset.range L,
          rem4Fast ((k + 1) * 0 + (k + 1 - L) * xb) ((k + 1) * 0 + (k + 1 - L) * xj)) =
          ∑ _k ∈ Finset.range L, 427286700047 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hlt : k < L := Finset.mem_range.mp hk
        have hsub : k + 1 - L = 0 := by omega
        simp only [Nat.mul_zero, hsub, Nat.zero_mul, Nat.add_zero, rem4Fast_0_0]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : (∑ k ∈ Finset.range (availLen4 0 0 xb xj),
        rem4Fast ((L + k + 1) * 0 + (L + k + 1 - L) * xb)
          ((L + k + 1) * 0 + (L + k + 1 - L) * xj)) =
        ∑ m ∈ Finset.range (availLen4 0 0 xb xj),
          rem4Fast ((0 + m + 1) * 0 + (0 + m + 1 - 0) * xb)
            ((0 + m + 1) * 0 + (0 + m + 1 - 0) * xj) := by
      apply Finset.sum_congr rfl
      intro m _
      have hsub1 : L + m + 1 - L = m + 1 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, hsub1]
    rw [h1, h2]
  · rw [availLoop4_eq, Nat.zero_add]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Nat.zero_add]

private theorem rem4_zero_of_ge_availLen4 {rb rj xb xj L k : ℕ} (hj : 0 < rj + xj)
    (hk : L + availLen4 rb rj xb xj ≤ k) :
    Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
      ((k + 1) * rj + (k + 1 - L) * xj) = 0 := by
  unfold availLen4 at hk
  have hgt_of_div : ∀ (C d g : ℕ), 0 < d → C / d + 1 ≤ g → C < g * d := by
    intro C d g hd hg
    have h1 : C < (C / d + 1) * d := by
      have hdm := Nat.div_add_mod C d
      have hml := Nat.mod_lt C hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (C / d)]
      omega
    exact h1.trans_le (Nat.mul_le_mul_right _ hg)
  have hcase_j : 1679 / (rj + xj) + 1 ≤ k + 1 - L →
      Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
        ((k + 1) * rj + (k + 1 - L) * xj) = 0 := by
    intro hgap
    have hgt := hgt_of_div 1679 (rj + xj) (k + 1 - L) hj hgap
    have hle : (k + 1 - L) * (rj + xj) ≤ (k + 1) * rj + (k + 1 - L) * xj := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right rj (Nat.sub_le _ _)) _
    unfold Height2307Cofactor.remaining
    rw [ite_eq_right (by omega)]
  split_ifs at hk with hb0
  · exact hcase_j (by omega)
  · rcases le_total (4024 / (rb + xb)) (1679 / (rj + xj)) with hle | hle
    · rw [min_eq_left hle] at hk
      have hgt := hgt_of_div 4024 (rb + xb) (k + 1 - L) (by omega) (by omega)
      have hle' : (k + 1 - L) * (rb + xb) ≤ (k + 1) * rb + (k + 1 - L) * xb := by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right rb (Nat.sub_le _ _)) _
      unfold Height2307Cofactor.remaining
      rw [ite_eq_right (by omega)]
    · rw [min_eq_right hle] at hk
      exact hcase_j (by omega)

theorem availMass4_anti {rb rb' rj rj' xb xb' xj xj' L : ℕ}
    (hrb : rb ≤ rb') (hrj : rj ≤ rj') (hxb : xb ≤ xb') (hxj : xj ≤ xj')
    (hj : 0 < rj + xj) :
    availMass4 rb' rj' xb' xj' L ≤ availMass4 rb rj xb xj L := by
  have hj' : 0 < rj' + xj' := by omega
  rw [availMass4_eq_sum hj', availMass4_eq_sum hj]
  have hN : L + availLen4 rb' rj' xb' xj' ≤ L + availLen4 rb rj xb xj := by
    apply Nat.add_le_add_left
    unfold availLen4
    have hdj : 1679 / (rj' + xj') ≤ 1679 / (rj + xj) := Nat.div_le_div_left (by omega) hj
    split_ifs with h1 h2
    · exact hdj
    · omega
    · exact (Nat.min_le_right _ _).trans hdj
    · exact le_min ((Nat.min_le_left _ _).trans (Nat.div_le_div_left (by omega) (by omega)))
        ((Nat.min_le_right _ _).trans hdj)
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hN))
  exact rem4Fast_anti
    (Nat.add_le_add (Nat.mul_le_mul_left _ hrb) (Nat.mul_le_mul_left _ hxb))
    (Nat.add_le_add (Nat.mul_le_mul_left _ hrj) (Nat.mul_le_mul_left _ hxj))

private theorem sum_range_rem4_le_availMass4 {rb rj xb xj L N : ℕ} (hj : 0 < rj + xj) :
    (∑ k ∈ Finset.range N,
      Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
        ((k + 1) * rj + (k + 1 - L) * xj)) ≤
      availMass4 rb rj xb xj L := by
  rw [availMass4_eq_sum hj]
  let M := L + availLen4 rb rj xb xj
  have hzero : ∀ k, M ≤ k →
      Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
        ((k + 1) * rj + (k + 1 - L) * xj) = 0 :=
    fun k hk => rem4_zero_of_ge_availLen4 hj hk
  have hsub : (∑ k ∈ Finset.range N,
      Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
        ((k + 1) * rj + (k + 1 - L) * xj)) ≤
      ∑ k ∈ Finset.range M,
        Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
          ((k + 1) * rj + (k + 1 - L) * xj) := by
    rcases le_total N M with hNM | hMN
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hNM)
    · have heq : (∑ k ∈ Finset.range N,
          Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
            ((k + 1) * rj + (k + 1 - L) * xj)) =
          ∑ k ∈ Finset.range M,
            Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - L) * xb)
              ((k + 1) * rj + (k + 1 - L) * xj) := by
        symm
        apply Finset.sum_subset (Finset.range_mono hMN)
        intro k _ hkM
        exact hzero k (by rw [Finset.mem_range] at hkM; omega)
      exact heq.le
  refine hsub.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  exact (rem4Fast_eq _ _).symm

theorem avail4_ge_of_mass_lt {n : ℕ} {a : Fin n → Shape} {l : Fin n → ℕ}
    (hlayers : LayerBudget4 a l) {z : Finset (Fin n)} (hz : ∀ j ∈ z, l j = 0)
    {q : Shape} (hqr : InBox q (shapeSum a z))
    {i : Fin n} (hi : i ∉ z) {L : ℕ} (hLpos : 1 ≤ L)
    (hj : 0 < q.j + (a i).j)
    (hsmall : availMass4 q.b q.j (a i).b (a i).j (L - 1) < layerNeed4) :
    L ≤ l i := by
  by_contra hlt
  have hli : l i ≤ L - 1 := by omega
  have hterm (k : ℕ) :
      Height2307Cofactor.remaining (∑ j, (k + 1 - l j) * (a j).b)
        (∑ j, (k + 1 - l j) * (a j).j) ≤
      Height2307Cofactor.remaining ((k + 1) * q.b + (k + 1 - (L - 1)) * (a i).b)
        ((k + 1) * q.j + (k + 1 - (L - 1)) * (a i).j) := by
    apply remaining4_anti
    · have hsub : insert i z ⊆ Finset.univ := Finset.subset_univ _
      have hsum1 := Finset.sum_le_sum_of_subset (f := fun j => (k + 1 - l j) * (a j).b) hsub
      rw [Finset.sum_insert hi] at hsum1
      have hzb : (∑ j ∈ z, (k + 1 - l j) * (a j).b) = (k + 1) * (shapeSum a z).b := by
        have h1 : (∑ j ∈ z, (k + 1 - l j) * (a j).b) = ∑ j ∈ z, (k + 1) * (a j).b :=
          Finset.sum_congr rfl fun j hjz => by rw [hz j hjz, Nat.sub_zero]
        rw [h1, ← Finset.mul_sum]; rfl
      have hqb : (k + 1) * q.b ≤ (k + 1) * (shapeSum a z).b := Nat.mul_le_mul_left _ hqr.1
      have hib : (k + 1 - (L - 1)) * (a i).b ≤ (k + 1 - l i) * (a i).b :=
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hli _)
      omega
    · have hsub : insert i z ⊆ Finset.univ := Finset.subset_univ _
      have hsum1 := Finset.sum_le_sum_of_subset (f := fun j => (k + 1 - l j) * (a j).j) hsub
      rw [Finset.sum_insert hi] at hsum1
      have hzj : (∑ j ∈ z, (k + 1 - l j) * (a j).j) = (k + 1) * (shapeSum a z).j := by
        have h1 : (∑ j ∈ z, (k + 1 - l j) * (a j).j) = ∑ j ∈ z, (k + 1) * (a j).j :=
          Finset.sum_congr rfl fun j hjz => by rw [hz j hjz, Nat.sub_zero]
        rw [h1, ← Finset.mul_sum]; rfl
      have hqj : (k + 1) * q.j ≤ (k + 1) * (shapeSum a z).j := Nat.mul_le_mul_left _ hqr.2.1
      have hij : (k + 1 - (L - 1)) * (a i).j ≤ (k + 1 - l i) * (a i).j :=
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hli _)
      omega
  have hle : layerNeed4 ≤ availMass4 q.b q.j (a i).b (a i).j (L - 1) :=
    hlayers.trans ((Finset.sum_le_sum fun k _ => hterm k).trans (sum_range_rem4_le_availMass4 hj))
  omega

theorem no_zero_cut_4 {n : ℕ} {a : Fin n → Shape} {l : Fin n → ℕ}
    (hlayers : LayerBudget4 a l) {z : Finset (Fin n)} (hz : ∀ j ∈ z, l j = 0)
    {rb rj : ℕ} (hrj : 0 < rj)
    (hb : rb ≤ (shapeSum a z).b) (hj : rj ≤ (shapeSum a z).j)
    (hsmall : availMass4 rb rj 0 0 0 < layerNeed4) : False := by
  have hterm (k : ℕ) :
      Height2307Cofactor.remaining (∑ j, (k + 1 - l j) * (a j).b)
        (∑ j, (k + 1 - l j) * (a j).j) ≤
      Height2307Cofactor.remaining ((k + 1) * rb + (k + 1 - 0) * 0)
        ((k + 1) * rj + (k + 1 - 0) * 0) := by
    apply remaining4_anti
    · simp only [Nat.mul_zero, Nat.add_zero]
      have hsum1 := Finset.sum_le_sum_of_subset (f := fun j => (k + 1 - l j) * (a j).b)
        (Finset.subset_univ z)
      have hzb : (∑ j ∈ z, (k + 1 - l j) * (a j).b) = (k + 1) * (shapeSum a z).b := by
        have h1 : (∑ j ∈ z, (k + 1 - l j) * (a j).b) = ∑ j ∈ z, (k + 1) * (a j).b :=
          Finset.sum_congr rfl fun j hjz => by rw [hz j hjz, Nat.sub_zero]
        rw [h1, ← Finset.mul_sum]; rfl
      exact (Nat.mul_le_mul_left _ hb).trans (hzb ▸ hsum1)
    · simp only [Nat.mul_zero, Nat.add_zero]
      have hsum1 := Finset.sum_le_sum_of_subset (f := fun j => (k + 1 - l j) * (a j).j)
        (Finset.subset_univ z)
      have hzj : (∑ j ∈ z, (k + 1 - l j) * (a j).j) = (k + 1) * (shapeSum a z).j := by
        have h1 : (∑ j ∈ z, (k + 1 - l j) * (a j).j) = ∑ j ∈ z, (k + 1) * (a j).j :=
          Finset.sum_congr rfl fun j hjz => by rw [hz j hjz, Nat.sub_zero]
        rw [h1, ← Finset.mul_sum]; rfl
      exact (Nat.mul_le_mul_left _ hj).trans (hzj ▸ hsum1)
  have hle : layerNeed4 ≤ availMass4 rb rj 0 0 0 :=
    hlayers.trans ((Finset.sum_le_sum fun k _ => hterm k).trans
      (sum_range_rem4_le_availMass4 (by omega : 0 < rj + 0)))
  omega

/-! ### 3. Uncontracted Bank-12 Available Mass Evaluator and Soundness -/

def tailLoop12 (xb xj : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, m, acc =>
      tailLoop12 xb xj n (m + 1) (acc + rem12Fast (m * xb) (m * xj))

private theorem tailLoop12_eq (xb xj : ℕ) :
    ∀ (n m acc : ℕ),
      tailLoop12 xb xj n m acc = acc + ∑ k ∈ Finset.range n, rem12Fast ((m + k) * xb) ((m + k) * xj) := by
  intro n
  induction n with
  | zero => intro m acc; simp [tailLoop12]
  | succ n ih =>
    intro m acc
    unfold tailLoop12
    rw [ih (m + 1), Finset.sum_range_succ']
    have hcongr : (∑ k ∈ Finset.range n, rem12Fast ((m + 1 + k) * xb) ((m + 1 + k) * xj)) =
        ∑ k ∈ Finset.range n, rem12Fast ((m + (k + 1)) * xb) ((m + (k + 1)) * xj) := by
      apply Finset.sum_congr rfl
      intro k _
      have h1 : m + 1 + k = m + (k + 1) := by omega
      rw [h1]
    rw [hcongr]
    simp only [Nat.add_zero]
    omega

def availLen12 (xb xj : ℕ) : ℕ :=
  if xb = 0 then 5179 / xj else min (12072 / xb) (5179 / xj)

def availMass12Zero (xb xj L : ℕ) : ℕ :=
  if xj = 0 then layerNeed12
  else L * 37092968269485 + tailLoop12 xb xj (availLen12 xb xj) 1 0

private theorem rem12Fast_0_0 : rem12Fast 0 0 = 37092968269485 := by decide +kernel

private theorem availMass12Zero_eq_sum {xb xj L : ℕ} (hxj : 0 < xj) :
    availMass12Zero xb xj L =
      ∑ k ∈ Finset.range (L + availLen12 xb xj),
        rem12Fast ((k + 1 - L) * xb) ((k + 1 - L) * xj) := by
  unfold availMass12Zero
  rw [ite_eq_right (by omega : xj ≠ 0), tailLoop12_eq, Nat.zero_add, Finset.sum_range_add]
  have h1 : (∑ k ∈ Finset.range L, rem12Fast ((k + 1 - L) * xb) ((k + 1 - L) * xj)) =
      L * 37092968269485 := by
    have hcongr : (∑ k ∈ Finset.range L, rem12Fast ((k + 1 - L) * xb) ((k + 1 - L) * xj)) =
        ∑ _k ∈ Finset.range L, 37092968269485 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < L := Finset.mem_range.mp hk
      have hsub : k + 1 - L = 0 := by omega
      simp only [hsub, Nat.zero_mul, rem12Fast_0_0]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (∑ k ∈ Finset.range (availLen12 xb xj),
      rem12Fast ((L + k + 1 - L) * xb) ((L + k + 1 - L) * xj)) =
      ∑ k ∈ Finset.range (availLen12 xb xj), rem12Fast ((1 + k) * xb) ((1 + k) * xj) := by
    apply Finset.sum_congr rfl
    intro k _
    have hsub : L + k + 1 - L = 1 + k := by omega
    rw [hsub]
  rw [h1, h2]

theorem availMass12Zero_anti {xb xb' xj xj' L : ℕ}
    (hxb : xb ≤ xb') (hxj : xj ≤ xj') (hpos : 0 < xj) :
    availMass12Zero xb' xj' L ≤ availMass12Zero xb xj L := by
  have hpos' : 0 < xj' := by omega
  rw [availMass12Zero_eq_sum hpos', availMass12Zero_eq_sum hpos]
  have hN : L + availLen12 xb' xj' ≤ L + availLen12 xb xj := by
    apply Nat.add_le_add_left
    unfold availLen12
    have hdj : 5179 / xj' ≤ 5179 / xj := Nat.div_le_div_left hxj hpos
    split_ifs with h1 h2
    · exact hdj
    · omega
    · exact (Nat.min_le_right _ _).trans hdj
    · exact le_min ((Nat.min_le_left _ _).trans (Nat.div_le_div_left hxb (by omega)))
        ((Nat.min_le_right _ _).trans hdj)
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hN))
  exact rem12Fast_anti (Nat.mul_le_mul_left _ hxb) (Nat.mul_le_mul_left _ hxj)

theorem avail12_ge_of_mass_lt {n : ℕ} {a : Fin n → Shape} {l12 : Fin n → ℕ}
    (hlayers : LayerBudget12 a l12) {i : Fin n} {L : ℕ} (hLpos : 1 ≤ L)
    (hxj : 0 < (a i).j)
    (hsmall : availMass12Zero (a i).b (a i).j (L - 1) < layerNeed12) :
    L ≤ l12 i := by
  by_contra hlt
  have hli : l12 i ≤ L - 1 := by omega
  have hterm (k : ℕ) :
      Left2276Bank12072.remaining12 (∑ j, (k + 1 - l12 j) * (a j).b)
        (∑ j, (k + 1 - l12 j) * (a j).j) ≤
      Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
        ((k + 1 - (L - 1)) * (a i).j) := by
    apply remaining12_anti
    · exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hli _)).trans
        (Finset.single_le_sum (f := fun j => (k + 1 - l12 j) * (a j).b)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hli _)).trans
        (Finset.single_le_sum (f := fun j => (k + 1 - l12 j) * (a j).j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let M := (L - 1) + availLen12 (a i).b (a i).j
  have hzero : ∀ k, M ≤ k →
      Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
        ((k + 1 - (L - 1)) * (a i).j) = 0 := by
    intro k hk
    have hgt_of_div : ∀ (C d g : ℕ), 0 < d → C / d + 1 ≤ g → C < g * d := by
      intro C d g hd hg
      have h1 : C < (C / d + 1) * d := by
        have hdm := Nat.div_add_mod C d
        have hml := Nat.mod_lt C hd
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (C / d)]
        omega
      exact h1.trans_le (Nat.mul_le_mul_right _ hg)
    dsimp only [M, availLen12] at hk
    unfold Left2276Bank12072.remaining12
    split_ifs at hk with hb0
    · have hgt := hgt_of_div 5179 (a i).j (k + 1 - (L - 1)) hxj (by omega)
      rw [ite_eq_right (by omega)]
    · rcases le_total (12072 / (a i).b) (5179 / (a i).j) with hle | hle
      · rw [min_eq_left hle] at hk
        have hgt := hgt_of_div 12072 (a i).b (k + 1 - (L - 1)) (by omega) (by omega)
        rw [ite_eq_right (by omega)]
      · rw [min_eq_right hle] at hk
        have hgt := hgt_of_div 5179 (a i).j (k + 1 - (L - 1)) hxj (by omega)
        rw [ite_eq_right (by omega)]
  have hsum_le : (∑ k ∈ Finset.range layerCount12,
      Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
        ((k + 1 - (L - 1)) * (a i).j)) ≤
      availMass12Zero (a i).b (a i).j (L - 1) := by
    rw [availMass12Zero_eq_sum hxj]
    have htrunc : (∑ k ∈ Finset.range layerCount12,
        Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
          ((k + 1 - (L - 1)) * (a i).j)) ≤
        ∑ k ∈ Finset.range M,
          Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
            ((k + 1 - (L - 1)) * (a i).j) := by
      rcases le_total layerCount12 M with hNM | hMN
      · exact Finset.sum_le_sum_of_subset (Finset.range_mono hNM)
      · have heq : (∑ k ∈ Finset.range layerCount12,
            Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
              ((k + 1 - (L - 1)) * (a i).j)) =
            ∑ k ∈ Finset.range M,
              Left2276Bank12072.remaining12 ((k + 1 - (L - 1)) * (a i).b)
                ((k + 1 - (L - 1)) * (a i).j) := by
          symm
          apply Finset.sum_subset (Finset.range_mono hMN)
          intro k _ hkM
          exact hzero k (by rw [Finset.mem_range] at hkM; omega)
        exact heq.le
    refine htrunc.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro k _
    exact (rem12Fast_eq _ _).symm
  have hle : layerNeed12 ≤ availMass12Zero (a i).b (a i).j (L - 1) :=
    hlayers.trans ((Finset.sum_le_sum fun k _ => hterm k).trans hsum_le)
  omega

/-! ### 4. Fast `Height2307Orders` Memoized Bank-4 Order Bridge -/

theorem avail4_ge_of_memo_lt {n : ℕ} {a : Fin n → Shape} {l : Fin n → ℕ}
    (hlayers : LayerBudget4 a l) {z : Finset (Fin n)} (hz : ∀ j ∈ z, l j = 0)
    {q : Shape} (hqr : InBox q (shapeSum a z))
    {i : Fin n} (hi : i ∉ z) {w L : ℕ} (hw : 0 < w) (hLpos : 1 ≤ L)
    (hj : 0 < q.j + (a i).j)
    (hsmall : Height2307Orders.beforeSlice w q 0 (L - 1) +
        Height2307Orders.afterSlice w q ⟨(a i).b, (a i).j, 0⟩ (L - 1) < layerNeed4) :
    L ≤ l i := by
  have hup : availMass4 q.b q.j (a i).b (a i).j (L - 1) ≤
      Height2307Orders.beforeSlice w q 0 (L - 1) +
        Height2307Orders.afterSlice w q ⟨(a i).b, (a i).j, 0⟩ (L - 1) := by
    rw [← Height2307Orders.mass_split]
    rw [availMass4_eq_sum hj]
    unfold Height2307Orders.upperMass
    have hlen : L - 1 + availLen4 q.b q.j (a i).b (a i).j ≤ L - 1 + 1679 / (q.j + (a i).j) := by
      apply Nat.add_le_add_left
      unfold availLen4
      split_ifs
      · exact le_rfl
      · exact Nat.min_le_right _ _
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono hlen))
    rw [rem4Fast_eq]
    exact Height2307Orders.remaining_le_upper hw
  exact avail4_ge_of_mass_lt hlayers hz hqr hi hLpos hj (lt_of_le_of_lt hup hsmall)

/-! ### 5. All 7 Bank-4 Zero-Order Exclusions and `(28, 3, 1)` Bank-12 Order -/

theorem excl_29_3 : availMass4 29 3 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_3_9  : availMass4 3  9 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_27_4 : availMass4 27 4 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_24_5 : availMass4 24 5 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_21_6 : availMass4 21 6 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_16_7 : availMass4 16 7 0 0 0 < layerNeed4 := by decide +kernel
theorem excl_10_8 : availMass4 10 8 0 0 0 < layerNeed4 := by decide +kernel

theorem mass12_28_3_5 : availMass12Zero 28 3 5 < layerNeed12 := by decide +kernel

theorem order12_28_3_1 {n : ℕ} {a : Fin n → Shape} {l12 : Fin n → ℕ}
    (hlayers : LayerBudget12 a l12) {i : Fin n} (hb : (a i).b = 28) (hj : (a i).j = 3) :
    6 ≤ l12 i := by
  apply avail12_ge_of_mass_lt hlayers (by decide) (by omega)
  rw [hb, hj]
  exact mass12_28_3_5

/-- Exact retained-sum characterization under Bank-4 exclusions:
either `z = ∅` or `r = shapeSum a z` satisfies `1 ≤ r.t ≤ 2`, `3 * r.t ≤ r.j ≤ 8`,
`r.t ≤ r.b`, `r.j ≤ 2 * r.b + r.t`, and `r.b ≤ maxB r.j` (`28, 26, 23, 20, 15, 9`). -/
def RetainedShape2276 (r : Shape) : Prop :=
  Valid r ∧ r.t ≤ 2 ∧ r.j ≤ 8 ∧ r.j ≤ 2 * r.b + r.t ∧
    ((r.j = 3 ∧ r.b ≤ 28) ∨
     (r.j = 4 ∧ r.b ≤ 26) ∨
     (r.j = 5 ∧ r.b ≤ 23) ∨
     (r.j = 6 ∧ r.b ≤ 20) ∨
     (r.j = 7 ∧ r.b ≤ 15) ∨
     (r.j = 8 ∧ r.b ≤ 9))

theorem no_cut_shape_2276 {n : ℕ} (a : Fin n → Shape) (l4 : Fin n → ℕ)
    (ha : ∀ i, Valid (a i)) (hstrong : ∀ i, (a i).j ≤ 2 * (a i).b + (a i).t)
    (hlayers : LayerBudget4 a l4) (z : Finset (Fin n)) (hz : ∀ j ∈ z, l4 j = 0) :
    z = ∅ ∨ RetainedShape2276 (shapeSum a z) := by
  rcases shapeSum_valid_or_empty ha z with hempty | hval
  · exact Or.inl hempty
  · right
    set r := shapeSum a z with hr
    have hstr : r.j ≤ 2 * r.b + r.t := by
      have h1 : (∑ i ∈ z, (a i).j) ≤ ∑ i ∈ z, (2 * (a i).b + (a i).t) :=
        Finset.sum_le_sum fun i _ => hstrong i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      exact h1
    have h3t : 3 * r.t ≤ r.j := hval.2.1
    have h3b : r.j ≤ 3 * r.b := hval.2.2
    have ht1 : 1 ≤ r.t := hval.1
    have hj8 : r.j ≤ 8 := by
      by_contra h
      have hj9 : 9 ≤ (shapeSum a z).j := by rw [← hr]; omega
      have hb3 : 3 ≤ (shapeSum a z).b := by rw [← hr]; omega
      exact no_zero_cut_4 hlayers hz (by decide) hb3 hj9 excl_3_9
    have ht2 : r.t ≤ 2 := by omega
    have hj3 : 3 ≤ r.j := by omega
    refine ⟨hval, ht2, hj8, hstr, ?_⟩
    interval_cases hjeq : r.j
    · left; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_29_3
    · right; left; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_27_4
    · right; right; left; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_24_5
    · right; right; right; left; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_21_6
    · right; right; right; right; left; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_16_7
    · right; right; right; right; right; refine ⟨rfl, ?_⟩
      by_contra h
      exact no_zero_cut_4 hlayers hz (by decide) (by rw [← hr]; omega) (by rw [← hr]; omega) excl_10_8

end Koala6974.Left2276Orders
