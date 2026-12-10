import ProximityPrize.SubmissionLower.Left2276OrderTable0
import ProximityPrize.SubmissionLower.Left2276OrderTable1
import ProximityPrize.SubmissionLower.Left2276OrderTable2
import ProximityPrize.SubmissionLower.Left2276OrderTable3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace Koala6974.Left2276OrderTable

open K1_13 (Shape InBox)
open P3_6_8 (shapeSum)
open Height2307Orders (Threshold beforeSlice afterSlice)
open Koala6974.Left2276Base (LayerBudget4 layerNeed4 LayerBudget12 layerNeed12)
open Koala6974.Left2276Orders (avail4_ge_of_memo_lt remaining4_anti
  availMass12Zero availMass12Zero_anti avail12_ge_of_mass_lt)
open Koala6974.Left2276Bands (Band2276 Admits2276 admits_floor_2276 bandLo bandJ)

def order4Thresholds (k : Band2276) : List Threshold :=
  match k.val with
  | 0 => th_0
  | 1 => th_1
  | 2 => th_2
  | 3 => th_6
  | 4 => th_10
  | 5 => th_13
  | 6 => th_16
  | 7 => th_18
  | 8 => th_20
  | 9 => th_23
  | 10 => th_3
  | 11 => th_7
  | 12 => th_11
  | 13 => th_14
  | 14 => th_26
  | 15 => th_42
  | 16 => th_34
  | 17 => th_4
  | 18 => th_27
  | 19 => th_38
  | 20 => th_5
  | 21 => th_29
  | 22 => th_5
  | 23 => th_15
  | 24 => th_21
  | 25 => th_29
  | 26 => th_32
  | 27 => th_36
  | 28 => th_39
  | 29 => th_40
  | 30 => th_8
  | 31 => th_28
  | 32 => th_8
  | 33 => th_17
  | 34 => th_24
  | 35 => th_30
  | 36 => th_31
  | 37 => th_33
  | 38 => th_35
  | 39 => th_9
  | 40 => th_9
  | 41 => th_12
  | 42 => th_19
  | 43 => th_19
  | 44 => th_45
  | 45 => th_44
  | 46 => th_43
  | 47 => th_41
  | 48 => th_41
  | 49 => th_37
  | 50 => th_37
  | 51 => th_22
  | 52 => th_25
  | 53 => th_22
  | 54 => th_25
  | _ => []

theorem order4Thresholds_ok (k : Band2276) :
    ∀ p ∈ order4Thresholds k, thresholdValid2276 ⟨bandLo k, bandJ k, 0⟩ p := by
  fin_cases k
  · exact th_0_ok
  · exact th_1_ok
  · exact th_2_ok
  · exact th_6_ok
  · exact th_10_ok
  · exact th_13_ok
  · exact th_16_ok
  · exact th_18_ok
  · exact th_20_ok
  · exact th_23_ok
  · exact th_3_ok
  · exact th_7_ok
  · exact th_11_ok
  · exact th_14_ok
  · exact th_26_ok
  · exact th_42_ok
  · exact th_34_ok
  · exact th_4_ok
  · exact th_27_ok
  · exact th_38_ok
  · exact th_5_ok
  · exact th_29_ok
  · exact th_5_ok
  · exact th_15_ok
  · exact th_21_ok
  · exact th_29_ok
  · exact th_32_ok
  · exact th_36_ok
  · exact th_39_ok
  · exact th_40_ok
  · exact th_8_ok
  · exact th_28_ok
  · exact th_8_ok
  · exact th_17_ok
  · exact th_24_ok
  · exact th_30_ok
  · exact th_31_ok
  · exact th_33_ok
  · exact th_35_ok
  · exact th_9_ok
  · exact th_9_ok
  · exact th_12_ok
  · exact th_19_ok
  · exact th_19_ok
  · exact th_45_ok
  · exact th_44_ok
  · exact th_43_ok
  · exact th_41_ok
  · exact th_41_ok
  · exact th_37_ok
  · exact th_37_ok
  · exact th_22_ok
  · exact th_25_ok
  · exact th_22_ok
  · exact th_25_ok

def order4Check (k : Band2276) (b j m : ℕ) : Bool :=
  decide (m ≤ 1) || (order4Thresholds k).any (fun p => decide (m ≤ p.m ∧ p.b ≤ b ∧ p.j ≤ j))

theorem order4Check_mono (k : Band2276) {b1 b2 j m : ℕ} (hb : b1 ≤ b2)
    (h : order4Check k b1 j m = true) : order4Check k b2 j m = true := by
  unfold order4Check at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact Bool.or_eq_true_iff.mpr (Or.inl h1)
  · apply Bool.or_eq_true_iff.mpr; right
    obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h2
    have hq' := of_decide_eq_true hq
    exact List.any_eq_true.mpr ⟨p, hp, decide_eq_true ⟨hq'.1, hq'.2.1.trans hb, hq'.2.2⟩⟩

theorem order4Check_sound {n : ℕ} {a : Fin n → Shape} {l4 : Fin n → ℕ}
    (hlayers : LayerBudget4 a l4) {z : Finset (Fin n)} (hz : ∀ j ∈ z, l4 j = 0)
    {k : Band2276} (hk : Admits2276 k (shapeSum a z))
    {i : Fin n} (hi : i ∉ z) (hpos : 0 < l4 i) {m : ℕ}
    (hchk : order4Check k (a i).b (a i).j m = true) :
    m ≤ l4 i := by
  classical
  unfold order4Check at hchk
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · have hm1 := of_decide_eq_true h1; omega
  · obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h2
    obtain ⟨hmp, hpb, hpj⟩ := of_decide_eq_true hq
    obtain ⟨hpm_pos, hpj_pos, hpw_pos, hmass⟩ := order4Thresholds_ok k p hp
    let a' : Fin n → Shape := fun idx => if idx = i then ⟨p.b, p.j, (a i).t⟩ else a idx
    have hlayers' : LayerBudget4 a' l4 := by
      refine hlayers.trans (Finset.sum_le_sum fun r _ => remaining4_anti ?_ ?_)
      · apply Finset.sum_le_sum; intro idx _
        by_cases h : idx = i
        · subst h; simp only [a', ↓reduceIte]; exact Nat.mul_le_mul_left _ hpb
        · simp only [a', h, ↓reduceIte]; exact le_rfl
      · apply Finset.sum_le_sum; intro idx _
        by_cases h : idx = i
        · subst h; simp only [a', ↓reduceIte]; exact Nat.mul_le_mul_left _ hpj
        · simp only [a', h, ↓reduceIte]; exact le_rfl
    have hsum_eq : shapeSum a' z = shapeSum a z := by
      unfold shapeSum
      congr 1
      · exact Finset.sum_congr rfl fun idx hidx => by
          have hne : idx ≠ i := fun h => hi (h ▸ hidx)
          simp [a', hne]
      · exact Finset.sum_congr rfl fun idx hidx => by
          have hne : idx ≠ i := fun h => hi (h ▸ hidx)
          simp [a', hne]
      · exact Finset.sum_congr rfl fun idx hidx => by
          have hne : idx ≠ i := fun h => hi (h ▸ hidx)
          simp [a', hne]
    have hqr0 := admits_floor_2276 hk
    have hqr : InBox ⟨bandLo k, bandJ k, 0⟩ (shapeSum a' z) :=
      hsum_eq.symm ▸ ⟨hqr0.1, hqr0.2.1, Nat.zero_le _⟩
    have hai_b : (a' i).b = p.b := by simp [a']
    have hai_j : (a' i).j = p.j := by simp [a']
    have hle_p : p.m ≤ l4 i :=
      avail4_ge_of_memo_lt hlayers' hz hqr hi hpw_pos hpm_pos (by omega)
        (by rwa [hai_b, hai_j])
    exact hmp.trans hle_p

theorem order12_18_50 {n : ℕ} {a : Fin n → Shape} {l12 : Fin n → ℕ}
    (hlayers : LayerBudget12 a l12) {i : Fin n} (hb : 18 ≤ (a i).b) (hj : 50 ≤ (a i).j) :
    129 ≤ l12 i := by
  apply avail12_ge_of_mass_lt hlayers (by decide) (by omega)
  exact lt_of_le_of_lt (availMass12Zero_anti hb hj (by decide)) mass12_18_50_128

end Koala6974.Left2276OrderTable
