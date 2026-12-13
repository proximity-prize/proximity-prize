import ProximityPrize.SubmissionLower.Rescue739Pure13
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_W
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_B

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bTables24k_Fast

open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_V2
open Koala6978.Jet4.Subcase2bTables24k_W Koala6978.Jet4.Subcase2bTables24k_B


































































































































































































































































































































































































private def checkWRowTree (r : ℕ) (row : Array T4) : Bool :=
  (row.size == 64) && (List.range 64).all fun c =>
    let idx := r * 64 + c
    if 11720 < idx then true else wSubTree24k idx == row[c]!

private def checkWRangeTree (r0 n : ℕ) : Bool :=
  (List.range n).all fun dr => checkWRowTree (r0 + dr) (wSub24k[r0 + dr]!)

private theorem wt_chk_0 : checkWRangeTree 0 46 = true := by decide +kernel
private theorem wt_chk_1 : checkWRangeTree 46 46 = true := by decide +kernel
private theorem wt_chk_2 : checkWRangeTree 92 46 = true := by decide +kernel
private theorem wt_chk_3 : checkWRangeTree 138 46 = true := by decide +kernel

theorem wSubTree24k_eq : ∀ i ≤ 11720, wSubTree24k i = wSubGet wSub24k i := by
  intro i hi
  have hr : i >>> 6 = i / 64 := Nat.shiftRight_eq_div_pow i 6
  have hc : i &&& 63 = i % 64 := Nat.and_two_pow_sub_one_eq_mod i 6
  have hrow : checkWRowTree (i / 64) (wSub24k[i / 64]!) = true := by
    have hgo : ∀ r0 n, checkWRangeTree r0 n = true → r0 ≤ i / 64 → i / 64 < r0 + n →
        checkWRowTree (i / 64) (wSub24k[i / 64]!) = true := fun r0 n h h1 h2 => by
      have hmem := List.all_eq_true.mp h (i / 64 - r0) (List.mem_range.mpr (by omega))
      simpa only [show r0 + (i / 64 - r0) = i / 64 by omega] using hmem
    by_cases h0 : i / 64 < 46
    · exact hgo 0 46 wt_chk_0 (by omega) h0
    by_cases h1 : i / 64 < 92
    · exact hgo 46 46 wt_chk_1 (by omega) h1
    by_cases h2 : i / 64 < 138
    · exact hgo 92 46 wt_chk_2 (by omega) h2
    exact hgo 138 46 wt_chk_3 (by omega) (by omega)
  unfold checkWRowTree at hrow
  simp only [Bool.and_eq_true] at hrow
  have hcell := List.all_eq_true.mp hrow.2 (i % 64) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  have hidx : (i / 64) * 64 + i % 64 = i := by omega
  simp only [hidx, show ¬ (11720 < i) by omega, ↓reduceIte, beq_iff_eq] at hcell
  unfold wSubGet; rw [hr, hc]; exact hcell

theorem wSubTree24k_valid : WSubValid24kF wSubTree24k := fun i hi => by
  rw [wSubTree24k_eq i hi]; exact wSub24k_valid i hi















































private def checkB2TreeGo : ℕ → List T4 → Bool
  | _, [] => true
  | i, e :: rest => (b2Tree24k i == e) && checkB2TreeGo (i + 1) rest

private theorem checkB2TreeGo_sound :
    ∀ (l : List T4) (i : ℕ),
      checkB2TreeGo i l = true →
      ∀ k, k < l.length → b2Tree24k (i + k) = l[k]! := by
  intro l; induction l with
  | nil => intro _ _ k hk; simp at hk
  | cons e rest ih =>
    intro i h k hk
    unfold checkB2TreeGo at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hrec := ih (i + 1) h.2 k' (by simp at hk; omega)
      simpa [show i + (k' + 1) = (i + 1) + k' by omega] using hrec

private theorem b2_size_eq : b2Tab24k.size = b2Size24k := by decide +kernel
private theorem b2_tree_chk : checkB2TreeGo 0 b2Tab24k.toList = true := by decide +kernel

theorem b2Tree24k_eq : ∀ i < b2Size24k, b2Tree24k i = b2Tab24k[i]! := by
  intro i hi
  have hlen : i < b2Tab24k.toList.length := by rw [Array.length_toList, b2_size_eq]; exact hi
  have h := checkB2TreeGo_sound b2Tab24k.toList 0 b2_tree_chk i hlen
  simp only [Nat.zero_add] at h
  have hget : b2Tab24k.toList[i]! = b2Tab24k[i]! := by
    have hi' : i < b2Tab24k.size := by rw [b2_size_eq]; exact hi
    simp [getElem!_pos, hi']
  exact h.trans hget

theorem b2Tree24k_bounds : ∀ i < b2Size24k,
    (b2Tree24k i).1 ≤ B_MAX24000 ∧ (b2Tree24k i).2.1 ≤ J_MAX24000 ∧ (b2Tree24k i).2.2.1 ≤ T_MAX24000 := fun i hi => by
  rw [b2Tree24k_eq i hi]; exact b2Tab24k_bounds i (by rw [b2_size_eq]; exact hi)

theorem b2Tree24k_valid : B2TabValid24kF b2Tree24k b2Size24k := fun i hi => by
  rw [b2Tree24k_eq i hi]; exact b2Tab24k_valid i (by rw [b2_size_eq]; exact hi)

end Koala6978.Jet4.Subcase2bTables24k_Fast
