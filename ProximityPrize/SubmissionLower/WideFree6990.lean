import ProximityPrize.SubmissionLower.Band78A1_WideData

/-! Source receipts for the second window at agreement 179526. The base
bank construction is from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e
(d4f404e5fa811582f0cb36d64e233d9683f368dc). The updated shapes and margins
were computed in the campaign math lane. -/

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 3500000

namespace Koala6978.Band78A1.WideFree6990

open K1 (I)
open K1_14 (L shapeSum)
open K1_14_1 (PoleData CRTLift)
open WideData (Ext axisOf)
open Research6969.PhysicalWindow (Cover covered)
open Research6969.PhysicalWindow.Fast (volF volF_eq)
open Research6966.HelperWindowPrefix (volume volume_eq_shapeSum)
open Research6966.HelperWindowIntervals (volume_mono)
open Lower6960.HelperSource (cutoffCount WidthGuard width_at_height)

private def firstBank : P1_7.Bank := ⟨⟨141, 196, 44, 2074⟩, 89201049600, 43370468⟩
private def secondBank : P1_7.Bank := ⟨⟨161, 223, 50, 2164⟩, 131790536704, 72243171⟩

private def rankRow : P1_7.Bank := ⟨⟨271, 376, 84, 3691⟩, 620337561600, 573622873⟩

def sideA (i : Ext) : ℕ :=
  if i = .inl 14 then 2610 else if i = .inl 15 then 2570 else if i = .inl 20 then 13285
  else if i = .inl 24 then 238427 else WideData.sideA i
def sideB : Ext → ℕ
  | .inr _ => 335640
  | .inl i => if i = 14 then 2610 else if i = 15 then 2570 else if i = 20 then 13285
    else if i = 24 then 238427 else WideData.sideB (.inl i)
def axBox (i : Ext) := Oct86.byAxis (axisOf i) (sideA i) (sideB i)

def bank : Ext → P1_7.Bank
  | .inl i => if i = 0 then firstBank else if i = 1 then secondBank else if i = 14 then rankRow
      else if i = 15 then WideData.bankW81_15 3634 else if i = 20 then WideData.bankW81_20 18788
      else if i = 24 then WideData.bankW81_24 337186 else WideData.bank i
  | .inr _ => WideData.bankW81_25 349929

def reserve : Ext → ℕ
  | .inl i => ![0, 1, 3, 1, 3, 4, 12, 5, 24, 5, 9, 23, 8, 16, 9, 11, 5, 16, 17, 14,
      77, 78, 152, 226, 229] i
  | .inr _ => 225

def cutoff (i : Ext) (h : ℕ) : ℕ := cutoffCount (bank i).shape 179526 h (reserve i) - 1

private theorem bank_ok (i : Ext) : P3_7_1.BankOK (bank i) := by
  rcases i with i | i
  · by_cases h0 : i = 0
    · subst i
      exact Banks.bank_ok_fast 141 196 44 2074 89201049600 43370468
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · by_cases h1 : i = 1
      · subst i
        exact Banks.bank_ok_fast 161 223 50 2164 131790536704 72243171
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      · by_cases h14 : i = 14
        · subst i
          exact Banks.bank_ok_fast 271 376 84 3691 620337561600 573622873
            (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
        · by_cases h15 : i = 15
          · subst i
            exact WideData.bankW81_15_ok _
          · by_cases h20 : i = 20
            · subst i
              exact WideData.bankW81_20_ok _
            · by_cases h24 : i = 24
              · subst i
                exact WideData.bankW81_24_ok _
              · simpa only [bank, if_neg h0, if_neg h1, if_neg h14, if_neg h15, if_neg h20, if_neg h24]
                  using WideData.free_checked i
  · exact WideData.bankW81_25_ok _

private theorem axes_ok (i : Ext) : sideA i ≤ sideB i ∧ sideB i ≤ (bank i).shape.U := by
  rcases i with i | i <;> fin_cases i <;> decide

private abbrev width (i : Ext) (h : ℕ) := cutoffCount (bank i).shape 179526 h (reserve i)

private theorem legal_width (i : Ext) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    WidthGuard (bank i) 179526 h (reserve i) :=
  width_at_height (bank i) 179526 2390 h (reserve i) lo (by omega)
    (by rcases i with i | i <;> fin_cases i <;> decide)
    (by rcases i with i | i <;> fin_cases i <;> unfold WidthGuard <;> decide +kernel)

theorem mark_cutoff2390 (i : Ext) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    cutoff i h + 2 * h * reserve i < (bank i).shape.m * 179526 :=
  Lower6960.FreeSource.buffered_fit (bank i) 179526 h (reserve i) (legal_width i lo hi)

theorem mark_cutoff (i : Ext) {h : ℕ} (lo : 2392 ≤ h) (hi : h ≤ 2619) :
    cutoff i h + 2 * h * reserve i < (bank i).shape.m * 179526 :=
  mark_cutoff2390 i (by omega) hi

private abbrev area (i : Ext) := Oct86.area3 (bank i).shape.U (sideA i) (sideB i)

private def debit (i : Ext) (h : ℕ) :=
  area i * (bank i).nodeRows + h * (sideA i + sideB i + 2) * (bank i).poleMoment

private def Check (i : Ext) (lo hi : ℕ) : Prop :=
  debit i hi <
    area i * volF (width i hi) (bank i).shape.B (bank i).shape.J (131071 - lo)

private instance (i : Ext) (lo hi : ℕ) : Decidable (Check i lo hi) := by
  unfold Check
  infer_instance

private theorem check_at (i : Ext) {h : ℕ} {ends : List ℕ}
    (cert : Cover (Check i) 2619 2390 ends) (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    debit i h < area i * shapeSum (bank i).shape (fun q j => width i h + j - q * (131071 - h)) := by
  obtain ⟨l, r, lh, hr, _, chk⟩ := covered cert lo hi
  have hn : (bank i).shape.J < 131071 - 2619 := by
    rcases i with i | i <;> fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071 - h :=
    hn.trans_le (Nat.sub_le_sub_left hi _)
  have widths : width i r ≤ width i h :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hr)) _
  have src := volume_mono (bank i).shape widths (Nat.sub_le_sub_left lh _) narrow
  rw [volume_eq_shapeSum _ _ _ narrow] at src
  simp only [Nat.mul_comm (131071 - h)] at src
  unfold Check at chk
  rw [volF_eq] at chk
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)) _).trans_lt
    (chk.trans_le (Nat.mul_le_mul_left _ src))

private theorem source_margin (i : Ext) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619) :
    debit i h < area i * shapeSum (bank i).shape (fun q j => width i h + j - q * (131071 - h)) := by
  rcases i with i | i
-- BEGIN generated receipts
  · fin_cases i
    · exact check_at (.inl 0) (ends := [2412, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 1) (ends := [2401, 2513, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 2) (ends := [2421, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 3) (ends := [2428, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 4) (ends := [2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 5) (ends := [2399, 2490, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 6) (ends := [2413, 2541, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 7) (ends := [2545, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 8) (ends := [2431, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 9) (ends := [2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 10) (ends := [2435, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 11) (ends := [2424, 2578, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 12) (ends := [2596, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 13) (ends := [2431, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 14) (ends := [2390, 2395, 2424, 2588, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 15) (ends := [2390, 2395, 2420, 2546, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 16) (ends := [2395, 2449, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 17) (ends := [2435, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 18) (ends := [2431, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 19) (ends := [2406, 2495, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 20) (ends := [2390, 2393, 2405, 2453, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 21) (ends := [2391, 2400, 2436, 2584, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 22) (ends := [2391, 2399, 2430, 2550, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 23) (ends := [2390, 2393, 2405, 2450, 2619]) (by simp only [Cover]; decide +kernel) lo hi
    · exact check_at (.inl 24) (ends := [2390, 2393, 2405, 2450, 2619]) (by simp only [Cover]; decide +kernel) lo hi
  · exact check_at (.inr 0) (ends := [2390, 2393, 2404, 2446, 2603, 2619]) (by simp only [Cover]; decide +kernel) lo hi
-- END generated receipts

theorem rows2390 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : 2390 ≤ h) (hi : h ≤ 2619) (i : Ext) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word (bank i).shape (cutoff i h) (axBox i), P ≠ 0 :=
  Oct86.exists_single_of_volume (bank i) (width i h) (sideA i) (sideB i)
    (axes_ok i).1 (axes_ok i).2 (axisOf i) (by omega) (by omega) Crt word
    (bank_ok i) (legal_width i lo hi) (source_margin i lo hi)

theorem rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : 2392 ≤ h) (hi : h ≤ 2619) (i : Ext) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word (bank i).shape (cutoff i h) (axBox i), P ≠ 0 :=
  rows2390 Crt word (by omega) hi i

end Koala6978.Band78A1.WideFree6990
