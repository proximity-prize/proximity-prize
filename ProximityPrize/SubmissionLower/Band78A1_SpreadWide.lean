import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Band78A1.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 231000⟩
def box : Fin 2 → ℕ := ![115500, 115500]

theorem excluded_of_bound {s : Shape} {U : Fin 2 → ℕ} {A nodes moment lo hi bound e a n h : ℕ}
    (lp : 0 < lo) (lower : lo ≤ h) (upper : h ≤ hi) (hiD : hi < 131071) (narrow : s.J < 131071 - hi)
    (ep : 0 < e) (ap : 0 < a)
    (wide : s.B * (131071 - lo) ≤ s.m * A)
    (full : 2 * 131071 * SpreadInterval.maxOrder s e < s.m * A)
    (cost : Nat.ble (ZSpreadFast.costSumF s.m s.B s.J A e a n lo hi) bound = true)
    (hlo : KoalaRect.rectDebit lo nodes moment U + KoalaRect.area U * (2 * lo) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - lo))
    (hhi : KoalaRect.rectDebit hi nodes moment U + KoalaRect.area U * (2 * hi) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - hi)) :
    PadeCutoff.excluded A h e a n s U nodes moment := by
  have hcost : SpreadInterval.costSum s A e a n lo hi ≤ bound := ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded lp lower upper hiD narrow ap ep wide full
  unfold SpreadInterval.Positive; dsimp only
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hlo,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hhi⟩

def spShape_0 : Shape := ⟨2075, 2885, 640, 231000⟩
def nodes_0 : ℕ := 273306115112960
def moment_0 : ℕ := 1939899167161

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 2885 640 1939899167161 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2325 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2325) * 393021566
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2325) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2328 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2328) * 393021566
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2328) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179652)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179652 e a n 2325 2328) 393021566) = true) :
    PadeCutoff.excluded 179652 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

theorem classify_band_0 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179652 h e a (e - c + a) spShape_0 box nodes_0 moment_0)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179652 h e a e spShape_0 box nodes_0 moment_0)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179652 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179652) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

def spShape_1 : Shape := ⟨2024, 2818, 612, 231000⟩
def nodes_1 : ℕ := 249864487698432
def moment_1 : ℕ := 1737052575489

private theorem node_cap_1 : P1_7_1.nodeRows spShape_1 ≤ nodes_1 := by
  have rank := P1_7_1_2.six_nodeRows spShape_1 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_1.m - 2 * spShape_1.J) spShape_1.J = 6 * nodes_1 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_1 : P1_7_1.groupedPoleMoment spShape_1.B spShape_1.J ≤ moment_1 :=
  _root_.ZPoleFast.certified_of_fast 2818 612 1737052575489 (by decide) (by decide +kernel)

private theorem pos_1_lo1 : KoalaRect.rectDebit 2325 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2325) * 354858422
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2325) := by decide +kernel
private theorem pos_1_hi1 : KoalaRect.rectDebit 2328 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2328) * 354858422
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2328) := by decide +kernel

private theorem from_fee_1 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_1 e < spShape_1.m * 179652)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_1.m spShape_1.B spShape_1.J 179652 e a n 2325 2328) 354858422) = true) :
    PadeCutoff.excluded 179652 h e a n spShape_1 box nodes_1 moment_1 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_1_lo1 pos_1_hi1

theorem classify_band_1 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179652 h e a (e - c + a) spShape_1 box nodes_1 moment_1)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179652 h e a e spShape_1 box nodes_1 moment_1)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside spShape_1 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_1.B * (131071 - h) ≤ spShape_1.m * 179652 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179652) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_1 pole_cap_1 S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem case33_8_26 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 8 26 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_9_27 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 9 27 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_10_28 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 10 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_11_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 11 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_12_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 12 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_13_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 13 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_14_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 14 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_15_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 15 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_17_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 17 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_18_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 33 18 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 33 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 33 a (33 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case33_8_26 lower upper
    · exact case33_9_27 lower upper
    · exact case33_10_28 lower upper
    · exact case33_11_29 lower upper
    · exact case33_12_30 lower upper
    · exact case33_13_31 lower upper
    · exact case33_14_32 lower upper
    · exact case33_15_33 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 33 a 33 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case33_17_33 lower upper
    · exact case33_18_33 lower upper
  exact classify_band_0 lower upper 33 15 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case34_8_27 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 8 27 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_9_28 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 9 28 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_10_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 10 29 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_11_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 11 30 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_12_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 12 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_13_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 13 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_14_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 14 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_15_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 15 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_18_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 18 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_19_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 34 19 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 34 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 34 a (34 - 15 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case34_8_27 lower upper
    · exact case34_9_28 lower upper
    · exact case34_10_29 lower upper
    · exact case34_11_30 lower upper
    · exact case34_12_31 lower upper
    · exact case34_13_32 lower upper
    · exact case34_14_33 lower upper
    · exact case34_15_34 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179652 h 34 a 34 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case34_18_34 lower upper
    · exact case34_19_34 lower upper
  exact classify_band_1 lower upper 34 15 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case35_8_28 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 8 28 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_9_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 9 29 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_10_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 10 30 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_11_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 11 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_12_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 12 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_13_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 13 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_14_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 14 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_15_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 15 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_18_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 18 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_19_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 19 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_20_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 35 20 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 35 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 35 a (35 - 15 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case35_8_28 lower upper
    · exact case35_9_29 lower upper
    · exact case35_10_30 lower upper
    · exact case35_11_31 lower upper
    · exact case35_12_32 lower upper
    · exact case35_13_33 lower upper
    · exact case35_14_34 lower upper
    · exact case35_15_35 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179652 h 35 a 35 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case35_18_35 lower upper
    · exact case35_19_35 lower upper
    · exact case35_20_35 lower upper
  exact classify_band_1 lower upper 35 15 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case36_7_28 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 7 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_8_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 8 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_9_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 9 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_10_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 10 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_11_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 11 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_12_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 12 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_13_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 13 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_14_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 14 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_15_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 15 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_19_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 19 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_20_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 20 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_21_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 36 21 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 36 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 36 a (36 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case36_7_28 lower upper
    · exact case36_8_29 lower upper
    · exact case36_9_30 lower upper
    · exact case36_10_31 lower upper
    · exact case36_11_32 lower upper
    · exact case36_12_33 lower upper
    · exact case36_13_34 lower upper
    · exact case36_14_35 lower upper
    · exact case36_15_36 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179652 h 36 a 36 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case36_19_36 lower upper
    · exact case36_20_36 lower upper
    · exact case36_21_36 lower upper
  exact classify_band_0 lower upper 36 15 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case37_7_28 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 7 28 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_8_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 8 29 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_9_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 9 30 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_10_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 10 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_11_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 11 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_12_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 12 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_13_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 13 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_14_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 14 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_15_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 15 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_16_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 16 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_19_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 19 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_20_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 20 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_21_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 37 21 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 37 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 37 a (37 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case37_7_28 lower upper
    · exact case37_8_29 lower upper
    · exact case37_9_30 lower upper
    · exact case37_10_31 lower upper
    · exact case37_11_32 lower upper
    · exact case37_12_33 lower upper
    · exact case37_13_34 lower upper
    · exact case37_14_35 lower upper
    · exact case37_15_36 lower upper
    · exact case37_16_37 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179652 h 37 a 37 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case37_19_37 lower upper
    · exact case37_20_37 lower upper
    · exact case37_21_37 lower upper
  exact classify_band_1 lower upper 37 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case38_7_29 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 7 29 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_8_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 8 30 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_9_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 9 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_10_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 10 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_11_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 11 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_12_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 12 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_13_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 13 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_14_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 14 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_15_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 15 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_16_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 16 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_20_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 20 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_21_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 21 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_22_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 38 22 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 38 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 38 a (38 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case38_7_29 lower upper
    · exact case38_8_30 lower upper
    · exact case38_9_31 lower upper
    · exact case38_10_32 lower upper
    · exact case38_11_33 lower upper
    · exact case38_12_34 lower upper
    · exact case38_13_35 lower upper
    · exact case38_14_36 lower upper
    · exact case38_15_37 lower upper
    · exact case38_16_38 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 22) :
      PadeCutoff.excluded 179652 h 38 a 38 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case38_20_38 lower upper
    · exact case38_21_38 lower upper
    · exact case38_22_38 lower upper
  exact classify_band_1 lower upper 38 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case39_7_30 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 7 30 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_8_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 8 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_9_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 9 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_10_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 10 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_11_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 11 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_12_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 12 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_13_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 13 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_14_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 14 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_15_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 15 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_16_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 16 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_20_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 20 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_21_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 21 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_22_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 22 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_23_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 39 23 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 39 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 39 a (39 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case39_7_30 lower upper
    · exact case39_8_31 lower upper
    · exact case39_9_32 lower upper
    · exact case39_10_33 lower upper
    · exact case39_11_34 lower upper
    · exact case39_12_35 lower upper
    · exact case39_13_36 lower upper
    · exact case39_14_37 lower upper
    · exact case39_15_38 lower upper
    · exact case39_16_39 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179652 h 39 a 39 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case39_20_39 lower upper
    · exact case39_21_39 lower upper
    · exact case39_22_39 lower upper
    · exact case39_23_39 lower upper
  exact classify_band_1 lower upper 39 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case40_7_31 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 7 31 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_8_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 8 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_9_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 9 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_10_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 10 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_11_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 11 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_12_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 12 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_13_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 13 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_14_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 14 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_15_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 15 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_16_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 16 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_21_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 21 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_22_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 22 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_23_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 23 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_24_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 40 24 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 40 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 40 a (40 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case40_7_31 lower upper
    · exact case40_8_32 lower upper
    · exact case40_9_33 lower upper
    · exact case40_10_34 lower upper
    · exact case40_11_35 lower upper
    · exact case40_12_36 lower upper
    · exact case40_13_37 lower upper
    · exact case40_14_38 lower upper
    · exact case40_15_39 lower upper
    · exact case40_16_40 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 24) :
      PadeCutoff.excluded 179652 h 40 a 40 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case40_21_40 lower upper
    · exact case40_22_40 lower upper
    · exact case40_23_40 lower upper
    · exact case40_24_40 lower upper
  exact classify_band_1 lower upper 40 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case41_7_32 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 7 32 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_8_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 8 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_9_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 9 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_10_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 10 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_11_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 11 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_12_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 12 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_13_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 13 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_14_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 14 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_15_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 15 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_16_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 16 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_21_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 21 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_22_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 22 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_23_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 23 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_24_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 24 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_25_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 41 25 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 41 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 41 a (41 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case41_7_32 lower upper
    · exact case41_8_33 lower upper
    · exact case41_9_34 lower upper
    · exact case41_10_35 lower upper
    · exact case41_11_36 lower upper
    · exact case41_12_37 lower upper
    · exact case41_13_38 lower upper
    · exact case41_14_39 lower upper
    · exact case41_15_40 lower upper
    · exact case41_16_41 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 25) :
      PadeCutoff.excluded 179652 h 41 a 41 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case41_21_41 lower upper
    · exact case41_22_41 lower upper
    · exact case41_23_41 lower upper
    · exact case41_24_41 lower upper
    · exact case41_25_41 lower upper
  exact classify_band_1 lower upper 41 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case42_7_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 7 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_8_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 8 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_9_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 9 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_10_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 10 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_11_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 11 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_12_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 12 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_13_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 13 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_14_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 14 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_15_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 15 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_16_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 16 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_22_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 22 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_23_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 23 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_24_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 24 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_25_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 25 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_26_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 42 26 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 42 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 42 a (42 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case42_7_33 lower upper
    · exact case42_8_34 lower upper
    · exact case42_9_35 lower upper
    · exact case42_10_36 lower upper
    · exact case42_11_37 lower upper
    · exact case42_12_38 lower upper
    · exact case42_13_39 lower upper
    · exact case42_14_40 lower upper
    · exact case42_15_41 lower upper
    · exact case42_16_42 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179652 h 42 a 42 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case42_22_42 lower upper
    · exact case42_23_42 lower upper
    · exact case42_24_42 lower upper
    · exact case42_25_42 lower upper
    · exact case42_26_42 lower upper
  exact classify_band_1 lower upper 42 16 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case43_7_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 7 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_8_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 8 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_9_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 9 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_10_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 10 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_11_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 11 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_12_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 12 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_13_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 13 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_14_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 14 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_15_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 15 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_16_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 16 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_17_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 17 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_22_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 22 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_23_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 23 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_24_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 24 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_25_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 25 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_26_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 43 26 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 43 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 43 a (43 - 17 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case43_7_33 lower upper
    · exact case43_8_34 lower upper
    · exact case43_9_35 lower upper
    · exact case43_10_36 lower upper
    · exact case43_11_37 lower upper
    · exact case43_12_38 lower upper
    · exact case43_13_39 lower upper
    · exact case43_14_40 lower upper
    · exact case43_15_41 lower upper
    · exact case43_16_42 lower upper
    · exact case43_17_43 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179652 h 43 a 43 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case43_22_43 lower upper
    · exact case43_23_43 lower upper
    · exact case43_24_43 lower upper
    · exact case43_25_43 lower upper
    · exact case43_26_43 lower upper
  exact classify_band_1 lower upper 43 17 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case44_6_33 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 6 33 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_7_34 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 7 34 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_8_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 8 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_9_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 9 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_10_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 10 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_11_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 11 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_12_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 12 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_13_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 13 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_14_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 14 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_15_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 15 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_16_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 16 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_17_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 17 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_23_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 23 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_24_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 24 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_25_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 25 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_26_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 26 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_27_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 44 27 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 44 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 44 a (44 - 17 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case44_6_33 lower upper
    · exact case44_7_34 lower upper
    · exact case44_8_35 lower upper
    · exact case44_9_36 lower upper
    · exact case44_10_37 lower upper
    · exact case44_11_38 lower upper
    · exact case44_12_39 lower upper
    · exact case44_13_40 lower upper
    · exact case44_14_41 lower upper
    · exact case44_15_42 lower upper
    · exact case44_16_43 lower upper
    · exact case44_17_44 lower upper
  have right (a : ℕ) (lo : 23 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179652 h 44 a 44 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case44_23_44 lower upper
    · exact case44_24_44 lower upper
    · exact case44_25_44 lower upper
    · exact case44_26_44 lower upper
    · exact case44_27_44 lower upper
  exact classify_band_1 lower upper 44 17 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case46_6_35 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 6 35 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_7_36 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 7 36 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_8_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 8 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_9_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 9 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_10_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 10 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_11_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 11 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_12_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 12 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_13_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 13 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_14_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 14 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_15_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 15 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_16_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 16 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_17_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 17 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_24_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 24 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_25_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 25 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_26_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 26 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_27_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 27 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_28_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 28 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_29_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 46 29 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 46 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 46 a (46 - 17 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case46_6_35 lower upper
    · exact case46_7_36 lower upper
    · exact case46_8_37 lower upper
    · exact case46_9_38 lower upper
    · exact case46_10_39 lower upper
    · exact case46_11_40 lower upper
    · exact case46_12_41 lower upper
    · exact case46_13_42 lower upper
    · exact case46_14_43 lower upper
    · exact case46_15_44 lower upper
    · exact case46_16_45 lower upper
    · exact case46_17_46 lower upper
  have right (a : ℕ) (lo : 24 ≤ a) (hi : a ≤ 29) :
      PadeCutoff.excluded 179652 h 46 a 46 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case46_24_46 lower upper
    · exact case46_25_46 lower upper
    · exact case46_26_46 lower upper
    · exact case46_27_46 lower upper
    · exact case46_28_46 lower upper
    · exact case46_29_46 lower upper
  exact classify_band_1 lower upper 46 17 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case48_6_37 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 6 37 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_7_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 7 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_8_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 8 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_9_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 9 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_10_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 10 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_11_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 11 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_12_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 12 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_13_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 13 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_14_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 14 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_15_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 15 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_16_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 16 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_17_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 17 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_25_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 25 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_26_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 26 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_27_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 27 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_28_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 28 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_29_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 29 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_30_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 30 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_31_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 48 31 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 48 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 48 a (48 - 17 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case48_6_37 lower upper
    · exact case48_7_38 lower upper
    · exact case48_8_39 lower upper
    · exact case48_9_40 lower upper
    · exact case48_10_41 lower upper
    · exact case48_11_42 lower upper
    · exact case48_12_43 lower upper
    · exact case48_13_44 lower upper
    · exact case48_14_45 lower upper
    · exact case48_15_46 lower upper
    · exact case48_16_47 lower upper
    · exact case48_17_48 lower upper
  have right (a : ℕ) (lo : 25 ≤ a) (hi : a ≤ 31) :
      PadeCutoff.excluded 179652 h 48 a 48 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case48_25_48 lower upper
    · exact case48_26_48 lower upper
    · exact case48_27_48 lower upper
    · exact case48_28_48 lower upper
    · exact case48_29_48 lower upper
    · exact case48_30_48 lower upper
    · exact case48_31_48 lower upper
  exact classify_band_1 lower upper 48 17 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case50_6_38 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 6 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_7_39 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 7 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_8_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 8 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_9_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 9 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_10_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 10 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_11_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 11 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_12_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 12 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_13_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 13 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_14_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 14 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_15_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 15 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_16_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 16 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_17_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 17 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_18_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 18 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_26_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 26 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_27_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 27 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_28_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 28 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_29_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 29 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_30_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 30 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_31_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 31 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_32_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 50 32 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 50 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 50 a (50 - 18 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case50_6_38 lower upper
    · exact case50_7_39 lower upper
    · exact case50_8_40 lower upper
    · exact case50_9_41 lower upper
    · exact case50_10_42 lower upper
    · exact case50_11_43 lower upper
    · exact case50_12_44 lower upper
    · exact case50_13_45 lower upper
    · exact case50_14_46 lower upper
    · exact case50_15_47 lower upper
    · exact case50_16_48 lower upper
    · exact case50_17_49 lower upper
    · exact case50_18_50 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 32) :
      PadeCutoff.excluded 179652 h 50 a 50 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case50_26_50 lower upper
    · exact case50_27_50 lower upper
    · exact case50_28_50 lower upper
    · exact case50_29_50 lower upper
    · exact case50_30_50 lower upper
    · exact case50_31_50 lower upper
    · exact case50_32_50 lower upper
  exact classify_band_1 lower upper 50 18 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case52_6_40 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 6 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_7_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 7 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_8_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 8 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_9_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 9 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_10_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 10 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_11_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 11 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_12_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 12 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_13_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 13 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_14_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 14 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_15_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 15 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_16_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 16 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_17_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 17 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_18_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 18 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_27_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 27 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_28_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 28 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_29_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 29 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_30_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 30 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_31_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 31 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_32_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 32 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_33_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 33 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_34_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 52 34 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 52 a (52 - 18 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case52_6_40 lower upper
    · exact case52_7_41 lower upper
    · exact case52_8_42 lower upper
    · exact case52_9_43 lower upper
    · exact case52_10_44 lower upper
    · exact case52_11_45 lower upper
    · exact case52_12_46 lower upper
    · exact case52_13_47 lower upper
    · exact case52_14_48 lower upper
    · exact case52_15_49 lower upper
    · exact case52_16_50 lower upper
    · exact case52_17_51 lower upper
    · exact case52_18_52 lower upper
  have right (a : ℕ) (lo : 27 ≤ a) (hi : a ≤ 34) :
      PadeCutoff.excluded 179652 h 52 a 52 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case52_27_52 lower upper
    · exact case52_28_52 lower upper
    · exact case52_29_52 lower upper
    · exact case52_30_52 lower upper
    · exact case52_31_52 lower upper
    · exact case52_32_52 lower upper
    · exact case52_33_52 lower upper
    · exact case52_34_52 lower upper
  exact classify_band_1 lower upper 52 18 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case54_6_41 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 6 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_7_42 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 7 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_8_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 8 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_9_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 9 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_10_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 10 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_11_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 11 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_12_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 12 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_13_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 13 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_14_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 14 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_15_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 15 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_16_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 16 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_17_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 17 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_18_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 18 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_19_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 19 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_28_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 28 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_29_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 29 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_30_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 30 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_31_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 31 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_32_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 32 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_33_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 33 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_34_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 34 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_35_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 54 35 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 54 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 19 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179652 h 54 a (54 - 19 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case54_6_41 lower upper
    · exact case54_7_42 lower upper
    · exact case54_8_43 lower upper
    · exact case54_9_44 lower upper
    · exact case54_10_45 lower upper
    · exact case54_11_46 lower upper
    · exact case54_12_47 lower upper
    · exact case54_13_48 lower upper
    · exact case54_14_49 lower upper
    · exact case54_15_50 lower upper
    · exact case54_16_51 lower upper
    · exact case54_17_52 lower upper
    · exact case54_18_53 lower upper
    · exact case54_19_54 lower upper
  have right (a : ℕ) (lo : 28 ≤ a) (hi : a ≤ 35) :
      PadeCutoff.excluded 179652 h 54 a 54 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case54_28_54 lower upper
    · exact case54_29_54 lower upper
    · exact case54_30_54 lower upper
    · exact case54_31_54 lower upper
    · exact case54_32_54 lower upper
    · exact case54_33_54 lower upper
    · exact case54_34_54 lower upper
    · exact case54_35_54 lower upper
  exact classify_band_1 lower upper 54 19 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case56_6_43 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 6 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_7_44 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 7 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_8_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 8 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_9_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 9 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_10_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 10 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_11_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 11 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_12_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 12 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_13_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 13 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_14_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 14 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_15_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 15 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_16_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 16 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_17_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 17 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_18_55 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 18 55 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_19_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 19 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_29_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 29 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_30_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 30 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_31_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 31 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_32_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 32 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_33_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 33 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_34_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 34 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_35_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 35 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_36_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 36 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_37_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 56 37 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 56 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 19 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179652 h 56 a (56 - 19 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case56_6_43 lower upper
    · exact case56_7_44 lower upper
    · exact case56_8_45 lower upper
    · exact case56_9_46 lower upper
    · exact case56_10_47 lower upper
    · exact case56_11_48 lower upper
    · exact case56_12_49 lower upper
    · exact case56_13_50 lower upper
    · exact case56_14_51 lower upper
    · exact case56_15_52 lower upper
    · exact case56_16_53 lower upper
    · exact case56_17_54 lower upper
    · exact case56_18_55 lower upper
    · exact case56_19_56 lower upper
  have right (a : ℕ) (lo : 29 ≤ a) (hi : a ≤ 37) :
      PadeCutoff.excluded 179652 h 56 a 56 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case56_29_56 lower upper
    · exact case56_30_56 lower upper
    · exact case56_31_56 lower upper
    · exact case56_32_56 lower upper
    · exact case56_33_56 lower upper
    · exact case56_34_56 lower upper
    · exact case56_35_56 lower upper
    · exact case56_36_56 lower upper
    · exact case56_37_56 lower upper
  exact classify_band_1 lower upper 56 19 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case58_6_45 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 6 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_7_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 7 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_8_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 8 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_9_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 9 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_10_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 10 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_11_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 11 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_12_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 12 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_13_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 13 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_14_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 14 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_15_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 15 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_16_55 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 16 55 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_17_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 17 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_18_57 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 18 57 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_19_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 19 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_30_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 30 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_31_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 31 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_32_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 32 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_33_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 33 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_34_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 34 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_35_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 35 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_36_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 36 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_37_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 37 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_38_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 38 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_39_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 58 39 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 58 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 19 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179652 h 58 a (58 - 19 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case58_6_45 lower upper
    · exact case58_7_46 lower upper
    · exact case58_8_47 lower upper
    · exact case58_9_48 lower upper
    · exact case58_10_49 lower upper
    · exact case58_11_50 lower upper
    · exact case58_12_51 lower upper
    · exact case58_13_52 lower upper
    · exact case58_14_53 lower upper
    · exact case58_15_54 lower upper
    · exact case58_16_55 lower upper
    · exact case58_17_56 lower upper
    · exact case58_18_57 lower upper
    · exact case58_19_58 lower upper
  have right (a : ℕ) (lo : 30 ≤ a) (hi : a ≤ 39) :
      PadeCutoff.excluded 179652 h 58 a 58 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case58_30_58 lower upper
    · exact case58_31_58 lower upper
    · exact case58_32_58 lower upper
    · exact case58_33_58 lower upper
    · exact case58_34_58 lower upper
    · exact case58_35_58 lower upper
    · exact case58_36_58 lower upper
    · exact case58_37_58 lower upper
    · exact case58_38_58 lower upper
    · exact case58_39_58 lower upper
  exact classify_band_1 lower upper 58 19 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case60_6_46 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 6 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_7_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 7 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_8_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 8 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_9_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 9 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_10_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 10 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_11_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 11 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_12_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 12 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_13_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 13 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_14_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 14 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_15_55 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 15 55 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_16_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 16 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_17_57 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 17 57 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_18_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 18 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_19_59 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 19 59 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_20_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 20 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_31_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 31 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_32_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 32 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_33_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 33 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_34_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 34 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_35_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 35 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_36_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 36 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_37_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 37 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_38_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 38 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_39_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 39 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case60_40_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 60 40 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 60 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 20 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179652 h 60 a (60 - 20 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case60_6_46 lower upper
    · exact case60_7_47 lower upper
    · exact case60_8_48 lower upper
    · exact case60_9_49 lower upper
    · exact case60_10_50 lower upper
    · exact case60_11_51 lower upper
    · exact case60_12_52 lower upper
    · exact case60_13_53 lower upper
    · exact case60_14_54 lower upper
    · exact case60_15_55 lower upper
    · exact case60_16_56 lower upper
    · exact case60_17_57 lower upper
    · exact case60_18_58 lower upper
    · exact case60_19_59 lower upper
    · exact case60_20_60 lower upper
  have right (a : ℕ) (lo : 31 ≤ a) (hi : a ≤ 40) :
      PadeCutoff.excluded 179652 h 60 a 60 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case60_31_60 lower upper
    · exact case60_32_60 lower upper
    · exact case60_33_60 lower upper
    · exact case60_34_60 lower upper
    · exact case60_35_60 lower upper
    · exact case60_36_60 lower upper
    · exact case60_37_60 lower upper
    · exact case60_38_60 lower upper
    · exact case60_39_60 lower upper
    · exact case60_40_60 lower upper
  exact classify_band_1 lower upper 60 20 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case62_5_47 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 5 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_6_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 6 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_7_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 7 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_8_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 8 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_9_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 9 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_10_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 10 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_11_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 11 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_12_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 12 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_13_55 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 13 55 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_14_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 14 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_15_57 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 15 57 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_16_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 16 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_17_59 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 17 59 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_18_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 18 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_19_61 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 19 61 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_20_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 20 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_32_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 32 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_33_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 33 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_34_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 34 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_35_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 35 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_36_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 36 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_37_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 37 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_38_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 38 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_39_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 39 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_40_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 40 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_41_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 41 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case62_42_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 62 42 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 62 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 20 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179652 h 62 a (62 - 20 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case62_5_47 lower upper
    · exact case62_6_48 lower upper
    · exact case62_7_49 lower upper
    · exact case62_8_50 lower upper
    · exact case62_9_51 lower upper
    · exact case62_10_52 lower upper
    · exact case62_11_53 lower upper
    · exact case62_12_54 lower upper
    · exact case62_13_55 lower upper
    · exact case62_14_56 lower upper
    · exact case62_15_57 lower upper
    · exact case62_16_58 lower upper
    · exact case62_17_59 lower upper
    · exact case62_18_60 lower upper
    · exact case62_19_61 lower upper
    · exact case62_20_62 lower upper
  have right (a : ℕ) (lo : 32 ≤ a) (hi : a ≤ 42) :
      PadeCutoff.excluded 179652 h 62 a 62 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case62_32_62 lower upper
    · exact case62_33_62 lower upper
    · exact case62_34_62 lower upper
    · exact case62_35_62 lower upper
    · exact case62_36_62 lower upper
    · exact case62_37_62 lower upper
    · exact case62_38_62 lower upper
    · exact case62_39_62 lower upper
    · exact case62_40_62 lower upper
    · exact case62_41_62 lower upper
    · exact case62_42_62 lower upper
  exact classify_band_1 lower upper 62 20 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case64_5_48 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 5 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_6_49 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 6 49 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_7_50 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 7 50 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_8_51 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 8 51 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_9_52 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 9 52 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_10_53 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 10 53 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_11_54 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 11 54 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_12_55 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 12 55 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_13_56 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 13 56 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_14_57 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 14 57 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_15_58 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 15 58 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_16_59 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 16 59 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_17_60 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 17 60 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_18_61 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 18 61 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_19_62 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 19 62 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_20_63 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 20 63 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_21_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 21 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_33_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 33 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_34_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 34 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_35_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 35 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_36_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 36 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_37_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 37 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_38_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 38 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_39_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 39 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_40_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 40 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_41_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 41 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_42_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 42 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_43_64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328) :
    PadeCutoff.excluded 179652 h 64 43 64 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify64 {h : ℕ} (lower : 2325 ≤ h) (upper : h ≤ 2328)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 64 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 21 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179652 h 64 a (64 - 21 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case64_5_48 lower upper
    · exact case64_6_49 lower upper
    · exact case64_7_50 lower upper
    · exact case64_8_51 lower upper
    · exact case64_9_52 lower upper
    · exact case64_10_53 lower upper
    · exact case64_11_54 lower upper
    · exact case64_12_55 lower upper
    · exact case64_13_56 lower upper
    · exact case64_14_57 lower upper
    · exact case64_15_58 lower upper
    · exact case64_16_59 lower upper
    · exact case64_17_60 lower upper
    · exact case64_18_61 lower upper
    · exact case64_19_62 lower upper
    · exact case64_20_63 lower upper
    · exact case64_21_64 lower upper
  have right (a : ℕ) (lo : 33 ≤ a) (hi : a ≤ 43) :
      PadeCutoff.excluded 179652 h 64 a 64 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case64_33_64 lower upper
    · exact case64_34_64 lower upper
    · exact case64_35_64 lower upper
    · exact case64_36_64 lower upper
    · exact case64_37_64 lower upper
    · exact case64_38_64 lower upper
    · exact case64_39_64 lower upper
    · exact case64_40_64 lower upper
    · exact case64_41_64 lower upper
    · exact case64_42_64 lower upper
    · exact case64_43_64 lower upper
  exact classify_band_1 lower upper 64 21 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

end Koala6978.Band78A1.SpreadWide

namespace Koala6978.Band78A1.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969

abbrev agreement : ℕ := 179652

def gradeN : ℕ → ℕ
  | 0 => 33
  | 1 => 34
  | 2 => 35
  | 3 => 36
  | 4 => 37
  | 5 => 38
  | 6 => 39
  | 7 => 40
  | 8 => 41
  | 9 => 42
  | 10 => 43
  | 11 => 44
  | 12 => 46
  | 13 => 48
  | 14 => 50
  | 15 => 52
  | 16 => 54
  | 17 => 56
  | 18 => 58
  | 19 => 60
  | 20 => 62
  | _ => 64
def grade (b : Fin 22) : ℕ := gradeN b.val

def contentN : ℕ → ℕ
  | 0 => 15
  | 1 => 15
  | 2 => 15
  | 3 => 15
  | 4 => 16
  | 5 => 16
  | 6 => 16
  | 7 => 16
  | 8 => 16
  | 9 => 16
  | 10 => 17
  | 11 => 17
  | 12 => 17
  | 13 => 17
  | 14 => 18
  | 15 => 18
  | 16 => 19
  | 17 => 19
  | 18 => 19
  | 19 => 20
  | 20 => 20
  | _ => 21
def content (b : Fin 22) : ℕ := contentN b.val

def maxGraphN : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 6
  | 5 => 6
  | 6 => 6
  | 7 => 6
  | 8 => 6
  | 9 => 6
  | 10 => 6
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 5
  | 15 => 5
  | 16 => 5
  | 17 => 5
  | 18 => 5
  | 19 => 5
  | 20 => 4
  | _ => 4
def maxGraph (b : Fin 22) : ℕ := maxGraphN b.val

def band (e : ℕ) : Fin 22 :=
  if e < 34 then ⟨0, by decide⟩
  else if e < 35 then ⟨1, by decide⟩
  else if e < 36 then ⟨2, by decide⟩
  else if e < 37 then ⟨3, by decide⟩
  else if e < 38 then ⟨4, by decide⟩
  else if e < 39 then ⟨5, by decide⟩
  else if e < 40 then ⟨6, by decide⟩
  else if e < 41 then ⟨7, by decide⟩
  else if e < 42 then ⟨8, by decide⟩
  else if e < 43 then ⟨9, by decide⟩
  else if e < 44 then ⟨10, by decide⟩
  else if e < 46 then ⟨11, by decide⟩
  else if e < 48 then ⟨12, by decide⟩
  else if e < 50 then ⟨13, by decide⟩
  else if e < 52 then ⟨14, by decide⟩
  else if e < 54 then ⟨15, by decide⟩
  else if e < 56 then ⟨16, by decide⟩
  else if e < 58 then ⟨17, by decide⟩
  else if e < 60 then ⟨18, by decide⟩
  else if e < 62 then ⟨19, by decide⟩
  else if e < 64 then ⟨20, by decide⟩
  else ⟨21, by decide⟩

theorem band_top {e : ℕ} (h : 64 ≤ e) : band e = ⟨21, by decide⟩ := by
  unfold band; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lower_bound {e : ℕ} (h : 33 ≤ e) : grade (band e) ≤ e := by
  rcases Nat.lt_or_ge e 64 with hl | hl
  · interval_cases e <;> decide
  · rw [band_top hl]; exact hl

theorem classify {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2325 ≤ h) (hi : h ≤ 2328) (b : Fin 22) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : grade b ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  fin_cases b
  · exact SpreadWide.classify33 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify34 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify35 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify36 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify37 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify38 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify39 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify40 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify41 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify42 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify43 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify44 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify46 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify48 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify50 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify52 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify54 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify56 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify58 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify60 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify62 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify64 lo hi Crt word S live geo pass whole (large.trans' (by decide))

theorem graph_above {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2325 ≤ h) (hi : h ≤ 2328) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 33 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6978.Band78A1.Classification
