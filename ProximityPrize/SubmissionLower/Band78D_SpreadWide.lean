import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Band78D.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 205000⟩
def box : Fin 2 → ℕ := ![102500, 102500]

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

def spShape_0 : Shape := ⟨1905, 2652, 576, 205000⟩
def nodes_0 : ℕ := 208358605062144
def moment_0 : ℕ := 1362869306678

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 2652 576 1362869306678 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2351 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2351) * 301908837
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2351) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2362 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2362) * 301908837
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2362) := by decide +kernel
private theorem pos_0_lo2 : KoalaRect.rectDebit 2363 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2363) * 305381258
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2363) := by decide +kernel
private theorem pos_0_hi2 : KoalaRect.rectDebit 2428 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2428) * 305381258
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179652) spShape_0.B spShape_0.J (131071 - 2428) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179652)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179652 e a n 2351 2362) 301908837 && Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179652 e a n 2363 2428) 305381258) = true) :
    PadeCutoff.excluded 179652 h e a n spShape_0 box nodes_0 moment_0 := by
  simp only [Bool.and_eq_true] at cost
  by_cases h0 : h ≤ 2362
  · exact excluded_of_bound (by decide) lower h0 (by decide) (by decide) ep ap (by decide) full cost.1 pos_0_lo1 pos_0_hi1
  ·
    exact excluded_of_bound (by decide) (by omega) upper (by decide) (by decide) ep ap (by decide) full cost.2 pos_0_lo2 pos_0_hi2

theorem classify_band_0 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) (e c amax : ℕ)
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

def spShape_1 : Shape := ⟨2024, 2818, 612, 205000⟩
def nodes_1 : ℕ := 249864487698432
def moment_1 : ℕ := 1737052575489

private theorem node_cap_1 : P1_7_1.nodeRows spShape_1 ≤ nodes_1 := by
  have rank := P1_7_1_2.six_nodeRows spShape_1 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_1.m - 2 * spShape_1.J) spShape_1.J = 6 * nodes_1 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_1 : P1_7_1.groupedPoleMoment spShape_1.B spShape_1.J ≤ moment_1 :=
  _root_.ZPoleFast.certified_of_fast 2818 612 1737052575489 (by decide) (by decide +kernel)

private theorem pos_1_lo1 : KoalaRect.rectDebit 2351 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2351) * 362112504
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2351) := by decide +kernel
private theorem pos_1_hi1 : KoalaRect.rectDebit 2371 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2371) * 362112504
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2371) := by decide +kernel
private theorem pos_1_lo2 : KoalaRect.rectDebit 2372 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2372) * 369365545
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2372) := by decide +kernel
private theorem pos_1_hi2 : KoalaRect.rectDebit 2428 nodes_1 moment_1 box + KoalaRect.area box * (2 * 2428) * 369365545
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_1.m * 179652) spShape_1.B spShape_1.J (131071 - 2428) := by decide +kernel

private theorem from_fee_1 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_1 e < spShape_1.m * 179652)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_1.m spShape_1.B spShape_1.J 179652 e a n 2351 2371) 362112504 && Nat.ble (ZSpreadFast.costSumF spShape_1.m spShape_1.B spShape_1.J 179652 e a n 2372 2428) 369365545) = true) :
    PadeCutoff.excluded 179652 h e a n spShape_1 box nodes_1 moment_1 := by
  simp only [Bool.and_eq_true] at cost
  by_cases h0 : h ≤ 2371
  · exact excluded_of_bound (by decide) lower h0 (by decide) (by decide) ep ap (by decide) full cost.1 pos_1_lo1 pos_1_hi1
  ·
    exact excluded_of_bound (by decide) (by omega) upper (by decide) (by decide) ep ap (by decide) full cost.2 pos_1_lo2 pos_1_hi2

theorem classify_band_1 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) (e c amax : ℕ)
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

private theorem case31_8_25 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 8 25 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_9_26 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 9 26 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_10_27 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 10 27 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_11_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 11 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_12_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 12 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_13_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 13 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_14_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 14 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_16_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 16 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case31_17_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 31 17 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 31 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179652 h 31 a (31 - 14 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case31_8_25 lower upper
    · exact case31_9_26 lower upper
    · exact case31_10_27 lower upper
    · exact case31_11_28 lower upper
    · exact case31_12_29 lower upper
    · exact case31_13_30 lower upper
    · exact case31_14_31 lower upper
  have right (a : ℕ) (lo : 16 ≤ a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 31 a 31 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case31_16_31 lower upper
    · exact case31_17_31 lower upper
  exact classify_band_0 lower upper 31 14 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case32_8_26 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 8 26 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_9_27 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 9 27 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_10_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 10 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_11_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 11 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_12_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 12 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_13_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 13 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_14_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 14 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_17_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 17 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case32_18_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 32 18 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 32 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179652 h 32 a (32 - 14 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case32_8_26 lower upper
    · exact case32_9_27 lower upper
    · exact case32_10_28 lower upper
    · exact case32_11_29 lower upper
    · exact case32_12_30 lower upper
    · exact case32_13_31 lower upper
    · exact case32_14_32 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 32 a 32 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case32_17_32 lower upper
    · exact case32_18_32 lower upper
  exact classify_band_0 lower upper 32 14 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case33_8_27 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 8 27 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_9_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 9 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_10_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 10 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_11_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 11 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_12_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 12 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_13_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 13 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_14_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 14 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_17_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 17 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_18_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 18 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case33_19_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 33 19 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 33 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179652 h 33 a (33 - 14 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case33_8_27 lower upper
    · exact case33_9_28 lower upper
    · exact case33_10_29 lower upper
    · exact case33_11_30 lower upper
    · exact case33_12_31 lower upper
    · exact case33_13_32 lower upper
    · exact case33_14_33 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179652 h 33 a 33 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case33_17_33 lower upper
    · exact case33_18_33 lower upper
    · exact case33_19_33 lower upper
  exact classify_band_0 lower upper 33 14 7 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case34_7_27 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 7 27 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_8_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 8 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_9_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 9 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_10_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 10 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_11_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 11 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_12_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 12 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_13_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 13 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_14_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 14 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_18_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 18 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_19_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 19 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case34_20_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 34 20 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 34 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179652 h 34 a (34 - 14 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case34_7_27 lower upper
    · exact case34_8_28 lower upper
    · exact case34_9_29 lower upper
    · exact case34_10_30 lower upper
    · exact case34_11_31 lower upper
    · exact case34_12_32 lower upper
    · exact case34_13_33 lower upper
    · exact case34_14_34 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 20) :
      PadeCutoff.excluded 179652 h 34 a 34 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case34_18_34 lower upper
    · exact case34_19_34 lower upper
    · exact case34_20_34 lower upper
  exact classify_band_0 lower upper 34 14 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case35_7_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 7 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_8_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 8 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_9_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 9 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_10_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 10 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_11_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 11 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_12_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 12 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_13_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 13 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_14_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 14 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_18_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 18 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_19_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 19 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_20_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 20 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case35_21_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 35 21 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 35 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 14 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179652 h 35 a (35 - 14 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case35_7_28 lower upper
    · exact case35_8_29 lower upper
    · exact case35_9_30 lower upper
    · exact case35_10_31 lower upper
    · exact case35_11_32 lower upper
    · exact case35_12_33 lower upper
    · exact case35_13_34 lower upper
    · exact case35_14_35 lower upper
  have right (a : ℕ) (lo : 18 ≤ a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179652 h 35 a 35 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case35_18_35 lower upper
    · exact case35_19_35 lower upper
    · exact case35_20_35 lower upper
    · exact case35_21_35 lower upper
  exact classify_band_0 lower upper 35 14 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case36_7_28 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 7 28 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_8_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 8 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_9_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 9 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_10_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 10 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_11_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 11 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_12_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 12 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_13_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 13 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_14_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 14 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_15_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 15 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_19_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 19 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_20_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 20 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case36_21_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 36 21 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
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

private theorem case37_7_29 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 7 29 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_8_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 8 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_9_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 9 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_10_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 10 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_11_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 11 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_12_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 12 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_13_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 13 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_14_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 14 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_15_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 15 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_19_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 19 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_20_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 20 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_21_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 21 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case37_22_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 37 22 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 37 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 37 a (37 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case37_7_29 lower upper
    · exact case37_8_30 lower upper
    · exact case37_9_31 lower upper
    · exact case37_10_32 lower upper
    · exact case37_11_33 lower upper
    · exact case37_12_34 lower upper
    · exact case37_13_35 lower upper
    · exact case37_14_36 lower upper
    · exact case37_15_37 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 22) :
      PadeCutoff.excluded 179652 h 37 a 37 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case37_19_37 lower upper
    · exact case37_20_37 lower upper
    · exact case37_21_37 lower upper
    · exact case37_22_37 lower upper
  exact classify_band_0 lower upper 37 15 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case38_7_30 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 7 30 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_8_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 8 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_9_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 9 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_10_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 10 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_11_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 11 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_12_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 12 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_13_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 13 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_14_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 14 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_15_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 15 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_20_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 20 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_21_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 21 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_22_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 22 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case38_23_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 38 23 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 38 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 38 a (38 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case38_7_30 lower upper
    · exact case38_8_31 lower upper
    · exact case38_9_32 lower upper
    · exact case38_10_33 lower upper
    · exact case38_11_34 lower upper
    · exact case38_12_35 lower upper
    · exact case38_13_36 lower upper
    · exact case38_14_37 lower upper
    · exact case38_15_38 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179652 h 38 a 38 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case38_20_38 lower upper
    · exact case38_21_38 lower upper
    · exact case38_22_38 lower upper
    · exact case38_23_38 lower upper
  exact classify_band_0 lower upper 38 15 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case39_7_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 7 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_8_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 8 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_9_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 9 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_10_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 10 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_11_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 11 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_12_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 12 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_13_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 13 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_14_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 14 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_15_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 15 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_20_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 20 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_21_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 21 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_22_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 22 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_23_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 23 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case39_24_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 39 24 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 39 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 39 a (39 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case39_7_31 lower upper
    · exact case39_8_32 lower upper
    · exact case39_9_33 lower upper
    · exact case39_10_34 lower upper
    · exact case39_11_35 lower upper
    · exact case39_12_36 lower upper
    · exact case39_13_37 lower upper
    · exact case39_14_38 lower upper
    · exact case39_15_39 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 24) :
      PadeCutoff.excluded 179652 h 39 a 39 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case39_20_39 lower upper
    · exact case39_21_39 lower upper
    · exact case39_22_39 lower upper
    · exact case39_23_39 lower upper
    · exact case39_24_39 lower upper
  exact classify_band_0 lower upper 39 15 6 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case40_6_31 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 6 31 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_7_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 7 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_8_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 8 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_9_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 9 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_10_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 10 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_11_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 11 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_12_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 12 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_13_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 13 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_14_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 14 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_15_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 15 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_21_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 21 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_22_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 22 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_23_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 23 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_24_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 24 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case40_25_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 40 25 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 40 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 40 a (40 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case40_6_31 lower upper
    · exact case40_7_32 lower upper
    · exact case40_8_33 lower upper
    · exact case40_9_34 lower upper
    · exact case40_10_35 lower upper
    · exact case40_11_36 lower upper
    · exact case40_12_37 lower upper
    · exact case40_13_38 lower upper
    · exact case40_14_39 lower upper
    · exact case40_15_40 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 25) :
      PadeCutoff.excluded 179652 h 40 a 40 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case40_21_40 lower upper
    · exact case40_22_40 lower upper
    · exact case40_23_40 lower upper
    · exact case40_24_40 lower upper
    · exact case40_25_40 lower upper
  exact classify_band_0 lower upper 40 15 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case41_6_32 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 6 32 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_7_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 7 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_8_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 8 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_9_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 9 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_10_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 10 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_11_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 11 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_12_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 12 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_13_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 13 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_14_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 14 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_15_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 15 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_21_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 21 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_22_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 22 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_23_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 23 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_24_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 24 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_25_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 25 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case41_26_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 41 26 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 41 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 41 a (41 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case41_6_32 lower upper
    · exact case41_7_33 lower upper
    · exact case41_8_34 lower upper
    · exact case41_9_35 lower upper
    · exact case41_10_36 lower upper
    · exact case41_11_37 lower upper
    · exact case41_12_38 lower upper
    · exact case41_13_39 lower upper
    · exact case41_14_40 lower upper
    · exact case41_15_41 lower upper
  have right (a : ℕ) (lo : 21 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179652 h 41 a 41 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case41_21_41 lower upper
    · exact case41_22_41 lower upper
    · exact case41_23_41 lower upper
    · exact case41_24_41 lower upper
    · exact case41_25_41 lower upper
    · exact case41_26_41 lower upper
  exact classify_band_0 lower upper 41 15 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case42_6_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 6 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_7_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 7 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_8_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 8 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_9_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 9 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_10_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 10 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_11_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 11 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_12_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 12 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_13_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 13 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_14_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 14 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_15_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 15 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_22_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 22 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_23_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 23 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_24_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 24 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_25_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 25 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_26_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 26 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case42_27_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 42 27 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 42 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179652 h 42 a (42 - 15 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case42_6_33 lower upper
    · exact case42_7_34 lower upper
    · exact case42_8_35 lower upper
    · exact case42_9_36 lower upper
    · exact case42_10_37 lower upper
    · exact case42_11_38 lower upper
    · exact case42_12_39 lower upper
    · exact case42_13_40 lower upper
    · exact case42_14_41 lower upper
    · exact case42_15_42 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179652 h 42 a 42 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case42_22_42 lower upper
    · exact case42_23_42 lower upper
    · exact case42_24_42 lower upper
    · exact case42_25_42 lower upper
    · exact case42_26_42 lower upper
    · exact case42_27_42 lower upper
  exact classify_band_0 lower upper 42 15 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case43_6_33 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 6 33 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_7_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 7 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_8_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 8 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_9_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 9 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_10_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 10 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_11_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 11 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_12_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 12 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_13_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 13 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_14_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 14 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_15_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 15 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_16_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 16 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_22_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 22 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_23_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 23 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_24_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 24 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_25_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 25 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_26_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 26 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case43_27_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 43 27 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 43 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 43 a (43 - 16 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case43_6_33 lower upper
    · exact case43_7_34 lower upper
    · exact case43_8_35 lower upper
    · exact case43_9_36 lower upper
    · exact case43_10_37 lower upper
    · exact case43_11_38 lower upper
    · exact case43_12_39 lower upper
    · exact case43_13_40 lower upper
    · exact case43_14_41 lower upper
    · exact case43_15_42 lower upper
    · exact case43_16_43 lower upper
  have right (a : ℕ) (lo : 22 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179652 h 43 a 43 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case43_22_43 lower upper
    · exact case43_23_43 lower upper
    · exact case43_24_43 lower upper
    · exact case43_25_43 lower upper
    · exact case43_26_43 lower upper
    · exact case43_27_43 lower upper
  exact classify_band_0 lower upper 43 16 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case44_6_34 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 6 34 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_7_35 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 7 35 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_8_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 8 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_9_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 9 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_10_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 10 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_11_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 11 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_12_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 12 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_13_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 13 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_14_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 14 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_15_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 15 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_16_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 16 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_23_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 23 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_24_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 24 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_25_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 25 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_26_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 26 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_27_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 27 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case44_28_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 44 28 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 44 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 44 a (44 - 16 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case44_6_34 lower upper
    · exact case44_7_35 lower upper
    · exact case44_8_36 lower upper
    · exact case44_9_37 lower upper
    · exact case44_10_38 lower upper
    · exact case44_11_39 lower upper
    · exact case44_12_40 lower upper
    · exact case44_13_41 lower upper
    · exact case44_14_42 lower upper
    · exact case44_15_43 lower upper
    · exact case44_16_44 lower upper
  have right (a : ℕ) (lo : 23 ≤ a) (hi : a ≤ 28) :
      PadeCutoff.excluded 179652 h 44 a 44 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case44_23_44 lower upper
    · exact case44_24_44 lower upper
    · exact case44_25_44 lower upper
    · exact case44_26_44 lower upper
    · exact case44_27_44 lower upper
    · exact case44_28_44 lower upper
  exact classify_band_0 lower upper 44 16 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case46_6_36 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 6 36 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_7_37 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 7 37 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_8_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 8 38 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_9_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 9 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_10_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 10 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_11_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 11 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_12_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 12 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_13_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 13 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_14_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 14 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_15_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 15 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_16_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 16 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_24_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 24 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_25_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 25 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_26_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 26 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_27_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 27 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_28_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 28 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_29_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 29 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case46_30_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 46 30 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 46 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 46 a (46 - 16 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case46_6_36 lower upper
    · exact case46_7_37 lower upper
    · exact case46_8_38 lower upper
    · exact case46_9_39 lower upper
    · exact case46_10_40 lower upper
    · exact case46_11_41 lower upper
    · exact case46_12_42 lower upper
    · exact case46_13_43 lower upper
    · exact case46_14_44 lower upper
    · exact case46_15_45 lower upper
    · exact case46_16_46 lower upper
  have right (a : ℕ) (lo : 24 ≤ a) (hi : a ≤ 30) :
      PadeCutoff.excluded 179652 h 46 a 46 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case46_24_46 lower upper
    · exact case46_25_46 lower upper
    · exact case46_26_46 lower upper
    · exact case46_27_46 lower upper
    · exact case46_28_46 lower upper
    · exact case46_29_46 lower upper
    · exact case46_30_46 lower upper
  exact classify_band_0 lower upper 46 16 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case48_6_38 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 6 38 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_7_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 7 39 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_8_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 8 40 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_9_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 9 41 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_10_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 10 42 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_11_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 11 43 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_12_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 12 44 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_13_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 13 45 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_14_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 14 46 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_15_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 15 47 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_16_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 16 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_25_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 25 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_26_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 26 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_27_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 27 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_28_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 28 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_29_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 29 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_30_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 30 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_31_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 31 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case48_32_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 48 32 48 spShape_1 box nodes_1 moment_1 :=
  from_fee_1 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 48 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 16 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179652 h 48 a (48 - 16 + a) spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case48_6_38 lower upper
    · exact case48_7_39 lower upper
    · exact case48_8_40 lower upper
    · exact case48_9_41 lower upper
    · exact case48_10_42 lower upper
    · exact case48_11_43 lower upper
    · exact case48_12_44 lower upper
    · exact case48_13_45 lower upper
    · exact case48_14_46 lower upper
    · exact case48_15_47 lower upper
    · exact case48_16_48 lower upper
  have right (a : ℕ) (lo : 25 ≤ a) (hi : a ≤ 32) :
      PadeCutoff.excluded 179652 h 48 a 48 spShape_1 box nodes_1 moment_1 := by
    interval_cases a
    · exact case48_25_48 lower upper
    · exact case48_26_48 lower upper
    · exact case48_27_48 lower upper
    · exact case48_28_48 lower upper
    · exact case48_29_48 lower upper
    · exact case48_30_48 lower upper
    · exact case48_31_48 lower upper
    · exact case48_32_48 lower upper
  exact classify_band_1 lower upper 48 16 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case50_6_39 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 6 39 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_7_40 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 7 40 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_8_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 8 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_9_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 9 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_10_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 10 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_11_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 11 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_12_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 12 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_13_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 13 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_14_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 14 47 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_15_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 15 48 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_16_49 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 16 49 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_17_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 17 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_26_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 26 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_27_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 27 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_28_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 28 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_29_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 29 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_30_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 30 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_31_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 31 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_32_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 32 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case50_33_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 50 33 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 50 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 50 a (50 - 17 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case50_6_39 lower upper
    · exact case50_7_40 lower upper
    · exact case50_8_41 lower upper
    · exact case50_9_42 lower upper
    · exact case50_10_43 lower upper
    · exact case50_11_44 lower upper
    · exact case50_12_45 lower upper
    · exact case50_13_46 lower upper
    · exact case50_14_47 lower upper
    · exact case50_15_48 lower upper
    · exact case50_16_49 lower upper
    · exact case50_17_50 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 33) :
      PadeCutoff.excluded 179652 h 50 a 50 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case50_26_50 lower upper
    · exact case50_27_50 lower upper
    · exact case50_28_50 lower upper
    · exact case50_29_50 lower upper
    · exact case50_30_50 lower upper
    · exact case50_31_50 lower upper
    · exact case50_32_50 lower upper
    · exact case50_33_50 lower upper
  exact classify_band_0 lower upper 50 17 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case52_6_41 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 6 41 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_7_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 7 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_8_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 8 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_9_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 9 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_10_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 10 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_11_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 11 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_12_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 12 47 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_13_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 13 48 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_14_49 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 14 49 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_15_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 15 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_16_51 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 16 51 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_17_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 17 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_27_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 27 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_28_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 28 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_29_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 29 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_30_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 30 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_31_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 31 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_32_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 32 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_33_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 33 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_34_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 34 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case52_35_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 52 35 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 17 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 17) :
      PadeCutoff.excluded 179652 h 52 a (52 - 17 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_6_41 lower upper
    · exact case52_7_42 lower upper
    · exact case52_8_43 lower upper
    · exact case52_9_44 lower upper
    · exact case52_10_45 lower upper
    · exact case52_11_46 lower upper
    · exact case52_12_47 lower upper
    · exact case52_13_48 lower upper
    · exact case52_14_49 lower upper
    · exact case52_15_50 lower upper
    · exact case52_16_51 lower upper
    · exact case52_17_52 lower upper
  have right (a : ℕ) (lo : 27 ≤ a) (hi : a ≤ 35) :
      PadeCutoff.excluded 179652 h 52 a 52 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_27_52 lower upper
    · exact case52_28_52 lower upper
    · exact case52_29_52 lower upper
    · exact case52_30_52 lower upper
    · exact case52_31_52 lower upper
    · exact case52_32_52 lower upper
    · exact case52_33_52 lower upper
    · exact case52_34_52 lower upper
    · exact case52_35_52 lower upper
  exact classify_band_0 lower upper 52 17 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case54_6_42 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 6 42 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_7_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 7 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_8_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 8 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_9_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 9 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_10_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 10 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_11_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 11 47 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_12_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 12 48 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_13_49 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 13 49 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_14_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 14 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_15_51 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 15 51 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_16_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 16 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_17_53 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 17 53 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_18_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 18 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_28_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 28 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_29_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 29 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_30_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 30 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_31_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 31 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_32_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 32 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_33_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 33 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_34_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 34 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_35_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 35 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case54_36_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 54 36 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 54 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 54 a (54 - 18 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case54_6_42 lower upper
    · exact case54_7_43 lower upper
    · exact case54_8_44 lower upper
    · exact case54_9_45 lower upper
    · exact case54_10_46 lower upper
    · exact case54_11_47 lower upper
    · exact case54_12_48 lower upper
    · exact case54_13_49 lower upper
    · exact case54_14_50 lower upper
    · exact case54_15_51 lower upper
    · exact case54_16_52 lower upper
    · exact case54_17_53 lower upper
    · exact case54_18_54 lower upper
  have right (a : ℕ) (lo : 28 ≤ a) (hi : a ≤ 36) :
      PadeCutoff.excluded 179652 h 54 a 54 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case54_28_54 lower upper
    · exact case54_29_54 lower upper
    · exact case54_30_54 lower upper
    · exact case54_31_54 lower upper
    · exact case54_32_54 lower upper
    · exact case54_33_54 lower upper
    · exact case54_34_54 lower upper
    · exact case54_35_54 lower upper
    · exact case54_36_54 lower upper
  exact classify_band_0 lower upper 54 18 5 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case56_5_43 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 5 43 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_6_44 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 6 44 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_7_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 7 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_8_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 8 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_9_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 9 47 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_10_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 10 48 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_11_49 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 11 49 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_12_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 12 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_13_51 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 13 51 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_14_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 14 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_15_53 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 15 53 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_16_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 16 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_17_55 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 17 55 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_18_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 18 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_29_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 29 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_30_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 30 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_31_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 31 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_32_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 32 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_33_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 33 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_34_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 34 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_35_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 35 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_36_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 36 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_37_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 37 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case56_38_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 56 38 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 56 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 56 a (56 - 18 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case56_5_43 lower upper
    · exact case56_6_44 lower upper
    · exact case56_7_45 lower upper
    · exact case56_8_46 lower upper
    · exact case56_9_47 lower upper
    · exact case56_10_48 lower upper
    · exact case56_11_49 lower upper
    · exact case56_12_50 lower upper
    · exact case56_13_51 lower upper
    · exact case56_14_52 lower upper
    · exact case56_15_53 lower upper
    · exact case56_16_54 lower upper
    · exact case56_17_55 lower upper
    · exact case56_18_56 lower upper
  have right (a : ℕ) (lo : 29 ≤ a) (hi : a ≤ 38) :
      PadeCutoff.excluded 179652 h 56 a 56 spShape_0 box nodes_0 moment_0 := by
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
    · exact case56_38_56 lower upper
  exact classify_band_0 lower upper 56 18 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

private theorem case58_5_45 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 5 45 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_6_46 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 6 46 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_7_47 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 7 47 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_8_48 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 8 48 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_9_49 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 9 49 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_10_50 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 10 50 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_11_51 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 11 51 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_12_52 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 12 52 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_13_53 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 13 53 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_14_54 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 14 54 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_15_55 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 15 55 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_16_56 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 16 56 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_17_57 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 17 57 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_18_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 18 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_30_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 30 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_31_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 31 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_32_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 32 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_33_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 33 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_34_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 34 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_35_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 35 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_36_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 36 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_37_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 37 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_38_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 38 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_39_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 39 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case58_40_58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428) :
    PadeCutoff.excluded 179652 h 58 40 58 spShape_0 box nodes_0 moment_0 :=
  from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify58 {h : ℕ} (lower : 2351 ≤ h) (upper : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179652 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 58 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 18 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179652 h 58 a (58 - 18 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case58_5_45 lower upper
    · exact case58_6_46 lower upper
    · exact case58_7_47 lower upper
    · exact case58_8_48 lower upper
    · exact case58_9_49 lower upper
    · exact case58_10_50 lower upper
    · exact case58_11_51 lower upper
    · exact case58_12_52 lower upper
    · exact case58_13_53 lower upper
    · exact case58_14_54 lower upper
    · exact case58_15_55 lower upper
    · exact case58_16_56 lower upper
    · exact case58_17_57 lower upper
    · exact case58_18_58 lower upper
  have right (a : ℕ) (lo : 30 ≤ a) (hi : a ≤ 40) :
      PadeCutoff.excluded 179652 h 58 a 58 spShape_0 box nodes_0 moment_0 := by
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
    · exact case58_40_58 lower upper
  exact classify_band_0 lower upper 58 18 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

end Koala6978.Band78D.SpreadWide

namespace Koala6978.Band78D.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969

abbrev agreement : ℕ := 179652

def gradeN : ℕ → ℕ
  | 0 => 31
  | 1 => 32
  | 2 => 33
  | 3 => 34
  | 4 => 35
  | 5 => 36
  | 6 => 37
  | 7 => 38
  | 8 => 39
  | 9 => 40
  | 10 => 41
  | 11 => 42
  | 12 => 43
  | 13 => 44
  | 14 => 46
  | 15 => 48
  | 16 => 50
  | 17 => 52
  | 18 => 54
  | 19 => 56
  | _ => 58
def grade (b : Fin 21) : ℕ := gradeN b.val

def contentN : ℕ → ℕ
  | 0 => 14
  | 1 => 14
  | 2 => 14
  | 3 => 14
  | 4 => 14
  | 5 => 15
  | 6 => 15
  | 7 => 15
  | 8 => 15
  | 9 => 15
  | 10 => 15
  | 11 => 15
  | 12 => 16
  | 13 => 16
  | 14 => 16
  | 15 => 16
  | 16 => 17
  | 17 => 17
  | 18 => 18
  | 19 => 18
  | _ => 18
def content (b : Fin 21) : ℕ := contentN b.val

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
  | 9 => 5
  | 10 => 5
  | 11 => 5
  | 12 => 5
  | 13 => 5
  | 14 => 5
  | 15 => 5
  | 16 => 5
  | 17 => 5
  | 18 => 5
  | 19 => 4
  | _ => 4
def maxGraph (b : Fin 21) : ℕ := maxGraphN b.val

def band (e : ℕ) : Fin 21 :=
  if e < 32 then ⟨0, by decide⟩
  else if e < 33 then ⟨1, by decide⟩
  else if e < 34 then ⟨2, by decide⟩
  else if e < 35 then ⟨3, by decide⟩
  else if e < 36 then ⟨4, by decide⟩
  else if e < 37 then ⟨5, by decide⟩
  else if e < 38 then ⟨6, by decide⟩
  else if e < 39 then ⟨7, by decide⟩
  else if e < 40 then ⟨8, by decide⟩
  else if e < 41 then ⟨9, by decide⟩
  else if e < 42 then ⟨10, by decide⟩
  else if e < 43 then ⟨11, by decide⟩
  else if e < 44 then ⟨12, by decide⟩
  else if e < 46 then ⟨13, by decide⟩
  else if e < 48 then ⟨14, by decide⟩
  else if e < 50 then ⟨15, by decide⟩
  else if e < 52 then ⟨16, by decide⟩
  else if e < 54 then ⟨17, by decide⟩
  else if e < 56 then ⟨18, by decide⟩
  else if e < 58 then ⟨19, by decide⟩
  else ⟨20, by decide⟩

theorem band_top {e : ℕ} (h : 58 ≤ e) : band e = ⟨20, by decide⟩ := by
  unfold band; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lower_bound {e : ℕ} (h : 31 ≤ e) : grade (band e) ≤ e := by
  rcases Nat.lt_or_ge e 58 with hl | hl
  · interval_cases e <;> decide
  · rw [band_top hl]; exact hl

theorem classify {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2351 ≤ h) (hi : h ≤ 2428) (b : Fin 21) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : grade b ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  fin_cases b
  · exact SpreadWide.classify31 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify32 lo hi Crt word S live geo pass whole (large.trans' (by decide))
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

theorem graph_above {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2351 ≤ h) (hi : h ≤ 2428) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 31 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6978.Band78D.Classification
