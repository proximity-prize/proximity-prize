import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Table80
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6978.Mid80.NewSmall (smallCap seed_zero_card_le)

abbrev env : Shape := ⟨2978, 4145, 900, 491000⟩
abbrev target : ℕ := 274739400000000000

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

def order2Check (m : JointLedger.Book) (mWidY g eLo ct a sHi : ℕ) : Bool :=
  let off := ct - a
  decide (ct < eLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (dueS2_zero_seed m mWidY g off eLo g true (smallCap a sHi : ℕ) 0 ≤ target)

theorem o2_seg {m : JointLedger.Book} {mWidY g eLo eHi ct a sLo sHi : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs55 : sHi ≤ 80)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2401 2703 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  refine order2_small hthresh hgc hoffSmall hoffChar hpaid ?_
  intro x hx T hsub hzeros
  obtain ⟨_, _, _, hdeg, _, hupS⟩ := hx
  have hnoPole : ∀ j i, (x.poles.block j).eval (K1_14_1.nodeL i) ≠ 0 := by
    intro j i h0; apply x.nodes i
    have hmul : K1_14_1.poleProduct x.poles = x.poles.block 0 * x.poles.block 1 := rfl
    rw [hmul, Polynomial.eval_mul]; fin_cases j
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
  exact seed_zero_card_le x.family hsub x.crt x.lowHeight x.highHeight hnoPole x.residues
    ha2 ha7 hs1 hs55 (Research6969.OrdinaryCell.native_prime x.native x.primitive)
    (NativeGraphMarks.slope_degree x.native x.primitive)
    ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
    (hupS sHi rfl) hzeros

private def rq_4_1117 : Request := ⟨⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩, 29, 4, 1, 513471, 72⟩
private theorem ok_4_1117 : P3_7_1.BankOK ⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩ :=
  bank_ok 2415 3362 751 27000 433417611116544 3595390627924 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1117 : Source env 2401 2703 := .oct rq_4_1117 21060 21060 ⟨ok_4_1117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2402, 2410, 2441, 2564, 2703], Oct86.cover (by decide +kernel)⟩
private def rq_4_1962 : Request := ⟨⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩, 30, 4, 1, 513471, 70⟩
private theorem ok_4_1962 : P3_7_1.BankOK ⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩ :=
  bank_ok 2573 3586 808 31000 528005053808640 4684330930551 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1962 : Source env 2401 2703 := .oct rq_4_1962 24800 24800 ⟨ok_4_1962, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2444, 2583, 2703], Oct86.cover (by decide +kernel)⟩
private def rq_4_2386 : Request := ⟨⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩, 43, 4, 1, 513471, 77⟩
private theorem ok_4_2386 : P3_7_1.BankOK ⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩ :=
  bank_ok 2894 4029 900 33000 745637259509760 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2386 : Source env 2401 2703 := .oct rq_4_2386 25740 25740 ⟨ok_4_2386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2430, 2524, 2703], Oct86.cover (by decide +kernel)⟩
private def rq_4_4310 : Request := ⟨⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩, 50, 4, 1, 513471, 36⟩
private theorem ok_4_4310 : P3_7_1.BankOK ⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩ :=
  bank_ok 2890 4029 883 372278 732655122907136 7303450408185 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4310 : Source env 2401 2703 := .rect rq_4_4310 12009 ⟨ok_4_4310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2430, 2525, 2703], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5374 : Request := ⟨⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩, 49, 4, 1, 513471, 38⟩
private theorem ok_4_5374 : P3_7_1.BankOK ⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩ :=
  bank_ok 2700 3761 844 162606 607946780180480 5649441748604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5374 : Source env 2401 2703 := .rect rq_4_5374 12265 ⟨ok_4_5374, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2445, 2587, 2703], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1062 : Request := ⟨⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩, 50, 5, 1, 641839, 35⟩
private theorem ok_5_1062 : P3_7_1.BankOK ⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩ :=
  bank_ok 2956 4120 900 234131 781888204570624 7965324963082 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1062 : Source env 2401 2703 := .rect rq_5_1062 11208 ⟨ok_5_1062, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2401, 2405, 2421, 2484, 2703], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3663 : Request := ⟨⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩, 45, 5, 1, 641839, 34⟩
private theorem ok_5_3663 : P3_7_1.BankOK ⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩ :=
  bank_ok 2680 3732 845 178241 598432084131840 5515359066045 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3663 : Source env 2401 2703 := .rect rq_5_3663 11152 ⟨ok_5_3663, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2402, 2410, 2441, 2564, 2703], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5392 : Request := ⟨⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩, 54, 5, 1, 641839, 36⟩
private theorem ok_5_5392 : P3_7_1.BankOK ⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩ :=
  bank_ok 2967 4133 900 283752 788414654840832 8046509347337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5392 : Source env 2401 2703 := .rect rq_5_5392 13325 ⟨ok_5_5392, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2402, 2410, 2442, 2569, 2703], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5919 : Request := ⟨⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩, 32, 5, 1, 641839, 72⟩
private theorem ok_5_5919 : P3_7_1.BankOK ⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩ :=
  bank_ok 2397 3340 733 30000 418446105378816 3454407133400 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5919 : Source env 2401 2703 := .oct rq_5_5919 23400 23400 ⟨ok_5_5919, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2450, 2610, 2703], Oct86.cover (by decide +kernel)⟩
private def rq_5_5933 : Request := ⟨⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩, 33, 5, 1, 641839, 66⟩
private theorem ok_5_5933 : P3_7_1.BankOK ⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩ :=
  bank_ok 2778 3867 867 33000 661342318493696 6308942916944 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5933 : Source env 2401 2703 := .oct rq_5_5933 25740 25740 ⟨ok_5_5933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2430, 2525, 2703], Oct86.cover (by decide +kernel)⟩
private def rq_5_6046 : Request := ⟨⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩, 56, 5, 1, 641839, 37⟩
private theorem ok_5_6046 : P3_7_1.BankOK ⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩ :=
  bank_ok 2794 3890 897 348487 687350201188352 6602512100349 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6046 : Source env 2401 2703 := .rect rq_5_6046 11533 ⟨ok_5_6046, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2440, 2567, 2703], Compact.rectangleCover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
