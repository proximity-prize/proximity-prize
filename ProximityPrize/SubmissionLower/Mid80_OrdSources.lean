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
abbrev target : ℕ := 274758700000000000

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
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs55 : sHi ≤ 55)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2407 2599 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def rq_2_250 : Request := ⟨⟨⟨2906, 4048, 900, 491000⟩, 752582713933824, 7525755318442⟩, 45, 2, 1, 256903, 30⟩
private theorem ok_2_250 : P3_7_1.BankOK ⟨⟨2906, 4048, 900, 491000⟩, 752582713933824, 7525755318442⟩ :=
  bank_ok 2906 4048 900 491000 752582713933824 7525755318442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_250 : Source env 2407 2599 := .rect rq_2_250 10139 ⟨ok_2_250, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2535, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_3221 : Request := ⟨⟨⟨2882, 4018, 900, 31173⟩, 738725816696832, 7347581928732⟩, 27, 2, 1, 256903, 60⟩
private theorem ok_2_3221 : P3_7_1.BankOK ⟨⟨2882, 4018, 900, 31173⟩, 738725816696832, 7347581928732⟩ :=
  bank_ok 2882 4018 900 31173 738725816696832 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_3221 : Source env 2407 2599 := .oct rq_2_3221 24846 24846 ⟨ok_2_3221, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_358 : Request := ⟨⟨⟨2788, 3881, 875, 491000⟩, 671340263112704, 6428493526596⟩, 51, 2, 1, 256903, 32⟩
private theorem ok_2_358 : P3_7_1.BankOK ⟨⟨2788, 3881, 875, 491000⟩, 671340263112704, 6428493526596⟩ :=
  bank_ok 2788 3881 875 491000 671340263112704 6428493526596 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_358 : Source env 2407 2599 := .rect rq_2_358 9919 ⟨ok_2_358, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2434, 2516, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_41 : Request := ⟨⟨⟨2535, 3529, 768, 491000⟩, 491408023617536, 4276565912194⟩, 75, 2, 1, 256903, 46⟩
private theorem ok_2_41 : P3_7_1.BankOK ⟨⟨2535, 3529, 768, 491000⟩, 491408023617536, 4276565912194⟩ :=
  bank_ok 2535 3529 768 491000 491408023617536 4276565912194 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_41 : Source env 2407 2599 := .rect rq_2_41 10487 ⟨ok_2_41, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2430, 2501, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4186 : Request := ⟨⟨⟨2662, 3707, 847, 491000⟩, 590506813816832, 5407078592496⟩, 63, 2, 1, 256903, 37⟩
private theorem ok_2_4186 : P3_7_1.BankOK ⟨⟨2662, 3707, 847, 491000⟩, 590506813816832, 5407078592496⟩ :=
  bank_ok 2662 3707 847 491000 590506813816832 5407078592496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4186 : Source env 2407 2599 := .rect rq_2_4186 9952 ⟨ok_2_4186, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2415, 2441, 2537, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4725 : Request := ⟨⟨⟨2736, 3813, 833, 31127⟩, 620052709900288, 5844921446766⟩, 45, 2, 1, 256903, 74⟩
private theorem ok_2_4725 : P3_7_1.BankOK ⟨⟨2736, 3813, 833, 31127⟩, 620052709900288, 5844921446766⟩ :=
  bank_ok 2736 3813 833 31127 620052709900288 5844921446766 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4725 : Source env 2407 2599 := .oct rq_2_4725 24617 24617 ⟨ok_2_4725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_496 : Request := ⟨⟨⟨2721, 3788, 841, 491000⟩, 616927288885248, 5765147773883⟩, 66, 2, 1, 256903, 38⟩
private theorem ok_2_496 : P3_7_1.BankOK ⟨⟨2721, 3788, 841, 491000⟩, 616927288885248, 5765147773883⟩ :=
  bank_ok 2721 3788 841 491000 616927288885248 5765147773883 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_496 : Source env 2407 2599 := .rect rq_2_496 10373 ⟨ok_2_496, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2536, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_594 : Request := ⟨⟨⟨2763, 3847, 869, 491000⟩, 654503489044480, 6215527910523⟩, 36, 2, 1, 256903, 28⟩
private theorem ok_2_594 : P3_7_1.BankOK ⟨⟨2763, 3847, 869, 491000⟩, 654503489044480, 6215527910523⟩ :=
  bank_ok 2763 3847 869 491000 654503489044480 6215527910523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_594 : Source env 2407 2599 := .rect rq_2_594 9351 ⟨ok_2_594, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_811 : Request := ⟨⟨⟨2939, 4093, 900, 31955⟩, 771858085969920, 7798495059757⟩, 18, 2, 1, 256903, 56⟩
private theorem ok_2_811 : P3_7_1.BankOK ⟨⟨2939, 4093, 900, 31955⟩, 771858085969920, 7798495059757⟩ :=
  bank_ok 2939 4093 900 31955 771858085969920 7798495059757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_811 : Source env 2407 2599 := .oct rq_2_811 25625 25625 ⟨ok_2_811, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_87 : Request := ⟨⟨⟨2636, 3674, 816, 31238⟩, 561593613549568, 5103698746767⟩, 64, 2, 1, 256903, 90⟩
private theorem ok_2_87 : P3_7_1.BankOK ⟨⟨2636, 3674, 816, 31238⟩, 561593613549568, 5103698746767⟩ :=
  bank_ok 2636 3674 816 31238 561593613549568 5103698746767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_87 : Source env 2407 2599 := .oct rq_2_87 24517 24517 ⟨ok_2_87, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_1526 : Request := ⟨⟨⟨2856, 3964, 897, 491000⟩, 722042823639040, 7015955761164⟩, 47, 3, 1, 385355, 29⟩
private theorem ok_3_1526 : P3_7_1.BankOK ⟨⟨2856, 3964, 897, 491000⟩, 722042823639040, 7015955761164⟩ :=
  bank_ok 2856 3964 897 491000 722042823639040 7015955761164 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1526 : Source env 2407 2599 := .rect rq_3_1526 10178 ⟨ok_3_1526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1659 : Request := ⟨⟨⟨2822, 3917, 886, 491000⟩, 696383973621760, 6687115485772⟩, 66, 3, 1, 385355, 35⟩
private theorem ok_3_1659 : P3_7_1.BankOK ⟨⟨2822, 3917, 886, 491000⟩, 696383973621760, 6687115485772⟩ :=
  bank_ok 2822 3917 886 491000 696383973621760 6687115485772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1659 : Source env 2407 2599 := .rect rq_3_1659 10709 ⟨ok_3_1659, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1719 : Request := ⟨⟨⟨2848, 3953, 894, 491000⟩, 715700435681280, 6935369219603⟩, 43, 3, 1, 385355, 28⟩
private theorem ok_3_1719 : P3_7_1.BankOK ⟨⟨2848, 3953, 894, 491000⟩, 715700435681280, 6935369219603⟩ :=
  bank_ok 2848 3953 894 491000 715700435681280 6935369219603 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1719 : Source env 2407 2599 := .rect rq_3_1719 10023 ⟨ok_3_1719, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2158 : Request := ⟨⟨⟨2869, 3996, 900, 491000⟩, 731276801474560, 7218762179938⟩, 80, 3, 1, 385355, 40⟩
private theorem ok_3_2158 : P3_7_1.BankOK ⟨⟨2869, 3996, 900, 491000⟩, 731276801474560, 7218762179938⟩ :=
  bank_ok 2869 3996 900 491000 731276801474560 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2158 : Source env 2407 2599 := .rect rq_3_2158 11479 ⟨ok_3_2158, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2415, 2441, 2536, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2355 : Request := ⟨⟨⟨2490, 3468, 762, 29154⟩, 469293240156160, 4018530616346⟩, 32, 3, 1, 385355, 64⟩
private theorem ok_3_2355 : P3_7_1.BankOK ⟨⟨2490, 3468, 762, 29154⟩, 469293240156160, 4018530616346⟩ :=
  bank_ok 2490 3468 762 29154 469293240156160 4018530616346 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2355 : Source env 2407 2599 := .oct rq_3_2355 23292 23292 ⟨ok_3_2355, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_2778 : Request := ⟨⟨⟨2290, 3191, 719, 25510⟩, 372274291015680, 2937909479230⟩, 31, 3, 1, 385355, 65⟩
private theorem ok_3_2778 : P3_7_1.BankOK ⟨⟨2290, 3191, 719, 25510⟩, 372274291015680, 2937909479230⟩ :=
  bank_ok 2290 3191 719 25510 372274291015680 2937909479230 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2778 : Source env 2407 2599 := .oct rq_3_2778 20088 20233 ⟨ok_3_2778, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_2996 : Request := ⟨⟨⟨2871, 3985, 899, 31629⟩, 731804467200000, 7148763782590⟩, 28, 3, 1, 385355, 57⟩
private theorem ok_3_2996 : P3_7_1.BankOK ⟨⟨2871, 3985, 899, 31629⟩, 731804467200000, 7148763782590⟩ :=
  bank_ok 2871 3985 899 31629 731804467200000 7148763782590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2996 : Source env 2407 2599 := .oct rq_3_2996 25096 25306 ⟨ok_3_2996, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_3185 : Request := ⟨⟨⟨2930, 4083, 900, 491000⟩, 766575657615360, 7737314551362⟩, 49, 3, 1, 385355, 30⟩
private theorem ok_3_3185 : P3_7_1.BankOK ⟨⟨2930, 4083, 900, 491000⟩, 766575657615360, 7737314551362⟩ :=
  bank_ok 2930 4083 900 491000 766575657615360 7737314551362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_3185 : Source env 2407 2599 := .rect rq_3_3185 10739 ⟨ok_3_3185, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2430, 2500, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_345 : Request := ⟨⟨⟨2945, 4102, 900, 34003⟩, 775390333501440, 7853838208996⟩, 61, 3, 1, 385355, 79⟩
private theorem ok_3_345 : P3_7_1.BankOK ⟨⟨2945, 4102, 900, 34003⟩, 775390333501440, 7853838208996⟩ :=
  bank_ok 2945 4102 900 34003 775390333501440 7853838208996 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_345 : Source env 2407 2599 := .oct rq_3_345 26571 26725 ⟨ok_3_345, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4112 : Request := ⟨⟨⟨2112, 2940, 661, 25005⟩, 291383377920000, 2113883967956⟩, 31, 3, 1, 385355, 67⟩
private theorem ok_3_4112 : P3_7_1.BankOK ⟨⟨2112, 2940, 661, 25005⟩, 291383377920000, 2113883967956⟩ :=
  bank_ok 2112 2940 661 25005 291383377920000 2113883967956 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4112 : Source env 2407 2599 := .oct rq_3_4112 19915 20050 ⟨ok_3_4112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4167 : Request := ⟨⟨⟨2600, 3620, 828, 491000⟩, 550587915042816, 4921379490208⟩, 56, 3, 1, 385355, 34⟩
private theorem ok_3_4167 : P3_7_1.BankOK ⟨⟨2600, 3620, 828, 491000⟩, 550587915042816, 4921379490208⟩ :=
  bank_ok 2600 3620 828 491000 550587915042816 4921379490208 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4167 : Source env 2407 2599 := .rect rq_3_4167 9825 ⟨ok_3_4167, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2535, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4305 : Request := ⟨⟨⟨2878, 3995, 900, 32170⟩, 736429560561664, 7212943561582⟩, 47, 3, 1, 385355, 68⟩
private theorem ok_3_4305 : P3_7_1.BankOK ⟨⟨2878, 3995, 900, 32170⟩, 736429560561664, 7212943561582⟩ :=
  bank_ok 2878 3995 900 32170 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4305 : Source env 2407 2599 := .oct rq_3_4305 25385 25385 ⟨ok_3_4305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4400 : Request := ⟨⟨⟨2639, 3673, 838, 491000⟩, 574471389839360, 5205600473191⟩, 48, 3, 1, 385355, 31⟩
private theorem ok_3_4400 : P3_7_1.BankOK ⟨⟨2639, 3673, 838, 491000⟩, 574471389839360, 5205600473191⟩ :=
  bank_ok 2639 3673 838 491000 574471389839360 5205600473191 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4400 : Source env 2407 2599 := .rect rq_3_4400 9671 ⟨ok_3_4400, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2448, 2570, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4517 : Request := ⟨⟨⟨2866, 3978, 898, 31549⟩, 728336871456768, 7102246681787⟩, 26, 3, 1, 385355, 56⟩
private theorem ok_3_4517 : P3_7_1.BankOK ⟨⟨2866, 3978, 898, 31549⟩, 728336871456768, 7102246681787⟩ :=
  bank_ok 2866 3978 898 31549 728336871456768 7102246681787 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4517 : Source env 2407 2599 := .oct rq_3_4517 25171 25171 ⟨ok_3_4517, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_692 : Request := ⟨⟨⟨2454, 3421, 768, 27330⟩, 456938164060160, 3869285728300⟩, 28, 3, 1, 385355, 61⟩
private theorem ok_3_692 : P3_7_1.BankOK ⟨⟨2454, 3421, 768, 27330⟩, 456938164060160, 3869285728300⟩ :=
  bank_ok 2454 3421 768 27330 456938164060160 3869285728300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_692 : Source env 2407 2599 := .oct rq_3_692 21606 21774 ⟨ok_3_692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_895 : Request := ⟨⟨⟨2439, 3398, 743, 491000⟩, 439537358602240, 3689972916107⟩, 47, 3, 1, 385355, 33⟩
private theorem ok_3_895 : P3_7_1.BankOK ⟨⟨2439, 3398, 743, 491000⟩, 439537358602240, 3689972916107⟩ :=
  bank_ok 2439 3398 743 491000 439537358602240 3689972916107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_895 : Source env 2407 2599 := .rect rq_3_895 9239 ⟨ok_3_895, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2434, 2516, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1005 : Request := ⟨⟨⟨2246, 3125, 685, 33046⟩, 343593417703424, 2645210757486⟩, 102, 4, 1, 513807, 181⟩
private theorem ok_4_1005 : P3_7_1.BankOK ⟨⟨2246, 3125, 685, 33046⟩, 343593417703424, 2645210757486⟩ :=
  bank_ok 2246 3125 685 33046 343593417703424 2645210757486 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1005 : Source env 2407 2599 := .oct rq_4_1005 25287 25345 ⟨ok_4_1005, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2463, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1117 : Request := ⟨⟨⟨2415, 3362, 751, 29307⟩, 433417611116544, 3595390627924⟩, 47, 4, 1, 513807, 72⟩
private theorem ok_4_1117 : P3_7_1.BankOK ⟨⟨2415, 3362, 751, 29307⟩, 433417611116544, 3595390627924⟩ :=
  bank_ok 2415 3362 751 29307 433417611116544 3595390627924 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1117 : Source env 2407 2599 := .oct rq_4_1117 23196 23196 ⟨ok_4_1117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1149 : Request := ⟨⟨⟨2890, 4023, 900, 491000⟩, 743329666170880, 7377075857392⟩, 121, 4, 1, 513807, 61⟩
private theorem ok_4_1149 : P3_7_1.BankOK ⟨⟨2890, 4023, 900, 491000⟩, 743329666170880, 7377075857392⟩ :=
  bank_ok 2890 4023 900 491000 743329666170880 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1149 : Source env 2407 2599 := .rect rq_4_1149 14090 ⟨ok_4_1149, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2416, 2445, 2552, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1336 : Request := ⟨⟨⟨2595, 3615, 820, 36267⟩, 544212315013120, 4862778886494⟩, 109, 4, 1, 513807, 149⟩
private theorem ok_4_1336 : P3_7_1.BankOK ⟨⟨2595, 3615, 820, 36267⟩, 544212315013120, 4862778886494⟩ :=
  bank_ok 2595 3615 820 36267 544212315013120 4862778886494 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1336 : Source env 2407 2599 := .oct rq_4_1336 27913 27994 ⟨ok_4_1336, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1405 : Request := ⟨⟨⟨2891, 4028, 900, 491000⟩, 743906210217984, 7406650290402⟩, 134, 4, 1, 513807, 72⟩
private theorem ok_4_1405 : P3_7_1.BankOK ⟨⟨2891, 4028, 900, 491000⟩, 743906210217984, 7406650290402⟩ :=
  bank_ok 2891 4028 900 491000 743906210217984 7406650290402 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1405 : Source env 2407 2599 := .rect rq_4_1405 15047 ⟨ok_4_1405, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2426, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1475 : Request := ⟨⟨⟨2916, 4058, 900, 491000⟩, 758396573712384, 7585793786812⟩, 99, 4, 1, 513807, 47⟩
private theorem ok_4_1475 : P3_7_1.BankOK ⟨⟨2916, 4058, 900, 491000⟩, 758396573712384, 7585793786812⟩ :=
  bank_ok 2916 4058 900 491000 758396573712384 7585793786812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1475 : Source env 2407 2599 := .rect rq_4_1475 12877 ⟨ok_4_1475, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2425, 2477, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1480 : Request := ⟨⟨⟨2810, 3914, 864, 40056⟩, 676751478620160, 6541605562582⟩, 122, 4, 1, 513807, 159⟩
private theorem ok_4_1480 : P3_7_1.BankOK ⟨⟨2810, 3914, 864, 40056⟩, 676751478620160, 6541605562582⟩ :=
  bank_ok 2810 3914 864 40056 676751478620160 6541605562582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1480 : Source env 2407 2599 := .oct rq_4_1480 30771 30854 ⟨ok_4_1480, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1605 : Request := ⟨⟨⟨2877, 4009, 880, 36868⟩, 723424914440192, 7168356995928⟩, 94, 4, 1, 513807, 110⟩
private theorem ok_4_1605 : P3_7_1.BankOK ⟨⟨2877, 4009, 880, 36868⟩, 723424914440192, 7168356995928⟩ :=
  bank_ok 2877 4009 880 36868 723424914440192 7168356995928 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1605 : Source env 2407 2599 := .oct rq_4_1605 28584 28584 ⟨ok_4_1605, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1627 : Request := ⟨⟨⟨2762, 3846, 877, 34118⟩, 658515087327232, 6254608082651⟩, 79, 4, 1, 513807, 94⟩
private theorem ok_4_1627 : P3_7_1.BankOK ⟨⟨2762, 3846, 877, 34118⟩, 658515087327232, 6254608082651⟩ :=
  bank_ok 2762 3846 877 34118 658515087327232 6254608082651 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1627 : Source env 2407 2599 := .oct rq_4_1627 26612 26612 ⟨ok_4_1627, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1755 : Request := ⟨⟨⟨2838, 3954, 862, 41942⟩, 690723551707136, 6747098214059⟩, 126, 4, 1, 513807, 169⟩
private theorem ok_4_1755 : P3_7_1.BankOK ⟨⟨2838, 3954, 862, 41942⟩, 690723551707136, 6747098214059⟩ :=
  bank_ok 2838 3954 862 41942 690723551707136 6747098214059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1755 : Source env 2407 2599 := .oct rq_4_1755 32272 32353 ⟨ok_4_1755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1773 : Request := ⟨⟨⟨1904, 2653, 591, 491000⟩, 212214080339968, 1392083359462⟩, 64, 4, 1, 513807, 49⟩
private theorem ok_4_1773 : P3_7_1.BankOK ⟨⟨1904, 2653, 591, 491000⟩, 212214080339968, 1392083359462⟩ :=
  bank_ok 1904 2653 591 491000 212214080339968 1392083359462 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1773 : Source env 2407 2599 := .rect rq_4_1773 8574 ⟨ok_4_1773, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2430, 2501, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1864 : Request := ⟨⟨⟨2766, 3851, 873, 491000⟩, 658379400019968, 6258630546081⟩, 80, 4, 1, 513807, 40⟩
private theorem ok_4_1864 : P3_7_1.BankOK ⟨⟨2766, 3851, 873, 491000⟩, 658379400019968, 6258630546081⟩ :=
  bank_ok 2766 3851 873 491000 658379400019968 6258630546081 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1864 : Source env 2407 2599 := .rect rq_4_1864 11559 ⟨ok_4_1864, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2421, 2465, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1870 : Request := ⟨⟨⟨2480, 3453, 786, 491000⟩, 476129048920064, 4059407945671⟩, 112, 4, 1, 513807, 70⟩
private theorem ok_4_1870 : P3_7_1.BankOK ⟨⟨2480, 3453, 786, 491000⟩, 476129048920064, 4059407945671⟩ :=
  bank_ok 2480 3453 786 491000 476129048920064 4059407945671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1870 : Source env 2407 2599 := .rect rq_4_1870 12739 ⟨ok_4_1870, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2430, 2500, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1962 : Request := ⟨⟨⟨2573, 3586, 808, 30581⟩, 528005053808640, 4684330930551⟩, 48, 4, 1, 513807, 70⟩
private theorem ok_4_1962 : P3_7_1.BankOK ⟨⟨2573, 3586, 808, 30581⟩, 528005053808640, 4684330930551⟩ :=
  bank_ok 2573 3586 808 30581 528005053808640 4684330930551 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1962 : Source env 2407 2599 := .oct rq_4_1962 24147 24147 ⟨ok_4_1962, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_2061 : Request := ⟨⟨⟨2966, 4130, 900, 37357⟩, 787820160221184, 8027724772252⟩, 80, 4, 1, 513807, 92⟩
private theorem ok_4_2061 : P3_7_1.BankOK ⟨⟨2966, 4130, 900, 37357⟩, 787820160221184, 8027724772252⟩ :=
  bank_ok 2966 4130 900 37357 787820160221184 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2061 : Source env 2407 2599 := .oct rq_4_2061 29248 29248 ⟨ok_4_2061, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_2093 : Request := ⟨⟨⟨2675, 3726, 815, 491000⟩, 579829875343360, 5334860065986⟩, 128, 4, 1, 513807, 80⟩
private theorem ok_4_2093 : P3_7_1.BankOK ⟨⟨2675, 3726, 815, 491000⟩, 579829875343360, 5334860065986⟩ :=
  bank_ok 2675 3726 815 491000 579829875343360 5334860065986 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2093 : Source env 2407 2599 := .rect rq_4_2093 14559 ⟨ok_4_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2426, 2482, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2267 : Request := ⟨⟨⟨2405, 3348, 749, 491000⟩, 428540100608000, 3540051097589⟩, 92, 4, 1, 513807, 55⟩
private theorem ok_4_2267 : P3_7_1.BankOK ⟨⟨2405, 3348, 749, 491000⟩, 428540100608000, 3540051097589⟩ :=
  bank_ok 2405 3348 749 491000 428540100608000 3540051097589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2267 : Source env 2407 2599 := .rect rq_4_2267 11274 ⟨ok_4_2267, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2349 : Request := ⟨⟨⟨2248, 3128, 679, 27688⟩, 341983095685120, 2635274982695⟩, 62, 4, 1, 513807, 99⟩
private theorem ok_4_2349 : P3_7_1.BankOK ⟨⟨2248, 3128, 679, 27688⟩, 341983095685120, 2635274982695⟩ :=
  bank_ok 2248 3128 679 27688 341983095685120 2635274982695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2349 : Source env 2407 2599 := .oct rq_4_2349 21419 21519 ⟨ok_4_2349, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2422, 2467, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_2386 : Request := ⟨⟨⟨2894, 4029, 900, 34069⟩, 745637259509760, 7412574847437⟩, 64, 4, 1, 513807, 77⟩
private theorem ok_4_2386 : P3_7_1.BankOK ⟨⟨2894, 4029, 900, 34069⟩, 745637259509760, 7412574847437⟩ :=
  bank_ok 2894 4029 900 34069 745637259509760 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2386 : Source env 2407 2599 := .oct rq_4_2386 26592 26759 ⟨ok_4_2386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_3629 : Request := ⟨⟨⟨2655, 3695, 805, 491000⟩, 564845889454080, 5143603823300⟩, 124, 4, 1, 513807, 78⟩
private theorem ok_4_3629 : P3_7_1.BankOK ⟨⟨2655, 3695, 805, 491000⟩, 564845889454080, 5143603823300⟩ :=
  bank_ok 2655 3695 805 491000 564845889454080 5143603823300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3629 : Source env 2407 2599 := .rect rq_4_3629 14351 ⟨ok_4_3629, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2434, 2517, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_3749 : Request := ⟨⟨⟨2336, 3253, 717, 34589⟩, 388417536655360, 3118989295038⟩, 105, 4, 1, 513807, 173⟩
private theorem ok_4_3749 : P3_7_1.BankOK ⟨⟨2336, 3253, 717, 34589⟩, 388417536655360, 3118989295038⟩ :=
  bank_ok 2336 3253 717 34589 388417536655360 3118989295038 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3749 : Source env 2407 2599 := .oct rq_4_3749 26586 26652 ⟨ok_4_3749, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_4242 : Request := ⟨⟨⟨2124, 2958, 670, 491000⟩, 298140252241920, 2178594767372⟩, 61, 4, 1, 513807, 41⟩
private theorem ok_4_4242 : P3_7_1.BankOK ⟨⟨2124, 2958, 670, 491000⟩, 298140252241920, 2178594767372⟩ :=
  bank_ok 2124 2958 670 491000 298140252241920 2178594767372 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4242 : Source env 2407 2599 := .rect rq_4_4242 8978 ⟨ok_4_4242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2430, 2501, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4275 : Request := ⟨⟨⟨1762, 2449, 537, 23790⟩, 165900282232832, 998732697627⟩, 67, 4, 1, 513807, 144⟩
private theorem ok_4_4275 : P3_7_1.BankOK ⟨⟨1762, 2449, 537, 23790⟩, 165900282232832, 998732697627⟩ :=
  bank_ok 1762 2449 537 23790 165900282232832 998732697627 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4275 : Source env 2407 2599 := .oct rq_4_4275 18263 18263 ⟨ok_4_4275, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2422, 2467, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_4310 : Request := ⟨⟨⟨2890, 4029, 883, 491000⟩, 732655122907136, 7303450408185⟩, 71, 4, 1, 513807, 36⟩
private theorem ok_4_4310 : P3_7_1.BankOK ⟨⟨2890, 4029, 883, 491000⟩, 732655122907136, 7303450408185⟩ :=
  bank_ok 2890 4029 883 491000 732655122907136 7303450408185 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4310 : Source env 2407 2599 := .rect rq_4_4310 11771 ⟨ok_4_4310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4418 : Request := ⟨⟨⟨2707, 3771, 871, 491000⟩, 626199405527040, 5838779305157⟩, 138, 4, 1, 513807, 89⟩
private theorem ok_4_4418 : P3_7_1.BankOK ⟨⟨2707, 3771, 871, 491000⟩, 626199405527040, 5838779305157⟩ :=
  bank_ok 2707 3771 871 491000 626199405527040 5838779305157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4418 : Source env 2407 2599 := .rect rq_4_4418 15396 ⟨ok_4_4418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2536, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4526 : Request := ⟨⟨⟨2680, 3735, 834, 35688⟩, 592529531863040, 5473700144587⟩, 98, 4, 1, 513807, 123⟩
private theorem ok_4_4526 : P3_7_1.BankOK ⟨⟨2680, 3735, 834, 35688⟩, 592529531863040, 5473700144587⟩ :=
  bank_ok 2680 3735 834 35688 592529531863040 5473700144587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4526 : Source env 2407 2599 := .oct rq_4_4526 27600 27699 ⟨ok_4_4526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_4607 : Request := ⟨⟨⟨2319, 3230, 723, 34941⟩, 384535242997760, 3068336806767⟩, 108, 4, 1, 513807, 180⟩
private theorem ok_4_4607 : P3_7_1.BankOK ⟨⟨2319, 3230, 723, 34941⟩, 384535242997760, 3068336806767⟩ :=
  bank_ok 2319 3230 723 34941 384535242997760 3068336806767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4607 : Source env 2407 2599 := .oct rq_4_4607 26901 26901 ⟨ok_4_4607, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_5374 : Request := ⟨⟨⟨2700, 3761, 844, 491000⟩, 607946780180480, 5649441748604⟩, 73, 4, 1, 513807, 38⟩
private theorem ok_4_5374 : P3_7_1.BankOK ⟨⟨2700, 3761, 844, 491000⟩, 607946780180480, 5649441748604⟩ :=
  bank_ok 2700 3761 844 491000 607946780180480 5649441748604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5374 : Source env 2407 2599 := .rect rq_4_5374 11133 ⟨ok_4_5374, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2480, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5692 : Request := ⟨⟨⟨2424, 3379, 766, 491000⟩, 443632820420608, 3710802393236⟩, 55, 4, 1, 513807, 34⟩
private theorem ok_4_5692 : P3_7_1.BankOK ⟨⟨2424, 3379, 766, 491000⟩, 443632820420608, 3710802393236⟩ :=
  bank_ok 2424 3379 766 491000 443632820420608 3710802393236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5692 : Source env 2407 2599 := .rect rq_4_5692 9659 ⟨ok_4_5692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2414, 2443, 2551, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5866 : Request := ⟨⟨⟨2657, 3699, 823, 36215⟩, 575379305660416, 5251136112303⟩, 103, 4, 1, 513807, 133⟩
private theorem ok_4_5866 : P3_7_1.BankOK ⟨⟨2657, 3699, 823, 36215⟩, 575379305660416, 5251136112303⟩ :=
  bank_ok 2657 3699 823 36215 575379305660416 5251136112303 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5866 : Source env 2407 2599 := .oct rq_4_5866 27973 28066 ⟨ok_4_5866, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6031 : Request := ⟨⟨⟨2938, 4087, 900, 491000⟩, 771270204719104, 7761747413456⟩, 146, 4, 1, 513807, 84⟩
private theorem ok_4_6031 : P3_7_1.BankOK ⟨⟨2938, 4087, 900, 491000⟩, 771270204719104, 7761747413456⟩ :=
  bank_ok 2938 4087 900 491000 771270204719104 7761747413456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6031 : Source env 2407 2599 := .rect rq_4_6031 16295 ⟨ok_4_6031, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2420, 2461, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6107 : Request := ⟨⟨⟨2888, 4006, 900, 35186⟩, 742177286651904, 7277124283748⟩, 32, 4, 1, 513807, 55⟩
private theorem ok_4_6107 : P3_7_1.BankOK ⟨⟨2888, 4006, 900, 35186⟩, 742177286651904, 7277124283748⟩ :=
  bank_ok 2888 4006 900 35186 742177286651904 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6107 : Source env 2407 2599 := .oct rq_4_6107 28217 28480 ⟨ok_4_6107, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6108 : Request := ⟨⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩, 48, 4, 1, 513807, 28⟩
private theorem ok_4_6108 : P3_7_1.BankOK ⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩ :=
  bank_ok 2863 3974 893 491000 723565095157760 7048653129790 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6108 : Source env 2407 2599 := .rect rq_4_6108 10751 ⟨ok_4_6108, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2416, 2445, 2552, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6109 : Request := ⟨⟨⟨2873, 3988, 899, 33057⟩, 732947782041600, 7166117956990⟩, 33, 4, 1, 513807, 56⟩
private theorem ok_4_6109 : P3_7_1.BankOK ⟨⟨2873, 3988, 899, 33057⟩, 732947782041600, 7166117956990⟩ :=
  bank_ok 2873 3988 899 33057 732947782041600 7166117956990 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6109 : Source env 2407 2599 := .oct rq_4_6109 26306 26306 ⟨ok_4_6109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6117 : Request := ⟨⟨⟨2869, 3982, 899, 491000⟩, 730662096076800, 7131438253840⟩, 59, 4, 1, 513807, 31⟩
private theorem ok_4_6117 : P3_7_1.BankOK ⟨⟨2869, 3982, 899, 491000⟩, 730662096076800, 7131438253840⟩ :=
  bank_ok 2869 3982 899 491000 730662096076800 7131438253840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6117 : Source env 2407 2599 := .rect rq_4_6117 11035 ⟨ok_4_6117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6118 : Request := ⟨⟨⟨2880, 3998, 900, 34740⟩, 737577216245760, 7230409005092⟩, 44, 4, 1, 513807, 62⟩
private theorem ok_4_6118 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 34740⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 34740 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6118 : Source env 2407 2599 := .oct rq_4_6118 27754 27754 ⟨ok_4_6118, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_615 : Request := ⟨⟨⟨2869, 3983, 896, 491000⟩, 728816294821888, 7118719784915⟩, 71, 4, 1, 513807, 35⟩
private theorem ok_4_615 : P3_7_1.BankOK ⟨⟨2869, 3983, 896, 491000⟩, 728816294821888, 7118719784915⟩ :=
  bank_ok 2869 3983 896 491000 728816294821888 7118719784915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_615 : Source env 2407 2599 := .rect rq_4_615 11444 ⟨ok_4_615, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_741 : Request := ⟨⟨⟨2828, 3935, 865, 39973⟩, 687099766636544, 6661280092387⟩, 119, 4, 1, 513807, 152⟩
private theorem ok_4_741 : P3_7_1.BankOK ⟨⟨2828, 3935, 865, 39973⟩, 687099766636544, 6661280092387⟩ :=
  bank_ok 2828 3935 865 39973 687099766636544 6661280092387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_741 : Source env 2407 2599 := .oct rq_4_741 30813 30813 ⟨ok_4_741, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_911 : Request := ⟨⟨⟨2878, 3995, 900, 33480⟩, 736429560561664, 7212943561582⟩, 51, 4, 1, 513807, 67⟩
private theorem ok_4_911 : P3_7_1.BankOK ⟨⟨2878, 3995, 900, 33480⟩, 736429560561664, 7212943561582⟩ :=
  bank_ok 2878 3995 900 33480 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_911 : Source env 2407 2599 := .oct rq_4_911 26320 26515 ⟨ok_4_911, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1062 : Request := ⟨⟨⟨2956, 4120, 900, 491000⟩, 781888204570624, 7965324963082⟩, 73, 5, 1, 642259, 35⟩
private theorem ok_5_1062 : P3_7_1.BankOK ⟨⟨2956, 4120, 900, 491000⟩, 781888204570624, 7965324963082⟩ :=
  bank_ok 2956 4120 900 491000 781888204570624 7965324963082 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1062 : Source env 2407 2599 := .rect rq_5_1062 12774 ⟨ok_5_1062, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2536, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1202 : Request := ⟨⟨⟨2918, 4062, 900, 491000⟩, 759562179969024, 7609900171556⟩, 119, 5, 1, 642259, 58⟩
private theorem ok_5_1202 : P3_7_1.BankOK ⟨⟨2918, 4062, 900, 491000⟩, 759562179969024, 7609900171556⟩ :=
  bank_ok 2918 4062 900 491000 759562179969024 7609900171556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1202 : Source env 2407 2599 := .rect rq_5_1202 14499 ⟨ok_5_1202, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2434, 2515, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1249 : Request := ⟨⟨⟨2700, 3759, 855, 34831⟩, 613926929694720, 5696707304429⟩, 88, 5, 1, 642259, 103⟩
private theorem ok_5_1249 : P3_7_1.BankOK ⟨⟨2700, 3759, 855, 34831⟩, 613926929694720, 5696707304429⟩ :=
  bank_ok 2700 3759 855 34831 613926929694720 5696707304429 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1249 : Source env 2407 2599 := .oct rq_5_1249 26978 27102 ⟨ok_5_1249, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1302 : Request := ⟨⟨⟨2267, 3156, 727, 27714⟩, 366990927593472, 2859740522231⟩, 54, 5, 1, 642259, 80⟩
private theorem ok_5_1302 : P3_7_1.BankOK ⟨⟨2267, 3156, 727, 27714⟩, 366990927593472, 2859740522231⟩ :=
  bank_ok 2267 3156 727 27714 366990927593472 2859740522231 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1302 : Source env 2407 2599 := .oct rq_5_1302 21652 21652 ⟨ok_5_1302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2463, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1315 : Request := ⟨⟨⟨2300, 3201, 711, 30079⟩, 372756540555264, 2941996167941⟩, 76, 5, 1, 642259, 108⟩
private theorem ok_5_1315 : P3_7_1.BankOK ⟨⟨2300, 3201, 711, 30079⟩, 372756540555264, 2941996167941⟩ :=
  bank_ok 2300 3201 711 30079 372756540555264 2941996167941 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1315 : Source env 2407 2599 := .oct rq_5_1315 23322 23322 ⟨ok_5_1315, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1413 : Request := ⟨⟨⟨2374, 3304, 722, 491000⟩, 404834929344512, 3296942877870⟩, 81, 5, 1, 642259, 48⟩
private theorem ok_5_1413 : P3_7_1.BankOK ⟨⟨2374, 3304, 722, 491000⟩, 404834929344512, 3296942877870⟩ :=
  bank_ok 2374 3304 722 491000 404834929344512 3296942877870 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1413 : Source env 2407 2599 := .rect rq_5_1413 11039 ⟨ok_5_1413, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2415, 2441, 2539, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1471 : Request := ⟨⟨⟨2286, 3182, 723, 491000⟩, 372375348051968, 2923847231903⟩, 79, 5, 1, 642259, 47⟩
private theorem ok_5_1471 : P3_7_1.BankOK ⟨⟨2286, 3182, 723, 491000⟩, 372375348051968, 2923847231903⟩ :=
  bank_ok 2286 3182 723 491000 372375348051968 2923847231903 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1471 : Source env 2407 2599 := .rect rq_5_1471 10480 ⟨ok_5_1471, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2416, 2446, 2557, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1495 : Request := ⟨⟨⟨2609, 3635, 826, 491000⟩, 553861030084608, 4978065133717⟩, 99, 5, 1, 642259, 52⟩
private theorem ok_5_1495 : P3_7_1.BankOK ⟨⟨2609, 3635, 826, 491000⟩, 553861030084608, 4978065133717⟩ :=
  bank_ok 2609 3635 826 491000 553861030084608 4978065133717 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1495 : Source env 2407 2599 := .rect rq_5_1495 12375 ⟨ok_5_1495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2425, 2477, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_176 : Request := ⟨⟨⟨2407, 3354, 750, 36333⟩, 429773036716032, 3564217164630⟩, 112, 5, 1, 642259, 175⟩
private theorem ok_5_176 : P3_7_1.BankOK ⟨⟨2407, 3354, 750, 36333⟩, 429773036716032, 3564217164630⟩ :=
  bank_ok 2407 3354 750 36333 429773036716032 3564217164630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_176 : Source env 2407 2599 := .oct rq_5_176 27901 27970 ⟨ok_5_176, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1810 : Request := ⟨⟨⟨2950, 4111, 900, 43327⟩, 778340368384000, 7909447957828⟩, 123, 5, 1, 642259, 145⟩
private theorem ok_5_1810 : P3_7_1.BankOK ⟨⟨2950, 4111, 900, 43327⟩, 778340368384000, 7909447957828⟩ :=
  bank_ok 2950 4111 900 43327 778340368384000 7909447957828 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1810 : Source env 2407 2599 := .oct rq_5_1810 33543 33647 ⟨ok_5_1810, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_2049 : Request := ⟨⟨⟨2664, 3708, 831, 42995⟩, 583038043947008, 5332319377568⟩, 136, 5, 1, 642259, 205⟩
private theorem ok_5_2049 : P3_7_1.BankOK ⟨⟨2664, 3708, 831, 42995⟩, 583038043947008, 5332319377568⟩ :=
  bank_ok 2664 3708 831 42995 583038043947008 5332319377568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2049 : Source env 2407 2599 := .oct rq_5_2049 33041 33110 ⟨ok_5_2049, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_208 : Request := ⟨⟨⟨2205, 3068, 691, 491000⟩, 331889402445824, 2509912385199⟩, 96, 5, 1, 642259, 65⟩
private theorem ok_5_208 : P3_7_1.BankOK ⟨⟨2205, 3068, 691, 491000⟩, 331889402445824, 2509912385199⟩ :=
  bank_ok 2205 3068 691 491000 331889402445824 2509912385199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_208 : Source env 2407 2599 := .rect rq_5_208 11374 ⟨ok_5_208, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2088 : Request := ⟨⟨⟨2956, 4114, 900, 491000⟩, 781888204570624, 7928043898652⟩, 93, 5, 1, 642259, 43⟩
private theorem ok_5_2088 : P3_7_1.BankOK ⟨⟨2956, 4114, 900, 491000⟩, 781888204570624, 7928043898652⟩ :=
  bank_ok 2956 4114 900 491000 781888204570624 7928043898652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2088 : Source env 2407 2599 := .rect rq_5_2088 13329 ⟨ok_5_2088, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2424, 2476, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2093 : Request := ⟨⟨⟨2815, 3917, 881, 491000⟩, 689559008968704, 6657814132531⟩, 122, 5, 1, 642259, 63⟩
private theorem ok_5_2093 : P3_7_1.BankOK ⟨⟨2815, 3917, 881, 491000⟩, 689559008968704, 6657814132531⟩ :=
  bank_ok 2815 3917 881 491000 689559008968704 6657814132531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2093 : Source env 2407 2599 := .rect rq_5_2093 14363 ⟨ok_5_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2414, 2443, 2550, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2171 : Request := ⟨⟨⟨2545, 3545, 781, 491000⟩, 502121356591104, 4396376768130⟩, 51, 5, 1, 642259, 30⟩
private theorem ok_5_2171 : P3_7_1.BankOK ⟨⟨2545, 3545, 781, 491000⟩, 502121356591104, 4396376768130⟩ :=
  bank_ok 2545 3545 781 491000 502121356591104 4396376768130 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2171 : Source env 2407 2599 := .rect rq_5_2171 10589 ⟨ok_5_2171, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2426, 2482, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2317 : Request := ⟨⟨⟨2342, 3262, 732, 491000⟩, 396833498857472, 3197901485155⟩, 93, 5, 1, 642259, 56⟩
private theorem ok_5_2317 : P3_7_1.BankOK ⟨⟨2342, 3262, 732, 491000⟩, 396833498857472, 3197901485155⟩ :=
  bank_ok 2342 3262 732 491000 396833498857472 3197901485155 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2317 : Source env 2407 2599 := .rect rq_5_2317 11423 ⟨ok_5_2317, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2422, 2466, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_232 : Request := ⟨⟨⟨2459, 3426, 776, 491000⟩, 462638411153408, 3918916273623⟩, 88, 5, 1, 642259, 49⟩
private theorem ok_5_232 : P3_7_1.BankOK ⟨⟨2459, 3426, 776, 491000⟩, 462638411153408, 3918916273623⟩ :=
  bank_ok 2459 3426 776 491000 462638411153408 3918916273623 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_232 : Source env 2407 2599 := .rect rq_5_232 11514 ⟨ok_5_232, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2535, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2474 : Request := ⟨⟨⟨2967, 4131, 900, 491000⟩, 788414654840832, 8033982979498⟩, 83, 5, 1, 642259, 39⟩
private theorem ok_5_2474 : P3_7_1.BankOK ⟨⟨2967, 4131, 900, 491000⟩, 788414654840832, 8033982979498⟩ :=
  bank_ok 2967 4131 900 491000 788414654840832 8033982979498 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2474 : Source env 2407 2599 := .rect rq_5_2474 13103 ⟨ok_5_2474, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2414, 2443, 2551, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2574 : Request := ⟨⟨⟨2911, 4053, 900, 491000⟩, 755486691426304, 7555733962577⟩, 165, 5, 1, 642259, 109⟩
private theorem ok_5_2574 : P3_7_1.BankOK ⟨⟨2911, 4053, 900, 491000⟩, 755486691426304, 7555733962577⟩ :=
  bank_ok 2911 4053 900 491000 755486691426304 7555733962577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2574 : Source env 2407 2599 := .rect rq_5_2574 18311 ⟨ok_5_2574, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2426, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2705 : Request := ⟨⟨⟨2970, 4140, 895, 38974⟩, 786855540817920, 8055390593432⟩, 91, 5, 1, 642259, 102⟩
private theorem ok_5_2705 : P3_7_1.BankOK ⟨⟨2970, 4140, 895, 38974⟩, 786855540817920, 8055390593432⟩ :=
  bank_ok 2970 4140 895 38974 786855540817920 8055390593432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2705 : Source env 2407 2599 := .oct rq_5_2705 30312 30312 ⟨ok_5_2705, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_2724 : Request := ⟨⟨⟨2392, 3331, 730, 491000⟩, 415199367790592, 3413617764128⟩, 127, 5, 1, 642259, 100⟩
private theorem ok_5_2724 : P3_7_1.BankOK ⟨⟨2392, 3331, 730, 491000⟩, 415199367790592, 3413617764128⟩ :=
  bank_ok 2392 3331 730 491000 415199367790592 3413617764128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2724 : Source env 2407 2599 := .rect rq_5_2724 14699 ⟨ok_5_2724, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2454, 2596, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3053 : Request := ⟨⟨⟨2836, 3947, 863, 38193⟩, 690242923266048, 6714786036576⟩, 99, 5, 1, 642259, 115⟩
private theorem ok_5_3053 : P3_7_1.BankOK ⟨⟨2836, 3947, 863, 38193⟩, 690242923266048, 6714786036576⟩ :=
  bank_ok 2836 3947 863 38193 690242923266048 6714786036576 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3053 : Source env 2407 2599 := .oct rq_5_3053 29572 29693 ⟨ok_5_3053, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_316 : Request := ⟨⟨⟨2697, 3753, 839, 491000⟩, 603712126976000, 5584994692283⟩, 89, 5, 1, 642259, 44⟩
private theorem ok_5_316 : P3_7_1.BankOK ⟨⟨2697, 3753, 839, 491000⟩, 603712126976000, 5584994692283⟩ :=
  bank_ok 2697 3753 839 491000 603712126976000 5584994692283 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_316 : Source env 2407 2599 := .rect rq_5_316 12187 ⟨ok_5_316, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2420, 2460, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3173 : Request := ⟨⟨⟨2762, 3847, 851, 36103⟩, 643688318894080, 6115292140569⟩, 82, 5, 1, 642259, 94⟩
private theorem ok_5_3173 : P3_7_1.BankOK ⟨⟨2762, 3847, 851, 36103⟩, 643688318894080, 6115292140569⟩ :=
  bank_ok 2762 3847 851 36103 643688318894080 6115292140569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3173 : Source env 2407 2599 := .oct rq_5_3173 28239 28239 ⟨ok_5_3173, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3277 : Request := ⟨⟨⟨2679, 3731, 843, 491000⟩, 596861554524160, 5500479113802⟩, 127, 5, 1, 642259, 74⟩
private theorem ok_5_3277 : P3_7_1.BankOK ⟨⟨2679, 3731, 843, 491000⟩, 596861554524160, 5500479113802⟩ :=
  bank_ok 2679 3731 843 491000 596861554524160 5500479113802 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3277 : Source env 2407 2599 := .rect rq_5_3277 14503 ⟨ok_5_3277, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2439, 2535, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3488 : Request := ⟨⟨⟨2395, 3334, 734, 33097⟩, 418097452810240, 3438114609201⟩, 96, 5, 1, 642259, 141⟩
private theorem ok_5_3488 : P3_7_1.BankOK ⟨⟨2395, 3334, 734, 33097⟩, 418097452810240, 3438114609201⟩ :=
  bank_ok 2395 3334 734 33097 418097452810240 3438114609201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3488 : Source env 2407 2599 := .oct rq_5_3488 25401 25481 ⟨ok_5_3488, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3515 : Request := ⟨⟨⟨2951, 4108, 900, 40375⟩, 778931083935744, 7890881712162⟩, 110, 5, 1, 642259, 124⟩
private theorem ok_5_3515 : P3_7_1.BankOK ⟨⟨2951, 4108, 900, 40375⟩, 778931083935744, 7890881712162⟩ :=
  bank_ok 2951 4108 900 40375 778931083935744 7890881712162 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3515 : Source env 2407 2599 := .oct rq_5_3515 31256 31256 ⟨ok_5_3515, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3608 : Request := ⟨⟨⟨2640, 3676, 821, 47506⟩, 566118976323584, 5136978111078⟩, 151, 5, 1, 642259, 270⟩
private theorem ok_5_3608 : P3_7_1.BankOK ⟨⟨2640, 3676, 821, 47506⟩, 566118976323584, 5136978111078⟩ :=
  bank_ok 2640 3676 821 47506 566118976323584 5136978111078 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3608 : Source env 2407 2599 := .oct rq_5_3608 36476 36476 ⟨ok_5_3608, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3663 : Request := ⟨⟨⟨2680, 3732, 845, 491000⟩, 598432084131840, 5515359066045⟩, 67, 5, 1, 642259, 34⟩
private theorem ok_5_3663 : P3_7_1.BankOK ⟨⟨2680, 3732, 845, 491000⟩, 598432084131840, 5515359066045⟩ :=
  bank_ok 2680 3732 845 491000 598432084131840 5515359066045 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3663 : Source env 2407 2599 := .rect rq_5_3663 11287 ⟨ok_5_3663, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2426, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3916 : Request := ⟨⟨⟨2659, 3702, 837, 33842⟩, 583755827249152, 5334271623575⟩, 46, 5, 1, 642259, 62⟩
private theorem ok_5_3916 : P3_7_1.BankOK ⟨⟨2659, 3702, 837, 33842⟩, 583755827249152, 5334271623575⟩ :=
  bank_ok 2659 3702 837 33842 583755827249152 5334271623575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3916 : Source env 2407 2599 := .oct rq_5_3916 26967 26967 ⟨ok_5_3916, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_4084 : Request := ⟨⟨⟨2958, 4121, 900, 42221⟩, 783072706166784, 7971550045063⟩, 113, 5, 1, 642259, 128⟩
private theorem ok_5_4084 : P3_7_1.BankOK ⟨⟨2958, 4121, 900, 42221⟩, 783072706166784, 7971550045063⟩ :=
  bank_ok 2958 4121 900 42221 783072706166784 7971550045063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4084 : Source env 2407 2599 := .oct rq_5_4084 32863 32863 ⟨ok_5_4084, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_4320 : Request := ⟨⟨⟨2880, 3998, 900, 36666⟩, 737577216245760, 7230409005092⟩, 45, 5, 1, 642259, 58⟩
private theorem ok_5_4320 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 36666⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 36666 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4320 : Source env 2407 2599 := .oct rq_5_4320 29297 29297 ⟨ok_5_4320, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_4707 : Request := ⟨⟨⟨2731, 3803, 838, 491000⟩, 620332591874048, 5822778957971⟩, 64, 5, 1, 642259, 33⟩
private theorem ok_5_4707 : P3_7_1.BankOK ⟨⟨2731, 3803, 838, 491000⟩, 620332591874048, 5822778957971⟩ :=
  bank_ok 2731 3803 838 491000 620332591874048 5822778957971 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4707 : Source env 2407 2599 := .rect rq_5_4707 11516 ⟨ok_5_4707, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2422, 2466, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5067 : Request := ⟨⟨⟨2916, 4057, 900, 491000⟩, 758396573712384, 7579775322151⟩, 149, 5, 1, 642259, 86⟩
private theorem ok_5_5067 : P3_7_1.BankOK ⟨⟨2916, 4057, 900, 491000⟩, 758396573712384, 7579775322151⟩ :=
  bank_ok 2916 4057 900 491000 758396573712384 7579775322151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5067 : Source env 2407 2599 := .rect rq_5_5067 16769 ⟨ok_5_5067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5212 : Request := ⟨⟨⟨2649, 3686, 804, 491000⟩, 561462526607360, 5098448180567⟩, 80, 5, 1, 642259, 42⟩
private theorem ok_5_5212 : P3_7_1.BankOK ⟨⟨2649, 3686, 804, 491000⟩, 561462526607360, 5098448180567⟩ :=
  bank_ok 2649 3686 804 491000 561462526607360 5098448180567 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5212 : Source env 2407 2599 := .rect rq_5_5212 11885 ⟨ok_5_5212, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2425, 2481, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5392 : Request := ⟨⟨⟨2967, 4133, 900, 491000⟩, 788414654840832, 8046509347337⟩, 76, 5, 1, 642259, 36⟩
private theorem ok_5_5392 : P3_7_1.BankOK ⟨⟨2967, 4133, 900, 491000⟩, 788414654840832, 8046509347337⟩ :=
  bank_ok 2967 4133 900 491000 788414654840832 8046509347337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5392 : Source env 2407 2599 := .rect rq_5_5392 12815 ⟨ok_5_5392, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2416, 2446, 2557, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5443 : Request := ⟨⟨⟨2859, 3980, 879, 491000⟩, 712714234101760, 6996544457228⟩, 87, 5, 1, 642259, 41⟩
private theorem ok_5_5443 : P3_7_1.BankOK ⟨⟨2859, 3980, 879, 491000⟩, 712714234101760, 6996544457228⟩ :=
  bank_ok 2859 3980 879 491000 712714234101760 6996544457228 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5443 : Source env 2407 2599 := .rect rq_5_5443 12709 ⟨ok_5_5443, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2429, 2496, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5539 : Request := ⟨⟨⟨2904, 4043, 892, 46557⟩, 746351146565632, 7443996097137⟩, 146, 5, 1, 642259, 201⟩
private theorem ok_5_5539 : P3_7_1.BankOK ⟨⟨2904, 4043, 892, 46557⟩, 746351146565632, 7443996097137⟩ :=
  bank_ok 2904 4043 892 46557 746351146565632 7443996097137 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5539 : Source env 2407 2599 := .oct rq_5_5539 35774 35851 ⟨ok_5_5539, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5806 : Request := ⟨⟨⟨2353, 3278, 748, 35276⟩, 407630686453760, 3303649678098⟩, 109, 5, 1, 642259, 174⟩
private theorem ok_5_5806 : P3_7_1.BankOK ⟨⟨2353, 3278, 748, 35276⟩, 407630686453760, 3303649678098⟩ :=
  bank_ok 2353 3278 748 35276 407630686453760 3303649678098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5806 : Source env 2407 2599 := .oct rq_5_5806 27116 27116 ⟨ok_5_5806, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5910 : Request := ⟨⟨⟨2099, 2925, 655, 491000⟩, 285403282145280, 2064677238424⟩, 46, 5, 1, 642259, 32⟩
private theorem ok_5_5910 : P3_7_1.BankOK ⟨⟨2099, 2925, 655, 491000⟩, 285403282145280, 2064677238424⟩ :=
  bank_ok 2099 2925 655 491000 285403282145280 2064677238424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5910 : Source env 2407 2599 := .rect rq_5_5910 8799 ⟨ok_5_5910, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2420, 2461, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5915 : Request := ⟨⟨⟨1877, 2614, 586, 22851⟩, 204212963901440, 1318521961983⟩, 42, 5, 1, 642259, 78⟩
private theorem ok_5_5915 : P3_7_1.BankOK ⟨⟨1877, 2614, 586, 22851⟩, 204212963901440, 1318521961983⟩ :=
  bank_ok 1877 2614 586 22851 204212963901440 1318521961983 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5915 : Source env 2407 2599 := .oct rq_5_5915 17844 17844 ⟨ok_5_5915, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2463, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5919 : Request := ⟨⟨⟨2397, 3340, 733, 29891⟩, 418446105378816, 3454407133400⟩, 49, 5, 1, 642259, 72⟩
private theorem ok_5_5919 : P3_7_1.BankOK ⟨⟨2397, 3340, 733, 29891⟩, 418446105378816, 3454407133400⟩ :=
  bank_ok 2397 3340 733 29891 418446105378816 3454407133400 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5919 : Source env 2407 2599 := .oct rq_5_5919 23520 23520 ⟨ok_5_5919, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5933 : Request := ⟨⟨⟨2778, 3867, 867, 33906⟩, 661342318493696, 6308942916944⟩, 53, 5, 1, 642259, 66⟩
private theorem ok_5_5933 : P3_7_1.BankOK ⟨⟨2778, 3867, 867, 33906⟩, 661342318493696, 6308942916944⟩ :=
  bank_ok 2778 3867 867 33906 661342318493696 6308942916944 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5933 : Source env 2407 2599 := .oct rq_5_5933 26720 26720 ⟨ok_5_5933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5947 : Request := ⟨⟨⟨1901, 2650, 589, 491000⟩, 210923565875200, 1383373535668⟩, 38, 5, 1, 642259, 31⟩
private theorem ok_5_5947 : P3_7_1.BankOK ⟨⟨1901, 2650, 589, 491000⟩, 210923565875200, 1383373535668⟩ :=
  bank_ok 1901 2650 589 491000 210923565875200 1383373535668 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5947 : Source env 2407 2599 := .rect rq_5_5947 7997 ⟨ok_5_5947, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2448, 2572, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5967 : Request := ⟨⟨⟨2197, 3058, 670, 491000⟩, 321587187023872, 2424808454322⟩, 98, 5, 1, 642259, 71⟩
private theorem ok_5_5967 : P3_7_1.BankOK ⟨⟨2197, 3058, 670, 491000⟩, 321587187023872, 2424808454322⟩ :=
  bank_ok 2197 3058 670 491000 321587187023872 2424808454322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5967 : Source env 2407 2599 := .rect rq_5_5967 11785 ⟨ok_5_5967, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2414, 2444, 2556, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5973 : Request := ⟨⟨⟨2940, 4094, 900, 491000⟩, 772446203412480, 7804631153572⟩, 154, 5, 1, 642259, 92⟩
private theorem ok_5_5973 : P3_7_1.BankOK ⟨⟨2940, 4094, 900, 491000⟩, 772446203412480, 7804631153572⟩ :=
  bank_ok 2940 4094 900 491000 772446203412480 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5973 : Source env 2407 2599 := .rect rq_5_5973 17295 ⟨ok_5_5973, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2411, 2425, 2477, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6046 : Request := ⟨⟨⟨2794, 3890, 897, 491000⟩, 687350201188352, 6602512100349⟩, 76, 5, 1, 642259, 37⟩
private theorem ok_5_6046 : P3_7_1.BankOK ⟨⟨2794, 3890, 897, 491000⟩, 687350201188352, 6602512100349⟩ :=
  bank_ok 2794 3890 897 491000 687350201188352 6602512100349 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6046 : Source env 2407 2599 := .rect rq_5_6046 11987 ⟨ok_5_6046, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2435, 2520, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6079 : Request := ⟨⟨⟨2929, 4076, 900, 43788⟩, 765989902090240, 7694683066018⟩, 127, 5, 1, 642259, 151⟩
private theorem ok_5_6079 : P3_7_1.BankOK ⟨⟨2929, 4076, 900, 43788⟩, 765989902090240, 7694683066018⟩ :=
  bank_ok 2929 4076 900 43788 765989902090240 7694683066018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6079 : Source env 2407 2599 := .oct rq_5_6079 33935 34036 ⟨ok_5_6079, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6152 : Request := ⟨⟨⟨2140, 2982, 685, 491000⟩, 308309538897920, 2274756952765⟩, 88, 5, 1, 642259, 61⟩
private theorem ok_5_6152 : P3_7_1.BankOK ⟨⟨2140, 2982, 685, 491000⟩, 308309538897920, 2274756952765⟩ :=
  bank_ok 2140 2982 685 491000 308309538897920 2274756952765 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6152 : Source env 2407 2599 := .rect rq_5_6152 10796 ⟨ok_5_6152, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2448, 2572, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6302 : Request := ⟨⟨⟨2872, 3988, 895, 39584⟩, 729908166787072, 7141355860632⟩, 31, 5, 1, 642259, 49⟩
private theorem ok_5_6302 : P3_7_1.BankOK ⟨⟨2872, 3988, 895, 39584⟩, 729908166787072, 7141355860632⟩ :=
  bank_ok 2872 3988 895 39584 729908166787072 7141355860632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6302 : Source env 2407 2599 := .oct rq_5_6302 31930 32357 ⟨ok_5_6302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6303 : Request := ⟨⟨⟨2844, 3952, 892, 491000⟩, 712241223565312, 6917687501233⟩, 43, 5, 1, 642259, 25⟩
private theorem ok_5_6303 : P3_7_1.BankOK ⟨⟨2844, 3952, 892, 491000⟩, 712241223565312, 6917687501233⟩ :=
  bank_ok 2844 3952 892 491000 712241223565312 6917687501233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6303 : Source env 2407 2599 := .rect rq_5_6303 11574 ⟨ok_5_6303, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6304 : Request := ⟨⟨⟨2876, 3992, 900, 37263⟩, 735282849644544, 7195506872586⟩, 32, 5, 1, 642259, 50⟩
private theorem ok_5_6304 : P3_7_1.BankOK ⟨⟨2876, 3992, 900, 37263⟩, 735282849644544, 7195506872586⟩ :=
  bank_ok 2876 3992 900 37263 735282849644544 7195506872586 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6304 : Source env 2407 2599 := .oct rq_5_6304 29955 29955 ⟨ok_5_6304, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6305 : Request := ⟨⟨⟨2878, 3995, 900, 37825⟩, 736429560561664, 7212943561582⟩, 34, 5, 1, 642259, 51⟩
private theorem ok_5_6305 : P3_7_1.BankOK ⟨⟨2878, 3995, 900, 37825⟩, 736429560561664, 7212943561582⟩ :=
  bank_ok 2878 3995 900 37825 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6305 : Source env 2407 2599 := .oct rq_5_6305 30279 30654 ⟨ok_5_6305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6306 : Request := ⟨⟨⟨2861, 3973, 894, 491000⟩, 723044945100800, 7049061803503⟩, 47, 5, 1, 642259, 26⟩
private theorem ok_5_6306 : P3_7_1.BankOK ⟨⟨2861, 3973, 894, 491000⟩, 723044945100800, 7049061803503⟩ :=
  bank_ok 2861 3973 894 491000 723044945100800 7049061803503 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6306 : Source env 2407 2599 := .rect rq_5_6306 11621 ⟨ok_5_6306, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6307 : Request := ⟨⟨⟨2860, 3970, 892, 36829⟩, 721254801735680, 7019713621015⟩, 35, 5, 1, 642259, 52⟩
private theorem ok_5_6307 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 36829⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 36829 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6307 : Source env 2407 2599 := .oct rq_5_6307 29556 29556 ⟨ok_5_6307, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6308 : Request := ⟨⟨⟨2879, 3993, 898, 37170⟩, 735763224330240, 7188892355727⟩, 37, 5, 1, 642259, 53⟩
private theorem ok_5_6308 : P3_7_1.BankOK ⟨⟨2879, 3993, 898, 37170⟩, 735763224330240, 7188892355727⟩ :=
  bank_ok 2879 3993 898 37170 735763224330240 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6308 : Source env 2407 2599 := .oct rq_5_6308 29659 30002 ⟨ok_5_6308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6309 : Request := ⟨⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩, 50, 5, 1, 642259, 27⟩
private theorem ok_5_6309 : P3_7_1.BankOK ⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩ :=
  bank_ok 2881 4001 899 491000 737530478592000 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6309 : Source env 2407 2599 := .rect rq_5_6309 11852 ⟨ok_5_6309, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2414, 2444, 2554, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6310 : Request := ⟨⟨⟨2862, 3970, 895, 35924⟩, 724224046006272, 7038031109592⟩, 38, 5, 1, 642259, 54⟩
private theorem ok_5_6310 : P3_7_1.BankOK ⟨⟨2862, 3970, 895, 35924⟩, 724224046006272, 7038031109592⟩ :=
  bank_ok 2862 3970 895 35924 724224046006272 7038031109592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6310 : Source env 2407 2599 := .oct rq_5_6310 28687 28687 ⟨ok_5_6310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6311 : Request := ⟨⟨⟨2889, 4010, 899, 36434⟩, 742128274636800, 7294259496340⟩, 40, 5, 1, 642259, 55⟩
private theorem ok_5_6311 : P3_7_1.BankOK ⟨⟨2889, 4010, 899, 36434⟩, 742128274636800, 7294259496340⟩ :=
  bank_ok 2889 4010 899 36434 742128274636800 7294259496340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6311 : Source env 2407 2599 := .oct rq_5_6311 28925 29240 ⟨ok_5_6311, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6312 : Request := ⟨⟨⟨2714, 3767, 850, 491000⟩, 618341277368320, 5709835511914⟩, 51, 5, 1, 642259, 28⟩
private theorem ok_5_6312 : P3_7_1.BankOK ⟨⟨2714, 3767, 850, 491000⟩, 618341277368320, 5709835511914⟩ :=
  bank_ok 2714 3767 850 491000 618341277368320 5709835511914 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6312 : Source env 2407 2599 := .rect rq_5_6312 11059 ⟨ok_5_6312, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6313 : Request := ⟨⟨⟨2880, 3998, 900, 37026⟩, 737577216245760, 7230409005092⟩, 42, 5, 1, 642259, 56⟩
private theorem ok_5_6313 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 37026⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 37026 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6313 : Source env 2407 2599 := .oct rq_5_6313 29669 29669 ⟨ok_5_6313, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_725 : Request := ⟨⟨⟨2366, 3298, 724, 30361⟩, 402633097216000, 3284774872818⟩, 58, 5, 1, 642259, 82⟩
private theorem ok_5_725 : P3_7_1.BankOK ⟨⟨2366, 3298, 724, 30361⟩, 402633097216000, 3284774872818⟩ :=
  bank_ok 2366 3298 724 30361 402633097216000 3284774872818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_725 : Source env 2407 2599 := .oct rq_5_725 23849 23849 ⟨ok_5_725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_836 : Request := ⟨⟨⟨2332, 3245, 734, 36578⟩, 393856712704000, 3151184620261⟩, 113, 5, 1, 642259, 187⟩
private theorem ok_5_836 : P3_7_1.BankOK ⟨⟨2332, 3245, 734, 36578⟩, 393856712704000, 3151184620261⟩ :=
  bank_ok 2332 3245 734 36578 393856712704000 3151184620261 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_836 : Source env 2407 2599 := .oct rq_5_836 28165 28230 ⟨ok_5_836, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_991141 : Request := ⟨⟨⟨2893, 4017, 900, 35823⟩, 745060006887424, 7341692793611⟩, 95, 2, 1, 256903, 114⟩
private theorem ok_2_991141 : P3_7_1.BankOK ⟨⟨2893, 4017, 900, 35823⟩, 745060006887424, 7341692793611⟩ :=
  bank_ok 2893 4017 900 35823 745060006887424 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_991141 : Source env 2407 2599 := .oct rq_2_991141 27823 27823 ⟨ok_2_991141, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_99971 : Request := ⟨⟨⟨2889, 4011, 900, 35295⟩, 742753358315520, 7306425461478⟩, 83, 3, 1, 385355, 97⟩
private theorem ok_3_99971 : P3_7_1.BankOK ⟨⟨2889, 4011, 900, 35295⟩, 742753358315520, 7306425461478⟩ :=
  bank_ok 2889 4011 900 35295 742753358315520 7306425461478 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_99971 : Source env 2407 2599 := .oct rq_3_99971 27509 27635 ⟨ok_3_99971, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_99601 : Request := ⟨⟨⟨2875, 3991, 900, 33177⟩, 734709848473600, 7189701028608⟩, 40, 4, 1, 513807, 60⟩
private theorem ok_4_99601 : P3_7_1.BankOK ⟨⟨2875, 3991, 900, 33177⟩, 734709848473600, 7189701028608⟩ :=
  bank_ok 2875 3991 900 33177 734709848473600 7189701028608 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_99601 : Source env 2407 2599 := .oct rq_4_99601 26317 26317 ⟨ok_4_99601, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_991121 : Request := ⟨⟨⟨2891, 4014, 900, 35146⟩, 743906210217984, 7324044673252⟩, 93, 2, 1, 256903, 112⟩
private theorem ok_2_991121 : P3_7_1.BankOK ⟨⟨2891, 4014, 900, 35146⟩, 743906210217984, 7324044673252⟩ :=
  bank_ok 2891 4014 900 35146 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_991121 : Source env 2407 2599 := .oct rq_2_991121 27240 27240 ⟨ok_2_991121, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_991101 : Request := ⟨⟨⟨2893, 4017, 900, 35963⟩, 745060006887424, 7341692793611⟩, 92, 2, 1, 256903, 110⟩
private theorem ok_2_991101 : P3_7_1.BankOK ⟨⟨2893, 4017, 900, 35963⟩, 745060006887424, 7341692793611⟩ :=
  bank_ok 2893 4017 900 35963 745060006887424 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_991101 : Source env 2407 2599 := .oct rq_2_991101 28042 28042 ⟨ok_2_991101, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_99591 : Request := ⟨⟨⟨2880, 3998, 900, 34648⟩, 737577216245760, 7230409005092⟩, 39, 4, 1, 513807, 59⟩
private theorem ok_4_99591 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 34648⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 34648 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_99591 : Source env 2407 2599 := .oct rq_4_99591 27619 27856 ⟨ok_4_99591, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_99501 : Request := ⟨⟨⟨2876, 3992, 900, 37263⟩, 735282849644544, 7195506872586⟩, 32, 5, 1, 642259, 50⟩
private theorem ok_5_99501 : P3_7_1.BankOK ⟨⟨2876, 3992, 900, 37263⟩, 735282849644544, 7195506872586⟩ :=
  bank_ok 2876 3992 900 37263 735282849644544 7195506872586 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_99501 : Source env 2407 2599 := .oct rq_5_99501 29955 29955 ⟨ok_5_99501, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_99500 : Request := ⟨⟨⟨2844, 3952, 892, 491000⟩, 712241223565312, 6917687501233⟩, 43, 5, 1, 642259, 25⟩
private theorem ok_5_99500 : P3_7_1.BankOK ⟨⟨2844, 3952, 892, 491000⟩, 712241223565312, 6917687501233⟩ :=
  bank_ok 2844 3952 892 491000 712241223565312 6917687501233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_99500 : Source env 2407 2599 := .rect rq_5_99500 11574 ⟨ok_5_99500, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_99571 : Request := ⟨⟨⟨2878, 3995, 900, 35798⟩, 736429560561664, 7212943561582⟩, 43, 5, 1, 642259, 57⟩
private theorem ok_5_99571 : P3_7_1.BankOK ⟨⟨2878, 3995, 900, 35798⟩, 736429560561664, 7212943561582⟩ :=
  bank_ok 2878 3995 900 35798 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_99571 : Source env 2407 2599 := .oct rq_5_99571 28339 28630 ⟨ok_5_99571, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2410, 2421, 2462, 2599], Oct86.cover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
