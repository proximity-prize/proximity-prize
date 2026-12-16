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
abbrev target : ℕ := 274767500000000000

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
    Done env 2404 2599 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def rq_2_250 : Request := ⟨⟨⟨2906, 4048, 900, 393080⟩, 752582713933824, 7525755318442⟩, 55, 2, 1, 256943, 30⟩
private theorem ok_2_250 : P3_7_1.BankOK ⟨⟨2906, 4048, 900, 393080⟩, 752582713933824, 7525755318442⟩ :=
  bank_ok 2906 4048 900 393080 752582713933824 7525755318442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_250 : Source env 2404 2599 := .rect rq_2_250 10119 ⟨ok_2_250, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2430, 2505, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_3221 : Request := ⟨⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩, 37, 2, 1, 256943, 60⟩
private theorem ok_2_3221 : P3_7_1.BankOK ⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩ :=
  bank_ok 2882 4018 900 33000 738725816696832 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_3221 : Source env 2404 2599 := .oct rq_2_3221 26400 26400 ⟨ok_2_3221, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2434, 2520, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_358 : Request := ⟨⟨⟨2788, 3881, 875, 338924⟩, 671340263112704, 6428493526596⟩, 59, 2, 1, 256943, 32⟩
private theorem ok_2_358 : P3_7_1.BankOK ⟨⟨2788, 3881, 875, 338924⟩, 671340263112704, 6428493526596⟩ :=
  bank_ok 2788 3881 875 338924 671340263112704 6428493526596 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_358 : Source env 2404 2599 := .rect rq_2_358 11029 ⟨ok_2_358, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2430, 2505, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_41 : Request := ⟨⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩, 84, 2, 1, 256943, 46⟩
private theorem ok_2_41 : P3_7_1.BankOK ⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩ :=
  bank_ok 2535 3529 768 386123 491408023617536 4276565912194 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_41 : Source env 2404 2599 := .rect rq_2_41 10214 ⟨ok_2_41, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2473, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4186 : Request := ⟨⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩, 70, 2, 1, 256943, 37⟩
private theorem ok_2_4186 : P3_7_1.BankOK ⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩ :=
  bank_ok 2662 3707 847 274601 590506813816832 5407078592496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4186 : Source env 2404 2599 := .rect rq_2_4186 10892 ⟨ok_2_4186, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4725 : Request := ⟨⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩, 55, 2, 1, 256943, 74⟩
private theorem ok_2_4725 : P3_7_1.BankOK ⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩ :=
  bank_ok 2736 3813 833 35000 620052709900288 5844921446766 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4725 : Source env 2404 2599 := .oct rq_2_4725 28700 28700 ⟨ok_2_4725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2490, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_496 : Request := ⟨⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩, 76, 2, 1, 256943, 38⟩
private theorem ok_2_496 : P3_7_1.BankOK ⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩ :=
  bank_ok 2721 3788 841 393377 616927288885248 5765147773883 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_496 : Source env 2404 2599 := .rect rq_2_496 10416 ⟨ok_2_496, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2407, 2418, 2457, 2597, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_594 : Request := ⟨⟨⟨2763, 3847, 869, 290169⟩, 654503489044480, 6215527910523⟩, 44, 2, 1, 256943, 28⟩
private theorem ok_2_594 : P3_7_1.BankOK ⟨⟨2763, 3847, 869, 290169⟩, 654503489044480, 6215527910523⟩ :=
  bank_ok 2763 3847 869 290169 654503489044480 6215527910523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_594 : Source env 2404 2599 := .rect rq_2_594 8612 ⟨ok_2_594, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2456, 2595, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_811 : Request := ⟨⟨⟨2939, 4093, 900, 34000⟩, 771858085969920, 7798495059757⟩, 28, 2, 1, 256943, 56⟩
private theorem ok_2_811 : P3_7_1.BankOK ⟨⟨2939, 4093, 900, 34000⟩, 771858085969920, 7798495059757⟩ :=
  bank_ok 2939 4093 900 34000 771858085969920 7798495059757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_811 : Source env 2404 2599 := .oct rq_2_811 27880 27880 ⟨ok_2_811, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2524, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_2_87 : Request := ⟨⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩, 74, 2, 1, 256943, 90⟩
private theorem ok_2_87 : P3_7_1.BankOK ⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩ :=
  bank_ok 2636 3674 816 33000 561593613549568 5103698746767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_87 : Source env 2404 2599 := .oct rq_2_87 26400 26400 ⟨ok_2_87, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2405, 2413, 2441, 2541, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_1659 : Request := ⟨⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩, 66, 3, 1, 385415, 35⟩
private theorem ok_3_1659 : P3_7_1.BankOK ⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩ :=
  bank_ok 2638 3676 822 380316 565679521529856 5141837400652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1659 : Source env 2404 2599 := .rect rq_3_1659 12215 ⟨ok_3_1659, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2430, 2505, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1719 : Request := ⟨⟨⟨2833, 3945, 900, 385132⟩, 710857080438784, 6926067436607⟩, 51, 3, 1, 385415, 28⟩
private theorem ok_3_1719 : P3_7_1.BankOK ⟨⟨2833, 3945, 900, 385132⟩, 710857080438784, 6926067436607⟩ :=
  bank_ok 2833 3945 900 385132 710857080438784 6926067436607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1719 : Source env 2404 2599 := .rect rq_3_1719 10251 ⟨ok_3_1719, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2158 : Request := ⟨⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩, 89, 3, 1, 385415, 40⟩
private theorem ok_3_2158 : P3_7_1.BankOK ⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩ :=
  bank_ok 2869 3996 900 390308 731276801474560 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2158 : Source env 2404 2599 := .rect rq_3_2158 12320 ⟨ok_3_2158, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_345 : Request := ⟨⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩, 72, 3, 1, 385415, 79⟩
private theorem ok_3_345 : P3_7_1.BankOK ⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩ :=
  bank_ok 2945 4102 900 36000 775390333501440 7853838208996 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_345 : Source env 2404 2599 := .oct rq_3_345 28800 28800 ⟨ok_3_345, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2491, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4045 : Request := ⟨⟨⟨2155, 3002, 678, 28000⟩, 310760333377536, 2305863430140⟩, 33, 3, 1, 385415, 62⟩
private theorem ok_3_4045 : P3_7_1.BankOK ⟨⟨2155, 3002, 678, 28000⟩, 310760333377536, 2305863430140⟩ :=
  bank_ok 2155 3002 678 28000 310760333377536 2305863430140 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4045 : Source env 2404 2599 := .oct rq_3_4045 22960 22960 ⟨ok_3_4045, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2471, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4305 : Request := ⟨⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩, 56, 3, 1, 385415, 68⟩
private theorem ok_3_4305 : P3_7_1.BankOK ⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩ :=
  bank_ok 2952 4110 899 38000 778863575040000 7896416413840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4305 : Source env 2404 2599 := .oct rq_3_4305 31160 31160 ⟨ok_3_4305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2525, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_4400 : Request := ⟨⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩, 56, 3, 1, 385415, 31⟩
private theorem ok_3_4400 : P3_7_1.BankOK ⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩ :=
  bank_ok 2639 3673 838 333246 574471389839360 5205600473191 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4400 : Source env 2404 2599 := .rect rq_3_4400 8698 ⟨ok_3_4400, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2431, 2510, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4517 : Request := ⟨⟨⟨2843, 3962, 877, 37000⟩, 702596832034816, 6882956492369⟩, 34, 3, 1, 385415, 56⟩
private theorem ok_3_4517 : P3_7_1.BankOK ⟨⟨2843, 3962, 877, 37000⟩, 702596832034816, 6882956492369⟩ :=
  bank_ok 2843 3962 877 37000 702596832034816 6882956492369 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4517 : Source env 2404 2599 := .oct rq_3_4517 30340 30340 ⟨ok_3_4517, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2430, 2505, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_3_692 : Request := ⟨⟨⟨2454, 3421, 768, 31000⟩, 456938164060160, 3869285728300⟩, 37, 3, 1, 385415, 61⟩
private theorem ok_3_692 : P3_7_1.BankOK ⟨⟨2454, 3421, 768, 31000⟩, 456938164060160, 3869285728300⟩ :=
  bank_ok 2454 3421 768 31000 456938164060160 3869285728300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_692 : Source env 2404 2599 := .oct rq_3_692 25420 25420 ⟨ok_3_692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2430, 2505, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1005 : Request := ⟨⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩, 112, 4, 1, 513887, 181⟩
private theorem ok_4_1005 : P3_7_1.BankOK ⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩ :=
  bank_ok 2246 3125 685 39000 343593417703424 2645210757486 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1005 : Source env 2404 2599 := .oct rq_4_1005 31200 31200 ⟨ok_4_1005, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2491, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1117 : Request := ⟨⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩, 54, 4, 1, 513887, 72⟩
private theorem ok_4_1117 : P3_7_1.BankOK ⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩ :=
  bank_ok 2415 3362 751 27000 433417611116544 3595390627924 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1117 : Source env 2404 2599 := .oct rq_4_1117 21060 21060 ⟨ok_4_1117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2473, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1136 : Request := ⟨⟨⟨2353, 3274, 721, 46000⟩, 396445417472000, 3198090425384⟩, 140, 4, 1, 513887, 269⟩
private theorem ok_4_1136 : P3_7_1.BankOK ⟨⟨2353, 3274, 721, 46000⟩, 396445417472000, 3198090425384⟩ :=
  bank_ok 2353 3274 721 46000 396445417472000 3198090425384 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1136 : Source env 2404 2599 := .oct rq_4_1136 35880 35880 ⟨ok_4_1136, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2440, 2545, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1149 : Request := ⟨⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩, 128, 4, 1, 513887, 61⟩
private theorem ok_4_1149 : P3_7_1.BankOK ⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩ :=
  bank_ok 2890 4023 900 383142 743329666170880 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1149 : Source env 2404 2599 := .rect rq_4_1149 17025 ⟨ok_4_1149, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1336 : Request := ⟨⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩, 120, 4, 1, 513887, 149⟩
private theorem ok_4_1336 : P3_7_1.BankOK ⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩ :=
  bank_ok 2595 3615 820 41000 544212315013120 4862778886494 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1336 : Source env 2404 2599 := .oct rq_4_1336 32800 32800 ⟨ok_4_1336, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2471, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1405 : Request := ⟨⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩, 141, 4, 1, 513887, 72⟩
private theorem ok_4_1405 : P3_7_1.BankOK ⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩ :=
  bank_ok 2891 4028 900 269173 743906210217984 7406650290402 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1405 : Source env 2404 2599 := .rect rq_4_1405 12985 ⟨ok_4_1405, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2407, 2418, 2457, 2596, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1475 : Request := ⟨⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩, 104, 4, 1, 513887, 47⟩
private theorem ok_4_1475 : P3_7_1.BankOK ⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩ :=
  bank_ok 2916 4058 900 341245 758396573712384 7585793786812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1475 : Source env 2404 2599 := .rect rq_4_1475 10151 ⟨ok_4_1475, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2527, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1480 : Request := ⟨⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩, 131, 4, 1, 513887, 159⟩
private theorem ok_4_1480 : P3_7_1.BankOK ⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩ :=
  bank_ok 2810 3914 864 39000 676751478620160 6541605562582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1480 : Source env 2404 2599 := .oct rq_4_1480 29640 29640 ⟨ok_4_1480, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2456, 2596, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1627 : Request := ⟨⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩, 88, 4, 1, 513887, 94⟩
private theorem ok_4_1627 : P3_7_1.BankOK ⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩ :=
  bank_ok 2762 3846 877 33000 658515087327232 6254608082651 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1627 : Source env 2404 2599 := .oct rq_4_1627 25740 25740 ⟨ok_4_1627, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1755 : Request := ⟨⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩, 134, 4, 1, 513887, 169⟩
private theorem ok_4_1755 : P3_7_1.BankOK ⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩ :=
  bank_ok 2838 3954 862 39000 690723551707136 6747098214059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1755 : Source env 2404 2599 := .oct rq_4_1755 29640 29640 ⟨ok_4_1755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2458, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_1870 : Request := ⟨⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩, 118, 4, 1, 513887, 70⟩
private theorem ok_4_1870 : P3_7_1.BankOK ⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩ :=
  bank_ok 2480 3453 786 192509 476129048920064 4059407945671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1870 : Source env 2404 2599 := .rect rq_4_1870 11628 ⟨ok_4_1870, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1962 : Request := ⟨⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩, 57, 4, 1, 513887, 70⟩
private theorem ok_4_1962 : P3_7_1.BankOK ⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩ :=
  bank_ok 2573 3586 808 31000 528005053808640 4684330930551 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1962 : Source env 2404 2599 := .oct rq_4_1962 24800 24800 ⟨ok_4_1962, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2425, 2486, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_2061 : Request := ⟨⟨⟨2966, 4130, 900, 44000⟩, 787820160221184, 8027724772252⟩, 92, 4, 1, 513887, 92⟩
private theorem ok_4_2061 : P3_7_1.BankOK ⟨⟨2966, 4130, 900, 44000⟩, 787820160221184, 8027724772252⟩ :=
  bank_ok 2966 4130 900 44000 787820160221184 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2061 : Source env 2404 2599 := .oct rq_4_2061 36080 36080 ⟨ok_4_2061, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2422, 2475, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_2093 : Request := ⟨⟨⟨2675, 3726, 815, 179074⟩, 579829875343360, 5334860065986⟩, 132, 4, 1, 513887, 80⟩
private theorem ok_4_2093 : P3_7_1.BankOK ⟨⟨2675, 3726, 815, 179074⟩, 579829875343360, 5334860065986⟩ :=
  bank_ok 2675 3726 815 179074 579829875343360 5334860065986 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2093 : Source env 2404 2599 := .rect rq_4_2093 12778 ⟨ok_4_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2440, 2545, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2386 : Request := ⟨⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩, 73, 4, 1, 513887, 77⟩
private theorem ok_4_2386 : P3_7_1.BankOK ⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩ :=
  bank_ok 2894 4029 900 33000 745637259509760 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2386 : Source env 2404 2599 := .oct rq_4_2386 25740 25740 ⟨ok_4_2386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2490, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_3418 : Request := ⟨⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩, 159, 4, 1, 513887, 257⟩
private theorem ok_4_3418 : P3_7_1.BankOK ⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩ :=
  bank_ok 2761 3846 841 45000 637419420909568 6054224845258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3418 : Source env 2404 2599 := .oct rq_4_3418 34200 34200 ⟨ok_4_3418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2490, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_3629 : Request := ⟨⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩, 131, 4, 1, 513887, 78⟩
private theorem ok_4_3629 : P3_7_1.BankOK ⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩ :=
  bank_ok 2655 3695 805 269056 564845889454080 5143603823300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3629 : Source env 2404 2599 := .rect rq_4_3629 15858 ⟨ok_4_3629, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2526, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_3749 : Request := ⟨⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩, 112, 4, 1, 513887, 173⟩
private theorem ok_4_3749 : P3_7_1.BankOK ⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩ :=
  bank_ok 2336 3253 717 33000 388417536655360 3118989295038 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3749 : Source env 2404 2599 := .oct rq_4_3749 25080 25080 ⟨ok_4_3749, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2457, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_3833 : Request := ⟨⟨⟨2739, 3815, 838, 237573⟩, 624408498012160, 5882140855855⟩, 170, 4, 1, 513887, 134⟩
private theorem ok_4_3833 : P3_7_1.BankOK ⟨⟨2739, 3815, 838, 237573⟩, 624408498012160, 5882140855855⟩ :=
  bank_ok 2739 3815 838 237573 624408498012160 5882140855855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3833 : Source env 2404 2599 := .rect rq_4_3833 16402 ⟨ok_4_3833, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2440, 2544, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4242 : Request := ⟨⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩, 67, 4, 1, 513887, 41⟩
private theorem ok_4_4242 : P3_7_1.BankOK ⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩ :=
  bank_ok 2124 2958 670 318357 298140252241920 2178594767372 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4242 : Source env 2404 2599 := .rect rq_4_4242 8105 ⟨ok_4_4242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2413, 2449, 2579, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4275 : Request := ⟨⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩, 75, 4, 1, 513887, 144⟩
private theorem ok_4_4275 : P3_7_1.BankOK ⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩ :=
  bank_ok 1762 2449 537 29000 165900282232832 998732697627 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4275 : Source env 2404 2599 := .oct rq_4_4275 23200 23200 ⟨ok_4_4275, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2431, 2512, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_4310 : Request := ⟨⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩, 80, 4, 1, 513887, 36⟩
private theorem ok_4_4310 : P3_7_1.BankOK ⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩ :=
  bank_ok 2890 4029 883 372278 732655122907136 7303450408185 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4310 : Source env 2404 2599 := .rect rq_4_4310 12009 ⟨ok_4_4310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4346 : Request := ⟨⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩, 165, 4, 1, 513887, 127⟩
private theorem ok_4_4346 : P3_7_1.BankOK ⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩ :=
  bank_ok 2705 3762 843 167836 609925454626816 5649079671086 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4346 : Source env 2404 2599 := .rect rq_4_4346 15655 ⟨ok_4_4346, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2412, 2444, 2558, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4418 : Request := ⟨⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩, 146, 4, 1, 513887, 89⟩
private theorem ok_4_4418 : P3_7_1.BankOK ⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩ :=
  bank_ok 2707 3771 871 255646 626199405527040 5838779305157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4418 : Source env 2404 2599 := .rect rq_4_4418 15689 ⟨ok_4_4418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4526 : Request := ⟨⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩, 109, 4, 1, 513887, 123⟩
private theorem ok_4_4526 : P3_7_1.BankOK ⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩ :=
  bank_ok 2680 3735 834 39000 592529531863040 5473700144587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4526 : Source env 2404 2599 := .oct rq_4_4526 30420 30420 ⟨ok_4_4526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2416, 2452, 2580, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_5374 : Request := ⟨⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩, 77, 4, 1, 513887, 38⟩
private theorem ok_4_5374 : P3_7_1.BankOK ⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩ :=
  bank_ok 2700 3761 844 162606 607946780180480 5649441748604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5374 : Source env 2404 2599 := .rect rq_4_5374 12265 ⟨ok_4_5374, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2440, 2543, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5692 : Request := ⟨⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩, 63, 4, 1, 513887, 34⟩
private theorem ok_4_5692 : P3_7_1.BankOK ⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩ :=
  bank_ok 2424 3379 766 290649 443632820420608 3710802393236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5692 : Source env 2404 2599 := .rect rq_4_5692 10225 ⟨ok_4_5692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5866 : Request := ⟨⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩, 114, 4, 1, 513887, 133⟩
private theorem ok_4_5866 : P3_7_1.BankOK ⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩ :=
  bank_ok 2657 3699 823 44000 575379305660416 5251136112303 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5866 : Source env 2404 2599 := .oct rq_4_5866 35200 35200 ⟨ok_4_5866, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2439, 2540, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6031 : Request := ⟨⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩, 149, 4, 1, 513887, 84⟩
private theorem ok_4_6031 : P3_7_1.BankOK ⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩ :=
  bank_ok 2938 4087 900 177634 771270204719104 7761747413456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6031 : Source env 2404 2599 := .rect rq_4_6031 13441 ⟨ok_4_6031, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2525, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6107 : Request := ⟨⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩, 42, 4, 1, 513887, 55⟩
private theorem ok_4_6107 : P3_7_1.BankOK ⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩ :=
  bank_ok 2888 4006 900 36582 742177286651904 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6107 : Source env 2404 2599 := .oct rq_4_6107 29997 29997 ⟨ok_4_6107, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2430, 2505, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6108 : Request := ⟨⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩, 58, 4, 1, 513887, 28⟩
private theorem ok_4_6108 : P3_7_1.BankOK ⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩ :=
  bank_ok 2863 3974 893 491000 723565095157760 7048653129790 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6108 : Source env 2404 2599 := .rect rq_4_6108 10742 ⟨ok_4_6108, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6109 : Request := ⟨⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩, 44, 4, 1, 513887, 56⟩
private theorem ok_4_6109 : P3_7_1.BankOK ⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩ :=
  bank_ok 2873 3988 899 35580 732947782041600 7166117956990 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6109 : Source env 2404 2599 := .oct rq_4_6109 28464 28464 ⟨ok_4_6109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2416, 2452, 2580, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6110 : Request := ⟨⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩, 46, 4, 1, 513887, 57⟩
private theorem ok_4_6110 : P3_7_1.BankOK ⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩ :=
  bank_ok 2871 3985 896 36146 729955563470848 7130242308148 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6110 : Source env 2404 2599 := .oct rq_4_6110 28916 28916 ⟨ok_4_6110, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6111 : Request := ⟨⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩, 62, 4, 1, 513887, 29⟩
private theorem ok_4_6111 : P3_7_1.BankOK ⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩ :=
  bank_ok 2872 3987 897 491000 731142651379712 7147964036247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6111 : Source env 2404 2599 := .rect rq_4_6111 10783 ⟨ok_4_6111, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6112 : Request := ⟨⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩, 48, 4, 1, 513887, 58⟩
private theorem ok_4_6112 : P3_7_1.BankOK ⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩ :=
  bank_ok 2883 4001 899 36222 738678512025600 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6112 : Source env 2404 2599 := .oct rq_4_6112 28977 28977 ⟨ok_4_6112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2457, 2596, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6113 : Request := ⟨⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩, 49, 4, 1, 513887, 59⟩
private theorem ok_4_6113 : P3_7_1.BankOK ⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩ :=
  bank_ok 2882 3997 898 36808 737482654089216 7212118847807 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6113 : Source env 2404 2599 := .oct rq_4_6113 30182 30182 ⟨ok_4_6113, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2431, 2509, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6114 : Request := ⟨⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩, 65, 4, 1, 513887, 30⟩
private theorem ok_4_6114 : P3_7_1.BankOK ⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩ :=
  bank_ok 2861 3967 893 491000 722432683409408 7008731334800 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6114 : Source env 2404 2599 := .rect rq_4_6114 10837 ⟨ok_4_6114, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2425, 2486, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6115 : Request := ⟨⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩, 51, 4, 1, 513887, 60⟩
private theorem ok_4_6115 : P3_7_1.BankOK ⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩ :=
  bank_ok 2872 3986 895 36090 729908166787072 7129824657368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6115 : Source env 2404 2599 := .oct rq_4_6115 28872 28872 ⟨ok_4_6115, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2405, 2412, 2437, 2526, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6116 : Request := ⟨⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩, 52, 4, 1, 513887, 61⟩
private theorem ok_4_6116 : P3_7_1.BankOK ⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩ :=
  bank_ok 2891 4015 900 35118 743906210217984 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6116 : Source env 2404 2599 := .oct rq_4_6116 28094 28094 ⟨ok_4_6116, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2524, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_6117 : Request := ⟨⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩, 69, 4, 1, 513887, 31⟩
private theorem ok_4_6117 : P3_7_1.BankOK ⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩ :=
  bank_ok 2877 3989 900 491000 735856087007232 7178098913777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6117 : Source env 2404 2599 := .rect rq_4_6117 10965 ⟨ok_4_6117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2456, 2595, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6118 : Request := ⟨⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩, 54, 4, 1, 513887, 62⟩
private theorem ok_4_6118 : P3_7_1.BankOK ⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩ :=
  bank_ok 2870 3982 894 35973 728152832737280 7100634982783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6118 : Source env 2404 2599 := .oct rq_4_6118 28778 28778 ⟨ok_4_6118, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2471, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_615 : Request := ⟨⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩, 74, 4, 1, 513887, 35⟩
private theorem ok_4_615 : P3_7_1.BankOK ⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩ :=
  bank_ok 2672 3719 835 432268 589106920292352 5403553230244 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_615 : Source env 2404 2599 := .rect rq_4_615 10197 ⟨ok_4_615, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_741 : Request := ⟨⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩, 128, 4, 1, 513887, 152⟩
private theorem ok_4_741 : P3_7_1.BankOK ⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩ :=
  bank_ok 2828 3935 865 39000 687099766636544 6661280092387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_741 : Source env 2404 2599 := .oct rq_4_741 29640 29640 ⟨ok_4_741, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2422, 2476, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_4_911 : Request := ⟨⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩, 57, 4, 1, 513887, 67⟩
private theorem ok_4_911 : P3_7_1.BankOK ⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩ :=
  bank_ok 2720 3789 843 36000 617530354302976 5780713318736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_911 : Source env 2404 2599 := .oct rq_4_911 28800 28800 ⟨ok_4_911, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2524, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1062 : Request := ⟨⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩, 80, 5, 1, 642359, 35⟩
private theorem ok_5_1062 : P3_7_1.BankOK ⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩ :=
  bank_ok 2956 4120 900 234131 781888204570624 7965324963082 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1062 : Source env 2404 2599 := .rect rq_5_1062 11208 ⟨ok_5_1062, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2430, 2505, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1413 : Request := ⟨⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩, 86, 5, 1, 642359, 48⟩
private theorem ok_5_1413 : P3_7_1.BankOK ⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩ :=
  bank_ok 2374 3304 722 167306 404834929344512 3296942877870 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1413 : Source env 2404 2599 := .rect rq_5_1413 10771 ⟨ok_5_1413, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2457, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1471 : Request := ⟨⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩, 84, 5, 1, 642359, 47⟩
private theorem ok_5_1471 : P3_7_1.BankOK ⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩ :=
  bank_ok 2286 3182 723 167692 372375348051968 2923847231903 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1471 : Source env 2404 2599 := .rect rq_5_1471 10221 ⟨ok_5_1471, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1575 : Request := ⟨⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩, 138, 5, 1, 642359, 182⟩
private theorem ok_5_1575 : P3_7_1.BankOK ⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩ :=
  bank_ok 2647 3684 837 45000 577864098906112 5251147258142 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1575 : Source env 2404 2599 := .oct rq_5_1575 35100 35100 ⟨ok_5_1575, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2439, 2539, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1685 : Request := ⟨⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩, 156, 5, 1, 642359, 290⟩
private theorem ok_5_1685 : P3_7_1.BankOK ⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩ :=
  bank_ok 2529 3516 770 55000 489776785653760 4234633782798 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1685 : Source env 2404 2599 := .oct rq_5_1685 44000 44000 ⟨ok_5_1685, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2431, 2510, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_176 : Request := ⟨⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩, 119, 5, 1, 642359, 175⟩
private theorem ok_5_176 : P3_7_1.BankOK ⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩ :=
  bank_ok 2407 3354 750 35000 429773036716032 3564217164630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_176 : Source env 2404 2599 := .oct rq_5_176 26600 26600 ⟨ok_5_176, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2439, 2540, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_1810 : Request := ⟨⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩, 133, 5, 1, 642359, 145⟩
private theorem ok_5_1810 : P3_7_1.BankOK ⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩ :=
  bank_ok 2950 4111 900 44000 778340368384000 7909447957828 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1810 : Source env 2404 2599 := .oct rq_5_1810 34320 34320 ⟨ok_5_1810, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2440, 2544, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_2006 : Request := ⟨⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩, 191, 5, 1, 642359, 163⟩
private theorem ok_5_2006 : P3_7_1.BankOK ⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩ :=
  bank_ok 2956 4112 882 230104 769950302863360 7791928746712 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2006 : Source env 2404 2599 := .rect rq_5_2006 21573 ⟨ok_5_2006, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2528, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2049 : Request := ⟨⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩, 144, 5, 1, 642359, 205⟩
private theorem ok_5_2049 : P3_7_1.BankOK ⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩ :=
  bank_ok 2664 3708 831 41000 583038043947008 5332319377568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2049 : Source env 2404 2599 := .oct rq_5_2049 31160 31160 ⟨ok_5_2049, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2471, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_208 : Request := ⟨⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩, 102, 5, 1, 642359, 65⟩
private theorem ok_5_208 : P3_7_1.BankOK ⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩ :=
  bank_ok 2205 3068 691 231648 331889402445824 2509912385199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_208 : Source env 2404 2599 := .rect rq_5_208 10386 ⟨ok_5_208, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2088 : Request := ⟨⟨⟨2956, 4114, 900, 259369⟩, 781888204570624, 7928043898652⟩, 101, 5, 1, 642359, 43⟩
private theorem ok_5_2088 : P3_7_1.BankOK ⟨⟨2956, 4114, 900, 259369⟩, 781888204570624, 7928043898652⟩ :=
  bank_ok 2956 4114 900 259369 781888204570624 7928043898652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2088 : Source env 2404 2599 := .rect rq_5_2088 14522 ⟨ok_5_2088, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2527, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_232 : Request := ⟨⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩, 97, 5, 1, 642359, 49⟩
private theorem ok_5_232 : P3_7_1.BankOK ⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩ :=
  bank_ok 2459 3426 776 407317 462638411153408 3918916273623 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_232 : Source env 2404 2599 := .rect rq_5_232 11958 ⟨ok_5_232, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2474 : Request := ⟨⟨⟨2967, 4131, 900, 451968⟩, 788414654840832, 8033982979498⟩, 88, 5, 1, 642359, 39⟩
private theorem ok_5_2474 : P3_7_1.BankOK ⟨⟨2967, 4131, 900, 451968⟩, 788414654840832, 8033982979498⟩ :=
  bank_ok 2967 4131 900 451968 788414654840832 8033982979498 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2474 : Source env 2404 2599 := .rect rq_5_2474 17985 ⟨ok_5_2474, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2525, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2574 : Request := ⟨⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩, 171, 5, 1, 642359, 109⟩
private theorem ok_5_2574 : P3_7_1.BankOK ⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩ :=
  bank_ok 2911 4053 900 200236 755486691426304 7555733962577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2574 : Source env 2404 2599 := .rect rq_5_2574 19930 ⟨ok_5_2574, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2526, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2600 : Request := ⟨⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩, 101, 5, 1, 642359, 64⟩
private theorem ok_5_2600 : P3_7_1.BankOK ⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩ :=
  bank_ok 2212 3080 701 243597 337904872980480 2570154198570 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2600 : Source env 2404 2599 := .rect rq_5_2600 10018 ⟨ok_5_2600, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2491, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2724 : Request := ⟨⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩, 133, 5, 1, 642359, 100⟩
private theorem ok_5_2724 : P3_7_1.BankOK ⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩ :=
  bank_ok 2392 3331 730 198158 415199367790592 3413617764128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2724 : Source env 2404 2599 := .rect rq_5_2724 16017 ⟨ok_5_2724, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2430, 2506, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2971 : Request := ⟨⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩, 187, 5, 1, 642359, 146⟩
private theorem ok_5_2971 : P3_7_1.BankOK ⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩ :=
  bank_ok 2873 3999 900 204438 733564554706944 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2971 : Source env 2404 2599 := .rect rq_5_2971 18830 ⟨ok_5_2971, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3173 : Request := ⟨⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩, 93, 5, 1, 642359, 94⟩
private theorem ok_5_3173 : P3_7_1.BankOK ⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩ :=
  bank_ok 2762 3847 851 48000 643688318894080 6115292140569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3173 : Source env 2404 2599 := .oct rq_5_3173 40320 40320 ⟨ok_5_3173, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2430, 2505, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3242 : Request := ⟨⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩, 187, 5, 1, 642359, 318⟩
private theorem ok_5_3242 : P3_7_1.BankOK ⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩ :=
  bank_ok 2952 4110 900 57000 779522035679232 7903255911012 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3242 : Source env 2404 2599 := .oct rq_5_3242 43320 43320 ⟨ok_5_3242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2439, 2540, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3277 : Request := ⟨⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩, 136, 5, 1, 642359, 74⟩
private theorem ok_5_3277 : P3_7_1.BankOK ⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩ :=
  bank_ok 2679 3731 843 413317 596861554524160 5500479113802 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3277 : Source env 2404 2599 := .rect rq_5_3277 12882 ⟨ok_5_3277, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2456, 2596, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3488 : Request := ⟨⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩, 106, 5, 1, 642359, 141⟩
private theorem ok_5_3488 : P3_7_1.BankOK ⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩ :=
  bank_ok 2395 3334 734 36000 418097452810240 3438114609201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3488 : Source env 2404 2599 := .oct rq_5_3488 28080 28080 ⟨ok_5_3488, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2457, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3608 : Request := ⟨⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩, 161, 5, 1, 642359, 270⟩
private theorem ok_5_3608 : P3_7_1.BankOK ⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩ :=
  bank_ok 2640 3676 821 49000 566118976323584 5136978111078 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3608 : Source env 2404 2599 := .oct rq_5_3608 38220 38220 ⟨ok_5_3608, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3663 : Request := ⟨⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩, 72, 5, 1, 642359, 34⟩
private theorem ok_5_3663 : P3_7_1.BankOK ⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩ :=
  bank_ok 2680 3732 845 178241 598432084131840 5515359066045 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3663 : Source env 2404 2599 := .rect rq_5_3663 11152 ⟨ok_5_3663, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2439, 2540, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3754 : Request := ⟨⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩, 194, 5, 1, 642359, 155⟩
private theorem ok_5_3754 : P3_7_1.BankOK ⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩ :=
  bank_ok 2970 4130 900 282529 790199555850240 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3754 : Source env 2404 2599 := .rect rq_5_3754 19034 ⟨ok_5_3754, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2473, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3916 : Request := ⟨⟨⟨2659, 3702, 837, 36000⟩, 583755827249152, 5334271623575⟩, 56, 5, 1, 642359, 62⟩
private theorem ok_5_3916 : P3_7_1.BankOK ⟨⟨2659, 3702, 837, 36000⟩, 583755827249152, 5334271623575⟩ :=
  bank_ok 2659 3702 837 36000 583755827249152 5334271623575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3916 : Source env 2404 2599 := .oct rq_5_3916 28800 28800 ⟨ok_5_3916, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2471, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_3944 : Request := ⟨⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩, 181, 5, 1, 642359, 136⟩
private theorem ok_5_3944 : P3_7_1.BankOK ⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩ :=
  bank_ok 2821 3924 890 272046 698204157640704 6749238215659 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3944 : Source env 2404 2599 := .rect rq_5_3944 17714 ⟨ok_5_3944, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2524, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_4084 : Request := ⟨⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩, 122, 5, 1, 642359, 128⟩
private theorem ok_5_4084 : P3_7_1.BankOK ⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩ :=
  bank_ok 2958 4121 900 41000 783072706166784 7971550045063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4084 : Source env 2404 2599 := .oct rq_5_4084 31980 31980 ⟨ok_5_4084, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2439, 2540, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_4320 : Request := ⟨⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩, 53, 5, 1, 642359, 58⟩
private theorem ok_5_4320 : P3_7_1.BankOK ⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩ :=
  bank_ok 2875 4008 887 36000 726656194969600 7206893744305 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4320 : Source env 2404 2599 := .oct rq_5_4320 28800 28800 ⟨ok_5_4320, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2457, 2596, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_4707 : Request := ⟨⟨⟨2731, 3803, 838, 254509⟩, 620332591874048, 5822778957971⟩, 71, 5, 1, 642359, 33⟩
private theorem ok_5_4707 : P3_7_1.BankOK ⟨⟨2731, 3803, 838, 254509⟩, 620332591874048, 5822778957971⟩ :=
  bank_ok 2731 3803 838 254509 620332591874048 5822778957971 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4707 : Source env 2404 2599 := .rect rq_5_4707 10328 ⟨ok_5_4707, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5067 : Request := ⟨⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩, 156, 5, 1, 642359, 86⟩
private theorem ok_5_5067 : P3_7_1.BankOK ⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩ :=
  bank_ok 2916 4057 900 267776 758396573712384 7579775322151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5067 : Source env 2404 2599 := .rect rq_5_5067 14331 ⟨ok_5_5067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2422, 2475, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5392 : Request := ⟨⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩, 84, 5, 1, 642359, 36⟩
private theorem ok_5_5392 : P3_7_1.BankOK ⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩ :=
  bank_ok 2967 4133 900 283752 788414654840832 8046509347337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5392 : Source env 2404 2599 := .rect rq_5_5392 13325 ⟨ok_5_5392, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2525, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5443 : Request := ⟨⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩, 93, 5, 1, 642359, 41⟩
private theorem ok_5_5443 : P3_7_1.BankOK ⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩ :=
  bank_ok 2859 3980 879 195067 712714234101760 6996544457228 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5443 : Source env 2404 2599 := .rect rq_5_5443 12537 ⟨ok_5_5443, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2411, 2440, 2544, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5539 : Request := ⟨⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩, 158, 5, 1, 642359, 201⟩
private theorem ok_5_5539 : P3_7_1.BankOK ⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩ :=
  bank_ok 2904 4043 892 53000 746351146565632 7443996097137 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5539 : Source env 2404 2599 := .oct rq_5_5539 41340 41340 ⟨ok_5_5539, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2430, 2505, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5590 : Request := ⟨⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩, 60, 5, 1, 642359, 29⟩
private theorem ok_5_5590 : P3_7_1.BankOK ⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩ :=
  bank_ok 2719 3791 834 333288 612018862161920 5742410692987 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5590 : Source env 2404 2599 := .rect rq_5_5590 10895 ⟨ok_5_5590, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5806 : Request := ⟨⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩, 115, 5, 1, 642359, 174⟩
private theorem ok_5_5806 : P3_7_1.BankOK ⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩ :=
  bank_ok 2353 3278 748 33000 407630686453760 3303649678098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5806 : Source env 2404 2599 := .oct rq_5_5806 25080 25080 ⟨ok_5_5806, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2440, 2544, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5910 : Request := ⟨⟨⟨2099, 2925, 655, 214435⟩, 285403282145280, 2064677238424⟩, 52, 5, 1, 642359, 32⟩
private theorem ok_5_5910 : P3_7_1.BankOK ⟨⟨2099, 2925, 655, 214435⟩, 285403282145280, 2064677238424⟩ :=
  bank_ok 2099 2925 655 214435 285403282145280 2064677238424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5910 : Source env 2404 2599 := .rect rq_5_5910 8538 ⟨ok_5_5910, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2473, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5915 : Request := ⟨⟨⟨1877, 2614, 586, 30000⟩, 204212963901440, 1318521961983⟩, 50, 5, 1, 642359, 78⟩
private theorem ok_5_5915 : P3_7_1.BankOK ⟨⟨1877, 2614, 586, 30000⟩, 204212963901440, 1318521961983⟩ :=
  bank_ok 1877 2614 586 30000 204212963901440 1318521961983 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5915 : Source env 2404 2599 := .oct rq_5_5915 24600 24600 ⟨ok_5_5915, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2411, 2440, 2545, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5919 : Request := ⟨⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩, 57, 5, 1, 642359, 72⟩
private theorem ok_5_5919 : P3_7_1.BankOK ⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩ :=
  bank_ok 2397 3340 733 30000 418446105378816 3454407133400 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5919 : Source env 2404 2599 := .oct rq_5_5919 23400 23400 ⟨ok_5_5919, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2525, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5933 : Request := ⟨⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩, 62, 5, 1, 642359, 66⟩
private theorem ok_5_5933 : P3_7_1.BankOK ⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩ :=
  bank_ok 2778 3867 867 33000 661342318493696 6308942916944 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5933 : Source env 2404 2599 := .oct rq_5_5933 25740 25740 ⟨ok_5_5933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2456, 2595, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_5947 : Request := ⟨⟨⟨1901, 2650, 589, 375523⟩, 210923565875200, 1383373535668⟩, 44, 5, 1, 642359, 31⟩
private theorem ok_5_5947 : P3_7_1.BankOK ⟨⟨1901, 2650, 589, 375523⟩, 210923565875200, 1383373535668⟩ :=
  bank_ok 1901 2650 589 375523 210923565875200 1383373535668 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5947 : Source env 2404 2599 := .rect rq_5_5947 6773 ⟨ok_5_5947, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2456, 2598, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5967 : Request := ⟨⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩, 103, 5, 1, 642359, 71⟩
private theorem ok_5_5967 : P3_7_1.BankOK ⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩ :=
  bank_ok 2197 3058 670 235558 321587187023872 2424808454322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5967 : Source env 2404 2599 := .rect rq_5_5967 9808 ⟨ok_5_5967, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2431, 2511, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5973 : Request := ⟨⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩, 164, 5, 1, 642359, 92⟩
private theorem ok_5_5973 : P3_7_1.BankOK ⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩ :=
  bank_ok 2940 4094 900 404909 772446203412480 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5973 : Source env 2404 2599 := .rect rq_5_5973 17233 ⟨ok_5_5973, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6046 : Request := ⟨⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩, 85, 5, 1, 642359, 37⟩
private theorem ok_5_6046 : P3_7_1.BankOK ⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩ :=
  bank_ok 2794 3890 897 348487 687350201188352 6602512100349 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6046 : Source env 2404 2599 := .rect rq_5_6046 11533 ⟨ok_5_6046, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2435, 2525, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6079 : Request := ⟨⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩, 139, 5, 1, 642359, 151⟩
private theorem ok_5_6079 : P3_7_1.BankOK ⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩ :=
  bank_ok 2929 4076 900 48000 765989902090240 7694683066018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6079 : Source env 2404 2599 := .oct rq_5_6079 38400 38400 ⟨ok_5_6079, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6302 : Request := ⟨⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩, 41, 5, 1, 642359, 49⟩
private theorem ok_5_6302 : P3_7_1.BankOK ⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩ :=
  bank_ok 2872 3988 895 40102 729908166787072 7141355860632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6302 : Source env 2404 2599 := .oct rq_5_6302 32883 32883 ⟨ok_5_6302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2422, 2475, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6303 : Request := ⟨⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩, 53, 5, 1, 642359, 25⟩
private theorem ok_5_6303 : P3_7_1.BankOK ⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩ :=
  bank_ok 2861 3972 894 491000 723044945100800 7043347245508 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6303 : Source env 2404 2599 := .rect rq_5_6303 11536 ⟨ok_5_6303, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6304 : Request := ⟨⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩, 43, 5, 1, 642359, 50⟩
private theorem ok_5_6304 : P3_7_1.BankOK ⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩ :=
  bank_ok 2879 3995 900 38861 737003270307840 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6304 : Source env 2404 2599 := .oct rq_5_6304 31088 31088 ⟨ok_5_6304, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2457, 2595, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6305 : Request := ⟨⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩, 44, 5, 1, 642359, 51⟩
private theorem ok_5_6305 : P3_7_1.BankOK ⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩ :=
  bank_ok 2894 4018 900 39227 745637259509760 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6305 : Source env 2404 2599 := .oct rq_5_6305 31381 31381 ⟨ok_5_6305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2524, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6306 : Request := ⟨⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩, 57, 5, 1, 642359, 26⟩
private theorem ok_5_6306 : P3_7_1.BankOK ⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩ :=
  bank_ok 2868 3980 897 491000 728862044717056 7107610113204 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6306 : Source env 2404 2599 := .rect rq_5_6306 11461 ⟨ok_5_6306, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2422, 2475, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6307 : Request := ⟨⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩, 46, 5, 1, 642359, 52⟩
private theorem ok_5_6307 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 38815 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6307 : Source env 2404 2599 := .oct rq_5_6307 31828 31828 ⟨ok_5_6307, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2408, 2422, 2472, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6308 : Request := ⟨⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩, 48, 5, 1, 642359, 53⟩
private theorem ok_5_6308 : P3_7_1.BankOK ⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩ :=
  bank_ok 2879 3993 898 38916 735763224330240 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6308 : Source env 2404 2599 := .oct rq_5_6308 31132 31132 ⟨ok_5_6308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2457, 2596, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6309 : Request := ⟨⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩, 61, 5, 1, 642359, 27⟩
private theorem ok_5_6309 : P3_7_1.BankOK ⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩ :=
  bank_ok 2881 4001 899 491000 737530478592000 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6309 : Source env 2404 2599 := .rect rq_5_6309 11843 ⟨ok_5_6309, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2417, 2456, 2595, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6310 : Request := ⟨⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩, 49, 5, 1, 642359, 54⟩
private theorem ok_5_6310 : P3_7_1.BankOK ⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩ :=
  bank_ok 2862 3970 895 38324 724224046006272 7038031109592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6310 : Source env 2404 2599 := .oct rq_5_6310 30659 30659 ⟨ok_5_6310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2456, 2595, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6311 : Request := ⟨⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩, 51, 5, 1, 642359, 55⟩
private theorem ok_5_6311 : P3_7_1.BankOK ⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩ :=
  bank_ok 2889 4010 899 38603 742128274636800 7294259496340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6311 : Source env 2404 2599 := .oct rq_5_6311 30882 30882 ⟨ok_5_6311, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2456, 2594, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_6312 : Request := ⟨⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩, 64, 5, 1, 642359, 28⟩
private theorem ok_5_6312 : P3_7_1.BankOK ⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩ :=
  bank_ok 2867 3977 895 491000 727063170383872 7078091123096 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6312 : Source env 2404 2599 := .rect rq_5_6312 11709 ⟨ok_5_6312, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2422, 2475, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6313 : Request := ⟨⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩, 52, 5, 1, 642359, 56⟩
private theorem ok_5_6313 : P3_7_1.BankOK ⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩ :=
  bank_ok 2869 3984 894 38167 727584351191040 7112130478238 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6313 : Source env 2404 2599 := .oct rq_5_6313 30533 30533 ⟨ok_5_6313, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2422, 2475, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_725 : Request := ⟨⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩, 62, 5, 1, 642359, 82⟩
private theorem ok_5_725 : P3_7_1.BankOK ⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩ :=
  bank_ok 2366 3298 724 26000 402633097216000 3284774872818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_725 : Source env 2404 2599 := .oct rq_5_725 19760 19760 ⟨ok_5_725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2408, 2426, 2490, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_800 : Request := ⟨⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩, 184, 5, 1, 642359, 311⟩
private theorem ok_5_800 : P3_7_1.BankOK ⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩ :=
  bank_ok 2893 4023 892 54000 740034572189696 7326066097427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_800 : Source env 2404 2599 := .oct rq_5_800 41040 41040 ⟨ok_5_800, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2405, 2413, 2441, 2541, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_5_836 : Request := ⟨⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩, 122, 5, 1, 642359, 187⟩
private theorem ok_5_836 : P3_7_1.BankOK ⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩ :=
  bank_ok 2332 3245 734 41000 393856712704000 3151184620261 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_836 : Source env 2404 2599 := .oct rq_5_836 31980 31980 ⟨ok_5_836, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2413, 2449, 2578, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_6_2371 : Request := ⟨⟨⟨2942, 4095, 900, 436963⟩, 773623146872832, 7810770531532⟩, 183, 6, 1, 770831, 124⟩
private theorem ok_6_2371 : P3_7_1.BankOK ⟨⟨2942, 4095, 900, 436963⟩, 773623146872832, 7810770531532⟩ :=
  bank_ok 2942 4095 900 436963 773623146872832 7810770531532 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2371 : Source env 2404 2599 := .rect rq_6_2371 16968 ⟨ok_6_2371, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2407, 2421, 2471, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_2499 : Request := ⟨⟨⟨2843, 3963, 900, 92000⟩, 716498520244224, 7028429789822⟩, 56, 6, 1, 770831, 42⟩
private theorem ok_6_2499 : P3_7_1.BankOK ⟨⟨2843, 3963, 900, 92000⟩, 716498520244224, 7028429789822⟩ :=
  bank_ok 2843 3963 900 92000 716498520244224 7028429789822 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2499 : Source env 2404 2599 := .oct rq_6_2499 69920 69920 ⟨ok_6_2499, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2405, 2412, 2437, 2526, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_6_2843 : Request := ⟨⟨⟨2611, 3631, 825, 281170⟩, 554306441314304, 4955777907009⟩, 161, 6, 1, 770831, 118⟩
private theorem ok_6_2843 : P3_7_1.BankOK ⟨⟨2611, 3631, 825, 281170⟩, 554306441314304, 4955777907009⟩ :=
  bank_ok 2611 3631 825 281170 554306441314304 4955777907009 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2843 : Source env 2404 2599 := .rect rq_6_2843 19078 ⟨ok_6_2843, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2406, 2416, 2452, 2581, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_3581 : Request := ⟨⟨⟨2919, 4067, 900, 428858⟩, 760145337384960, 7640106403786⟩, 134, 6, 1, 770831, 60⟩
private theorem ok_6_3581 : P3_7_1.BankOK ⟨⟨2919, 4067, 900, 428858⟩, 760145337384960, 7640106403786⟩ :=
  bank_ok 2919 4067 900 428858 760145337384960 7640106403786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3581 : Source env 2404 2599 := .rect rq_6_3581 14505 ⟨ok_6_3581, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2490, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_3759 : Request := ⟨⟨⟨2402, 3344, 741, 61000⟩, 423880471347200, 3497148211501⟩, 44, 6, 1, 770831, 43⟩
private theorem ok_6_3759 : P3_7_1.BankOK ⟨⟨2402, 3344, 741, 61000⟩, 423880471347200, 3497148211501⟩ :=
  bank_ok 2402 3344 741 61000 423880471347200 3497148211501 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3759 : Source env 2404 2599 := .oct rq_6_3759 47580 47580 ⟨ok_6_3759, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2405, 2413, 2441, 2542, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_6_492 : Request := ⟨⟨⟨2067, 2878, 653, 36000⟩, 275104287686656, 1955053706868⟩, 85, 6, 1, 770831, 119⟩
private theorem ok_6_492 : P3_7_1.BankOK ⟨⟨2067, 2878, 653, 36000⟩, 275104287686656, 1955053706868⟩ :=
  bank_ok 2067 2878 653 36000 275104287686656 1955053706868 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_492 : Source env 2404 2599 := .oct rq_6_492 29520 29520 ⟨ok_6_492, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2412, 2444, 2560, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_6_5473 : Request := ⟨⟨⟨2867, 3990, 870, 48000⟩, 711600226435072, 6997012586705⟩, 162, 6, 1, 770831, 230⟩
private theorem ok_6_5473 : P3_7_1.BankOK ⟨⟨2867, 3990, 870, 48000⟩, 711600226435072, 6997012586705⟩ :=
  bank_ok 2867 3990 870 48000 711600226435072 6997012586705 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5473 : Source env 2404 2599 := .oct rq_6_5473 36480 36480 ⟨ok_6_5473, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2404, 2407, 2418, 2458, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_6_61 : Request := ⟨⟨⟨2965, 4129, 900, 52000⟩, 787225901793280, 8021469881587⟩, 173, 6, 1, 770831, 251⟩
private theorem ok_6_61 : P3_7_1.BankOK ⟨⟨2965, 4129, 900, 52000⟩, 787225901793280, 8021469881587⟩ :=
  bank_ok 2965 4129 900 52000 787225901793280 8021469881587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_61 : Source env 2404 2599 := .oct rq_6_61 39520 39520 ⟨ok_6_61, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2525, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_7_1191 : Request := ⟨⟨⟨2914, 4062, 900, 95000⟩, 757231912222720, 7609900171556⟩, 77, 7, 1, 899303, 40⟩
private theorem ok_7_1191 : P3_7_1.BankOK ⟨⟨2914, 4062, 900, 95000⟩, 757231912222720, 7609900171556⟩ :=
  bank_ok 2914 4062 900 95000 757231912222720 7609900171556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1191 : Source env 2404 2599 := .oct rq_7_1191 68400 68400 ⟨ok_7_1191, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2416, 2452, 2579, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_7_1495 : Request := ⟨⟨⟨2601, 3621, 808, 233615⟩, 540970864345088, 4833211228866⟩, 186, 7, 1, 899303, 205⟩
private theorem ok_7_1495 : P3_7_1.BankOK ⟨⟨2601, 3621, 808, 233615⟩, 540970864345088, 4833211228866⟩ :=
  bank_ok 2601 3621 808 233615 540970864345088 4833211228866 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1495 : Source env 2404 2599 := .rect rq_7_1495 22875 ⟨ok_7_1495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2408, 2426, 2491, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_1978 : Request := ⟨⟨⟨2930, 4081, 900, 465798⟩, 766575657615360, 7725117769323⟩, 80, 7, 1, 899303, 19⟩
private theorem ok_7_1978 : P3_7_1.BankOK ⟨⟨2930, 4081, 900, 465798⟩, 766575657615360, 7725117769323⟩ :=
  bank_ok 2930 4081 900 465798 766575657615360 7725117769323 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1978 : Source env 2404 2599 := .rect rq_7_1978 42367 ⟨ok_7_1978, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2526, 2599], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_3050 : Request := ⟨⟨⟨2751, 3829, 855, 70000⟩, 640231327924224, 6045614588609⟩, 196, 7, 1, 899303, 438⟩
private theorem ok_7_3050 : P3_7_1.BankOK ⟨⟨2751, 3829, 855, 70000⟩, 640231327924224, 6045614588609⟩ :=
  bank_ok 2751 3829 855 70000 640231327924224 6045614588609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_3050 : Source env 2404 2599 := .oct rq_7_3050 54600 54600 ⟨ok_7_3050, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2410, 2435, 2524, 2599], Oct86.cover (by decide +kernel)⟩
private def rq_7_698 : Request := ⟨⟨⟨2633, 3660, 812, 202751⟩, 558079742836736, 5022112878353⟩, 189, 7, 1, 899303, 215⟩
private theorem ok_7_698 : P3_7_1.BankOK ⟨⟨2633, 3660, 812, 202751⟩, 558079742836736, 5022112878353⟩ :=
  bank_ok 2633 3660 812 202751 558079742836736 5022112878353 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_698 : Source env 2404 2599 := .rect rq_7_698 20263 ⟨ok_7_698, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2405, 2412, 2437, 2526, 2599], Compact.rectangleCover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
