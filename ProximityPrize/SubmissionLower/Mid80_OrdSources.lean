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
abbrev target : ℕ := 274776490000000000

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
    Done env 2416 2539 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def rq_2_41 : Request := ⟨⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩, 102, 2, 1, 257063, 46⟩
private theorem ok_2_41 : P3_7_1.BankOK ⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩ :=
  bank_ok 2535 3529 768 386123 491408023617536 4276565912194 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_41 : Source env 2416 2539 := .rect rq_2_41 10214 ⟨ok_2_41, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2446, 2527, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_87 : Request := ⟨⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩, 93, 2, 1, 257063, 90⟩
private theorem ok_2_87 : P3_7_1.BankOK ⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩ :=
  bank_ok 2636 3674 816 33000 561593613549568 5103698746767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_87 : Source env 2416 2539 := .oct rq_2_87 26400 26400 ⟨ok_2_87, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_2_250 : Request := ⟨⟨⟨2906, 4048, 900, 393080⟩, 752582713933824, 7525755318442⟩, 77, 2, 1, 257063, 30⟩
private theorem ok_2_250 : P3_7_1.BankOK ⟨⟨2906, 4048, 900, 393080⟩, 752582713933824, 7525755318442⟩ :=
  bank_ok 2906 4048 900 393080 752582713933824 7525755318442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_250 : Source env 2416 2539 := .rect rq_2_250 10119 ⟨ok_2_250, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_358 : Request := ⟨⟨⟨2788, 3881, 875, 338924⟩, 671340263112704, 6428493526596⟩, 80, 2, 1, 257063, 32⟩
private theorem ok_2_358 : P3_7_1.BankOK ⟨⟨2788, 3881, 875, 338924⟩, 671340263112704, 6428493526596⟩ :=
  bank_ok 2788 3881 875 338924 671340263112704 6428493526596 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_358 : Source env 2416 2539 := .rect rq_2_358 11029 ⟨ok_2_358, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_496 : Request := ⟨⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩, 96, 2, 1, 257063, 38⟩
private theorem ok_2_496 : P3_7_1.BankOK ⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩ :=
  bank_ok 2721 3788 841 393377 616927288885248 5765147773883 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_496 : Source env 2416 2539 := .rect rq_2_496 10416 ⟨ok_2_496, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2420, 2433, 2477, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_594 : Request := ⟨⟨⟨2763, 3847, 869, 290169⟩, 654503489044480, 6215527910523⟩, 64, 2, 1, 257063, 28⟩
private theorem ok_2_594 : P3_7_1.BankOK ⟨⟨2763, 3847, 869, 290169⟩, 654503489044480, 6215527910523⟩ :=
  bank_ok 2763 3847 869 290169 654503489044480 6215527910523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_594 : Source env 2416 2539 := .rect rq_2_594 8612 ⟨ok_2_594, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_811 : Request := ⟨⟨⟨2939, 4093, 900, 34000⟩, 771858085969920, 7798495059757⟩, 50, 2, 1, 257063, 56⟩
private theorem ok_2_811 : P3_7_1.BankOK ⟨⟨2939, 4093, 900, 34000⟩, 771858085969920, 7798495059757⟩ :=
  bank_ok 2939 4093 900 34000 771858085969920 7798495059757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_811 : Source env 2416 2539 := .oct rq_2_811 27880 27880 ⟨ok_2_811, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_2_3221 : Request := ⟨⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩, 59, 2, 1, 257063, 60⟩
private theorem ok_2_3221 : P3_7_1.BankOK ⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩ :=
  bank_ok 2882 4018 900 33000 738725816696832 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_3221 : Source env 2416 2539 := .oct rq_2_3221 26400 26400 ⟨ok_2_3221, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_2_4186 : Request := ⟨⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩, 90, 2, 1, 257063, 37⟩
private theorem ok_2_4186 : P3_7_1.BankOK ⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩ :=
  bank_ok 2662 3707 847 274601 590506813816832 5407078592496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4186 : Source env 2416 2539 := .rect rq_2_4186 10892 ⟨ok_2_4186, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4725 : Request := ⟨⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩, 75, 2, 1, 257063, 74⟩
private theorem ok_2_4725 : P3_7_1.BankOK ⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩ :=
  bank_ok 2736 3813 833 35000 620052709900288 5844921446766 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4725 : Source env 2416 2539 := .oct rq_2_4725 28700 28700 ⟨ok_2_4725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2509, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_140 : Request := ⟨⟨⟨2814, 3923, 894, 34000⟩, 696679179223040, 6767182180003⟩, 51, 3, 1, 385595, 54⟩
private theorem ok_3_140 : P3_7_1.BankOK ⟨⟨2814, 3923, 894, 34000⟩, 696679179223040, 6767182180003⟩ :=
  bank_ok 2814 3923 894 34000 696679179223040 6767182180003 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_140 : Source env 2416 2539 := .oct rq_3_140 27880 27880 ⟨ok_3_140, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2436, 2490, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_345 : Request := ⟨⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩, 94, 3, 1, 385595, 79⟩
private theorem ok_3_345 : P3_7_1.BankOK ⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩ :=
  bank_ok 2945 4102 900 36000 775390333501440 7853838208996 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_345 : Source env 2416 2539 := .oct rq_3_345 28800 28800 ⟨ok_3_345, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_692 : Request := ⟨⟨⟨2454, 3421, 768, 31000⟩, 456938164060160, 3869285728300⟩, 55, 3, 1, 385595, 61⟩
private theorem ok_3_692 : P3_7_1.BankOK ⟨⟨2454, 3421, 768, 31000⟩, 456938164060160, 3869285728300⟩ :=
  bank_ok 2454 3421 768 31000 456938164060160 3869285728300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_692 : Source env 2416 2539 := .oct rq_3_692 25420 25420 ⟨ok_3_692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2522, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_895 : Request := ⟨⟨⟨2439, 3398, 743, 420405⟩, 439537358602240, 3689972916107⟩, 73, 3, 1, 385595, 33⟩
private theorem ok_3_895 : P3_7_1.BankOK ⟨⟨2439, 3398, 743, 420405⟩, 439537358602240, 3689972916107⟩ :=
  bank_ok 2439 3398 743 420405 439537358602240 3689972916107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_895 : Source env 2416 2539 := .rect rq_3_895 8860 ⟨ok_3_895, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2424, 2454, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1526 : Request := ⟨⟨⟨2872, 4002, 895, 217834⟩, 729908166787072, 7222430081496⟩, 74, 3, 1, 385595, 29⟩
private theorem ok_3_1526 : P3_7_1.BankOK ⟨⟨2872, 4002, 895, 217834⟩, 729908166787072, 7222430081496⟩ :=
  bank_ok 2872 4002 895 217834 729908166787072 7222430081496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1526 : Source env 2416 2539 := .rect rq_3_1526 9736 ⟨ok_3_1526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2432, 2475, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1659 : Request := ⟨⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩, 86, 3, 1, 385595, 35⟩
private theorem ok_3_1659 : P3_7_1.BankOK ⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩ :=
  bank_ok 2638 3676 822 380316 565679521529856 5141837400652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1659 : Source env 2416 2539 := .rect rq_3_1659 12215 ⟨ok_3_1659, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1719 : Request := ⟨⟨⟨2833, 3945, 900, 385132⟩, 710857080438784, 6926067436607⟩, 72, 3, 1, 385595, 28⟩
private theorem ok_3_1719 : P3_7_1.BankOK ⟨⟨2833, 3945, 900, 385132⟩, 710857080438784, 6926067436607⟩ :=
  bank_ok 2833 3945 900 385132 710857080438784 6926067436607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1719 : Source env 2416 2539 := .rect rq_3_1719 10251 ⟨ok_3_1719, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_1950 : Request := ⟨⟨⟨2666, 3711, 838, 481515⟩, 587737659342848, 5381150671927⟩, 64, 3, 1, 385595, 27⟩
private theorem ok_3_1950 : P3_7_1.BankOK ⟨⟨2666, 3711, 838, 481515⟩, 587737659342848, 5381150671927⟩ :=
  bank_ok 2666 3711 838 481515 587737659342848 5381150671927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1950 : Source env 2416 2539 := .rect rq_3_1950 10129 ⟨ok_3_1950, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2158 : Request := ⟨⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩, 110, 3, 1, 385595, 40⟩
private theorem ok_3_2158 : P3_7_1.BankOK ⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩ :=
  bank_ok 2869 3996 900 390308 731276801474560 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2158 : Source env 2416 2539 := .rect rq_3_2158 12320 ⟨ok_3_2158, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2355 : Request := ⟨⟨⟨2490, 3468, 762, 35000⟩, 469293240156160, 4018530616346⟩, 59, 3, 1, 385595, 64⟩
private theorem ok_3_2355 : P3_7_1.BankOK ⟨⟨2490, 3468, 762, 35000⟩, 469293240156160, 4018530616346⟩ :=
  bank_ok 2490 3468 762 35000 469293240156160 4018530616346 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2355 : Source env 2416 2539 := .oct rq_3_2355 29400 29400 ⟨ok_3_2355, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2525, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_2778 : Request := ⟨⟨⟨2290, 3191, 719, 29000⟩, 372274291015680, 2937909479230⟩, 57, 3, 1, 385595, 65⟩
private theorem ok_3_2778 : P3_7_1.BankOK ⟨⟨2290, 3191, 719, 29000⟩, 372274291015680, 2937909479230⟩ :=
  bank_ok 2290 3191 719 29000 372274291015680 2937909479230 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2778 : Source env 2416 2539 := .oct rq_3_2778 23780 23780 ⟨ok_3_2778, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_2996 : Request := ⟨⟨⟨2837, 3954, 882, 36000⟩, 702299033567232, 6868583310269⟩, 58, 3, 1, 385595, 57⟩
private theorem ok_3_2996 : P3_7_1.BankOK ⟨⟨2837, 3954, 882, 36000⟩, 702299033567232, 6868583310269⟩ :=
  bank_ok 2837 3954 882 36000 702299033567232 6868583310269 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2996 : Source env 2416 2539 := .oct rq_3_2996 29520 29520 ⟨ok_3_2996, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2427, 2457, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_3185 : Request := ⟨⟨⟨2930, 4083, 900, 429206⟩, 766575657615360, 7737314551362⟩, 80, 3, 1, 385595, 30⟩
private theorem ok_3_3185 : P3_7_1.BankOK ⟨⟨2930, 4083, 900, 429206⟩, 766575657615360, 7737314551362⟩ :=
  bank_ok 2930 4083 900 429206 766575657615360 7737314551362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_3185 : Source env 2416 2539 := .rect rq_3_3185 12096 ⟨ok_3_3185, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_3712 : Request := ⟨⟨⟨2724, 3794, 836, 35000⟩, 615660197511168, 5767794384512⟩, 50, 3, 1, 385595, 55⟩
private theorem ok_3_3712 : P3_7_1.BankOK ⟨⟨2724, 3794, 836, 35000⟩, 615660197511168, 5767794384512⟩ :=
  bank_ok 2724 3794 836 35000 615660197511168 5767794384512 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_3712 : Source env 2416 2539 := .oct rq_3_3712 28700 28700 ⟨ok_3_3712, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4045 : Request := ⟨⟨⟨2155, 3002, 678, 28000⟩, 310760333377536, 2305863430140⟩, 49, 3, 1, 385595, 62⟩
private theorem ok_3_4045 : P3_7_1.BankOK ⟨⟨2155, 3002, 678, 28000⟩, 310760333377536, 2305863430140⟩ :=
  bank_ok 2155 3002 678 28000 310760333377536 2305863430140 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4045 : Source env 2416 2539 := .oct rq_3_4045 22960 22960 ⟨ok_3_4045, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4112 : Request := ⟨⟨⟨2112, 2940, 661, 26000⟩, 291383377920000, 2113883967956⟩, 54, 3, 1, 385595, 67⟩
private theorem ok_3_4112 : P3_7_1.BankOK ⟨⟨2112, 2940, 661, 26000⟩, 291383377920000, 2113883967956⟩ :=
  bank_ok 2112 2940 661 26000 291383377920000 2113883967956 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4112 : Source env 2416 2539 := .oct rq_3_4112 20800 20800 ⟨ok_3_4112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2436, 2490, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4167 : Request := ⟨⟨⟨2600, 3620, 828, 266229⟩, 550587915042816, 4921379490208⟩, 82, 3, 1, 385595, 34⟩
private theorem ok_3_4167 : P3_7_1.BankOK ⟨⟨2600, 3620, 828, 266229⟩, 550587915042816, 4921379490208⟩ :=
  bank_ok 2600 3620 828 266229 550587915042816 4921379490208 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4167 : Source env 2416 2539 := .rect rq_3_4167 8695 ⟨ok_3_4167, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4305 : Request := ⟨⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩, 78, 3, 1, 385595, 68⟩
private theorem ok_3_4305 : P3_7_1.BankOK ⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩ :=
  bank_ok 2952 4110 899 38000 778863575040000 7896416413840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4305 : Source env 2416 2539 := .oct rq_3_4305 31160 31160 ⟨ok_3_4305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4400 : Request := ⟨⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩, 76, 3, 1, 385595, 31⟩
private theorem ok_3_4400 : P3_7_1.BankOK ⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩ :=
  bank_ok 2639 3673 838 333246 574471389839360 5205600473191 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4400 : Source env 2416 2539 := .rect rq_3_4400 8698 ⟨ok_3_4400, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4517 : Request := ⟨⟨⟨2843, 3962, 877, 37000⟩, 702596832034816, 6882956492369⟩, 55, 3, 1, 385595, 56⟩
private theorem ok_3_4517 : P3_7_1.BankOK ⟨⟨2843, 3962, 877, 37000⟩, 702596832034816, 6882956492369⟩ :=
  bank_ok 2843 3962 877 37000 702596832034816 6882956492369 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4517 : Source env 2416 2539 := .oct rq_3_4517 30340 30340 ⟨ok_3_4517, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2507, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4709 : Request := ⟨⟨⟨2817, 3923, 867, 36000⟩, 682325124841472, 6607957301368⟩, 46, 3, 1, 385595, 52⟩
private theorem ok_3_4709 : P3_7_1.BankOK ⟨⟨2817, 3923, 867, 36000⟩, 682325124841472, 6607957301368⟩ :=
  bank_ok 2817 3923 867 36000 682325124841472 6607957301368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4709 : Source env 2416 2539 := .oct rq_3_4709 29520 29520 ⟨ok_3_4709, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2526, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_4949 : Request := ⟨⟨⟨2619, 3649, 822, 33000⟩, 556587616305152, 5021165852767⟩, 58, 3, 1, 385595, 60⟩
private theorem ok_3_4949 : P3_7_1.BankOK ⟨⟨2619, 3649, 822, 33000⟩, 556587616305152, 5021165852767⟩ :=
  bank_ok 2619 3649 822 33000 556587616305152 5021165852767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4949 : Source env 2416 2539 := .oct rq_3_4949 27060 27060 ⟨ok_3_4949, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_3_5044 : Request := ⟨⟨⟨2917, 4063, 900, 324768⟩, 758979258744832, 7615934903772⟩, 64, 3, 1, 385595, 26⟩
private theorem ok_3_5044 : P3_7_1.BankOK ⟨⟨2917, 4063, 900, 324768⟩, 758979258744832, 7615934903772⟩ :=
  bank_ok 2917 4063 900 324768 758979258744832 7615934903772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_5044 : Source env 2416 2539 := .rect rq_3_5044 10211 ⟨ok_3_5044, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_5466 : Request := ⟨⟨⟨2655, 3703, 833, 31000⟩, 579685327568896, 5319107727181⟩, 46, 3, 1, 385595, 53⟩
private theorem ok_3_5466 : P3_7_1.BankOK ⟨⟨2655, 3703, 833, 31000⟩, 579685327568896, 5319107727181⟩ :=
  bank_ok 2655 3703 833 31000 579685327568896 5319107727181 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_5466 : Source env 2416 2539 := .oct rq_3_5466 24800 24800 ⟨ok_3_5466, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2427, 2457, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_615 : Request := ⟨⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩, 94, 4, 1, 514127, 35⟩
private theorem ok_4_615 : P3_7_1.BankOK ⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩ :=
  bank_ok 2672 3719 835 432268 589106920292352 5403553230244 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_615 : Source env 2416 2539 := .rect rq_4_615 10197 ⟨ok_4_615, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_626 : Request := ⟨⟨⟨2953, 4110, 900, 49000⟩, 780113223614464, 7903255911012⟩, 130, 4, 1, 514127, 109⟩
private theorem ok_4_626 : P3_7_1.BankOK ⟨⟨2953, 4110, 900, 49000⟩, 780113223614464, 7903255911012⟩ :=
  bank_ok 2953 4110 900 49000 780113223614464 7903255911012 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_626 : Source env 2416 2539 := .oct rq_4_626 40180 40180 ⟨ok_4_626, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_741 : Request := ⟨⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩, 149, 4, 1, 514127, 152⟩
private theorem ok_4_741 : P3_7_1.BankOK ⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩ :=
  bank_ok 2828 3935 865 39000 687099766636544 6661280092387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_741 : Source env 2416 2539 := .oct rq_4_741 29640 29640 ⟨ok_4_741, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_911 : Request := ⟨⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩, 77, 4, 1, 514127, 67⟩
private theorem ok_4_911 : P3_7_1.BankOK ⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩ :=
  bank_ok 2720 3789 843 36000 617530354302976 5780713318736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_911 : Source env 2416 2539 := .oct rq_4_911 28800 28800 ⟨ok_4_911, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2526, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1005 : Request := ⟨⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩, 129, 4, 1, 514127, 181⟩
private theorem ok_4_1005 : P3_7_1.BankOK ⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩ :=
  bank_ok 2246 3125 685 39000 343593417703424 2645210757486 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1005 : Source env 2416 2539 := .oct rq_4_1005 31200 31200 ⟨ok_4_1005, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1117 : Request := ⟨⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩, 71, 4, 1, 514127, 72⟩
private theorem ok_4_1117 : P3_7_1.BankOK ⟨⟨2415, 3362, 751, 27000⟩, 433417611116544, 3595390627924⟩ :=
  bank_ok 2415 3362 751 27000 433417611116544 3595390627924 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1117 : Source env 2416 2539 := .oct rq_4_1117 21060 21060 ⟨ok_4_1117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2454, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1136 : Request := ⟨⟨⟨2353, 3274, 721, 46000⟩, 396445417472000, 3198090425384⟩, 158, 4, 1, 514127, 269⟩
private theorem ok_4_1136 : P3_7_1.BankOK ⟨⟨2353, 3274, 721, 46000⟩, 396445417472000, 3198090425384⟩ :=
  bank_ok 2353 3274 721 46000 396445417472000 3198090425384 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1136 : Source env 2416 2539 := .oct rq_4_1136 35880 35880 ⟨ok_4_1136, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2525, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1149 : Request := ⟨⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩, 149, 4, 1, 514127, 61⟩
private theorem ok_4_1149 : P3_7_1.BankOK ⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩ :=
  bank_ok 2890 4023 900 383142 743329666170880 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1149 : Source env 2416 2539 := .rect rq_4_1149 17025 ⟨ok_4_1149, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2522, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1194 : Request := ⟨⟨⟨2636, 3671, 818, 243526⟩, 562636392235008, 5099982406488⟩, 192, 4, 1, 514127, 151⟩
private theorem ok_4_1194 : P3_7_1.BankOK ⟨⟨2636, 3671, 818, 243526⟩, 562636392235008, 5099982406488⟩ :=
  bank_ok 2636 3671 818 243526 562636392235008 5099982406488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1194 : Source env 2416 2539 := .rect rq_4_1194 16794 ⟨ok_4_1194, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1336 : Request := ⟨⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩, 139, 4, 1, 514127, 149⟩
private theorem ok_4_1336 : P3_7_1.BankOK ⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩ :=
  bank_ok 2595 3615 820 41000 544212315013120 4862778886494 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1336 : Source env 2416 2539 := .oct rq_4_1336 32800 32800 ⟨ok_4_1336, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1405 : Request := ⟨⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩, 162, 4, 1, 514127, 72⟩
private theorem ok_4_1405 : P3_7_1.BankOK ⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩ :=
  bank_ok 2891 4028 900 269173 743906210217984 7406650290402 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1405 : Source env 2416 2539 := .rect rq_4_1405 12985 ⟨ok_4_1405, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1475 : Request := ⟨⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩, 125, 4, 1, 514127, 47⟩
private theorem ok_4_1475 : P3_7_1.BankOK ⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩ :=
  bank_ok 2916 4058 900 341245 758396573712384 7585793786812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1475 : Source env 2416 2539 := .rect rq_4_1475 10151 ⟨ok_4_1475, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1480 : Request := ⟨⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩, 152, 4, 1, 514127, 159⟩
private theorem ok_4_1480 : P3_7_1.BankOK ⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩ :=
  bank_ok 2810 3914 864 39000 676751478620160 6541605562582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1480 : Source env 2416 2539 := .oct rq_4_1480 29640 29640 ⟨ok_4_1480, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1605 : Request := ⟨⟨⟨2877, 4009, 880, 46000⟩, 723424914440192, 7168356995928⟩, 128, 4, 1, 514127, 110⟩
private theorem ok_4_1605 : P3_7_1.BankOK ⟨⟨2877, 4009, 880, 46000⟩, 723424914440192, 7168356995928⟩ :=
  bank_ok 2877 4009 880 46000 723424914440192 7168356995928 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1605 : Source env 2416 2539 := .oct rq_4_1605 37720 37720 ⟨ok_4_1605, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2423, 2444, 2514, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1627 : Request := ⟨⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩, 108, 4, 1, 514127, 94⟩
private theorem ok_4_1627 : P3_7_1.BankOK ⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩ :=
  bank_ok 2762 3846 877 33000 658515087327232 6254608082651 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1627 : Source env 2416 2539 := .oct rq_4_1627 25740 25740 ⟨ok_4_1627, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2479, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1755 : Request := ⟨⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩, 154, 4, 1, 514127, 169⟩
private theorem ok_4_1755 : P3_7_1.BankOK ⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩ :=
  bank_ok 2838 3954 862 39000 690723551707136 6747098214059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1755 : Source env 2416 2539 := .oct rq_4_1755 29640 29640 ⟨ok_4_1755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2423, 2450, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_1773 : Request := ⟨⟨⟨1904, 2653, 591, 216603⟩, 212214080339968, 1392083359462⟩, 83, 4, 1, 514127, 49⟩
private theorem ok_4_1773 : P3_7_1.BankOK ⟨⟨1904, 2653, 591, 216603⟩, 212214080339968, 1392083359462⟩ :=
  bank_ok 1904 2653 591 216603 212214080339968 1392083359462 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1773 : Source env 2416 2539 := .rect rq_4_1773 9775 ⟨ok_4_1773, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2448, 2529, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1864 : Request := ⟨⟨⟨2766, 3851, 873, 264839⟩, 658379400019968, 6258630546081⟩, 106, 4, 1, 514127, 40⟩
private theorem ok_4_1864 : P3_7_1.BankOK ⟨⟨2766, 3851, 873, 264839⟩, 658379400019968, 6258630546081⟩ :=
  bank_ok 2766 3851 873 264839 658379400019968 6258630546081 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1864 : Source env 2416 2539 := .rect rq_4_1864 9661 ⟨ok_4_1864, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1870 : Request := ⟨⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩, 136, 4, 1, 514127, 70⟩
private theorem ok_4_1870 : P3_7_1.BankOK ⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩ :=
  bank_ok 2480 3453 786 192509 476129048920064 4059407945671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1870 : Source env 2416 2539 := .rect rq_4_1870 11628 ⟨ok_4_1870, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2432, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1962 : Request := ⟨⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩, 76, 4, 1, 514127, 70⟩
private theorem ok_4_1962 : P3_7_1.BankOK ⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩ :=
  bank_ok 2573 3586 808 31000 528005053808640 4684330930551 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1962 : Source env 2416 2539 := .oct rq_4_1962 24800 24800 ⟨ok_4_1962, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2480, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_2061 : Request := ⟨⟨⟨2966, 4130, 900, 44000⟩, 787820160221184, 8027724772252⟩, 114, 4, 1, 514127, 92⟩
private theorem ok_4_2061 : P3_7_1.BankOK ⟨⟨2966, 4130, 900, 44000⟩, 787820160221184, 8027724772252⟩ :=
  bank_ok 2966 4130 900 44000 787820160221184 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2061 : Source env 2416 2539 := .oct rq_4_2061 36080 36080 ⟨ok_4_2061, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_2093 : Request := ⟨⟨⟨2675, 3726, 815, 179074⟩, 579829875343360, 5334860065986⟩, 152, 4, 1, 514127, 80⟩
private theorem ok_4_2093 : P3_7_1.BankOK ⟨⟨2675, 3726, 815, 179074⟩, 579829875343360, 5334860065986⟩ :=
  bank_ok 2675 3726 815 179074 579829875343360 5334860065986 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2093 : Source env 2416 2539 := .rect rq_4_2093 12778 ⟨ok_4_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2267 : Request := ⟨⟨⟨2405, 3348, 749, 427871⟩, 428540100608000, 3540051097589⟩, 116, 4, 1, 514127, 55⟩
private theorem ok_4_2267 : P3_7_1.BankOK ⟨⟨2405, 3348, 749, 427871⟩, 428540100608000, 3540051097589⟩ :=
  bank_ok 2405 3348 749 427871 428540100608000 3540051097589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2267 : Source env 2416 2539 := .rect rq_4_2267 9236 ⟨ok_4_2267, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2349 : Request := ⟨⟨⟨2248, 3128, 679, 29000⟩, 341983095685120, 2635274982695⟩, 87, 4, 1, 514127, 99⟩
private theorem ok_4_2349 : P3_7_1.BankOK ⟨⟨2248, 3128, 679, 29000⟩, 341983095685120, 2635274982695⟩ :=
  bank_ok 2248 3128 679 29000 341983095685120 2635274982695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2349 : Source env 2416 2539 := .oct rq_4_2349 22620 22620 ⟨ok_4_2349, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2513, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_2386 : Request := ⟨⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩, 94, 4, 1, 514127, 77⟩
private theorem ok_4_2386 : P3_7_1.BankOK ⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩ :=
  bank_ok 2894 4029 900 33000 745637259509760 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2386 : Source env 2416 2539 := .oct rq_4_2386 25740 25740 ⟨ok_4_2386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2526, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_3418 : Request := ⟨⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩, 179, 4, 1, 514127, 257⟩
private theorem ok_4_3418 : P3_7_1.BankOK ⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩ :=
  bank_ok 2761 3846 841 45000 637419420909568 6054224845258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3418 : Source env 2416 2539 := .oct rq_4_3418 34200 34200 ⟨ok_4_3418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2527, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_3629 : Request := ⟨⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩, 151, 4, 1, 514127, 78⟩
private theorem ok_4_3629 : P3_7_1.BankOK ⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩ :=
  bank_ok 2655 3695 805 269056 564845889454080 5143603823300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3629 : Source env 2416 2539 := .rect rq_4_3629 15858 ⟨ok_4_3629, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2429, 2466, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_3749 : Request := ⟨⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩, 129, 4, 1, 514127, 173⟩
private theorem ok_4_3749 : P3_7_1.BankOK ⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩ :=
  bank_ok 2336 3253 717 33000 388417536655360 3118989295038 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3749 : Source env 2416 2539 := .oct rq_4_3749 25080 25080 ⟨ok_4_3749, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2495, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_3833 : Request := ⟨⟨⟨2739, 3815, 838, 237573⟩, 624408498012160, 5882140855855⟩, 191, 4, 1, 514127, 134⟩
private theorem ok_4_3833 : P3_7_1.BankOK ⟨⟨2739, 3815, 838, 237573⟩, 624408498012160, 5882140855855⟩ :=
  bank_ok 2739 3815 838 237573 624408498012160 5882140855855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3833 : Source env 2416 2539 := .rect rq_4_3833 16402 ⟨ok_4_3833, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4174 : Request := ⟨⟨⟨2942, 4094, 900, 56000⟩, 773623146872832, 7804631153572⟩, 205, 4, 1, 514127, 298⟩
private theorem ok_4_4174 : P3_7_1.BankOK ⟨⟨2942, 4094, 900, 56000⟩, 773623146872832, 7804631153572⟩ :=
  bank_ok 2942 4094 900 56000 773623146872832 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4174 : Source env 2416 2539 := .oct rq_4_4174 43680 43680 ⟨ok_4_4174, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_4242 : Request := ⟨⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩, 83, 4, 1, 514127, 41⟩
private theorem ok_4_4242 : P3_7_1.BankOK ⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩ :=
  bank_ok 2124 2958 670 318357 298140252241920 2178594767372 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4242 : Source env 2416 2539 := .rect rq_4_4242 8105 ⟨ok_4_4242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2509, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4275 : Request := ⟨⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩, 88, 4, 1, 514127, 144⟩
private theorem ok_4_4275 : P3_7_1.BankOK ⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩ :=
  bank_ok 1762 2449 537 29000 165900282232832 998732697627 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4275 : Source env 2416 2539 := .oct rq_4_4275 23200 23200 ⟨ok_4_4275, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2514, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_4310 : Request := ⟨⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩, 101, 4, 1, 514127, 36⟩
private theorem ok_4_4310 : P3_7_1.BankOK ⟨⟨2890, 4029, 883, 372278⟩, 732655122907136, 7303450408185⟩ :=
  bank_ok 2890 4029 883 372278 732655122907136 7303450408185 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4310 : Source env 2416 2539 := .rect rq_4_4310 12009 ⟨ok_4_4310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2446, 2526, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4346 : Request := ⟨⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩, 185, 4, 1, 514127, 127⟩
private theorem ok_4_4346 : P3_7_1.BankOK ⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩ :=
  bank_ok 2705 3762 843 167836 609925454626816 5649079671086 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4346 : Source env 2416 2539 := .rect rq_4_4346 15655 ⟨ok_4_4346, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4418 : Request := ⟨⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩, 166, 4, 1, 514127, 89⟩
private theorem ok_4_4418 : P3_7_1.BankOK ⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩ :=
  bank_ok 2707 3771 871 255646 626199405527040 5838779305157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4418 : Source env 2416 2539 := .rect rq_4_4418 15689 ⟨ok_4_4418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4526 : Request := ⟨⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩, 129, 4, 1, 514127, 123⟩
private theorem ok_4_4526 : P3_7_1.BankOK ⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩ :=
  bank_ok 2680 3735 834 39000 592529531863040 5473700144587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4526 : Source env 2416 2539 := .oct rq_4_4526 30420 30420 ⟨ok_4_4526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_4607 : Request := ⟨⟨⟨2319, 3230, 723, 42000⟩, 384535242997760, 3068336806767⟩, 135, 4, 1, 514127, 180⟩
private theorem ok_4_4607 : P3_7_1.BankOK ⟨⟨2319, 3230, 723, 42000⟩, 384535242997760, 3068336806767⟩ :=
  bank_ok 2319 3230 723 42000 384535242997760 3068336806767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4607 : Source env 2416 2539 := .oct rq_4_4607 33600 33600 ⟨ok_4_4607, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_5374 : Request := ⟨⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩, 97, 4, 1, 514127, 38⟩
private theorem ok_4_5374 : P3_7_1.BankOK ⟨⟨2700, 3761, 844, 162606⟩, 607946780180480, 5649441748604⟩ :=
  bank_ok 2700 3761 844 162606 607946780180480 5649441748604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5374 : Source env 2416 2539 := .rect rq_4_5374 12265 ⟨ok_4_5374, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2522, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5692 : Request := ⟨⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩, 80, 4, 1, 514127, 34⟩
private theorem ok_4_5692 : P3_7_1.BankOK ⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩ :=
  bank_ok 2424 3379 766 290649 443632820420608 3710802393236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5692 : Source env 2416 2539 := .rect rq_4_5692 10225 ⟨ok_4_5692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2424, 2454, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5866 : Request := ⟨⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩, 134, 4, 1, 514127, 133⟩
private theorem ok_4_5866 : P3_7_1.BankOK ⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩ :=
  bank_ok 2657 3699 823 44000 575379305660416 5251136112303 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5866 : Source env 2416 2539 := .oct rq_4_5866 35200 35200 ⟨ok_4_5866, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6031 : Request := ⟨⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩, 171, 4, 1, 514127, 84⟩
private theorem ok_4_6031 : P3_7_1.BankOK ⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩ :=
  bank_ok 2938 4087 900 177634 771270204719104 7761747413456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6031 : Source env 2416 2539 := .rect rq_4_6031 13441 ⟨ok_4_6031, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2436, 2490, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6090 : Request := ⟨⟨⟨2843, 3946, 891, 491000⟩, 711076290232320, 6877916505063⟩, 53, 4, 1, 514127, 22⟩
private theorem ok_4_6090 : P3_7_1.BankOK ⟨⟨2843, 3946, 891, 491000⟩, 711076290232320, 6877916505063⟩ :=
  bank_ok 2843 3946 891 491000 711076290232320 6877916505063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6090 : Source env 2416 2539 := .rect rq_4_6090 10160 ⟨ok_4_6090, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2507, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6091 : Request := ⟨⟨⟨2882, 4001, 897, 38826⟩, 736860646408192, 7229139425584⟩, 41, 4, 1, 514127, 44⟩
private theorem ok_4_6091 : P3_7_1.BankOK ⟨⟨2882, 4001, 897, 38826⟩, 736860646408192, 7229139425584⟩ :=
  bank_ok 2882 4001 897 38826 736860646408192 7229139425584 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6091 : Source env 2416 2539 := .oct rq_4_6091 31837 31837 ⟨ok_4_6091, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2479, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6092 : Request := ⟨⟨⟨2887, 4014, 900, 38514⟩, 741601451180032, 7324044673252⟩, 43, 4, 1, 514127, 45⟩
private theorem ok_4_6092 : P3_7_1.BankOK ⟨⟨2887, 4014, 900, 38514⟩, 741601451180032, 7324044673252⟩ :=
  bank_ok 2887 4014 900 38514 741601451180032 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6092 : Source env 2416 2539 := .oct rq_4_6092 31581 31581 ⟨ok_4_6092, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6093 : Request := ⟨⟨⟨2856, 3963, 892, 491000⟩, 718995788922880, 6979915891897⟩, 58, 4, 1, 514127, 23⟩
private theorem ok_4_6093 : P3_7_1.BankOK ⟨⟨2856, 3963, 892, 491000⟩, 718995788922880, 6979915891897⟩ :=
  bank_ok 2856 3963 892 491000 718995788922880 6979915891897 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6093 : Source env 2416 2539 := .rect rq_4_6093 10243 ⟨ok_4_6093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6094 : Request := ⟨⟨⟨2877, 3993, 898, 36369⟩, 734618116161536, 7188892355727⟩, 45, 4, 1, 514127, 46⟩
private theorem ok_4_6094 : P3_7_1.BankOK ⟨⟨2877, 3993, 898, 36369⟩, 734618116161536, 7188892355727⟩ :=
  bank_ok 2877 3993 898 36369 734618116161536 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6094 : Source env 2416 2539 := .oct rq_4_6094 29822 29822 ⟨ok_4_6094, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2493, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6095 : Request := ⟨⟨⟨2870, 3983, 897, 37831⟩, 730001877237760, 7124885600581⟩, 47, 4, 1, 514127, 47⟩
private theorem ok_4_6095 : P3_7_1.BankOK ⟨⟨2870, 3983, 897, 37831⟩, 730001877237760, 7124885600581⟩ :=
  bank_ok 2870 3983 897 37831 730001877237760 7124885600581 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6095 : Source env 2416 2539 := .oct rq_4_6095 31021 31021 ⟨ok_4_6095, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2526, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6096 : Request := ⟨⟨⟨2873, 3987, 897, 491000⟩, 731713391558656, 7147964036247⟩, 63, 4, 1, 514127, 24⟩
private theorem ok_4_6096 : P3_7_1.BankOK ⟨⟨2873, 3987, 897, 491000⟩, 731713391558656, 7147964036247⟩ :=
  bank_ok 2873 3987 897 491000 731713391558656 7147964036247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6096 : Source env 2416 2539 := .rect rq_4_6096 10407 ⟨ok_4_6096, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6097 : Request := ⟨⟨⟨2887, 4006, 900, 37498⟩, 741601451180032, 7277124283748⟩, 50, 4, 1, 514127, 48⟩
private theorem ok_4_6097 : P3_7_1.BankOK ⟨⟨2887, 4006, 900, 37498⟩, 741601451180032, 7277124283748⟩ :=
  bank_ok 2887 4006 900 37498 741601451180032 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6097 : Source env 2416 2539 := .oct rq_4_6097 30748 30748 ⟨ok_4_6097, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6098 : Request := ⟨⟨⟨2884, 4004, 900, 37369⟩, 739875361914880, 7265426252962⟩, 52, 4, 1, 514127, 49⟩
private theorem ok_4_6098 : P3_7_1.BankOK ⟨⟨2884, 4004, 900, 37369⟩, 739875361914880, 7265426252962⟩ :=
  bank_ok 2884 4004 900 37369 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6098 : Source env 2416 2539 := .oct rq_4_6098 30642 30642 ⟨ok_4_6098, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6099 : Request := ⟨⟨⟨2858, 3966, 895, 491000⟩, 721956974362624, 7015209148248⟩, 67, 4, 1, 514127, 25⟩
private theorem ok_4_6099 : P3_7_1.BankOK ⟨⟨2858, 3966, 895, 491000⟩, 721956974362624, 7015209148248⟩ :=
  bank_ok 2858 3966 895 491000 721956974362624 7015209148248 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6099 : Source env 2416 2539 := .rect rq_4_6099 10648 ⟨ok_4_6099, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2507, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6100 : Request := ⟨⟨⟨2886, 4005, 900, 37346⟩, 741025851899904, 7271273666377⟩, 54, 4, 1, 514127, 50⟩
private theorem ok_4_6100 : P3_7_1.BankOK ⟨⟨2886, 4005, 900, 37346⟩, 741025851899904, 7271273666377⟩ :=
  bank_ok 2886 4005 900 37346 741025851899904 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6100 : Source env 2416 2539 := .oct rq_4_6100 30623 30623 ⟨ok_4_6100, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6101 : Request := ⟨⟨⟨2892, 4014, 899, 35993⟩, 743856340992000, 7317724355440⟩, 56, 4, 1, 514127, 51⟩
private theorem ok_4_6101 : P3_7_1.BankOK ⟨⟨2892, 4014, 899, 35993⟩, 743856340992000, 7317724355440⟩ :=
  bank_ok 2892 4014 899 35993 743856340992000 7317724355440 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6101 : Source env 2416 2539 := .oct rq_4_6101 29514 29514 ⟨ok_4_6101, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6102 : Request := ⟨⟨⟨2823, 3919, 880, 491000⟩, 693362993659904, 6662895152643⟩, 70, 4, 1, 514127, 26⟩
private theorem ok_4_6102 : P3_7_1.BankOK ⟨⟨2823, 3919, 880, 491000⟩, 693362993659904, 6662895152643⟩ :=
  bank_ok 2823 3919 880 491000 693362993659904 6662895152643 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6102 : Source env 2416 2539 := .rect rq_4_6102 10402 ⟨ok_4_6102, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6103 : Request := ⟨⟨⟨2877, 3992, 898, 36042⟩, 734618116161536, 7183093702342⟩, 58, 4, 1, 514127, 52⟩
private theorem ok_4_6103 : P3_7_1.BankOK ⟨⟨2877, 3992, 898, 36042⟩, 734618116161536, 7183093702342⟩ :=
  bank_ok 2877 3992 898 36042 734618116161536 7183093702342 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6103 : Source env 2416 2539 := .oct rq_4_6103 29554 29554 ⟨ok_4_6103, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6104 : Request := ⟨⟨⟨2894, 4017, 900, 36145⟩, 745637259509760, 7341692793611⟩, 60, 4, 1, 514127, 53⟩
private theorem ok_4_6104 : P3_7_1.BankOK ⟨⟨2894, 4017, 900, 36145⟩, 745637259509760, 7341692793611⟩ :=
  bank_ok 2894 4017 900 36145 745637259509760 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6104 : Source env 2416 2539 := .oct rq_4_6104 29638 29638 ⟨ok_4_6104, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2523, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6105 : Request := ⟨⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩, 76, 4, 1, 514127, 27⟩
private theorem ok_4_6105 : P3_7_1.BankOK ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩ :=
  bank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6105 : Source env 2416 2539 := .rect rq_4_6105 10667 ⟨ok_4_6105, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2436, 2490, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6106 : Request := ⟨⟨⟨2877, 3994, 900, 36311⟩, 735856087007232, 7207128138172⟩, 62, 4, 1, 514127, 54⟩
private theorem ok_4_6106 : P3_7_1.BankOK ⟨⟨2877, 3994, 900, 36311⟩, 735856087007232, 7207128138172⟩ :=
  bank_ok 2877 3994 900 36311 735856087007232 7207128138172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6106 : Source env 2416 2539 := .oct rq_4_6106 29775 29775 ⟨ok_4_6106, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6107 : Request := ⟨⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩, 64, 4, 1, 514127, 55⟩
private theorem ok_4_6107 : P3_7_1.BankOK ⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩ :=
  bank_ok 2888 4006 900 36582 742177286651904 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6107 : Source env 2416 2539 := .oct rq_4_6107 29997 29997 ⟨ok_4_6107, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6108 : Request := ⟨⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩, 79, 4, 1, 514127, 28⟩
private theorem ok_4_6108 : P3_7_1.BankOK ⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩ :=
  bank_ok 2863 3974 893 491000 723565095157760 7048653129790 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6108 : Source env 2416 2539 := .rect rq_4_6108 10742 ⟨ok_4_6108, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6109 : Request := ⟨⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩, 65, 4, 1, 514127, 56⟩
private theorem ok_4_6109 : P3_7_1.BankOK ⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩ :=
  bank_ok 2873 3988 899 35580 732947782041600 7166117956990 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6109 : Source env 2416 2539 := .oct rq_4_6109 28464 28464 ⟨ok_4_6109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6110 : Request := ⟨⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩, 67, 4, 1, 514127, 57⟩
private theorem ok_4_6110 : P3_7_1.BankOK ⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩ :=
  bank_ok 2871 3985 896 36146 729955563470848 7130242308148 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6110 : Source env 2416 2539 := .oct rq_4_6110 28916 28916 ⟨ok_4_6110, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6111 : Request := ⟨⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩, 83, 4, 1, 514127, 29⟩
private theorem ok_4_6111 : P3_7_1.BankOK ⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩ :=
  bank_ok 2872 3987 897 491000 731142651379712 7147964036247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6111 : Source env 2416 2539 := .rect rq_4_6111 10783 ⟨ok_4_6111, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6112 : Request := ⟨⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩, 69, 4, 1, 514127, 58⟩
private theorem ok_4_6112 : P3_7_1.BankOK ⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩ :=
  bank_ok 2883 4001 899 36222 738678512025600 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6112 : Source env 2416 2539 := .oct rq_4_6112 28977 28977 ⟨ok_4_6112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6113 : Request := ⟨⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩, 71, 4, 1, 514127, 59⟩
private theorem ok_4_6113 : P3_7_1.BankOK ⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩ :=
  bank_ok 2882 3997 898 36808 737482654089216 7212118847807 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6113 : Source env 2416 2539 := .oct rq_4_6113 30182 30182 ⟨ok_4_6113, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6114 : Request := ⟨⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩, 86, 4, 1, 514127, 30⟩
private theorem ok_4_6114 : P3_7_1.BankOK ⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩ :=
  bank_ok 2861 3967 893 491000 722432683409408 7008731334800 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6114 : Source env 2416 2539 := .rect rq_4_6114 10837 ⟨ok_4_6114, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6115 : Request := ⟨⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩, 72, 4, 1, 514127, 60⟩
private theorem ok_4_6115 : P3_7_1.BankOK ⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩ :=
  bank_ok 2872 3986 895 36090 729908166787072 7129824657368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6115 : Source env 2416 2539 := .oct rq_4_6115 28872 28872 ⟨ok_4_6115, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6116 : Request := ⟨⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩, 74, 4, 1, 514127, 61⟩
private theorem ok_4_6116 : P3_7_1.BankOK ⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩ :=
  bank_ok 2891 4015 900 35118 743906210217984 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6116 : Source env 2416 2539 := .oct rq_4_6116 28094 28094 ⟨ok_4_6116, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2523, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_4_6117 : Request := ⟨⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩, 90, 4, 1, 514127, 31⟩
private theorem ok_4_6117 : P3_7_1.BankOK ⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩ :=
  bank_ok 2877 3989 900 491000 735856087007232 7178098913777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6117 : Source env 2416 2539 := .rect rq_4_6117 10965 ⟨ok_4_6117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2436, 2490, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6118 : Request := ⟨⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩, 75, 4, 1, 514127, 62⟩
private theorem ok_4_6118 : P3_7_1.BankOK ⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩ :=
  bank_ok 2870 3982 894 35973 728152832737280 7100634982783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6118 : Source env 2416 2539 := .oct rq_4_6118 28778 28778 ⟨ok_4_6118, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2436, 2490, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_176 : Request := ⟨⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩, 137, 5, 1, 642659, 175⟩
private theorem ok_5_176 : P3_7_1.BankOK ⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩ :=
  bank_ok 2407 3354 750 35000 429773036716032 3564217164630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_176 : Source env 2416 2539 := .oct rq_5_176 26600 26600 ⟨ok_5_176, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_208 : Request := ⟨⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩, 118, 5, 1, 642659, 65⟩
private theorem ok_5_208 : P3_7_1.BankOK ⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩ :=
  bank_ok 2205 3068 691 231648 331889402445824 2509912385199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_208 : Source env 2416 2539 := .rect rq_5_208 10386 ⟨ok_5_208, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2442, 2512, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_232 : Request := ⟨⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩, 115, 5, 1, 642659, 49⟩
private theorem ok_5_232 : P3_7_1.BankOK ⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩ :=
  bank_ok 2459 3426 776 407317 462638411153408 3918916273623 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_232 : Source env 2416 2539 := .rect rq_5_232 11958 ⟨ok_5_232, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_316 : Request := ⟨⟨⟨2697, 3753, 839, 462493⟩, 603712126976000, 5584994692283⟩, 118, 5, 1, 642659, 44⟩
private theorem ok_5_316 : P3_7_1.BankOK ⟨⟨2697, 3753, 839, 462493⟩, 603712126976000, 5584994692283⟩ :=
  bank_ok 2697 3753 839 462493 603712126976000 5584994692283 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_316 : Source env 2416 2539 := .rect rq_5_316 13278 ⟨ok_5_316, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_725 : Request := ⟨⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩, 79, 5, 1, 642659, 82⟩
private theorem ok_5_725 : P3_7_1.BankOK ⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩ :=
  bank_ok 2366 3298 724 26000 402633097216000 3284774872818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_725 : Source env 2416 2539 := .oct rq_5_725 19760 19760 ⟨ok_5_725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2454, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_788 : Request := ⟨⟨⟨2353, 3271, 720, 45000⟩, 396027872149504, 3185224377621⟩, 171, 5, 1, 642659, 375⟩
private theorem ok_5_788 : P3_7_1.BankOK ⟨⟨2353, 3271, 720, 45000⟩, 396027872149504, 3185224377621⟩ :=
  bank_ok 2353 3271 720 45000 396027872149504 3185224377621 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_788 : Source env 2416 2539 := .oct rq_5_788 34200 34200 ⟨ok_5_788, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2455, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_800 : Request := ⟨⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩, 205, 5, 1, 642659, 311⟩
private theorem ok_5_800 : P3_7_1.BankOK ⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩ :=
  bank_ok 2893 4023 892 54000 740034572189696 7326066097427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_800 : Source env 2416 2539 := .oct rq_5_800 41040 41040 ⟨ok_5_800, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2436, 2490, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_836 : Request := ⟨⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩, 140, 5, 1, 642659, 187⟩
private theorem ok_5_836 : P3_7_1.BankOK ⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩ :=
  bank_ok 2332 3245 734 41000 393856712704000 3151184620261 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_836 : Source env 2416 2539 := .oct rq_5_836 31980 31980 ⟨ok_5_836, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2525, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1062 : Request := ⟨⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩, 102, 5, 1, 642659, 35⟩
private theorem ok_5_1062 : P3_7_1.BankOK ⟨⟨2956, 4120, 900, 234131⟩, 781888204570624, 7965324963082⟩ :=
  bank_ok 2956 4120 900 234131 781888204570624 7965324963082 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1062 : Source env 2416 2539 := .rect rq_5_1062 11208 ⟨ok_5_1062, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2432, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1202 : Request := ⟨⟨⟨2918, 4062, 900, 178418⟩, 759562179969024, 7609900171556⟩, 146, 5, 1, 642659, 58⟩
private theorem ok_5_1202 : P3_7_1.BankOK ⟨⟨2918, 4062, 900, 178418⟩, 759562179969024, 7609900171556⟩ :=
  bank_ok 2918 4062 900 178418 759562179969024 7609900171556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1202 : Source env 2416 2539 := .rect rq_5_1202 12922 ⟨ok_5_1202, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1249 : Request := ⟨⟨⟨2700, 3759, 855, 39000⟩, 613926929694720, 5696707304429⟩, 119, 5, 1, 642659, 103⟩
private theorem ok_5_1249 : P3_7_1.BankOK ⟨⟨2700, 3759, 855, 39000⟩, 613926929694720, 5696707304429⟩ :=
  bank_ok 2700 3759 855 39000 613926929694720 5696707304429 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1249 : Source env 2416 2539 := .oct rq_5_1249 31200 31200 ⟨ok_5_1249, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1302 : Request := ⟨⟨⟨2267, 3156, 727, 34000⟩, 366990927593472, 2859740522231⟩, 81, 5, 1, 642659, 80⟩
private theorem ok_5_1302 : P3_7_1.BankOK ⟨⟨2267, 3156, 727, 34000⟩, 366990927593472, 2859740522231⟩ :=
  bank_ok 2267 3156 727 34000 366990927593472 2859740522231 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1302 : Source env 2416 2539 := .oct rq_5_1302 27880 27880 ⟨ok_5_1302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1310 : Request := ⟨⟨⟨1943, 2700, 606, 277182⟩, 226331108311040, 1502025507130⟩, 120, 5, 1, 642659, 91⟩
private theorem ok_5_1310 : P3_7_1.BankOK ⟨⟨1943, 2700, 606, 277182⟩, 226331108311040, 1502025507130⟩ :=
  bank_ok 1943 2700 606 277182 226331108311040 1502025507130 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1310 : Source env 2416 2539 := .rect rq_5_1310 12819 ⟨ok_5_1310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2423, 2444, 2515, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1315 : Request := ⟨⟨⟨2300, 3201, 711, 34000⟩, 372756540555264, 2941996167941⟩, 103, 5, 1, 642659, 108⟩
private theorem ok_5_1315 : P3_7_1.BankOK ⟨⟨2300, 3201, 711, 34000⟩, 372756540555264, 2941996167941⟩ :=
  bank_ok 2300 3201 711 34000 372756540555264 2941996167941 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1315 : Source env 2416 2539 := .oct rq_5_1315 27200 27200 ⟨ok_5_1315, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2420, 2433, 2477, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1413 : Request := ⟨⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩, 103, 5, 1, 642659, 48⟩
private theorem ok_5_1413 : P3_7_1.BankOK ⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩ :=
  bank_ok 2374 3304 722 167306 404834929344512 3296942877870 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1413 : Source env 2416 2539 := .rect rq_5_1413 10771 ⟨ok_5_1413, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1471 : Request := ⟨⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩, 101, 5, 1, 642659, 47⟩
private theorem ok_5_1471 : P3_7_1.BankOK ⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩ :=
  bank_ok 2286 3182 723 167692 372375348051968 2923847231903 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1471 : Source env 2416 2539 := .rect rq_5_1471 10221 ⟨ok_5_1471, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1495 : Request := ⟨⟨⟨2609, 3635, 826, 398716⟩, 553861030084608, 4978065133717⟩, 126, 5, 1, 642659, 52⟩
private theorem ok_5_1495 : P3_7_1.BankOK ⟨⟨2609, 3635, 826, 398716⟩, 553861030084608, 4978065133717⟩ :=
  bank_ok 2609 3635 826 398716 553861030084608 4978065133717 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1495 : Source env 2416 2539 := .rect rq_5_1495 13259 ⟨ok_5_1495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1575 : Request := ⟨⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩, 158, 5, 1, 642659, 182⟩
private theorem ok_5_1575 : P3_7_1.BankOK ⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩ :=
  bank_ok 2647 3684 837 45000 577864098906112 5251147258142 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1575 : Source env 2416 2539 := .oct rq_5_1575 35100 35100 ⟨ok_5_1575, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2429, 2465, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1685 : Request := ⟨⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩, 175, 5, 1, 642659, 290⟩
private theorem ok_5_1685 : P3_7_1.BankOK ⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩ :=
  bank_ok 2529 3516 770 55000 489776785653760 4234633782798 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1685 : Source env 2416 2539 := .oct rq_5_1685 44000 44000 ⟨ok_5_1685, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_1810 : Request := ⟨⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩, 155, 5, 1, 642659, 145⟩
private theorem ok_5_1810 : P3_7_1.BankOK ⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩ :=
  bank_ok 2950 4111 900 44000 778340368384000 7909447957828 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1810 : Source env 2416 2539 := .oct rq_5_1810 34320 34320 ⟨ok_5_1810, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_2006 : Request := ⟨⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩, 212, 5, 1, 642659, 163⟩
private theorem ok_5_2006 : P3_7_1.BankOK ⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩ :=
  bank_ok 2956 4112 882 230104 769950302863360 7791928746712 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2006 : Source env 2416 2539 := .rect rq_5_2006 21573 ⟨ok_5_2006, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2049 : Request := ⟨⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩, 164, 5, 1, 642659, 205⟩
private theorem ok_5_2049 : P3_7_1.BankOK ⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩ :=
  bank_ok 2664 3708 831 41000 583038043947008 5332319377568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2049 : Source env 2416 2539 := .oct rq_5_2049 31160 31160 ⟨ok_5_2049, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_2088 : Request := ⟨⟨⟨2956, 4114, 900, 259369⟩, 781888204570624, 7928043898652⟩, 123, 5, 1, 642659, 43⟩
private theorem ok_5_2088 : P3_7_1.BankOK ⟨⟨2956, 4114, 900, 259369⟩, 781888204570624, 7928043898652⟩ :=
  bank_ok 2956 4114 900 259369 781888204570624 7928043898652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2088 : Source env 2416 2539 := .rect rq_5_2088 14522 ⟨ok_5_2088, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2093 : Request := ⟨⟨⟨2815, 3917, 881, 191787⟩, 689559008968704, 6657814132531⟩, 147, 5, 1, 642659, 63⟩
private theorem ok_5_2093 : P3_7_1.BankOK ⟨⟨2815, 3917, 881, 191787⟩, 689559008968704, 6657814132531⟩ :=
  bank_ok 2815 3917 881 191787 689559008968704 6657814132531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2093 : Source env 2416 2539 := .rect rq_5_2093 17181 ⟨ok_5_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2446, 2526, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2171 : Request := ⟨⟨⟨2545, 3545, 781, 212392⟩, 502121356591104, 4396376768130⟩, 75, 5, 1, 642659, 30⟩
private theorem ok_5_2171 : P3_7_1.BankOK ⟨⟨2545, 3545, 781, 212392⟩, 502121356591104, 4396376768130⟩ :=
  bank_ok 2545 3545 781 212392 502121356591104 4396376768130 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2171 : Source env 2416 2539 := .rect rq_5_2171 12042 ⟨ok_5_2171, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2523, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2317 : Request := ⟨⟨⟨2342, 3262, 732, 172781⟩, 396833498857472, 3197901485155⟩, 115, 5, 1, 642659, 56⟩
private theorem ok_5_2317 : P3_7_1.BankOK ⟨⟨2342, 3262, 732, 172781⟩, 396833498857472, 3197901485155⟩ :=
  bank_ok 2342 3262 732 172781 396833498857472 3197901485155 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2317 : Source env 2416 2539 := .rect rq_5_2317 11681 ⟨ok_5_2317, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2474 : Request := ⟨⟨⟨2967, 4131, 900, 451968⟩, 788414654840832, 8033982979498⟩, 110, 5, 1, 642659, 39⟩
private theorem ok_5_2474 : P3_7_1.BankOK ⟨⟨2967, 4131, 900, 451968⟩, 788414654840832, 8033982979498⟩ :=
  bank_ok 2967 4131 900 451968 788414654840832 8033982979498 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2474 : Source env 2416 2539 := .rect rq_5_2474 17985 ⟨ok_5_2474, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2574 : Request := ⟨⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩, 192, 5, 1, 642659, 109⟩
private theorem ok_5_2574 : P3_7_1.BankOK ⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩ :=
  bank_ok 2911 4053 900 200236 755486691426304 7555733962577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2574 : Source env 2416 2539 := .rect rq_5_2574 19930 ⟨ok_5_2574, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2600 : Request := ⟨⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩, 117, 5, 1, 642659, 64⟩
private theorem ok_5_2600 : P3_7_1.BankOK ⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩ :=
  bank_ok 2212 3080 701 243597 337904872980480 2570154198570 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2600 : Source env 2416 2539 := .rect rq_5_2600 10018 ⟨ok_5_2600, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2705 : Request := ⟨⟨⟨2970, 4140, 895, 49000⟩, 786855540817920, 8055390593432⟩, 126, 5, 1, 642659, 102⟩
private theorem ok_5_2705 : P3_7_1.BankOK ⟨⟨2970, 4140, 895, 49000⟩, 786855540817920, 8055390593432⟩ :=
  bank_ok 2970 4140 895 49000 786855540817920 8055390593432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2705 : Source env 2416 2539 := .oct rq_5_2705 40180 40180 ⟨ok_5_2705, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_2724 : Request := ⟨⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩, 151, 5, 1, 642659, 100⟩
private theorem ok_5_2724 : P3_7_1.BankOK ⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩ :=
  bank_ok 2392 3331 730 198158 415199367790592 3413617764128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2724 : Source env 2416 2539 := .rect rq_5_2724 16017 ⟨ok_5_2724, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2448, 2529, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2971 : Request := ⟨⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩, 208, 5, 1, 642659, 146⟩
private theorem ok_5_2971 : P3_7_1.BankOK ⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩ :=
  bank_ok 2873 3999 900 204438 733564554706944 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2971 : Source env 2416 2539 := .rect rq_5_2971 18830 ⟨ok_5_2971, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3053 : Request := ⟨⟨⟨2836, 3947, 863, 37000⟩, 690242923266048, 6714786036576⟩, 129, 5, 1, 642659, 115⟩
private theorem ok_5_3053 : P3_7_1.BankOK ⟨⟨2836, 3947, 863, 37000⟩, 690242923266048, 6714786036576⟩ :=
  bank_ok 2836 3947 863 37000 690242923266048 6714786036576 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3053 : Source env 2416 2539 := .oct rq_5_3053 28860 28860 ⟨ok_5_3053, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2448, 2528, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3173 : Request := ⟨⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩, 114, 5, 1, 642659, 94⟩
private theorem ok_5_3173 : P3_7_1.BankOK ⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩ :=
  bank_ok 2762 3847 851 48000 643688318894080 6115292140569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3173 : Source env 2416 2539 := .oct rq_5_3173 40320 40320 ⟨ok_5_3173, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3242 : Request := ⟨⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩, 209, 5, 1, 642659, 318⟩
private theorem ok_5_3242 : P3_7_1.BankOK ⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩ :=
  bank_ok 2952 4110 900 57000 779522035679232 7903255911012 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3242 : Source env 2416 2539 := .oct rq_5_3242 43320 43320 ⟨ok_5_3242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3277 : Request := ⟨⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩, 156, 5, 1, 642659, 74⟩
private theorem ok_5_3277 : P3_7_1.BankOK ⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩ :=
  bank_ok 2679 3731 843 413317 596861554524160 5500479113802 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3277 : Source env 2416 2539 := .rect rq_5_3277 12882 ⟨ok_5_3277, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2420, 2433, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3333 : Request := ⟨⟨⟨2503, 3484, 767, 50000⟩, 477160062058496, 4099334659426⟩, 182, 5, 1, 642659, 353⟩
private theorem ok_5_3333 : P3_7_1.BankOK ⟨⟨2503, 3484, 767, 50000⟩, 477160062058496, 4099334659426⟩ :=
  bank_ok 2503 3484 767 50000 477160062058496 4099334659426 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3333 : Source env 2416 2539 := .oct rq_5_3333 38000 38000 ⟨ok_5_3333, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2448, 2528, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3488 : Request := ⟨⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩, 123, 5, 1, 642659, 141⟩
private theorem ok_5_3488 : P3_7_1.BankOK ⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩ :=
  bank_ok 2395 3334 734 36000 418097452810240 3438114609201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3488 : Source env 2416 2539 := .oct rq_5_3488 28080 28080 ⟨ok_5_3488, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2455, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3515 : Request := ⟨⟨⟨2951, 4108, 900, 43000⟩, 778931083935744, 7890881712162⟩, 143, 5, 1, 642659, 124⟩
private theorem ok_5_3515 : P3_7_1.BankOK ⟨⟨2951, 4108, 900, 43000⟩, 778931083935744, 7890881712162⟩ :=
  bank_ok 2951 4108 900 43000 778931083935744 7890881712162 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3515 : Source env 2416 2539 := .oct rq_5_3515 33540 33540 ⟨ok_5_3515, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2512, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3548 : Request := ⟨⟨⟨2546, 3541, 776, 183962⟩, 500117632974848, 4358586091658⟩, 154, 5, 1, 642659, 90⟩
private theorem ok_5_3548 : P3_7_1.BankOK ⟨⟨2546, 3541, 776, 183962⟩, 500117632974848, 4358586091658⟩ :=
  bank_ok 2546 3541 776 183962 500117632974848 4358586091658 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3548 : Source env 2416 2539 := .rect rq_5_3548 13566 ⟨ok_5_3548, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2523, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3608 : Request := ⟨⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩, 180, 5, 1, 642659, 270⟩
private theorem ok_5_3608 : P3_7_1.BankOK ⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩ :=
  bank_ok 2640 3676 821 49000 566118976323584 5136978111078 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3608 : Source env 2416 2539 := .oct rq_5_3608 38220 38220 ⟨ok_5_3608, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3663 : Request := ⟨⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩, 92, 5, 1, 642659, 34⟩
private theorem ok_5_3663 : P3_7_1.BankOK ⟨⟨2680, 3732, 845, 178241⟩, 598432084131840, 5515359066045⟩ :=
  bank_ok 2680 3732 845 178241 598432084131840 5515359066045 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3663 : Source env 2416 2539 := .rect rq_5_3663 11152 ⟨ok_5_3663, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3754 : Request := ⟨⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩, 216, 5, 1, 642659, 155⟩
private theorem ok_5_3754 : P3_7_1.BankOK ⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩ :=
  bank_ok 2970 4130 900 282529 790199555850240 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3754 : Source env 2416 2539 := .rect rq_5_3754 19034 ⟨ok_5_3754, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3846 : Request := ⟨⟨⟨2969, 4130, 900, 70000⟩, 789604352655360, 8027724772252⟩, 221, 5, 1, 642659, 379⟩
private theorem ok_5_3846 : P3_7_1.BankOK ⟨⟨2969, 4130, 900, 70000⟩, 789604352655360, 8027724772252⟩ :=
  bank_ok 2969 4130 900 70000 789604352655360 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3846 : Source env 2416 2539 := .oct rq_5_3846 54600 54600 ⟨ok_5_3846, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2512, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3916 : Request := ⟨⟨⟨2659, 3702, 837, 36000⟩, 583755827249152, 5334271623575⟩, 76, 5, 1, 642659, 62⟩
private theorem ok_5_3916 : P3_7_1.BankOK ⟨⟨2659, 3702, 837, 36000⟩, 583755827249152, 5334271623575⟩ :=
  bank_ok 2659 3702 837 36000 583755827249152 5334271623575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3916 : Source env 2416 2539 := .oct rq_5_3916 28800 28800 ⟨ok_5_3916, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_3944 : Request := ⟨⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩, 202, 5, 1, 642659, 136⟩
private theorem ok_5_3944 : P3_7_1.BankOK ⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩ :=
  bank_ok 2821 3924 890 272046 698204157640704 6749238215659 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3944 : Source env 2416 2539 := .rect rq_5_3944 17714 ⟨ok_5_3944, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2436, 2490, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_4084 : Request := ⟨⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩, 144, 5, 1, 642659, 128⟩
private theorem ok_5_4084 : P3_7_1.BankOK ⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩ :=
  bank_ok 2958 4121 900 41000 783072706166784 7971550045063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4084 : Source env 2416 2539 := .oct rq_5_4084 31980 31980 ⟨ok_5_4084, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_4320 : Request := ⟨⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩, 74, 5, 1, 642659, 58⟩
private theorem ok_5_4320 : P3_7_1.BankOK ⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩ :=
  bank_ok 2875 4008 887 36000 726656194969600 7206893744305 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4320 : Source env 2416 2539 := .oct rq_5_4320 28800 28800 ⟨ok_5_4320, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_4579 : Request := ⟨⟨⟨2311, 3218, 712, 178823⟩, 377163009228800, 2995876885496⟩, 175, 5, 1, 642659, 184⟩
private theorem ok_5_4579 : P3_7_1.BankOK ⟨⟨2311, 3218, 712, 178823⟩, 377163009228800, 2995876885496⟩ :=
  bank_ok 2311 3218 712 178823 377163009228800 2995876885496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4579 : Source env 2416 2539 := .rect rq_5_4579 17513 ⟨ok_5_4579, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_4707 : Request := ⟨⟨⟨2731, 3803, 838, 254509⟩, 620332591874048, 5822778957971⟩, 91, 5, 1, 642659, 33⟩
private theorem ok_5_4707 : P3_7_1.BankOK ⟨⟨2731, 3803, 838, 254509⟩, 620332591874048, 5822778957971⟩ :=
  bank_ok 2731 3803 838 254509 620332591874048 5822778957971 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4707 : Source env 2416 2539 := .rect rq_5_4707 10328 ⟨ok_5_4707, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5067 : Request := ⟨⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩, 178, 5, 1, 642659, 86⟩
private theorem ok_5_5067 : P3_7_1.BankOK ⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩ :=
  bank_ok 2916 4057 900 267776 758396573712384 7579775322151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5067 : Source env 2416 2539 := .rect rq_5_5067 14331 ⟨ok_5_5067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5212 : Request := ⟨⟨⟨2649, 3686, 804, 340803⟩, 561462526607360, 5098448180567⟩, 108, 5, 1, 642659, 42⟩
private theorem ok_5_5212 : P3_7_1.BankOK ⟨⟨2649, 3686, 804, 340803⟩, 561462526607360, 5098448180567⟩ :=
  bank_ok 2649 3686 804 340803 561462526607360 5098448180567 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5212 : Source env 2416 2539 := .rect rq_5_5212 11553 ⟨ok_5_5212, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5392 : Request := ⟨⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩, 106, 5, 1, 642659, 36⟩
private theorem ok_5_5392 : P3_7_1.BankOK ⟨⟨2967, 4133, 900, 283752⟩, 788414654840832, 8046509347337⟩ :=
  bank_ok 2967 4133 900 283752 788414654840832 8046509347337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5392 : Source env 2416 2539 := .rect rq_5_5392 13325 ⟨ok_5_5392, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2509, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5443 : Request := ⟨⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩, 115, 5, 1, 642659, 41⟩
private theorem ok_5_5443 : P3_7_1.BankOK ⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩ :=
  bank_ok 2859 3980 879 195067 712714234101760 6996544457228 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5443 : Source env 2416 2539 := .rect rq_5_5443 12537 ⟨ok_5_5443, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2420, 2433, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5539 : Request := ⟨⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩, 180, 5, 1, 642659, 201⟩
private theorem ok_5_5539 : P3_7_1.BankOK ⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩ :=
  bank_ok 2904 4043 892 53000 746351146565632 7443996097137 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5539 : Source env 2416 2539 := .oct rq_5_5539 41340 41340 ⟨ok_5_5539, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2420, 2433, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_5590 : Request := ⟨⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩, 80, 5, 1, 642659, 29⟩
private theorem ok_5_5590 : P3_7_1.BankOK ⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩ :=
  bank_ok 2719 3791 834 333288 612018862161920 5742410692987 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5590 : Source env 2416 2539 := .rect rq_5_5590 10895 ⟨ok_5_5590, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2433, 2480, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5806 : Request := ⟨⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩, 133, 5, 1, 642659, 174⟩
private theorem ok_5_5806 : P3_7_1.BankOK ⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩ :=
  bank_ok 2353 3278 748 33000 407630686453760 3303649678098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5806 : Source env 2416 2539 := .oct rq_5_5806 25080 25080 ⟨ok_5_5806, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_5839 : Request := ⟨⟨⟨2725, 3790, 833, 212987⟩, 614486547890176, 5732180638855⟩, 206, 5, 1, 642659, 181⟩
private theorem ok_5_5839 : P3_7_1.BankOK ⟨⟨2725, 3790, 833, 212987⟩, 614486547890176, 5732180638855⟩ :=
  bank_ok 2725 3790 833 212987 614486547890176 5732180638855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5839 : Source env 2416 2539 := .rect rq_5_5839 20047 ⟨ok_5_5839, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5910 : Request := ⟨⟨⟨2099, 2925, 655, 214435⟩, 285403282145280, 2064677238424⟩, 67, 5, 1, 642659, 32⟩
private theorem ok_5_5910 : P3_7_1.BankOK ⟨⟨2099, 2925, 655, 214435⟩, 285403282145280, 2064677238424⟩ :=
  bank_ok 2099 2925 655 214435 285403282145280 2064677238424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5910 : Source env 2416 2539 := .rect rq_5_5910 8538 ⟨ok_5_5910, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2523, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5915 : Request := ⟨⟨⟨1877, 2614, 586, 30000⟩, 204212963901440, 1318521961983⟩, 64, 5, 1, 642659, 78⟩
private theorem ok_5_5915 : P3_7_1.BankOK ⟨⟨1877, 2614, 586, 30000⟩, 204212963901440, 1318521961983⟩ :=
  bank_ok 1877 2614 586 30000 204212963901440 1318521961983 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5915 : Source env 2416 2539 := .oct rq_5_5915 24600 24600 ⟨ok_5_5915, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2513, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_5919 : Request := ⟨⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩, 75, 5, 1, 642659, 72⟩
private theorem ok_5_5919 : P3_7_1.BankOK ⟨⟨2397, 3340, 733, 30000⟩, 418446105378816, 3454407133400⟩ :=
  bank_ok 2397 3340 733 30000 418446105378816 3454407133400 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5919 : Source env 2416 2539 := .oct rq_5_5919 23400 23400 ⟨ok_5_5919, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_5933 : Request := ⟨⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩, 82, 5, 1, 642659, 66⟩
private theorem ok_5_5933 : P3_7_1.BankOK ⟨⟨2778, 3867, 867, 33000⟩, 661342318493696, 6308942916944⟩ :=
  bank_ok 2778 3867 867 33000 661342318493696 6308942916944 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5933 : Source env 2416 2539 := .oct rq_5_5933 25740 25740 ⟨ok_5_5933, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2522, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_5947 : Request := ⟨⟨⟨1901, 2650, 589, 375523⟩, 210923565875200, 1383373535668⟩, 58, 5, 1, 642659, 31⟩
private theorem ok_5_5947 : P3_7_1.BankOK ⟨⟨1901, 2650, 589, 375523⟩, 210923565875200, 1383373535668⟩ :=
  bank_ok 1901 2650 589 375523 210923565875200 1383373535668 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5947 : Source env 2416 2539 := .rect rq_5_5947 6773 ⟨ok_5_5947, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5967 : Request := ⟨⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩, 119, 5, 1, 642659, 71⟩
private theorem ok_5_5967 : P3_7_1.BankOK ⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩ :=
  bank_ok 2197 3058 670 235558 321587187023872 2424808454322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5967 : Source env 2416 2539 := .rect rq_5_5967 9808 ⟨ok_5_5967, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5973 : Request := ⟨⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩, 185, 5, 1, 642659, 92⟩
private theorem ok_5_5973 : P3_7_1.BankOK ⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩ :=
  bank_ok 2940 4094 900 404909 772446203412480 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5973 : Source env 2416 2539 := .rect rq_5_5973 17233 ⟨ok_5_5973, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6046 : Request := ⟨⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩, 106, 5, 1, 642659, 37⟩
private theorem ok_5_6046 : P3_7_1.BankOK ⟨⟨2794, 3890, 897, 348487⟩, 687350201188352, 6602512100349⟩ :=
  bank_ok 2794 3890 897 348487 687350201188352 6602512100349 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6046 : Source env 2416 2539 := .rect rq_5_6046 11533 ⟨ok_5_6046, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2432, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6079 : Request := ⟨⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩, 160, 5, 1, 642659, 151⟩
private theorem ok_5_6079 : P3_7_1.BankOK ⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩ :=
  bank_ok 2929 4076 900 48000 765989902090240 7694683066018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6079 : Source env 2416 2539 := .oct rq_5_6079 38400 38400 ⟨ok_5_6079, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6120 : Request := ⟨⟨⟨2519, 3505, 758, 220779⟩, 479687601029120, 4141151361624⟩, 187, 5, 1, 642659, 180⟩
private theorem ok_5_6120 : P3_7_1.BankOK ⟨⟨2519, 3505, 758, 220779⟩, 479687601029120, 4141151361624⟩ :=
  bank_ok 2519 3505 758 220779 479687601029120 4141151361624 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6120 : Source env 2416 2539 := .rect rq_5_6120 19675 ⟨ok_5_6120, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6152 : Request := ⟨⟨⟨2140, 2982, 685, 356087⟩, 308309538897920, 2274756952765⟩, 110, 5, 1, 642659, 61⟩
private theorem ok_5_6152 : P3_7_1.BankOK ⟨⟨2140, 2982, 685, 356087⟩, 308309538897920, 2274756952765⟩ :=
  bank_ok 2140 2982 685 356087 308309538897920 2274756952765 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6152 : Source env 2416 2539 := .rect rq_5_6152 9020 ⟨ok_5_6152, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2433, 2480, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6287 : Request := ⟨⟨⟨2891, 4013, 899, 47558⟩, 743280082944000, 7311853329490⟩, 47, 5, 1, 642659, 39⟩
private theorem ok_5_6287 : P3_7_1.BankOK ⟨⟨2891, 4013, 899, 47558⟩, 743280082944000, 7311853329490⟩ :=
  bank_ok 2891 4013 899 47558 743280082944000 7311853329490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6287 : Source env 2416 2539 := .oct rq_5_6287 38997 38997 ⟨ok_5_6287, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2479, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6288 : Request := ⟨⟨⟨2855, 3962, 889, 491000⟩, 716601580584960, 6956027755046⟩, 53, 5, 1, 642659, 20⟩
private theorem ok_5_6288 : P3_7_1.BankOK ⟨⟨2855, 3962, 889, 491000⟩, 716601580584960, 6956027755046⟩ :=
  bank_ok 2855 3962 889 491000 716601580584960 6956027755046 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6288 : Source env 2416 2539 := .rect rq_5_6288 13327 ⟨ok_5_6288, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6289 : Request := ⟨⟨⟨2865, 3976, 894, 44791⟩, 725312771194880, 7066224421058⟩, 48, 5, 1, 642659, 40⟩
private theorem ok_5_6289 : P3_7_1.BankOK ⟨⟨2865, 3976, 894, 44791⟩, 725312771194880, 7066224421058⟩ :=
  bank_ok 2865 3976 894 44791 725312771194880 7066224421058 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6289 : Source env 2416 2539 := .oct rq_5_6289 36728 36728 ⟨ok_5_6289, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6290 : Request := ⟨⟨⟨2876, 3993, 898, 43254⟩, 734045915578368, 7188892355727⟩, 49, 5, 1, 642659, 41⟩
private theorem ok_5_6290 : P3_7_1.BankOK ⟨⟨2876, 3993, 898, 43254⟩, 734045915578368, 7188892355727⟩ :=
  bank_ok 2876 3993 898 43254 734045915578368 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6290 : Source env 2416 2539 := .oct rq_5_6290 35468 35468 ⟨ok_5_6290, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2479, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6291 : Request := ⟨⟨⟨2880, 3995, 899, 491000⟩, 736956815769600, 7206722566840⟩, 58, 5, 1, 642659, 21⟩
private theorem ok_5_6291 : P3_7_1.BankOK ⟨⟨2880, 3995, 899, 491000⟩, 736956815769600, 7206722566840⟩ :=
  bank_ok 2880 3995 899 491000 736956815769600 7206722566840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6291 : Source env 2416 2539 := .rect rq_5_6291 12319 ⟨ok_5_6291, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6292 : Request := ⟨⟨⟨2883, 4003, 898, 43521⟩, 738056268677120, 7247054320437⟩, 51, 5, 1, 642659, 42⟩
private theorem ok_5_6292 : P3_7_1.BankOK ⟨⟨2883, 4003, 898, 43521⟩, 738056268677120, 7247054320437⟩ :=
  bank_ok 2883 4003 898 43521 738056268677120 7247054320437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6292 : Source env 2416 2539 := .oct rq_5_6292 35687 35687 ⟨ok_5_6292, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6293 : Request := ⟨⟨⟨2870, 3982, 898, 42330⟩, 730617661095936, 7125282253237⟩, 52, 5, 1, 642659, 43⟩
private theorem ok_5_6293 : P3_7_1.BankOK ⟨⟨2870, 3982, 898, 42330⟩, 730617661095936, 7125282253237⟩ :=
  bank_ok 2870 3982 898 42330 730617661095936 7125282253237 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6293 : Source env 2416 2539 := .oct rq_5_6293 34710 34710 ⟨ok_5_6293, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6294 : Request := ⟨⟨⟨2871, 3984, 895, 491000⟩, 729338697744384, 7118306139672⟩, 62, 5, 1, 642659, 22⟩
private theorem ok_5_6294 : P3_7_1.BankOK ⟨⟨2871, 3984, 895, 491000⟩, 729338697744384, 7118306139672⟩ :=
  bank_ok 2871 3984 895 491000 729338697744384 7118306139672 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6294 : Source env 2416 2539 := .rect rq_5_6294 11566 ⟨ok_5_6294, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6295 : Request := ⟨⟨⟨2890, 4013, 899, 42541⟩, 742704060825600, 7311853329490⟩, 54, 5, 1, 642659, 44⟩
private theorem ok_5_6295 : P3_7_1.BankOK ⟨⟨2890, 4013, 899, 42541⟩, 742704060825600, 7311853329490⟩ :=
  bank_ok 2890 4013 899 42541 742704060825600 7311853329490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6295 : Source env 2416 2539 := .oct rq_5_6295 34883 34883 ⟨ok_5_6295, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2522, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6296 : Request := ⟨⟨⟨2892, 4015, 900, 41272⟩, 744482990456832, 7329924166772⟩, 56, 5, 1, 642659, 45⟩
private theorem ok_5_6296 : P3_7_1.BankOK ⟨⟨2892, 4015, 900, 41272⟩, 744482990456832, 7329924166772⟩ :=
  bank_ok 2892 4015 900 41272 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6296 : Source env 2416 2539 := .oct rq_5_6296 33843 33843 ⟨ok_5_6296, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6297 : Request := ⟨⟨⟨2862, 3970, 893, 491000⟩, 722998772105216, 7025821768304⟩, 66, 5, 1, 642659, 23⟩
private theorem ok_5_6297 : P3_7_1.BankOK ⟨⟨2862, 3970, 893, 491000⟩, 722998772105216, 7025821768304⟩ :=
  bank_ok 2862 3970 893 491000 722998772105216 7025821768304 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6297 : Source env 2416 2539 := .rect rq_5_6297 11843 ⟨ok_5_6297, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6298 : Request := ⟨⟨⟨2880, 3998, 897, 41756⟩, 735715164160000, 7211692131051⟩, 58, 5, 1, 642659, 46⟩
private theorem ok_5_6298 : P3_7_1.BankOK ⟨⟨2880, 3998, 897, 41756⟩, 735715164160000, 7211692131051⟩ :=
  bank_ok 2880 3998 897 41756 735715164160000 7211692131051 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6298 : Source env 2416 2539 := .oct rq_5_6298 34239 34239 ⟨ok_5_6298, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6299 : Request := ⟨⟨⟨2880, 3998, 900, 40511⟩, 737577216245760, 7230409005092⟩, 59, 5, 1, 642659, 47⟩
private theorem ok_5_6299 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 40511⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 40511 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6299 : Source env 2416 2539 := .oct rq_5_6299 33219 33219 ⟨ok_5_6299, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2436, 2490, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6300 : Request := ⟨⟨⟨2860, 3970, 892, 491000⟩, 721254801735680, 7019713621015⟩, 70, 5, 1, 642659, 24⟩
private theorem ok_5_6300 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 491000⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 491000 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6300 : Source env 2416 2539 := .rect rq_5_6300 11879 ⟨ok_5_6300, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6301 : Request := ⟨⟨⟨2881, 3997, 897, 39587⟩, 736287787581440, 7205882744102⟩, 60, 5, 1, 642659, 48⟩
private theorem ok_5_6301 : P3_7_1.BankOK ⟨⟨2881, 3997, 897, 39587⟩, 736287787581440, 7205882744102⟩ :=
  bank_ok 2881 3997 897 39587 736287787581440 7205882744102 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6301 : Source env 2416 2539 := .oct rq_5_6301 32461 32461 ⟨ok_5_6301, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2522, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6302 : Request := ⟨⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩, 62, 5, 1, 642659, 49⟩
private theorem ok_5_6302 : P3_7_1.BankOK ⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩ :=
  bank_ok 2872 3988 895 40102 729908166787072 7141355860632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6302 : Source env 2416 2539 := .oct rq_5_6302 32883 32883 ⟨ok_5_6302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2507, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6303 : Request := ⟨⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩, 74, 5, 1, 642659, 25⟩
private theorem ok_5_6303 : P3_7_1.BankOK ⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩ :=
  bank_ok 2861 3972 894 491000 723044945100800 7043347245508 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6303 : Source env 2416 2539 := .rect rq_5_6303 11536 ⟨ok_5_6303, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6304 : Request := ⟨⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩, 64, 5, 1, 642659, 50⟩
private theorem ok_5_6304 : P3_7_1.BankOK ⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩ :=
  bank_ok 2879 3995 900 38861 737003270307840 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6304 : Source env 2416 2539 := .oct rq_5_6304 31088 31088 ⟨ok_5_6304, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6305 : Request := ⟨⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩, 66, 5, 1, 642659, 51⟩
private theorem ok_5_6305 : P3_7_1.BankOK ⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩ :=
  bank_ok 2894 4018 900 39227 745637259509760 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6305 : Source env 2416 2539 := .oct rq_5_6305 31381 31381 ⟨ok_5_6305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6306 : Request := ⟨⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩, 78, 5, 1, 642659, 26⟩
private theorem ok_5_6306 : P3_7_1.BankOK ⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩ :=
  bank_ok 2868 3980 897 491000 728862044717056 7107610113204 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6306 : Source env 2416 2539 := .rect rq_5_6306 11461 ⟨ok_5_6306, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6307 : Request := ⟨⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩, 67, 5, 1, 642659, 52⟩
private theorem ok_5_6307 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 38815 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6307 : Source env 2416 2539 := .oct rq_5_6307 31828 31828 ⟨ok_5_6307, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6308 : Request := ⟨⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩, 69, 5, 1, 642659, 53⟩
private theorem ok_5_6308 : P3_7_1.BankOK ⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩ :=
  bank_ok 2879 3993 898 38916 735763224330240 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6308 : Source env 2416 2539 := .oct rq_5_6308 31132 31132 ⟨ok_5_6308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6309 : Request := ⟨⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩, 82, 5, 1, 642659, 27⟩
private theorem ok_5_6309 : P3_7_1.BankOK ⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩ :=
  bank_ok 2881 4001 899 491000 737530478592000 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6309 : Source env 2416 2539 := .rect rq_5_6309 11843 ⟨ok_5_6309, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6310 : Request := ⟨⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩, 70, 5, 1, 642659, 54⟩
private theorem ok_5_6310 : P3_7_1.BankOK ⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩ :=
  bank_ok 2862 3970 895 38324 724224046006272 7038031109592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6310 : Source env 2416 2539 := .oct rq_5_6310 30659 30659 ⟨ok_5_6310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2475, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6311 : Request := ⟨⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩, 72, 5, 1, 642659, 55⟩
private theorem ok_5_6311 : P3_7_1.BankOK ⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩ :=
  bank_ok 2889 4010 899 38603 742128274636800 7294259496340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6311 : Source env 2416 2539 := .oct rq_5_6311 30882 30882 ⟨ok_5_6311, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2493, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_5_6312 : Request := ⟨⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩, 85, 5, 1, 642659, 28⟩
private theorem ok_5_6312 : P3_7_1.BankOK ⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩ :=
  bank_ok 2867 3977 895 491000 727063170383872 7078091123096 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6312 : Source env 2416 2539 := .rect rq_5_6312 11709 ⟨ok_5_6312, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6313 : Request := ⟨⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩, 73, 5, 1, 642659, 56⟩
private theorem ok_5_6313 : P3_7_1.BankOK ⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩ :=
  bank_ok 2869 3984 894 38167 727584351191040 7112130478238 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6313 : Source env 2416 2539 := .oct rq_5_6313 30533 30533 ⟨ok_5_6313, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_61 : Request := ⟨⟨⟨2965, 4129, 900, 52000⟩, 787225901793280, 8021469881587⟩, 195, 6, 1, 771191, 251⟩
private theorem ok_6_61 : P3_7_1.BankOK ⟨⟨2965, 4129, 900, 52000⟩, 787225901793280, 8021469881587⟩ :=
  bank_ok 2965 4129 900 52000 787225901793280 8021469881587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_61 : Source env 2416 2539 := .oct rq_6_61 39520 39520 ⟨ok_6_61, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2509, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_268 : Request := ⟨⟨⟨2937, 4091, 881, 58000⟩, 758273070858240, 7657835983576⟩, 182, 6, 1, 771191, 211⟩
private theorem ok_6_268 : P3_7_1.BankOK ⟨⟨2937, 4091, 881, 58000⟩, 758273070858240, 7657835983576⟩ :=
  bank_ok 2937 4091 881 58000 758273070858240 7657835983576 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_268 : Source env 2416 2539 := .oct rq_6_268 46400 46400 ⟨ok_6_268, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2448, 2529, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_396 : Request := ⟨⟨⟨2575, 3580, 797, 245079⟩, 523465043476480, 4609803313870⟩, 194, 6, 1, 771191, 171⟩
private theorem ok_6_396 : P3_7_1.BankOK ⟨⟨2575, 3580, 797, 245079⟩, 523465043476480, 4609803313870⟩ :=
  bank_ok 2575 3580 797 245079 523465043476480 4609803313870 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_396 : Source env 2416 2539 := .rect rq_6_396 18083 ⟨ok_6_396, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2450, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_454 : Request := ⟨⟨⟨2879, 4003, 900, 69000⟩, 737003270307840, 7259582042602⟩, 216, 6, 1, 771191, 350⟩
private theorem ok_6_454 : P3_7_1.BankOK ⟨⟨2879, 4003, 900, 69000⟩, 737003270307840, 7259582042602⟩ :=
  bank_ok 2879 4003 900 69000 737003270307840 7259582042602 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_454 : Source env 2416 2539 := .oct rq_6_454 55200 55200 ⟨ok_6_454, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_492 : Request := ⟨⟨⟨2067, 2878, 653, 36000⟩, 275104287686656, 1955053706868⟩, 101, 6, 1, 771191, 119⟩
private theorem ok_6_492 : P3_7_1.BankOK ⟨⟨2067, 2878, 653, 36000⟩, 275104287686656, 1955053706868⟩ :=
  bank_ok 2067 2878 653 36000 275104287686656 1955053706868 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_492 : Source env 2416 2539 := .oct rq_6_492 29520 29520 ⟨ok_6_492, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_586 : Request := ⟨⟨⟨2912, 4049, 874, 71000⟩, 739406151680000, 7361768765633⟩, 214, 6, 1, 771191, 368⟩
private theorem ok_6_586 : P3_7_1.BankOK ⟨⟨2912, 4049, 874, 71000⟩, 739406151680000, 7361768765633⟩ :=
  bank_ok 2912 4049 874 71000 739406151680000 7361768765633 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_586 : Source env 2416 2539 := .oct rq_6_586 56800 56800 ⟨ok_6_586, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_607 : Request := ⟨⟨⟨2813, 3917, 865, 69000⟩, 678966325673984, 6563667738916⟩, 68, 6, 1, 771191, 38⟩
private theorem ok_6_607 : P3_7_1.BankOK ⟨⟨2813, 3917, 865, 69000⟩, 678966325673984, 6563667738916⟩ :=
  bank_ok 2813 3917 865 69000 678966325673984 6563667738916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_607 : Source env 2416 2539 := .oct rq_6_607 51060 51060 ⟨ok_6_607, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_961 : Request := ⟨⟨⟨2315, 3219, 711, 420020⟩, 378222950744064, 2995599941273⟩, 183, 6, 1, 771191, 210⟩
private theorem ok_6_961 : P3_7_1.BankOK ⟨⟨2315, 3219, 711, 420020⟩, 378222950744064, 2995599941273⟩ :=
  bank_ok 2315 3219 711 420020 378222950744064 2995599941273 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_961 : Source env 2416 2539 := .rect rq_6_961 17820 ⟨ok_6_961, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2462, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_1077 : Request := ⟨⟨⟨2707, 3764, 840, 175151⟩, 609289030336512, 5643111981025⟩, 205, 6, 1, 771191, 186⟩
private theorem ok_6_1077 : P3_7_1.BankOK ⟨⟨2707, 3764, 840, 175151⟩, 609289030336512, 5643111981025⟩ :=
  bank_ok 2707 3764 840 175151 609289030336512 5643111981025 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_1077 : Source env 2416 2539 := .rect rq_6_1077 17468 ⟨ok_6_1077, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2446, 2526, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_1660 : Request := ⟨⟨⟨2743, 3815, 861, 202954⟩, 639441219092480, 6007219232403⟩, 182, 6, 1, 771191, 107⟩
private theorem ok_6_1660 : P3_7_1.BankOK ⟨⟨2743, 3815, 861, 202954⟩, 639441219092480, 6007219232403⟩ :=
  bank_ok 2743 3815 861 202954 639441219092480 6007219232403 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_1660 : Source env 2416 2539 := .rect rq_6_1660 15683 ⟨ok_6_1660, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2493, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_1671 : Request := ⟨⟨⟨2843, 3958, 898, 247304⟩, 715295505776640, 6987829306617⟩, 220, 6, 1, 771191, 183⟩
private theorem ok_6_1671 : P3_7_1.BankOK ⟨⟨2843, 3958, 898, 247304⟩, 715295505776640, 6987829306617⟩ :=
  bank_ok 2843 3958 898 247304 715295505776640 6987829306617 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_1671 : Source env 2416 2539 := .rect rq_6_1671 22757 ⟨ok_6_1671, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_1996 : Request := ⟨⟨⟨2787, 3880, 863, 383403⟩, 663823828647936, 6354644460240⟩, 75, 6, 1, 771191, 20⟩
private theorem ok_6_1996 : P3_7_1.BankOK ⟨⟨2787, 3880, 863, 383403⟩, 663823828647936, 6354644460240⟩ :=
  bank_ok 2787 3880 863 383403 663823828647936 6354644460240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_1996 : Source env 2416 2539 := .rect rq_6_1996 36638 ⟨ok_6_1996, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_2064 : Request := ⟨⟨⟨2956, 4115, 900, 70000⟩, 781888204570624, 7934249148722⟩, 215, 6, 1, 771191, 330⟩
private theorem ok_6_2064 : P3_7_1.BankOK ⟨⟨2956, 4115, 900, 70000⟩, 781888204570624, 7934249148722⟩ :=
  bank_ok 2956 4115 900 70000 781888204570624 7934249148722 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2064 : Source env 2416 2539 := .oct rq_6_2064 56000 56000 ⟨ok_6_2064, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_2195 : Request := ⟨⟨⟨2722, 3790, 842, 71000⟩, 617991831027712, 5780293335773⟩, 69, 6, 1, 771191, 40⟩
private theorem ok_6_2195 : P3_7_1.BankOK ⟨⟨2722, 3790, 842, 71000⟩, 617991831027712, 5780293335773⟩ :=
  bank_ok 2722 3790 842 71000 617991831027712 5780293335773 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2195 : Source env 2416 2539 := .oct rq_6_2195 53960 53960 ⟨ok_6_2195, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2479, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_2371 : Request := ⟨⟨⟨2942, 4095, 900, 436963⟩, 773623146872832, 7810770531532⟩, 205, 6, 1, 771191, 124⟩
private theorem ok_6_2371 : P3_7_1.BankOK ⟨⟨2942, 4095, 900, 436963⟩, 773623146872832, 7810770531532⟩ :=
  bank_ok 2942 4095 900 436963 773623146872832 7810770531532 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2371 : Source env 2416 2539 := .rect rq_6_2371 16968 ⟨ok_6_2371, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2420, 2433, 2477, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_2499 : Request := ⟨⟨⟨2843, 3963, 900, 92000⟩, 716498520244224, 7028429789822⟩, 77, 6, 1, 771191, 42⟩
private theorem ok_6_2499 : P3_7_1.BankOK ⟨⟨2843, 3963, 900, 92000⟩, 716498520244224, 7028429789822⟩ :=
  bank_ok 2843 3963 900 92000 716498520244224 7028429789822 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2499 : Source env 2416 2539 := .oct rq_6_2499 69920 69920 ⟨ok_6_2499, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_2531 : Request := ⟨⟨⟨2959, 4121, 900, 62000⟩, 783665311252480, 7971550045063⟩, 223, 6, 1, 771191, 401⟩
private theorem ok_6_2531 : P3_7_1.BankOK ⟨⟨2959, 4121, 900, 62000⟩, 783665311252480, 7971550045063⟩ :=
  bank_ok 2959 4121 900 62000 783665311252480 7971550045063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2531 : Source env 2416 2539 := .oct rq_6_2531 47120 47120 ⟨ok_6_2531, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2423, 2443, 2511, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_2616 : Request := ⟨⟨⟨2857, 3978, 878, 261460⟩, 710983708573696, 6979047064290⟩, 184, 6, 1, 771191, 97⟩
private theorem ok_6_2616 : P3_7_1.BankOK ⟨⟨2857, 3978, 878, 261460⟩, 710983708573696, 6979047064290⟩ :=
  bank_ok 2857 3978 878 261460 710983708573696 6979047064290 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2616 : Source env 2416 2539 := .rect rq_6_2616 17950 ⟨ok_6_2616, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2420, 2433, 2476, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_2843 : Request := ⟨⟨⟨2611, 3631, 825, 281170⟩, 554306441314304, 4955777907009⟩, 180, 6, 1, 771191, 118⟩
private theorem ok_6_2843 : P3_7_1.BankOK ⟨⟨2611, 3631, 825, 281170⟩, 554306441314304, 4955777907009⟩ :=
  bank_ok 2611 3631 825 281170 554306441314304 4955777907009 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_2843 : Source env 2416 2539 := .rect rq_6_2843 19078 ⟨ok_6_2843, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2436, 2490, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_3494 : Request := ⟨⟨⟨2908, 4045, 874, 47000⟩, 737136705536000, 7338391684633⟩, 183, 6, 1, 771191, 234⟩
private theorem ok_6_3494 : P3_7_1.BankOK ⟨⟨2908, 4045, 874, 47000⟩, 737136705536000, 7338391684633⟩ :=
  bank_ok 2908 4045 874 47000 737136705536000 7338391684633 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3494 : Source env 2416 2539 := .oct rq_6_3494 35720 35720 ⟨ok_6_3494, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2433, 2480, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_3581 : Request := ⟨⟨⟨2919, 4067, 900, 428858⟩, 760145337384960, 7640106403786⟩, 156, 6, 1, 771191, 60⟩
private theorem ok_6_3581 : P3_7_1.BankOK ⟨⟨2919, 4067, 900, 428858⟩, 760145337384960, 7640106403786⟩ :=
  bank_ok 2919 4067 900 428858 760145337384960 7640106403786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3581 : Source env 2416 2539 := .rect rq_6_3581 14505 ⟨ok_6_3581, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_3693 : Request := ⟨⟨⟨2783, 3869, 865, 65000⟩, 662852680024064, 6308135625932⟩, 213, 6, 1, 771191, 394⟩
private theorem ok_6_3693 : P3_7_1.BankOK ⟨⟨2783, 3869, 865, 65000⟩, 662852680024064, 6308135625932⟩ :=
  bank_ok 2783 3869 865 65000 662852680024064 6308135625932 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3693 : Source env 2416 2539 := .oct rq_6_3693 50700 50700 ⟨ok_6_3693, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_3759 : Request := ⟨⟨⟨2402, 3344, 741, 61000⟩, 423880471347200, 3497148211501⟩, 61, 6, 1, 771191, 43⟩
private theorem ok_6_3759 : P3_7_1.BankOK ⟨⟨2402, 3344, 741, 61000⟩, 423880471347200, 3497148211501⟩ :=
  bank_ok 2402 3344 741 61000 423880471347200 3497148211501 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3759 : Source env 2416 2539 := .oct rq_6_3759 47580 47580 ⟨ok_6_3759, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2454, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_3799 : Request := ⟨⟨⟨2887, 4025, 900, 82000⟩, 741601451180032, 7388895963767⟩, 74, 6, 1, 771191, 39⟩
private theorem ok_6_3799 : P3_7_1.BankOK ⟨⟨2887, 4025, 900, 82000⟩, 741601451180032, 7388895963767⟩ :=
  bank_ok 2887 4025 900 82000 741601451180032 7388895963767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3799 : Source env 2416 2539 := .oct rq_6_3799 60680 60680 ⟨ok_6_3799, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2522, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_3989 : Request := ⟨⟨⟨2956, 4116, 900, 57000⟩, 781888204570624, 7940457701858⟩, 182, 6, 1, 771191, 197⟩
private theorem ok_6_3989 : P3_7_1.BankOK ⟨⟨2956, 4116, 900, 57000⟩, 781888204570624, 7940457701858⟩ :=
  bank_ok 2956 4116 900 57000 781888204570624 7940457701858 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_3989 : Source env 2416 2539 := .oct rq_6_3989 45600 45600 ⟨ok_6_3989, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_4065 : Request := ⟨⟨⟨2500, 3481, 762, 318741⟩, 473522575769600, 4067225536529⟩, 197, 6, 1, 771191, 214⟩
private theorem ok_6_4065 : P3_7_1.BankOK ⟨⟨2500, 3481, 762, 318741⟩, 473522575769600, 4067225536529⟩ :=
  bank_ok 2500 3481 762 318741 473522575769600 4067225536529 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_4065 : Source env 2416 2539 := .rect rq_6_4065 20605 ⟨ok_6_4065, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_4611 : Request := ⟨⟨⟨2368, 3295, 746, 41000⟩, 412647283752960, 3352214014685⟩, 151, 6, 1, 771191, 219⟩
private theorem ok_6_4611 : P3_7_1.BankOK ⟨⟨2368, 3295, 746, 41000⟩, 412647283752960, 3352214014685⟩ :=
  bank_ok 2368 3295 746 41000 412647283752960 3352214014685 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_4611 : Source env 2416 2539 := .oct rq_6_4611 31980 31980 ⟨ok_6_4611, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_4669 : Request := ⟨⟨⟨2655, 3698, 832, 488545⟩, 579158912532480, 5291069025724⟩, 72, 6, 1, 771191, 19⟩
private theorem ok_6_4669 : P3_7_1.BankOK ⟨⟨2655, 3698, 832, 488545⟩, 579158912532480, 5291069025724⟩ :=
  bank_ok 2655 3698 832 488545 579158912532480 5291069025724 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_4669 : Source env 2416 2539 := .rect rq_6_4669 43554 ⟨ok_6_4669, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2428, 2461, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_5004 : Request := ⟨⟨⟨2943, 4093, 900, 58000⟩, 774211972890624, 7798495059757⟩, 218, 6, 1, 771191, 376⟩
private theorem ok_6_5004 : P3_7_1.BankOK ⟨⟨2943, 4093, 900, 58000⟩, 774211972890624, 7798495059757⟩ :=
  bank_ok 2943 4093 900 58000 774211972890624 7798495059757 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5004 : Source env 2416 2539 := .oct rq_6_5004 44080 44080 ⟨ok_6_5004, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2526, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_5308 : Request := ⟨⟨⟨2516, 3503, 779, 65000⟩, 488446374707200, 4222421577658⟩, 61, 6, 1, 771191, 37⟩
private theorem ok_6_5308 : P3_7_1.BankOK ⟨⟨2516, 3503, 779, 65000⟩, 488446374707200, 4222421577658⟩ :=
  bank_ok 2516 3503 779 65000 488446374707200 4222421577658 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5308 : Source env 2416 2539 := .oct rq_6_5308 48100 48100 ⟨ok_6_5308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_5473 : Request := ⟨⟨⟨2867, 3990, 870, 48000⟩, 711600226435072, 6997012586705⟩, 183, 6, 1, 771191, 230⟩
private theorem ok_6_5473 : P3_7_1.BankOK ⟨⟨2867, 3990, 870, 48000⟩, 711600226435072, 6997012586705⟩ :=
  bank_ok 2867 3990 870 48000 711600226435072 6997012586705 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5473 : Source env 2416 2539 := .oct rq_6_5473 36480 36480 ⟨ok_6_5473, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_5477 : Request := ⟨⟨⟨2168, 3020, 672, 39000⟩, 312866275065856, 2334531063356⟩, 139, 6, 1, 771191, 227⟩
private theorem ok_6_5477 : P3_7_1.BankOK ⟨⟨2168, 3020, 672, 39000⟩, 312866275065856, 2334531063356⟩ :=
  bank_ok 2168 3020 672 39000 312866275065856 2334531063356 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5477 : Source env 2416 2539 := .oct rq_6_5477 30420 30420 ⟨ok_6_5477, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_5867 : Request := ⟨⟨⟨2532, 3521, 761, 44000⟩, 486703786885120, 4215252942008⟩, 153, 6, 1, 771191, 206⟩
private theorem ok_6_5867 : P3_7_1.BankOK ⟨⟨2532, 3521, 761, 44000⟩, 486703786885120, 4215252942008⟩ :=
  bank_ok 2532 3521 761 44000 486703786885120 4215252942008 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5867 : Source env 2416 2539 := .oct rq_6_5867 34320 34320 ⟨ok_6_5867, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2446, 2528, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_5882 : Request := ⟨⟨⟨2656, 3699, 798, 61000⟩, 561575689453568, 5126521947855⟩, 193, 6, 1, 771191, 362⟩
private theorem ok_6_5882 : P3_7_1.BankOK ⟨⟨2656, 3699, 798, 61000⟩, 561575689453568, 5126521947855⟩ :=
  bank_ok 2656 3699 798 61000 561575689453568 5126521947855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_5882 : Source env 2416 2539 := .oct rq_6_5882 47580 47580 ⟨ok_6_5882, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2437, 2494, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_6_6148 : Request := ⟨⟨⟨2779, 3863, 856, 344753⟩, 655502239858688, 6225871462205⟩, 216, 6, 1, 771191, 187⟩
private theorem ok_6_6148 : P3_7_1.BankOK ⟨⟨2779, 3863, 856, 344753⟩, 655502239858688, 6225871462205⟩ :=
  bank_ok 2779 3863 856 344753 655502239858688 6225871462205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_6148 : Source env 2416 2539 := .rect rq_6_6148 23585 ⟨ok_6_6148, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2423, 2444, 2514, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_396 : Request := ⟨⟨⟨2554, 3560, 785, 405134⟩, 508072224358400, 4474299325438⟩, 87, 7, 1, 899723, 18⟩
private theorem ok_7_396 : P3_7_1.BankOK ⟨⟨2554, 3560, 785, 405134⟩, 508072224358400, 4474299325438⟩ :=
  bank_ok 2554 3560 785 405134 508072224358400 4474299325438 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_396 : Source env 2416 2539 := .rect rq_7_396 40305 ⟨ok_7_396, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2441, 2508, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_675 : Request := ⟨⟨⟨2627, 3656, 810, 89000⟩, 554197832957952, 4994873721448⟩, 88, 7, 1, 899723, 39⟩
private theorem ok_7_675 : P3_7_1.BankOK ⟨⟨2627, 3656, 810, 89000⟩, 554197832957952, 4994873721448⟩ :=
  bank_ok 2627 3656 810 89000 554197832957952 4994873721448 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_675 : Source env 2416 2539 := .oct rq_7_675 64080 64080 ⟨ok_7_675, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2461, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_698 : Request := ⟨⟨⟨2633, 3660, 812, 202751⟩, 558079742836736, 5022112878353⟩, 208, 7, 1, 899723, 215⟩
private theorem ok_7_698 : P3_7_1.BankOK ⟨⟨2633, 3660, 812, 202751⟩, 558079742836736, 5022112878353⟩ :=
  bank_ok 2633 3660 812 202751 558079742836736 5022112878353 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_698 : Source env 2416 2539 := .rect rq_7_698 20263 ⟨ok_7_698, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2437, 2494, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_750 : Request := ⟨⟨⟨2800, 3898, 866, 99000⟩, 672547581722624, 6467499715140⟩, 94, 7, 1, 899723, 36⟩
private theorem ok_7_750 : P3_7_1.BankOK ⟨⟨2800, 3898, 866, 99000⟩, 672547581722624, 6467499715140⟩ :=
  bank_ok 2800 3898 866 99000 672547581722624 6467499715140 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_750 : Source env 2416 2539 := .oct rq_7_750 71280 71280 ⟨ok_7_750, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2423, 2443, 2510, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_1158 : Request := ⟨⟨⟨2592, 3613, 805, 90000⟩, 535275174100992, 4785054805915⟩, 85, 7, 1, 899723, 35⟩
private theorem ok_7_1158 : P3_7_1.BankOK ⟨⟨2592, 3613, 805, 90000⟩, 535275174100992, 4785054805915⟩ :=
  bank_ok 2592 3613 805 90000 535275174100992 4785054805915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1158 : Source env 2416 2539 := .oct rq_7_1158 64800 64800 ⟨ok_7_1158, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_1191 : Request := ⟨⟨⟨2914, 4062, 900, 95000⟩, 757231912222720, 7609900171556⟩, 98, 7, 1, 899723, 40⟩
private theorem ok_7_1191 : P3_7_1.BankOK ⟨⟨2914, 4062, 900, 95000⟩, 757231912222720, 7609900171556⟩ :=
  bank_ok 2914 4062 900 95000 757231912222720 7609900171556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1191 : Source env 2416 2539 := .oct rq_7_1191 68400 68400 ⟨ok_7_1191, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2445, 2521, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_1495 : Request := ⟨⟨⟨2601, 3621, 808, 233615⟩, 540970864345088, 4833211228866⟩, 205, 7, 1, 899723, 205⟩
private theorem ok_7_1495 : P3_7_1.BankOK ⟨⟨2601, 3621, 808, 233615⟩, 540970864345088, 4833211228866⟩ :=
  bank_ok 2601 3621 808 233615 540970864345088 4833211228866 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1495 : Source env 2416 2539 := .rect rq_7_1495 22875 ⟨ok_7_1495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2442, 2512, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_1978 : Request := ⟨⟨⟨2930, 4081, 900, 465798⟩, 766575657615360, 7725117769323⟩, 101, 7, 1, 899723, 19⟩
private theorem ok_7_1978 : P3_7_1.BankOK ⟨⟨2930, 4081, 900, 465798⟩, 766575657615360, 7725117769323⟩ :=
  bank_ok 2930 4081 900 465798 766575657615360 7725117769323 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_1978 : Source env 2416 2539 := .rect rq_7_1978 42367 ⟨ok_7_1978, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2445, 2522, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_2016 : Request := ⟨⟨⟨2920, 4064, 886, 83000⟩, 751722517233664, 7529524435539⟩, 232, 7, 1, 899723, 488⟩
private theorem ok_7_2016 : P3_7_1.BankOK ⟨⟨2920, 4064, 886, 83000⟩, 751722517233664, 7529524435539⟩ :=
  bank_ok 2920 4064 886 83000 751722517233664 7529524435539 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_2016 : Source env 2416 2539 := .oct rq_7_2016 66400 66400 ⟨ok_7_2016, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2442, 2512, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_2338 : Request := ⟨⟨⟨2009, 2795, 617, 185289⟩, 247262981128192, 1702578833601⟩, 162, 7, 1, 899723, 257⟩
private theorem ok_7_2338 : P3_7_1.BankOK ⟨⟨2009, 2795, 617, 185289⟩, 247262981128192, 1702578833601⟩ :=
  bank_ok 2009 2795 617 185289 247262981128192 1702578833601 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_2338 : Source env 2416 2539 := .rect rq_7_2338 17782 ⟨ok_7_2338, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2424, 2455, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_2355 : Request := ⟨⟨⟨2842, 3961, 885, 96000⟩, 706891450417152, 6926074322050⟩, 96, 7, 1, 899723, 38⟩
private theorem ok_7_2355 : P3_7_1.BankOK ⟨⟨2842, 3961, 885, 96000⟩, 706891450417152, 6926074322050⟩ :=
  bank_ok 2842 3961 885 96000 706891450417152 6926074322050 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_2355 : Source env 2416 2539 := .oct rq_7_2355 69120 69120 ⟨ok_7_2355, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_3050 : Request := ⟨⟨⟨2751, 3829, 855, 70000⟩, 640231327924224, 6045614588609⟩, 217, 7, 1, 899723, 438⟩
private theorem ok_7_3050 : P3_7_1.BankOK ⟨⟨2751, 3829, 855, 70000⟩, 640231327924224, 6045614588609⟩ :=
  bank_ok 2751 3829 855 70000 640231327924224 6045614588609 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_3050 : Source env 2416 2539 := .oct rq_7_3050 54600 54600 ⟨ok_7_3050, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2419, 2429, 2463, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_3894 : Request := ⟨⟨⟨2667, 3712, 802, 80000⟩, 568953494044672, 5204981493758⟩, 201, 7, 1, 899723, 411⟩
private theorem ok_7_3894 : P3_7_1.BankOK ⟨⟨2667, 3712, 802, 80000⟩, 568953494044672, 5204981493758⟩ :=
  bank_ok 2667 3712 802 80000 568953494044672 5204981493758 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_3894 : Source env 2416 2539 := .oct rq_7_3894 65600 65600 ⟨ok_7_3894, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2423, 2450, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_3917 : Request := ⟨⟨⟨2941, 4090, 900, 77000⟩, 773034557046784, 7780106474172⟩, 234, 7, 1, 899723, 472⟩
private theorem ok_7_3917 : P3_7_1.BankOK ⟨⟨2941, 4090, 900, 77000⟩, 773034557046784, 7780106474172⟩ :=
  bank_ok 2941 4090 900 77000 773034557046784 7780106474172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_3917 : Source env 2416 2539 := .oct rq_7_3917 60060 60060 ⟨ok_7_3917, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_4526 : Request := ⟨⟨⟨2841, 3950, 874, 84000⟩, 699669053440000, 6797911105883⟩, 234, 7, 1, 899723, 553⟩
private theorem ok_7_4526 : P3_7_1.BankOK ⟨⟨2841, 3950, 874, 84000⟩, 699669053440000, 6797911105883⟩ :=
  bank_ok 2841 3950 874 84000 699669053440000 6797911105883 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_4526 : Source env 2416 2539 := .oct rq_7_4526 67200 67200 ⟨ok_7_4526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2428, 2462, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_5510 : Request := ⟨⟨⟨2790, 3882, 863, 351408⟩, 665425696260096, 6365199939456⟩, 228, 7, 1, 899723, 235⟩
private theorem ok_7_5510 : P3_7_1.BankOK ⟨⟨2790, 3882, 863, 351408⟩, 665425696260096, 6365199939456⟩ :=
  bank_ok 2790 3882 863 351408 665425696260096 6365199939456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_5510 : Source env 2416 2539 := .rect rq_7_5510 22848 ⟨ok_7_5510, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2424, 2447, 2524, 2539], Compact.rectangleCover (by decide +kernel)⟩
private def rq_7_5656 : Request := ⟨⟨⟨2841, 3950, 871, 87000⟩, 697845319467008, 6779753627925⟩, 225, 7, 1, 899723, 462⟩
private theorem ok_7_5656 : P3_7_1.BankOK ⟨⟨2841, 3950, 871, 87000⟩, 697845319467008, 6779753627925⟩ :=
  bank_ok 2841 3950 871 87000 697845319467008 6779753627925 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_5656 : Source env 2416 2539 := .oct rq_7_5656 71340 71340 ⟨ok_7_5656, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2441, 2508, 2539], Oct86.cover (by decide +kernel)⟩
private def rq_7_6187 : Request := ⟨⟨⟨2950, 4108, 900, 71000⟩, 778340368384000, 7890881712162⟩, 236, 7, 1, 899723, 510⟩
private theorem ok_7_6187 : P3_7_1.BankOK ⟨⟨2950, 4108, 900, 71000⟩, 778340368384000, 7890881712162⟩ :=
  bank_ok 2950 4108 900 71000 778340368384000 7890881712162 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_6187 : Source env 2416 2539 := .oct rq_7_6187 53960 53960 ⟨ok_7_6187, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2432, 2476, 2539], Oct86.cover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
