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
abbrev target : ℕ := 274749840000000000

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
    Done env 2415 2659 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def rq_2_3221 : Request := ⟨⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩, 24, 2, 1, 256823, 60⟩
private theorem ok_2_3221 : P3_7_1.BankOK ⟨⟨2882, 4018, 900, 33000⟩, 738725816696832, 7347581928732⟩ :=
  bank_ok 2882 4018 900 33000 738725816696832 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_3221 : Source env 2415 2659 := .oct rq_2_3221 26400 26400 ⟨ok_2_3221, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_2_41 : Request := ⟨⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩, 72, 2, 1, 256823, 46⟩
private theorem ok_2_41 : P3_7_1.BankOK ⟨⟨2535, 3529, 768, 386123⟩, 491408023617536, 4276565912194⟩ :=
  bank_ok 2535 3529 768 386123 491408023617536 4276565912194 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_41 : Source env 2415 2659 := .rect rq_2_41 10214 ⟨ok_2_41, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2419, 2434, 2491, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4186 : Request := ⟨⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩, 57, 2, 1, 256823, 37⟩
private theorem ok_2_4186 : P3_7_1.BankOK ⟨⟨2662, 3707, 847, 274601⟩, 590506813816832, 5407078592496⟩ :=
  bank_ok 2662 3707 847 274601 590506813816832 5407078592496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4186 : Source env 2415 2659 := .rect rq_2_4186 10892 ⟨ok_2_4186, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2448, 2549, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_4725 : Request := ⟨⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩, 42, 2, 1, 256823, 74⟩
private theorem ok_2_4725 : P3_7_1.BankOK ⟨⟨2736, 3813, 833, 35000⟩, 620052709900288, 5844921446766⟩ :=
  bank_ok 2736 3813 833 35000 620052709900288 5844921446766 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_4725 : Source env 2415 2659 := .oct rq_2_4725 28700 28700 ⟨ok_2_4725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2510, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_2_496 : Request := ⟨⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩, 63, 2, 1, 256823, 38⟩
private theorem ok_2_496 : P3_7_1.BankOK ⟨⟨2721, 3788, 841, 393377⟩, 616927288885248, 5765147773883⟩ :=
  bank_ok 2721 3788 841 393377 616927288885248 5765147773883 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_496 : Source env 2415 2659 := .rect rq_2_496 10416 ⟨ok_2_496, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2449, 2547, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_87 : Request := ⟨⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩, 61, 2, 1, 256823, 90⟩
private theorem ok_2_87 : P3_7_1.BankOK ⟨⟨2636, 3674, 816, 33000⟩, 561593613549568, 5103698746767⟩ :=
  bank_ok 2636 3674 816 33000 561593613549568 5103698746767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_87 : Source env 2415 2659 := .oct rq_2_87 26400 26400 ⟨ok_2_87, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2545, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_1659 : Request := ⟨⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩, 54, 3, 1, 385235, 35⟩
private theorem ok_3_1659 : P3_7_1.BankOK ⟨⟨2638, 3676, 822, 380316⟩, 565679521529856, 5141837400652⟩ :=
  bank_ok 2638 3676 822 380316 565679521529856 5141837400652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_1659 : Source env 2415 2659 := .rect rq_3_1659 12215 ⟨ok_3_1659, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2158 : Request := ⟨⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩, 75, 3, 1, 385235, 40⟩
private theorem ok_3_2158 : P3_7_1.BankOK ⟨⟨2869, 3996, 900, 390308⟩, 731276801474560, 7218762179938⟩ :=
  bank_ok 2869 3996 900 390308 731276801474560 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2158 : Source env 2415 2659 := .rect rq_3_2158 12320 ⟨ok_3_2158, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2447, 2544, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_2355 : Request := ⟨⟨⟨2490, 3468, 762, 35000⟩, 469293240156160, 4018530616346⟩, 29, 3, 1, 385235, 64⟩
private theorem ok_3_2355 : P3_7_1.BankOK ⟨⟨2490, 3468, 762, 35000⟩, 469293240156160, 4018530616346⟩ :=
  bank_ok 2490 3468 762 35000 469293240156160 4018530616346 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2355 : Source env 2415 2659 := .oct rq_3_2355 29400 29400 ⟨ok_3_2355, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2418, 2430, 2475, 2644, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_2778 : Request := ⟨⟨⟨2290, 3191, 719, 29000⟩, 372274291015680, 2937909479230⟩, 29, 3, 1, 385235, 65⟩
private theorem ok_3_2778 : P3_7_1.BankOK ⟨⟨2290, 3191, 719, 29000⟩, 372274291015680, 2937909479230⟩ :=
  bank_ok 2290 3191 719 29000 372274291015680 2937909479230 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_2778 : Source env 2415 2659 := .oct rq_3_2778 23780 23780 ⟨ok_3_2778, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2489, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_345 : Request := ⟨⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩, 58, 3, 1, 385235, 79⟩
private theorem ok_3_345 : P3_7_1.BankOK ⟨⟨2945, 4102, 900, 36000⟩, 775390333501440, 7853838208996⟩ :=
  bank_ok 2945 4102 900 36000 775390333501440 7853838208996 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_345 : Source env 2415 2659 := .oct rq_3_345 28800 28800 ⟨ok_3_345, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2525, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_4112 : Request := ⟨⟨⟨2112, 2940, 661, 26000⟩, 291383377920000, 2113883967956⟩, 28, 3, 1, 385235, 67⟩
private theorem ok_3_4112 : P3_7_1.BankOK ⟨⟨2112, 2940, 661, 26000⟩, 291383377920000, 2113883967956⟩ :=
  bank_ok 2112 2940 661 26000 291383377920000 2113883967956 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4112 : Source env 2415 2659 := .oct rq_3_4112 20800 20800 ⟨ok_3_4112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2461, 2601, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_4167 : Request := ⟨⟨⟨2600, 3620, 828, 266229⟩, 550587915042816, 4921379490208⟩, 51, 3, 1, 385235, 34⟩
private theorem ok_3_4167 : P3_7_1.BankOK ⟨⟨2600, 3620, 828, 266229⟩, 550587915042816, 4921379490208⟩ :=
  bank_ok 2600 3620 828 266229 550587915042816 4921379490208 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4167 : Source env 2415 2659 := .rect rq_3_4167 8695 ⟨ok_3_4167, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2418, 2430, 2475, 2643, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_4305 : Request := ⟨⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩, 42, 3, 1, 385235, 68⟩
private theorem ok_3_4305 : P3_7_1.BankOK ⟨⟨2952, 4110, 899, 38000⟩, 778863575040000, 7896416413840⟩ :=
  bank_ok 2952 4110 899 38000 778863575040000 7896416413840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4305 : Source env 2415 2659 := .oct rq_3_4305 31160 31160 ⟨ok_3_4305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2545, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_3_4400 : Request := ⟨⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩, 44, 3, 1, 385235, 31⟩
private theorem ok_3_4400 : P3_7_1.BankOK ⟨⟨2639, 3673, 838, 333246⟩, 574471389839360, 5205600473191⟩ :=
  bank_ok 2639 3673 838 333246 574471389839360 5205600473191 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_4400 : Source env 2415 2659 := .rect rq_3_4400 8698 ⟨ok_3_4400, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2424, 2454, 2566, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_895 : Request := ⟨⟨⟨2439, 3398, 743, 420405⟩, 439537358602240, 3689972916107⟩, 44, 3, 1, 385235, 33⟩
private theorem ok_3_895 : P3_7_1.BankOK ⟨⟨2439, 3398, 743, 420405⟩, 439537358602240, 3689972916107⟩ :=
  bank_ok 2439 3398 743 420405 439537358602240 3689972916107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_895 : Source env 2415 2659 := .rect rq_3_895 8860 ⟨ok_3_895, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2490, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1005 : Request := ⟨⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩, 101, 4, 1, 513647, 181⟩
private theorem ok_4_1005 : P3_7_1.BankOK ⟨⟨2246, 3125, 685, 39000⟩, 343593417703424, 2645210757486⟩ :=
  bank_ok 2246 3125 685 39000 343593417703424 2645210757486 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1005 : Source env 2415 2659 := .oct rq_4_1005 31200 31200 ⟨ok_4_1005, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2423, 2457, 2587, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1149 : Request := ⟨⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩, 114, 4, 1, 513647, 61⟩
private theorem ok_4_1149 : P3_7_1.BankOK ⟨⟨2890, 4023, 900, 383142⟩, 743329666170880, 7377075857392⟩ :=
  bank_ok 2890 4023 900 383142 743329666170880 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1149 : Source env 2415 2659 := .rect rq_4_1149 17025 ⟨ok_4_1149, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2448, 2548, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1194 : Request := ⟨⟨⟨2636, 3671, 818, 243526⟩, 562636392235008, 5099982406488⟩, 160, 4, 1, 513647, 151⟩
private theorem ok_4_1194 : P3_7_1.BankOK ⟨⟨2636, 3671, 818, 243526⟩, 562636392235008, 5099982406488⟩ :=
  bank_ok 2636 3671 818 243526 562636392235008 5099982406488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1194 : Source env 2415 2659 := .rect rq_4_1194 16794 ⟨ok_4_1194, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1336 : Request := ⟨⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩, 108, 4, 1, 513647, 149⟩
private theorem ok_4_1336 : P3_7_1.BankOK ⟨⟨2595, 3615, 820, 41000⟩, 544212315013120, 4862778886494⟩ :=
  bank_ok 2595 3615 820 41000 544212315013120 4862778886494 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1336 : Source env 2415 2659 := .oct rq_4_1336 32800 32800 ⟨ok_4_1336, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1405 : Request := ⟨⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩, 127, 4, 1, 513647, 72⟩
private theorem ok_4_1405 : P3_7_1.BankOK ⟨⟨2891, 4028, 900, 269173⟩, 743906210217984, 7406650290402⟩ :=
  bank_ok 2891 4028 900 269173 743906210217984 7406650290402 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1405 : Source env 2415 2659 := .rect rq_4_1405 12985 ⟨ok_4_1405, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2428, 2469, 2622, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1475 : Request := ⟨⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩, 90, 4, 1, 513647, 47⟩
private theorem ok_4_1475 : P3_7_1.BankOK ⟨⟨2916, 4058, 900, 341245⟩, 758396573712384, 7585793786812⟩ :=
  bank_ok 2916 4058 900 341245 758396573712384 7585793786812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1475 : Source env 2415 2659 := .rect rq_4_1475 10151 ⟨ok_4_1475, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1480 : Request := ⟨⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩, 118, 4, 1, 513647, 159⟩
private theorem ok_4_1480 : P3_7_1.BankOK ⟨⟨2810, 3914, 864, 39000⟩, 676751478620160, 6541605562582⟩ :=
  bank_ok 2810 3914 864 39000 676751478620160 6541605562582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1480 : Source env 2415 2659 := .oct rq_4_1480 29640 29640 ⟨ok_4_1480, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2418, 2430, 2474, 2639, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1605 : Request := ⟨⟨⟨2877, 4009, 880, 46000⟩, 723424914440192, 7168356995928⟩, 93, 4, 1, 513647, 110⟩
private theorem ok_4_1605 : P3_7_1.BankOK ⟨⟨2877, 4009, 880, 46000⟩, 723424914440192, 7168356995928⟩ :=
  bank_ok 2877 4009 880 46000 723424914440192 7168356995928 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1605 : Source env 2415 2659 := .oct rq_4_1605 37720 37720 ⟨ok_4_1605, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2623, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1627 : Request := ⟨⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩, 75, 4, 1, 513647, 94⟩
private theorem ok_4_1627 : P3_7_1.BankOK ⟨⟨2762, 3846, 877, 33000⟩, 658515087327232, 6254608082651⟩ :=
  bank_ok 2762 3846 877 33000 658515087327232 6254608082651 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1627 : Source env 2415 2659 := .oct rq_4_1627 25740 25740 ⟨ok_4_1627, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2418, 2429, 2470, 2624, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1755 : Request := ⟨⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩, 120, 4, 1, 513647, 169⟩
private theorem ok_4_1755 : P3_7_1.BankOK ⟨⟨2838, 3954, 862, 39000⟩, 690723551707136, 6747098214059⟩ :=
  bank_ok 2838 3954 862 39000 690723551707136 6747098214059 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1755 : Source env 2415 2659 := .oct rq_4_1755 29640 29640 ⟨ok_4_1755, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2510, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_1773 : Request := ⟨⟨⟨1904, 2653, 591, 216603⟩, 212214080339968, 1392083359462⟩, 60, 4, 1, 513647, 49⟩
private theorem ok_4_1773 : P3_7_1.BankOK ⟨⟨1904, 2653, 591, 216603⟩, 212214080339968, 1392083359462⟩ :=
  bank_ok 1904 2653 591 216603 212214080339968 1392083359462 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1773 : Source env 2415 2659 := .rect rq_4_1773 9775 ⟨ok_4_1773, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2419, 2434, 2491, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1870 : Request := ⟨⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩, 106, 4, 1, 513647, 70⟩
private theorem ok_4_1870 : P3_7_1.BankOK ⟨⟨2480, 3453, 786, 192509⟩, 476129048920064, 4059407945671⟩ :=
  bank_ok 2480 3453 786 192509 476129048920064 4059407945671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1870 : Source env 2415 2659 := .rect rq_4_1870 11628 ⟨ok_4_1870, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_1962 : Request := ⟨⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩, 45, 4, 1, 513647, 70⟩
private theorem ok_4_1962 : P3_7_1.BankOK ⟨⟨2573, 3586, 808, 31000⟩, 528005053808640, 4684330930551⟩ :=
  bank_ok 2573 3586 808 31000 528005053808640 4684330930551 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_1962 : Source env 2415 2659 := .oct rq_4_1962 24800 24800 ⟨ok_4_1962, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2623, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_2267 : Request := ⟨⟨⟨2405, 3348, 749, 427871⟩, 428540100608000, 3540051097589⟩, 87, 4, 1, 513647, 55⟩
private theorem ok_4_2267 : P3_7_1.BankOK ⟨⟨2405, 3348, 749, 427871⟩, 428540100608000, 3540051097589⟩ :=
  bank_ok 2405 3348 749 427871 428540100608000 3540051097589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2267 : Source env 2415 2659 := .rect rq_4_2267 9236 ⟨ok_4_2267, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2449, 2547, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_2349 : Request := ⟨⟨⟨2248, 3128, 679, 29000⟩, 341983095685120, 2635274982695⟩, 60, 4, 1, 513647, 99⟩
private theorem ok_4_2349 : P3_7_1.BankOK ⟨⟨2248, 3128, 679, 29000⟩, 341983095685120, 2635274982695⟩ :=
  bank_ok 2248 3128 679 29000 341983095685120 2635274982695 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2349 : Source env 2415 2659 := .oct rq_4_2349 22620 22620 ⟨ok_4_2349, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2491, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_2386 : Request := ⟨⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩, 59, 4, 1, 513647, 77⟩
private theorem ok_4_2386 : P3_7_1.BankOK ⟨⟨2894, 4029, 900, 33000⟩, 745637259509760, 7412574847437⟩ :=
  bank_ok 2894 4029 900 33000 745637259509760 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_2386 : Source env 2415 2659 := .oct rq_4_2386 25740 25740 ⟨ok_4_2386, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2448, 2548, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_3418 : Request := ⟨⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩, 146, 4, 1, 513647, 257⟩
private theorem ok_4_3418 : P3_7_1.BankOK ⟨⟨2761, 3846, 841, 45000⟩, 637419420909568, 6054224845258⟩ :=
  bank_ok 2761 3846 841 45000 637419420909568 6054224845258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3418 : Source env 2415 2659 := .oct rq_4_3418 34200 34200 ⟨ok_4_3418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_3629 : Request := ⟨⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩, 119, 4, 1, 513647, 78⟩
private theorem ok_4_3629 : P3_7_1.BankOK ⟨⟨2655, 3695, 805, 269056⟩, 564845889454080, 5143603823300⟩ :=
  bank_ok 2655 3695 805 269056 564845889454080 5143603823300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3629 : Source env 2415 2659 := .rect rq_4_3629 15858 ⟨ok_4_3629, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2424, 2454, 2567, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_3749 : Request := ⟨⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩, 101, 4, 1, 513647, 173⟩
private theorem ok_4_3749 : P3_7_1.BankOK ⟨⟨2336, 3253, 717, 33000⟩, 388417536655360, 3118989295038⟩ :=
  bank_ok 2336 3253 717 33000 388417536655360 3118989295038 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_3749 : Source env 2415 2659 := .oct rq_4_3749 25080 25080 ⟨ok_4_3749, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2470, 2628, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_4174 : Request := ⟨⟨⟨2942, 4094, 900, 56000⟩, 773623146872832, 7804631153572⟩, 169, 4, 1, 513647, 298⟩
private theorem ok_4_4174 : P3_7_1.BankOK ⟨⟨2942, 4094, 900, 56000⟩, 773623146872832, 7804631153572⟩ :=
  bank_ok 2942 4094 900 56000 773623146872832 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4174 : Source env 2415 2659 := .oct rq_4_4174 43680 43680 ⟨ok_4_4174, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2525, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_4242 : Request := ⟨⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩, 57, 4, 1, 513647, 41⟩
private theorem ok_4_4242 : P3_7_1.BankOK ⟨⟨2124, 2958, 670, 318357⟩, 298140252241920, 2178594767372⟩ :=
  bank_ok 2124 2958 670 318357 298140252241920 2178594767372 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4242 : Source env 2415 2659 := .rect rq_4_4242 8105 ⟨ok_4_4242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2424, 2461, 2601, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4275 : Request := ⟨⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩, 67, 4, 1, 513647, 144⟩
private theorem ok_4_4275 : P3_7_1.BankOK ⟨⟨1762, 2449, 537, 29000⟩, 165900282232832, 998732697627⟩ :=
  bank_ok 1762 2449 537 29000 165900282232832 998732697627 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4275 : Source env 2415 2659 := .oct rq_4_4275 23200 23200 ⟨ok_4_4275, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2450, 2554, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_4346 : Request := ⟨⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩, 153, 4, 1, 513647, 127⟩
private theorem ok_4_4346 : P3_7_1.BankOK ⟨⟨2705, 3762, 843, 167836⟩, 609925454626816, 5649079671086⟩ :=
  bank_ok 2705 3762 843 167836 609925454626816 5649079671086 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4346 : Source env 2415 2659 := .rect rq_4_4346 15655 ⟨ok_4_4346, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4418 : Request := ⟨⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩, 133, 4, 1, 513647, 89⟩
private theorem ok_4_4418 : P3_7_1.BankOK ⟨⟨2707, 3771, 871, 255646⟩, 626199405527040, 5838779305157⟩ :=
  bank_ok 2707 3771 871 255646 626199405527040 5838779305157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4418 : Source env 2415 2659 := .rect rq_4_4418 15689 ⟨ok_4_4418, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2438, 2509, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_4526 : Request := ⟨⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩, 96, 4, 1, 513647, 123⟩
private theorem ok_4_4526 : P3_7_1.BankOK ⟨⟨2680, 3735, 834, 39000⟩, 592529531863040, 5473700144587⟩ :=
  bank_ok 2680 3735 834 39000 592529531863040 5473700144587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4526 : Source env 2415 2659 := .oct rq_4_4526 30420 30420 ⟨ok_4_4526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2509, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_4607 : Request := ⟨⟨⟨2319, 3230, 723, 42000⟩, 384535242997760, 3068336806767⟩, 107, 4, 1, 513647, 180⟩
private theorem ok_4_4607 : P3_7_1.BankOK ⟨⟨2319, 3230, 723, 42000⟩, 384535242997760, 3068336806767⟩ :=
  bank_ok 2319 3230 723 42000 384535242997760 3068336806767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_4607 : Source env 2415 2659 := .oct rq_4_4607 33600 33600 ⟨ok_4_4607, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2509, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_5692 : Request := ⟨⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩, 51, 4, 1, 513647, 34⟩
private theorem ok_4_5692 : P3_7_1.BankOK ⟨⟨2424, 3379, 766, 290649⟩, 443632820420608, 3710802393236⟩ :=
  bank_ok 2424 3379 766 290649 443632820420608 3710802393236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5692 : Source env 2415 2659 := .rect rq_4_5692 10225 ⟨ok_4_5692, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2443, 2529, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_5866 : Request := ⟨⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩, 102, 4, 1, 513647, 133⟩
private theorem ok_4_5866 : P3_7_1.BankOK ⟨⟨2657, 3699, 823, 44000⟩, 575379305660416, 5251136112303⟩ :=
  bank_ok 2657 3699 823 44000 575379305660416 5251136112303 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_5866 : Source env 2415 2659 := .oct rq_4_5866 35200 35200 ⟨ok_4_5866, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2622, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6031 : Request := ⟨⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩, 135, 4, 1, 513647, 84⟩
private theorem ok_4_6031 : P3_7_1.BankOK ⟨⟨2938, 4087, 900, 177634⟩, 771270204719104, 7761747413456⟩ :=
  bank_ok 2938 4087 900 177634 771270204719104 7761747413456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6031 : Source env 2415 2659 := .rect rq_4_6031 13441 ⟨ok_4_6031, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2565, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6101 : Request := ⟨⟨⟨2892, 4014, 899, 35993⟩, 743856340992000, 7317724355440⟩, 21, 4, 1, 513647, 51⟩
private theorem ok_4_6101 : P3_7_1.BankOK ⟨⟨2892, 4014, 899, 35993⟩, 743856340992000, 7317724355440⟩ :=
  bank_ok 2892 4014 899 35993 743856340992000 7317724355440 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6101 : Source env 2415 2659 := .oct rq_4_6101 29514 29514 ⟨ok_4_6101, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6102 : Request := ⟨⟨⟨2823, 3919, 880, 491000⟩, 693362993659904, 6662895152643⟩, 36, 4, 1, 513647, 26⟩
private theorem ok_4_6102 : P3_7_1.BankOK ⟨⟨2823, 3919, 880, 491000⟩, 693362993659904, 6662895152643⟩ :=
  bank_ok 2823 3919 880 491000 693362993659904 6662895152643 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6102 : Source env 2415 2659 := .rect rq_4_6102 10402 ⟨ok_4_6102, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2438, 2508, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6105 : Request := ⟨⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩, 41, 4, 1, 513647, 27⟩
private theorem ok_4_6105 : P3_7_1.BankOK ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩ :=
  bank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6105 : Source env 2415 2659 := .rect rq_4_6105 10667 ⟨ok_4_6105, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2437, 2504, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6106 : Request := ⟨⟨⟨2877, 3994, 900, 36311⟩, 735856087007232, 7207128138172⟩, 27, 4, 1, 513647, 54⟩
private theorem ok_4_6106 : P3_7_1.BankOK ⟨⟨2877, 3994, 900, 36311⟩, 735856087007232, 7207128138172⟩ :=
  bank_ok 2877 3994 900 36311 735856087007232 7207128138172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6106 : Source env 2415 2659 := .oct rq_4_6106 29775 29775 ⟨ok_4_6106, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6107 : Request := ⟨⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩, 29, 4, 1, 513647, 55⟩
private theorem ok_4_6107 : P3_7_1.BankOK ⟨⟨2888, 4006, 900, 36582⟩, 742177286651904, 7277124283748⟩ :=
  bank_ok 2888 4006 900 36582 742177286651904 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6107 : Source env 2415 2659 := .oct rq_4_6107 29997 29997 ⟨ok_4_6107, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2418, 2429, 2470, 2623, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6108 : Request := ⟨⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩, 44, 4, 1, 513647, 28⟩
private theorem ok_4_6108 : P3_7_1.BankOK ⟨⟨2863, 3974, 893, 491000⟩, 723565095157760, 7048653129790⟩ :=
  bank_ok 2863 3974 893 491000 723565095157760 7048653129790 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6108 : Source env 2415 2659 := .rect rq_4_6108 10742 ⟨ok_4_6108, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2564, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6109 : Request := ⟨⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩, 30, 4, 1, 513647, 56⟩
private theorem ok_4_6109 : P3_7_1.BankOK ⟨⟨2873, 3988, 899, 35580⟩, 732947782041600, 7166117956990⟩ :=
  bank_ok 2873 3988 899 35580 732947782041600 7166117956990 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6109 : Source env 2415 2659 := .oct rq_4_6109 28464 28464 ⟨ok_4_6109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2524, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6110 : Request := ⟨⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩, 32, 4, 1, 513647, 57⟩
private theorem ok_4_6110 : P3_7_1.BankOK ⟨⟨2871, 3985, 896, 36146⟩, 729955563470848, 7130242308148⟩ :=
  bank_ok 2871 3985 896 36146 729955563470848 7130242308148 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6110 : Source env 2415 2659 := .oct rq_4_6110 28916 28916 ⟨ok_4_6110, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2489, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6111 : Request := ⟨⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩, 48, 4, 1, 513647, 29⟩
private theorem ok_4_6111 : P3_7_1.BankOK ⟨⟨2872, 3987, 897, 491000⟩, 731142651379712, 7147964036247⟩ :=
  bank_ok 2872 3987 897 491000 731142651379712 7147964036247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6111 : Source env 2415 2659 := .rect rq_4_6111 10783 ⟨ok_4_6111, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2447, 2544, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6112 : Request := ⟨⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩, 34, 4, 1, 513647, 58⟩
private theorem ok_4_6112 : P3_7_1.BankOK ⟨⟨2883, 4001, 899, 36222⟩, 738678512025600, 7241650988590⟩ :=
  bank_ok 2883 4001 899 36222 738678512025600 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6112 : Source env 2415 2659 := .oct rq_4_6112 28977 28977 ⟨ok_4_6112, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2429, 2473, 2637, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6113 : Request := ⟨⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩, 36, 4, 1, 513647, 59⟩
private theorem ok_4_6113 : P3_7_1.BankOK ⟨⟨2882, 3997, 898, 36808⟩, 737482654089216, 7212118847807⟩ :=
  bank_ok 2882 3997 898 36808 737482654089216 7212118847807 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6113 : Source env 2415 2659 := .oct rq_4_6113 30182 30182 ⟨ok_4_6113, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6114 : Request := ⟨⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩, 51, 4, 1, 513647, 30⟩
private theorem ok_4_6114 : P3_7_1.BankOK ⟨⟨2861, 3967, 893, 491000⟩, 722432683409408, 7008731334800⟩ :=
  bank_ok 2861 3967 893 491000 722432683409408 7008731334800 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6114 : Source env 2415 2659 := .rect rq_4_6114 10837 ⟨ok_4_6114, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2564, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6115 : Request := ⟨⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩, 37, 4, 1, 513647, 60⟩
private theorem ok_4_6115 : P3_7_1.BankOK ⟨⟨2872, 3986, 895, 36090⟩, 729908166787072, 7129824657368⟩ :=
  bank_ok 2872 3986 895 36090 729908166787072 7129824657368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6115 : Source env 2415 2659 := .oct rq_4_6115 28872 28872 ⟨ok_4_6115, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2509, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6116 : Request := ⟨⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩, 39, 4, 1, 513647, 61⟩
private theorem ok_4_6116 : P3_7_1.BankOK ⟨⟨2891, 4015, 900, 35118⟩, 743906210217984, 7329924166772⟩ :=
  bank_ok 2891 4015 900 35118 743906210217984 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6116 : Source env 2415 2659 := .oct rq_4_6116 28094 28094 ⟨ok_4_6116, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_6117 : Request := ⟨⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩, 55, 4, 1, 513647, 31⟩
private theorem ok_4_6117 : P3_7_1.BankOK ⟨⟨2877, 3989, 900, 491000⟩, 735856087007232, 7178098913777⟩ :=
  bank_ok 2877 3989 900 491000 735856087007232 7178098913777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6117 : Source env 2415 2659 := .rect rq_4_6117 10965 ⟨ok_4_6117, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2443, 2528, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_6118 : Request := ⟨⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩, 40, 4, 1, 513647, 62⟩
private theorem ok_4_6118 : P3_7_1.BankOK ⟨⟨2870, 3982, 894, 35973⟩, 728152832737280, 7100634982783⟩ :=
  bank_ok 2870 3982 894 35973 728152832737280 7100634982783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_6118 : Source env 2415 2659 := .oct rq_4_6118 28778 28778 ⟨ok_4_6118, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2544, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_615 : Request := ⟨⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩, 61, 4, 1, 513647, 35⟩
private theorem ok_4_615 : P3_7_1.BankOK ⟨⟨2672, 3719, 835, 432268⟩, 589106920292352, 5403553230244⟩ :=
  bank_ok 2672 3719 835 432268 589106920292352 5403553230244 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_615 : Source env 2415 2659 := .rect rq_4_615 10197 ⟨ok_4_615, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2564, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_626 : Request := ⟨⟨⟨2953, 4110, 900, 49000⟩, 780113223614464, 7903255911012⟩, 94, 4, 1, 513647, 109⟩
private theorem ok_4_626 : P3_7_1.BankOK ⟨⟨2953, 4110, 900, 49000⟩, 780113223614464, 7903255911012⟩ :=
  bank_ok 2953 4110 900 49000 780113223614464 7903255911012 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_626 : Source env 2415 2659 := .oct rq_4_626 40180 40180 ⟨ok_4_626, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2525, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_741 : Request := ⟨⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩, 115, 4, 1, 513647, 152⟩
private theorem ok_4_741 : P3_7_1.BankOK ⟨⟨2828, 3935, 865, 39000⟩, 687099766636544, 6661280092387⟩ :=
  bank_ok 2828 3935 865 39000 687099766636544 6661280092387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_741 : Source env 2415 2659 := .oct rq_4_741 29640 29640 ⟨ok_4_741, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_4_911 : Request := ⟨⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩, 44, 4, 1, 513647, 67⟩
private theorem ok_4_911 : P3_7_1.BankOK ⟨⟨2720, 3789, 843, 36000⟩, 617530354302976, 5780713318736⟩ :=
  bank_ok 2720 3789 843 36000 617530354302976 5780713318736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_911 : Source env 2415 2659 := .oct rq_4_911 28800 28800 ⟨ok_4_911, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2564, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1202 : Request := ⟨⟨⟨2918, 4062, 900, 178418⟩, 759562179969024, 7609900171556⟩, 110, 5, 1, 642059, 58⟩
private theorem ok_5_1202 : P3_7_1.BankOK ⟨⟨2918, 4062, 900, 178418⟩, 759562179969024, 7609900171556⟩ :=
  bank_ok 2918 4062 900 178418 759562179969024 7609900171556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1202 : Source env 2415 2659 := .rect rq_5_1202 12922 ⟨ok_5_1202, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2565, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1249 : Request := ⟨⟨⟨2700, 3759, 855, 39000⟩, 613926929694720, 5696707304429⟩, 86, 5, 1, 642059, 103⟩
private theorem ok_5_1249 : P3_7_1.BankOK ⟨⟨2700, 3759, 855, 39000⟩, 613926929694720, 5696707304429⟩ :=
  bank_ok 2700 3759 855 39000 613926929694720 5696707304429 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1249 : Source env 2415 2659 := .oct rq_5_1249 31200 31200 ⟨ok_5_1249, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2423, 2456, 2580, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1302 : Request := ⟨⟨⟨2267, 3156, 727, 34000⟩, 366990927593472, 2859740522231⟩, 53, 5, 1, 642059, 80⟩
private theorem ok_5_1302 : P3_7_1.BankOK ⟨⟨2267, 3156, 727, 34000⟩, 366990927593472, 2859740522231⟩ :=
  bank_ok 2267 3156 727 34000 366990927593472 2859740522231 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1302 : Source env 2415 2659 := .oct rq_5_1302 27880 27880 ⟨ok_5_1302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2443, 2530, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1310 : Request := ⟨⟨⟨1943, 2700, 606, 277182⟩, 226331108311040, 1502025507130⟩, 96, 5, 1, 642059, 91⟩
private theorem ok_5_1310 : P3_7_1.BankOK ⟨⟨1943, 2700, 606, 277182⟩, 226331108311040, 1502025507130⟩ :=
  bank_ok 1943 2700 606 277182 226331108311040 1502025507130 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1310 : Source env 2415 2659 := .rect rq_5_1310 12819 ⟨ok_5_1310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2448, 2550, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1315 : Request := ⟨⟨⟨2300, 3201, 711, 34000⟩, 372756540555264, 2941996167941⟩, 75, 5, 1, 642059, 108⟩
private theorem ok_5_1315 : P3_7_1.BankOK ⟨⟨2300, 3201, 711, 34000⟩, 372756540555264, 2941996167941⟩ :=
  bank_ok 2300 3201 711 34000 372756540555264 2941996167941 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1315 : Source env 2415 2659 := .oct rq_5_1315 27200 27200 ⟨ok_5_1315, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2470, 2628, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1413 : Request := ⟨⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩, 75, 5, 1, 642059, 48⟩
private theorem ok_5_1413 : P3_7_1.BankOK ⟨⟨2374, 3304, 722, 167306⟩, 404834929344512, 3296942877870⟩ :=
  bank_ok 2374 3304 722 167306 404834929344512 3296942877870 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1413 : Source env 2415 2659 := .rect rq_5_1413 10771 ⟨ok_5_1413, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2419, 2434, 2491, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1471 : Request := ⟨⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩, 73, 5, 1, 642059, 47⟩
private theorem ok_5_1471 : P3_7_1.BankOK ⟨⟨2286, 3182, 723, 167692⟩, 372375348051968, 2923847231903⟩ :=
  bank_ok 2286 3182 723 167692 372375348051968 2923847231903 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1471 : Source env 2415 2659 := .rect rq_5_1471 10221 ⟨ok_5_1471, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2442, 2525, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1495 : Request := ⟨⟨⟨2609, 3635, 826, 398716⟩, 553861030084608, 4978065133717⟩, 95, 5, 1, 642059, 52⟩
private theorem ok_5_1495 : P3_7_1.BankOK ⟨⟨2609, 3635, 826, 398716⟩, 553861030084608, 4978065133717⟩ :=
  bank_ok 2609 3635 826 398716 553861030084608 4978065133717 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1495 : Source env 2415 2659 := .rect rq_5_1495 13259 ⟨ok_5_1495, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_1575 : Request := ⟨⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩, 126, 5, 1, 642059, 182⟩
private theorem ok_5_1575 : P3_7_1.BankOK ⟨⟨2647, 3684, 837, 45000⟩, 577864098906112, 5251147258142⟩ :=
  bank_ok 2647 3684 837 45000 577864098906112 5251147258142 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1575 : Source env 2415 2659 := .oct rq_5_1575 35100 35100 ⟨ok_5_1575, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2623, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1685 : Request := ⟨⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩, 144, 5, 1, 642059, 290⟩
private theorem ok_5_1685 : P3_7_1.BankOK ⟨⟨2529, 3516, 770, 55000⟩, 489776785653760, 4234633782798⟩ :=
  bank_ok 2529 3516 770 55000 489776785653760 4234633782798 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1685 : Source env 2415 2659 := .oct rq_5_1685 44000 44000 ⟨ok_5_1685, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2443, 2530, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_176 : Request := ⟨⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩, 108, 5, 1, 642059, 175⟩
private theorem ok_5_176 : P3_7_1.BankOK ⟨⟨2407, 3354, 750, 35000⟩, 429773036716032, 3564217164630⟩ :=
  bank_ok 2407 3354 750 35000 429773036716032 3564217164630 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_176 : Source env 2415 2659 := .oct rq_5_176 26600 26600 ⟨ok_5_176, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2489, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_1810 : Request := ⟨⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩, 119, 5, 1, 642059, 145⟩
private theorem ok_5_1810 : P3_7_1.BankOK ⟨⟨2950, 4111, 900, 44000⟩, 778340368384000, 7909447957828⟩ :=
  bank_ok 2950 4111 900 44000 778340368384000 7909447957828 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_1810 : Source env 2415 2659 := .oct rq_5_1810 34320 34320 ⟨ok_5_1810, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2565, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_2006 : Request := ⟨⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩, 177, 5, 1, 642059, 163⟩
private theorem ok_5_2006 : P3_7_1.BankOK ⟨⟨2956, 4112, 882, 230104⟩, 769950302863360, 7791928746712⟩ :=
  bank_ok 2956 4112 882 230104 769950302863360 7791928746712 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2006 : Source env 2415 2659 := .rect rq_5_2006 21573 ⟨ok_5_2006, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2450, 2553, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2049 : Request := ⟨⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩, 131, 5, 1, 642059, 205⟩
private theorem ok_5_2049 : P3_7_1.BankOK ⟨⟨2664, 3708, 831, 41000⟩, 583038043947008, 5332319377568⟩ :=
  bank_ok 2664 3708 831 41000 583038043947008 5332319377568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2049 : Source env 2415 2659 := .oct rq_5_2049 31160 31160 ⟨ok_5_2049, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2545, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_208 : Request := ⟨⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩, 91, 5, 1, 642059, 65⟩
private theorem ok_5_208 : P3_7_1.BankOK ⟨⟨2205, 3068, 691, 231648⟩, 331889402445824, 2509912385199⟩ :=
  bank_ok 2205 3068 691 231648 331889402445824 2509912385199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_208 : Source env 2415 2659 := .rect rq_5_208 10386 ⟨ok_5_208, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2424, 2462, 2605, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2093 : Request := ⟨⟨⟨2815, 3917, 881, 191787⟩, 689559008968704, 6657814132531⟩, 113, 5, 1, 642059, 63⟩
private theorem ok_5_2093 : P3_7_1.BankOK ⟨⟨2815, 3917, 881, 191787⟩, 689559008968704, 6657814132531⟩ :=
  bank_ok 2815 3917 881 191787 689559008968704 6657814132531 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2093 : Source env 2415 2659 := .rect rq_5_2093 17181 ⟨ok_5_2093, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2447, 2544, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2171 : Request := ⟨⟨⟨2545, 3545, 781, 212392⟩, 502121356591104, 4396376768130⟩, 44, 5, 1, 642059, 30⟩
private theorem ok_5_2171 : P3_7_1.BankOK ⟨⟨2545, 3545, 781, 212392⟩, 502121356591104, 4396376768130⟩ :=
  bank_ok 2545 3545 781 212392 502121356591104 4396376768130 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2171 : Source env 2415 2659 := .rect rq_5_2171 12042 ⟨ok_5_2171, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2457, 2585, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2317 : Request := ⟨⟨⟨2342, 3262, 732, 172781⟩, 396833498857472, 3197901485155⟩, 87, 5, 1, 642059, 56⟩
private theorem ok_5_2317 : P3_7_1.BankOK ⟨⟨2342, 3262, 732, 172781⟩, 396833498857472, 3197901485155⟩ :=
  bank_ok 2342 3262 732 172781 396833498857472 3197901485155 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2317 : Source env 2415 2659 := .rect rq_5_2317 11681 ⟨ok_5_2317, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2417, 2428, 2469, 2623, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_232 : Request := ⟨⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩, 85, 5, 1, 642059, 49⟩
private theorem ok_5_232 : P3_7_1.BankOK ⟨⟨2459, 3426, 776, 407317⟩, 462638411153408, 3918916273623⟩ :=
  bank_ok 2459 3426 776 407317 462638411153408 3918916273623 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_232 : Source env 2415 2659 := .rect rq_5_232 11958 ⟨ok_5_232, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2437, 2505, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2574 : Request := ⟨⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩, 157, 5, 1, 642059, 109⟩
private theorem ok_5_2574 : P3_7_1.BankOK ⟨⟨2911, 4053, 900, 200236⟩, 755486691426304, 7555733962577⟩ :=
  bank_ok 2911 4053 900 200236 755486691426304 7555733962577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2574 : Source env 2415 2659 := .rect rq_5_2574 19930 ⟨ok_5_2574, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2600 : Request := ⟨⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩, 90, 5, 1, 642059, 64⟩
private theorem ok_5_2600 : P3_7_1.BankOK ⟨⟨2212, 3080, 701, 243597⟩, 337904872980480, 2570154198570⟩ :=
  bank_ok 2212 3080 701 243597 337904872980480 2570154198570 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2600 : Source env 2415 2659 := .rect rq_5_2600 10018 ⟨ok_5_2600, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2425, 2466, 2622, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2705 : Request := ⟨⟨⟨2970, 4140, 895, 49000⟩, 786855540817920, 8055390593432⟩, 90, 5, 1, 642059, 102⟩
private theorem ok_5_2705 : P3_7_1.BankOK ⟨⟨2970, 4140, 895, 49000⟩, 786855540817920, 8055390593432⟩ :=
  bank_ok 2970 4140 895 49000 786855540817920 8055390593432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2705 : Source env 2415 2659 := .oct rq_5_2705 40180 40180 ⟨ok_5_2705, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2429, 2474, 2644, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_2724 : Request := ⟨⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩, 122, 5, 1, 642059, 100⟩
private theorem ok_5_2724 : P3_7_1.BankOK ⟨⟨2392, 3331, 730, 198158⟩, 415199367790592, 3413617764128⟩ :=
  bank_ok 2392 3331 730 198158 415199367790592 3413617764128 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2724 : Source env 2415 2659 := .rect rq_5_2724 16017 ⟨ok_5_2724, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2424, 2454, 2568, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_2971 : Request := ⟨⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩, 173, 5, 1, 642059, 146⟩
private theorem ok_5_2971 : P3_7_1.BankOK ⟨⟨2873, 3999, 900, 204438⟩, 733564554706944, 7236237213692⟩ :=
  bank_ok 2873 3999 900 204438 733564554706944 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_2971 : Source env 2415 2659 := .rect rq_5_2971 18830 ⟨ok_5_2971, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2447, 2544, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3053 : Request := ⟨⟨⟨2836, 3947, 863, 37000⟩, 690242923266048, 6714786036576⟩, 94, 5, 1, 642059, 115⟩
private theorem ok_5_3053 : P3_7_1.BankOK ⟨⟨2836, 3947, 863, 37000⟩, 690242923266048, 6714786036576⟩ :=
  bank_ok 2836 3947 863 37000 690242923266048 6714786036576 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3053 : Source env 2415 2659 := .oct rq_5_3053 28860 28860 ⟨ok_5_3053, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2565, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_316 : Request := ⟨⟨⟨2697, 3753, 839, 462493⟩, 603712126976000, 5584994692283⟩, 85, 5, 1, 642059, 44⟩
private theorem ok_5_316 : P3_7_1.BankOK ⟨⟨2697, 3753, 839, 462493⟩, 603712126976000, 5584994692283⟩ :=
  bank_ok 2697 3753 839 462493 603712126976000 5584994692283 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_316 : Source env 2415 2659 := .rect rq_5_316 13278 ⟨ok_5_316, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2442, 2524, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3173 : Request := ⟨⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩, 80, 5, 1, 642059, 94⟩
private theorem ok_5_3173 : P3_7_1.BankOK ⟨⟨2762, 3847, 851, 48000⟩, 643688318894080, 6115292140569⟩ :=
  bank_ok 2762 3847 851 48000 643688318894080 6115292140569 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3173 : Source env 2415 2659 := .oct rq_5_3173 40320 40320 ⟨ok_5_3173, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2509, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3242 : Request := ⟨⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩, 173, 5, 1, 642059, 318⟩
private theorem ok_5_3242 : P3_7_1.BankOK ⟨⟨2952, 4110, 900, 57000⟩, 779522035679232, 7903255911012⟩ :=
  bank_ok 2952 4110 900 57000 779522035679232 7903255911012 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3242 : Source env 2415 2659 := .oct rq_5_3242 43320 43320 ⟨ok_5_3242, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2565, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3277 : Request := ⟨⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩, 123, 5, 1, 642059, 74⟩
private theorem ok_5_3277 : P3_7_1.BankOK ⟨⟨2679, 3731, 843, 413317⟩, 596861554524160, 5500479113802⟩ :=
  bank_ok 2679 3731 843 413317 596861554524160 5500479113802 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3277 : Source env 2415 2659 := .rect rq_5_3277 12882 ⟨ok_5_3277, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2442, 2525, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3488 : Request := ⟨⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩, 94, 5, 1, 642059, 141⟩
private theorem ok_5_3488 : P3_7_1.BankOK ⟨⟨2395, 3334, 734, 36000⟩, 418097452810240, 3438114609201⟩ :=
  bank_ok 2395 3334 734 36000 418097452810240 3438114609201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3488 : Source env 2415 2659 := .oct rq_5_3488 28080 28080 ⟨ok_5_3488, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2462, 2606, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3515 : Request := ⟨⟨⟨2951, 4108, 900, 43000⟩, 778931083935744, 7890881712162⟩, 108, 5, 1, 642059, 124⟩
private theorem ok_5_3515 : P3_7_1.BankOK ⟨⟨2951, 4108, 900, 43000⟩, 778931083935744, 7890881712162⟩ :=
  bank_ok 2951 4108 900 43000 778931083935744 7890881712162 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3515 : Source env 2415 2659 := .oct rq_5_3515 33540 33540 ⟨ok_5_3515, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3548 : Request := ⟨⟨⟨2546, 3541, 776, 183962⟩, 500117632974848, 4358586091658⟩, 123, 5, 1, 642059, 90⟩
private theorem ok_5_3548 : P3_7_1.BankOK ⟨⟨2546, 3541, 776, 183962⟩, 500117632974848, 4358586091658⟩ :=
  bank_ok 2546 3541 776 183962 500117632974848 4358586091658 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3548 : Source env 2415 2659 := .rect rq_5_3548 13566 ⟨ok_5_3548, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2457, 2585, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3608 : Request := ⟨⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩, 148, 5, 1, 642059, 270⟩
private theorem ok_5_3608 : P3_7_1.BankOK ⟨⟨2640, 3676, 821, 49000⟩, 566118976323584, 5136978111078⟩ :=
  bank_ok 2640 3676 821 49000 566118976323584 5136978111078 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3608 : Source env 2415 2659 := .oct rq_5_3608 38220 38220 ⟨ok_5_3608, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2524, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3754 : Request := ⟨⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩, 180, 5, 1, 642059, 155⟩
private theorem ok_5_3754 : P3_7_1.BankOK ⟨⟨2970, 4130, 900, 282529⟩, 790199555850240, 8027724772252⟩ :=
  bank_ok 2970 4130 900 282529 790199555850240 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3754 : Source env 2415 2659 := .rect rq_5_3754 19034 ⟨ok_5_3754, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2418, 2430, 2475, 2644, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_3846 : Request := ⟨⟨⟨2969, 4130, 900, 70000⟩, 789604352655360, 8027724772252⟩, 185, 5, 1, 642059, 379⟩
private theorem ok_5_3846 : P3_7_1.BankOK ⟨⟨2969, 4130, 900, 70000⟩, 789604352655360, 8027724772252⟩ :=
  bank_ok 2969 4130 900 70000 789604352655360 8027724772252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3846 : Source env 2415 2659 := .oct rq_5_3846 54600 54600 ⟨ok_5_3846, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2448, 2549, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_3944 : Request := ⟨⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩, 168, 5, 1, 642059, 136⟩
private theorem ok_5_3944 : P3_7_1.BankOK ⟨⟨2821, 3924, 890, 272046⟩, 698204157640704, 6749238215659⟩ :=
  bank_ok 2821 3924 890 272046 698204157640704 6749238215659 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_3944 : Source env 2415 2659 := .rect rq_5_3944 17714 ⟨ok_5_3944, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_4084 : Request := ⟨⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩, 108, 5, 1, 642059, 128⟩
private theorem ok_5_4084 : P3_7_1.BankOK ⟨⟨2958, 4121, 900, 41000⟩, 783072706166784, 7971550045063⟩ :=
  bank_ok 2958 4121 900 41000 783072706166784 7971550045063 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4084 : Source env 2415 2659 := .oct rq_5_4084 31980 31980 ⟨ok_5_4084, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2565, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_4320 : Request := ⟨⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩, 39, 5, 1, 642059, 58⟩
private theorem ok_5_4320 : P3_7_1.BankOK ⟨⟨2875, 4008, 887, 36000⟩, 726656194969600, 7206893744305⟩ :=
  bank_ok 2875 4008 887 36000 726656194969600 7206893744305 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4320 : Source env 2415 2659 := .oct rq_5_4320 28800 28800 ⟨ok_5_4320, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2418, 2433, 2488, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_4579 : Request := ⟨⟨⟨2311, 3218, 712, 178823⟩, 377163009228800, 2995876885496⟩, 147, 5, 1, 642059, 184⟩
private theorem ok_5_4579 : P3_7_1.BankOK ⟨⟨2311, 3218, 712, 178823⟩, 377163009228800, 2995876885496⟩ :=
  bank_ok 2311 3218 712 178823 377163009228800 2995876885496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_4579 : Source env 2415 2659 := .rect rq_5_4579 17513 ⟨ok_5_4579, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2419, 2434, 2490, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5067 : Request := ⟨⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩, 142, 5, 1, 642059, 86⟩
private theorem ok_5_5067 : P3_7_1.BankOK ⟨⟨2916, 4057, 900, 267776⟩, 758396573712384, 7579775322151⟩ :=
  bank_ok 2916 4057 900 267776 758396573712384 7579775322151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5067 : Source env 2415 2659 := .rect rq_5_5067 14331 ⟨ok_5_5067, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2442, 2524, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5443 : Request := ⟨⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩, 80, 5, 1, 642059, 41⟩
private theorem ok_5_5443 : P3_7_1.BankOK ⟨⟨2859, 3980, 879, 195067⟩, 712714234101760, 6996544457228⟩ :=
  bank_ok 2859 3980 879 195067 712714234101760 6996544457228 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5443 : Source env 2415 2659 := .rect rq_5_5443 12537 ⟨ok_5_5443, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2418, 2433, 2489, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5539 : Request := ⟨⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩, 144, 5, 1, 642059, 201⟩
private theorem ok_5_5539 : P3_7_1.BankOK ⟨⟨2904, 4043, 892, 53000⟩, 746351146565632, 7443996097137⟩ :=
  bank_ok 2904 4043 892 53000 746351146565632 7443996097137 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5539 : Source env 2415 2659 := .oct rq_5_5539 41340 41340 ⟨ok_5_5539, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2564, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_5590 : Request := ⟨⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩, 47, 5, 1, 642059, 29⟩
private theorem ok_5_5590 : P3_7_1.BankOK ⟨⟨2719, 3791, 834, 333288⟩, 612018862161920, 5742410692987⟩ :=
  bank_ok 2719 3791 834 333288 612018862161920 5742410692987 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5590 : Source env 2415 2659 := .rect rq_5_5590 10895 ⟨ok_5_5590, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2438, 2509, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5806 : Request := ⟨⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩, 104, 5, 1, 642059, 174⟩
private theorem ok_5_5806 : P3_7_1.BankOK ⟨⟨2353, 3278, 748, 33000⟩, 407630686453760, 3303649678098⟩ :=
  bank_ok 2353 3278 748 33000 407630686453760 3303649678098 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5806 : Source env 2415 2659 := .oct rq_5_5806 25080 25080 ⟨ok_5_5806, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2545, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_5967 : Request := ⟨⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩, 93, 5, 1, 642059, 71⟩
private theorem ok_5_5967 : P3_7_1.BankOK ⟨⟨2197, 3058, 670, 235558⟩, 321587187023872, 2424808454322⟩ :=
  bank_ok 2197 3058 670 235558 321587187023872 2424808454322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5967 : Source env 2415 2659 := .rect rq_5_5967 9808 ⟨ok_5_5967, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2424, 2454, 2568, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_5973 : Request := ⟨⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩, 150, 5, 1, 642059, 92⟩
private theorem ok_5_5973 : P3_7_1.BankOK ⟨⟨2940, 4094, 900, 404909⟩, 772446203412480, 7804631153572⟩ :=
  bank_ok 2940 4094 900 404909 772446203412480 7804631153572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_5973 : Source env 2415 2659 := .rect rq_5_5973 17233 ⟨ok_5_5973, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2416, 2423, 2449, 2547, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6079 : Request := ⟨⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩, 125, 5, 1, 642059, 151⟩
private theorem ok_5_6079 : P3_7_1.BankOK ⟨⟨2929, 4076, 900, 48000⟩, 765989902090240, 7694683066018⟩ :=
  bank_ok 2929 4076 900 48000 765989902090240 7694683066018 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6079 : Source env 2415 2659 := .oct rq_5_6079 38400 38400 ⟨ok_5_6079, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2449, 2547, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6152 : Request := ⟨⟨⟨2140, 2982, 685, 356087⟩, 308309538897920, 2274756952765⟩, 84, 5, 1, 642059, 61⟩
private theorem ok_5_6152 : P3_7_1.BankOK ⟨⟨2140, 2982, 685, 356087⟩, 308309538897920, 2274756952765⟩ :=
  bank_ok 2140 2982 685 356087 308309538897920 2274756952765 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6152 : Source env 2415 2659 := .rect rq_5_6152 9020 ⟨ok_5_6152, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2419, 2438, 2510, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6294 : Request := ⟨⟨⟨2871, 3984, 895, 491000⟩, 729338697744384, 7118306139672⟩, 27, 5, 1, 642059, 22⟩
private theorem ok_5_6294 : P3_7_1.BankOK ⟨⟨2871, 3984, 895, 491000⟩, 729338697744384, 7118306139672⟩ :=
  bank_ok 2871 3984 895 491000 729338697744384 7118306139672 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6294 : Source env 2415 2659 := .rect rq_5_6294 11566 ⟨ok_5_6294, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2421, 2447, 2544, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6295 : Request := ⟨⟨⟨2890, 4013, 899, 42541⟩, 742704060825600, 7311853329490⟩, 19, 5, 1, 642059, 44⟩
private theorem ok_5_6295 : P3_7_1.BankOK ⟨⟨2890, 4013, 899, 42541⟩, 742704060825600, 7311853329490⟩ :=
  bank_ok 2890 4013 899 42541 742704060825600 7311853329490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6295 : Source env 2415 2659 := .oct rq_5_6295 34883 34883 ⟨ok_5_6295, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2544, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6297 : Request := ⟨⟨⟨2862, 3970, 893, 491000⟩, 722998772105216, 7025821768304⟩, 31, 5, 1, 642059, 23⟩
private theorem ok_5_6297 : P3_7_1.BankOK ⟨⟨2862, 3970, 893, 491000⟩, 722998772105216, 7025821768304⟩ :=
  bank_ok 2862 3970 893 491000 722998772105216 7025821768304 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6297 : Source env 2415 2659 := .rect rq_5_6297 11843 ⟨ok_5_6297, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2452, 2564, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6298 : Request := ⟨⟨⟨2880, 3998, 897, 41756⟩, 735715164160000, 7211692131051⟩, 23, 5, 1, 642059, 46⟩
private theorem ok_5_6298 : P3_7_1.BankOK ⟨⟨2880, 3998, 897, 41756⟩, 735715164160000, 7211692131051⟩ :=
  bank_ok 2880 3998 897 41756 735715164160000 7211692131051 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6298 : Source env 2415 2659 := .oct rq_5_6298 34239 34239 ⟨ok_5_6298, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6299 : Request := ⟨⟨⟨2880, 3998, 900, 40511⟩, 737577216245760, 7230409005092⟩, 24, 5, 1, 642059, 47⟩
private theorem ok_5_6299 : P3_7_1.BankOK ⟨⟨2880, 3998, 900, 40511⟩, 737577216245760, 7230409005092⟩ :=
  bank_ok 2880 3998 900 40511 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6299 : Source env 2415 2659 := .oct rq_5_6299 33219 33219 ⟨ok_5_6299, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2420, 2442, 2524, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6300 : Request := ⟨⟨⟨2860, 3970, 892, 491000⟩, 721254801735680, 7019713621015⟩, 35, 5, 1, 642059, 24⟩
private theorem ok_5_6300 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 491000⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 491000 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6300 : Source env 2415 2659 := .rect rq_5_6300 11879 ⟨ok_5_6300, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2456, 2579, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6301 : Request := ⟨⟨⟨2881, 3997, 897, 39587⟩, 736287787581440, 7205882744102⟩, 25, 5, 1, 642059, 48⟩
private theorem ok_5_6301 : P3_7_1.BankOK ⟨⟨2881, 3997, 897, 39587⟩, 736287787581440, 7205882744102⟩ :=
  bank_ok 2881 3997 897 39587 736287787581440 7205882744102 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6301 : Source env 2415 2659 := .oct rq_5_6301 32461 32461 ⟨ok_5_6301, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2564, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6302 : Request := ⟨⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩, 27, 5, 1, 642059, 49⟩
private theorem ok_5_6302 : P3_7_1.BankOK ⟨⟨2872, 3988, 895, 40102⟩, 729908166787072, 7141355860632⟩ :=
  bank_ok 2872 3988 895 40102 729908166787072 7141355860632 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6302 : Source env 2415 2659 := .oct rq_5_6302 32883 32883 ⟨ok_5_6302, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2563, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6303 : Request := ⟨⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩, 39, 5, 1, 642059, 25⟩
private theorem ok_5_6303 : P3_7_1.BankOK ⟨⟨2861, 3972, 894, 491000⟩, 723044945100800, 7043347245508⟩ :=
  bank_ok 2861 3972 894 491000 723044945100800 7043347245508 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6303 : Source env 2415 2659 := .rect rq_5_6303 11536 ⟨ok_5_6303, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2423, 2456, 2579, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6304 : Request := ⟨⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩, 29, 5, 1, 642059, 50⟩
private theorem ok_5_6304 : P3_7_1.BankOK ⟨⟨2879, 3995, 900, 38861⟩, 737003270307840, 7212943561582⟩ :=
  bank_ok 2879 3995 900 38861 737003270307840 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6304 : Source env 2415 2659 := .oct rq_5_6304 31088 31088 ⟨ok_5_6304, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2622, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6305 : Request := ⟨⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩, 31, 5, 1, 642059, 51⟩
private theorem ok_5_6305 : P3_7_1.BankOK ⟨⟨2894, 4018, 900, 39227⟩, 745637259509760, 7347581928732⟩ :=
  bank_ok 2894 4018 900 39227 745637259509760 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6305 : Source env 2415 2659 := .oct rq_5_6305 31381 31381 ⟨ok_5_6305, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2416, 2423, 2449, 2546, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6306 : Request := ⟨⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩, 43, 5, 1, 642059, 26⟩
private theorem ok_5_6306 : P3_7_1.BankOK ⟨⟨2868, 3980, 897, 491000⟩, 728862044717056, 7107610113204⟩ :=
  bank_ok 2868 3980 897 491000 728862044717056 7107610113204 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6306 : Source env 2415 2659 := .rect rq_5_6306 11461 ⟨ok_5_6306, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2451, 2560, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6307 : Request := ⟨⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩, 32, 5, 1, 642059, 52⟩
private theorem ok_5_6307 : P3_7_1.BankOK ⟨⟨2860, 3970, 892, 38815⟩, 721254801735680, 7019713621015⟩ :=
  bank_ok 2860 3970 892 38815 721254801735680 7019713621015 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6307 : Source env 2415 2659 := .oct rq_5_6307 31828 31828 ⟨ok_5_6307, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2437, 2504, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6308 : Request := ⟨⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩, 34, 5, 1, 642059, 53⟩
private theorem ok_5_6308 : P3_7_1.BankOK ⟨⟨2879, 3993, 898, 38916⟩, 735763224330240, 7188892355727⟩ :=
  bank_ok 2879 3993 898 38916 735763224330240 7188892355727 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6308 : Source env 2415 2659 := .oct rq_5_6308 31132 31132 ⟨ok_5_6308, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2429, 2473, 2637, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6309 : Request := ⟨⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩, 47, 5, 1, 642059, 27⟩
private theorem ok_5_6309 : P3_7_1.BankOK ⟨⟨2881, 4001, 899, 491000⟩, 737530478592000, 7241650988590⟩ :=
  bank_ok 2881 4001 899 491000 737530478592000 7241650988590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6309 : Source env 2415 2659 := .rect rq_5_6309 11843 ⟨ok_5_6309, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2420, 2442, 2524, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6310 : Request := ⟨⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩, 35, 5, 1, 642059, 54⟩
private theorem ok_5_6310 : P3_7_1.BankOK ⟨⟨2862, 3970, 895, 38324⟩, 724224046006272, 7038031109592⟩ :=
  bank_ok 2862 3970 895 38324 724224046006272 7038031109592 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6310 : Source env 2415 2659 := .oct rq_5_6310 30659 30659 ⟨ok_5_6310, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2421, 2447, 2543, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6311 : Request := ⟨⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩, 37, 5, 1, 642059, 55⟩
private theorem ok_5_6311 : P3_7_1.BankOK ⟨⟨2889, 4010, 899, 38603⟩, 742128274636800, 7294259496340⟩ :=
  bank_ok 2889 4010 899 38603 742128274636800 7294259496340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6311 : Source env 2415 2659 := .oct rq_5_6311 30882 30882 ⟨ok_5_6311, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2438, 2509, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_6312 : Request := ⟨⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩, 50, 5, 1, 642059, 28⟩
private theorem ok_5_6312 : P3_7_1.BankOK ⟨⟨2867, 3977, 895, 491000⟩, 727063170383872, 7078091123096⟩ :=
  bank_ok 2867 3977 895 491000 727063170383872 7078091123096 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6312 : Source env 2415 2659 := .rect rq_5_6312 11709 ⟨ok_5_6312, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2422, 2451, 2560, 2659], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_6313 : Request := ⟨⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩, 38, 5, 1, 642059, 56⟩
private theorem ok_5_6313 : P3_7_1.BankOK ⟨⟨2869, 3984, 894, 38167⟩, 727584351191040, 7112130478238⟩ :=
  bank_ok 2869 3984 894 38167 727584351191040 7112130478238 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_6313 : Source env 2415 2659 := .oct rq_5_6313 30533 30533 ⟨ok_5_6313, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2422, 2452, 2563, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_725 : Request := ⟨⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩, 51, 5, 1, 642059, 82⟩
private theorem ok_5_725 : P3_7_1.BankOK ⟨⟨2366, 3298, 724, 26000⟩, 402633097216000, 3284774872818⟩ :=
  bank_ok 2366 3298 724 26000 402633097216000 3284774872818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_725 : Source env 2415 2659 := .oct rq_5_725 19760 19760 ⟨ok_5_725, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2624, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_800 : Request := ⟨⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩, 170, 5, 1, 642059, 311⟩
private theorem ok_5_800 : P3_7_1.BankOK ⟨⟨2893, 4023, 892, 54000⟩, 740034572189696, 7326066097427⟩ :=
  bank_ok 2893 4023 892 54000 740034572189696 7326066097427 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_800 : Source env 2415 2659 := .oct rq_5_800 41040 41040 ⟨ok_5_800, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2419, 2437, 2505, 2659], Oct86.cover (by decide +kernel)⟩
private def rq_5_836 : Request := ⟨⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩, 111, 5, 1, 642059, 187⟩
private theorem ok_5_836 : P3_7_1.BankOK ⟨⟨2332, 3245, 734, 41000⟩, 393856712704000, 3151184620261⟩ :=
  bank_ok 2332 3245 734 41000 393856712704000 3151184620261 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_836 : Source env 2415 2659 := .oct rq_5_836 31980 31980 ⟨ok_5_836, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2424, 2462, 2605, 2659], Oct86.cover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
