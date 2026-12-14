import ProximityPrize.Benchmark.TargetLower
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

abbrev env : Shape := ⟨2978, 4145, 900, 416000⟩
abbrev target : ℕ := 274793500000000000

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
    Done env 2368 2511 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private theorem bank_2385_3314_743 (u : ℕ) : P3_7_1.BankOK ⟨⟨2385, 3314, 743, u⟩, 418041756123136, 3404227533107⟩ :=
  bank_ok 2385 3314 743 u 418041756123136 3404227533107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2440_3391_759 (u : ℕ) : P3_7_1.BankOK ⟨⟨2440, 3391, 759, u⟩, 447109414256640, 3726784063391⟩ :=
  bank_ok 2440 3391 759 u 447109414256640 3726784063391 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2468_3433_771 (u : ℕ) : P3_7_1.BankOK ⟨⟨2468, 3433, 771, u⟩, 464169203138560, 3925038183442⟩ :=
  bank_ok 2468 3433 771 u 464169203138560 3925038183442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2487_3460_783 (u : ℕ) : P3_7_1.BankOK ⟨⟨2487, 3460, 783, u⟩, 477766411616256, 4073889374072⟩ :=
  bank_ok 2487 3460 783 u 477766411616256 4073889374072 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2495_3468_775 (u : ℕ) : P3_7_1.BankOK ⟨⟨2495, 3468, 775, u⟩, 477493502935040, 4071729537017⟩ :=
  bank_ok 2495 3468 775 u 477493502935040 4071729537017 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2544_3539_794 (u : ℕ) : P3_7_1.BankOK ⟨⟨2544, 3539, 794, u⟩, 507996270755840, 4428916383257⟩ :=
  bank_ok 2544 3539 794 u 507996270755840 4428916383257 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2563_3566_805 (u : ℕ) : P3_7_1.BankOK ⟨⟨2563, 3566, 805, u⟩, 521945115787264, 4587420453246⟩ :=
  bank_ok 2563 3566 805 u 521945115787264 4587420453246 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2582_3592_805 (u : ℕ) : P3_7_1.BankOK ⟨⟨2582, 3592, 805, u⟩, 530658529902592, 4696048430639⟩ :=
  bank_ok 2582 3592 805 u 530658529902592 4696048430639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2582_3592_811 (u : ℕ) : P3_7_1.BankOK ⟨⟨2582, 3592, 811, u⟩, 533648200171520, 4723191038976⟩ :=
  bank_ok 2582 3592 811 u 533648200171520 4723191038976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2605_3621_807 (u : ℕ) : P3_7_1.BankOK ⟨⟨2605, 3621, 807, u⟩, 542327523246080, 4828563398785⟩ :=
  bank_ok 2605 3621 807 u 542327523246080 4828563398785 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2660_3698_823 (u : ℕ) : P3_7_1.BankOK ⟨⟨2660, 3698, 823, u⟩, 576835730538496, 5246565446103⟩ :=
  bank_ok 2660 3698 823 u 576835730538496 5246565446103 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2696_3751_839 (u : ℕ) : P3_7_1.BankOK ⟨⟨2696, 3751, 839, u⟩, 603210619289600, 5575413465943⟩ :=
  bank_ok 2696 3751 839 u 603210619289600 5575413465943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2696_3751_845 (u : ℕ) : P3_7_1.BankOK ⟨⟨2696, 3751, 845, u⟩, 606472715894784, 5606343084552⟩ :=
  bank_ok 2696 3751 845 u 606472715894784 5606343084552 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2715_3775_839 (u : ℕ) : P3_7_1.BankOK ⟨⟨2715, 3775, 839, u⟩, 612776919695360, 5691129119143⟩ :=
  bank_ok 2715 3775 839 u 612776919695360 5691129119143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2715_3775_852 (u : ℕ) : P3_7_1.BankOK ⟨⟨2715, 3775, 852, u⟩, 619953250631680, 5759489503894⟩ :=
  bank_ok 2715 3775 852 u 619953250631680 5759489503894 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2715_3778_845 (u : ℕ) : P3_7_1.BankOK ⟨⟨2715, 3778, 845, u⟩, 616094705909760, 5737386770556⟩ :=
  bank_ok 2715 3778 845 u 616094705909760 5737386770556 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2734_3804_856 (u : ℕ) : P3_7_1.BankOK ⟨⟨2734, 3804, 856, u⟩, 631957020213248, 5924754841817⟩ :=
  bank_ok 2734 3804 856 u 631957020213248 5924754841817 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2770_3852_855 (u : ℕ) : P3_7_1.BankOK ⟨⟨2770, 3852, 855, u⟩, 650180228546560, 6163356172233⟩ :=
  bank_ok 2770 3852 855 u 650180228546560 6163356172233 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2770_3852_868 (u : ℕ) : P3_7_1.BankOK ⟨⟨2770, 3852, 868, u⟩, 657654213246976, 6236019890873⟩ :=
  bank_ok 2770 3852 868 u 657654213246976 6236019890873 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2772_3857_862 (u : ℕ) : P3_7_1.BankOK ⟨⟨2772, 3857, 862, u⟩, 655269422170112, 6228500030537⟩ :=
  bank_ok 2772 3857 862 u 655269422170112 6228500030537 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2772_3857_868 (u : ℕ) : P3_7_1.BankOK ⟨⟨2772, 3857, 868, u⟩, 658719192907776, 6262136195538⟩ :=
  bank_ok 2772 3857 868 u 658719192907776 6262136195538 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2791_3884_873 (u : ℕ) : P3_7_1.BankOK ⟨⟨2791, 3884, 873, u⟩, 671796880211968, 6433081320590⟩ :=
  bank_ok 2791 3884 873 u 671796880211968 6433081320590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2810_3910_873 (u : ℕ) : P3_7_1.BankOK ⟨⟨2810, 3910, 873, u⟩, 682089934749696, 6572837550749⟩ :=
  bank_ok 2810 3910 873 u 682089934749696 6572837550749 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2810_3910_879 (u : ℕ) : P3_7_1.BankOK ⟨⟨2810, 3910, 879, u⟩, 685636342251520, 6607891069028⟩ :=
  bank_ok 2810 3910 879 u 685636342251520 6607891069028 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2825_3928_871 (u : ℕ) : P3_7_1.BankOK ⟨⟨2825, 3928, 871, u⟩, 689074794921984, 6658909904617⟩ :=
  bank_ok 2825 3928 871 u 689074794921984 6658909904617 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2825_3928_884 (u : ℕ) : P3_7_1.BankOK ⟨⟨2825, 3928, 884, u⟩, 696852489175040, 6735988405652⟩ :=
  bank_ok 2825 3928 884 u 696852489175040 6735988405652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2829_3937_885 (u : ℕ) : P3_7_1.BankOK ⟨⟨2829, 3937, 885, u⟩, 699664577331200, 6791795509358⟩ :=
  bank_ok 2829 3937 885 u 699664577331200 6791795509358 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3963_884 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3963, 884, u⟩, 709632068157440, 6931254268752⟩ :=
  bank_ok 2848 3963 884 u 709632068157440 6931254268752 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3963_890 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3963, 890, u⟩, 713276449357824, 6967764425704⟩ :=
  bank_ok 2848 3963 890 u 713276449357824 6967764425704 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3963_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3963, 896, u⟩, 716910761082880, 7004191162785⟩ :=
  bank_ok 2848 3963 896 u 716910761082880 7004191162785 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2867_3990_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2867, 3990, 896, u⟩, 727677966745600, 7159104169683⟩ :=
  bank_ok 2867 3990 896 u 727677966745600 7159104169683 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2872_3997_873 (u : ℕ) : P3_7_1.BankOK ⟨⟨2872, 3997, 873, u⟩, 716253101817856, 7055497715560⟩ :=
  bank_ok 2872 3997 873 u 716253101817856 7055497715560 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2872_3997_885 (u : ℕ) : P3_7_1.BankOK ⟨⟨2872, 3997, 885, u⟩, 723718657277952, 7130864107768⟩ :=
  bank_ok 2872 3997 885 u 723718657277952 7130864107768 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4005_887 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4005, 887, u⟩, 729489756651520, 7189536910513⟩ :=
  bank_ok 2880 4005 887 u 729489756651520 7189536910513 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4005_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4005, 900, u⟩, 737577216245760, 7271273666377⟩ :=
  bank_ok 2880 4005 900 u 737577216245760 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2886_4016_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2886, 4016, 896, u⟩, 738530059091968, 7310469142715⟩ :=
  bank_ok 2886 4016 896 u 738530059091968 7310469142715 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2930_4078_891 (u : ℕ) : P3_7_1.BankOK ⟨⟨2930, 4078, 891, u⟩, 760744757428224, 7646786836523⟩ :=
  bank_ok 2930 4078 891 u 760744757428224 7646786836523 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2935_4082_890 (u : ℕ) : P3_7_1.BankOK ⟨⟨2935, 4082, 890, u⟩, 763000997806080, 7664249063938⟩ :=
  bank_ok 2935 4082 890 u 763000997806080 7664249063938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2959_4118_899 (u : ℕ) : P3_7_1.BankOK ⟨⟨2959, 4118, 899, u⟩, 783003077836800, 7946000635240⟩ :=
  bank_ok 2959 4118 899 u 783003077836800 7946000635240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4013_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4013, 900, u⟩, 737577216245760, 7318168391797⟩ :=
  bank_ok 2880 4013 900 u 737577216245760 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2829_3944_888 (u : ℕ) : P3_7_1.BankOK ⟨⟨2829, 3944, 888, u⟩, 701458021089280, 6848743285594⟩ :=
  bank_ok 2829 3944 888 u 701458021089280 6848743285594 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4014_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4014, 900, u⟩, 737577216245760, 7324044673252⟩ :=
  bank_ok 2880 4014 900 u 737577216245760 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2707_3772_839 (u : ℕ) : P3_7_1.BankOK ⟨⟨2707, 3772, 839, u⟩, 608739314892800, 5676576087643⟩ :=
  bank_ok 2707 3772 839 u 608739314892800 5676576087643 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2783_3877_873 (u : ℕ) : P3_7_1.BankOK ⟨⟨2783, 3877, 873, u⟩, 667487706808320, 6395803398300⟩ :=
  bank_ok 2783 3877 873 u 667487706808320 6395803398300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2573_3584_799 (u : ℕ) : P3_7_1.BankOK ⟨⟨2573, 3584, 799, u⟩, 523547915059200, 4635430385524⟩ :=
  bank_ok 2573 3584 799 u 523547915059200 4635430385524 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2696_3757_841 (u : ℕ) : P3_7_1.BankOK ⟨⟨2696, 3757, 841, u⟩, 604299045634048, 5614564161293⟩ :=
  bank_ok 2696 3757 841 u 604299045634048 5614564161293 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2581_3595_802 (u : ℕ) : P3_7_1.BankOK ⟨⟨2581, 3595, 802, u⟩, 528701161472000, 4695059027705⟩ :=
  bank_ok 2581 3595 802 u 528701161472000 4695059027705 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2614_3641_819 (u : ℕ) : P3_7_1.BankOK ⟨⟨2614, 3641, 819, u⟩, 552677752176640, 4971659768409⟩ :=
  bank_ok 2614 3641 819 u 552677752176640 4971659768409 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3970_890 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3970, 890, u⟩, 713276449357824, 7007490352714⟩ :=
  bank_ok 2848 3970 890 u 713276449357824 7007490352714 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2867_3997_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2867, 3997, 896, u⟩, 727677966745600, 7199644279930⟩ :=
  bank_ok 2867 3997 896 u 727677966745600 7199644279930 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2810_3917_879 (u : ℕ) : P3_7_1.BankOK ⟨⟨2810, 3917, 879, u⟩, 685636342251520, 6646077817628⟩ :=
  bank_ok 2810 3917 879 u 685636342251520 6646077817628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2704_3768_851 (u : ℕ) : P3_7_1.BankOK ⟨⟨2704, 3768, 851, u⟩, 613790237851648, 5719936110479⟩ :=
  bank_ok 2704 3768 851 u 613790237851648 5719936110479 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2639_3676_828 (u : ℕ) : P3_7_1.BankOK ⟨⟨2639, 3676, 828, u⟩, 569284598169600, 5170951107440⟩ :=
  bank_ok 2639 3676 828 u 569284598169600 5170951107440 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2821_3930_883 (u : ℕ) : P3_7_1.BankOK ⟨⟨2821, 3930, 883, u⟩, 694047906725888, 6741118815219⟩ :=
  bank_ok 2821 3930 883 u 694047906725888 6741118815219 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2629_3662_826 (u : ℕ) : P3_7_1.BankOK ⟨⟨2629, 3662, 826, u⟩, 563428109058048, 5098194736909⟩ :=
  bank_ok 2629 3662 826 u 563428109058048 5098194736909 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2486_3463_772 (u : ℕ) : P3_7_1.BankOK ⟨⟨2486, 3463, 772, u⟩, 472253347921920, 4040660465056⟩ :=
  bank_ok 2486 3463 772 u 472253347921920 4040660465056 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2582_3599_798 (u : ℕ) : P3_7_1.BankOK ⟨⟨2582, 3599, 798, u⟩, 527158991650816, 4693630379555⟩ :=
  bank_ok 2582 3599 798 u 527158991650816 4693630379555 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2541_3540_796 (u : ℕ) : P3_7_1.BankOK ⟨⟨2541, 3540, 796, u⟩, 507619811524608, 4441614182446⟩ :=
  bank_ok 2541 3540 796 u 507619811524608 4441614182446 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3971_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3971, 896, u⟩, 716910761082880, 7049850824885⟩ :=
  bank_ok 2848 3971 896 u 716910761082880 7049850824885 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3971_890 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3971, 890, u⟩, 713276449357824, 7013178044680⟩ :=
  bank_ok 2848 3971 890 u 713276449357824 7013178044680 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2791_3891_873 (u : ℕ) : P3_7_1.BankOK ⟨⟨2791, 3891, 873, u⟩, 671796880211968, 6470506928341⟩ :=
  bank_ok 2791 3891 873 u 671796880211968 6470506928341 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2886_4023_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2886, 4023, 896, u⟩, 738530059091968, 7351590355575⟩ :=
  bank_ok 2886 4023 896 u 738530059091968 7351590355575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2810_3916_879 (u : ℕ) : P3_7_1.BankOK ⟨⟨2810, 3916, 879, u⟩, 685636342251520, 6640613391628⟩ :=
  bank_ok 2810 3916 879 u 685636342251520 6640613391628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2772_3864_862 (u : ℕ) : P3_7_1.BankOK ⟨⟨2772, 3864, 862, u⟩, 655269422170112, 6264983604944⟩ :=
  bank_ok 2772 3864 862 u 655269422170112 6264983604944 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2734_3811_856 (u : ℕ) : P3_7_1.BankOK ⟨⟨2734, 3811, 856, u⟩, 631957020213248, 5959950386915⟩ :=
  bank_ok 2734 3811 856 u 631957020213248 5959950386915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2867_3996_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2867, 3996, 896, u⟩, 727677966745600, 7193843289735⟩ :=
  bank_ok 2867 3996 896 u 727677966745600 7193843289735 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2825_3937_884 (u : ℕ) : P3_7_1.BankOK ⟨⟨2825, 3937, 884, u⟩, 696852489175040, 6785837047517⟩ :=
  bank_ok 2825 3937 884 u 696852489175040 6785837047517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2495_3476_775 (u : ℕ) : P3_7_1.BankOK ⟨⟨2495, 3476, 775, u⟩, 477493502935040, 4102059408553⟩ :=
  bank_ok 2495 3476 775 u 477493502935040 4102059408553 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2873_4003_889 (u : ℕ) : P3_7_1.BankOK ⟨⟨2873, 4003, 889, u⟩, 726764484034560, 7190561793036⟩ :=
  bank_ok 2873 4003 889 u 726764484034560 7190561793036 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2781_3875_871 (u : ℕ) : P3_7_1.BankOK ⟨⟨2781, 3875, 871, u⟩, 665257590652928, 6373823065525⟩ :=
  bank_ok 2781 3875 871 u 665257590652928 6373823065525 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2873_4003_891 (u : ℕ) : P3_7_1.BankOK ⟨⟨2873, 4003, 891, u⟩, 728003421143040, 7203132439723⟩ :=
  bank_ok 2873 4003 891 u 728003421143040 7203132439723 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2772_3865_863 (u : ℕ) : P3_7_1.BankOK ⟨⟨2772, 3865, 863, u⟩, 655845067063296, 6275857885680⟩ :=
  bank_ok 2772 3865 863 u 655845067063296 6275857885680 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2848_3970_888 (u : ℕ) : P3_7_1.BankOK ⟨⟨2848, 3970, 888, u⟩, 712062780047360, 6995257754058⟩ :=
  bank_ok 2848 3970 888 u 712062780047360 6995257754058 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4015_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4015, 900, u⟩, 737577216245760, 7329924166772⟩ :=
  bank_ok 2880 4015 900 u 737577216245760 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2696_3758_839 (u : ℕ) : P3_7_1.BankOK ⟨⟨2696, 3758, 839, u⟩, 603210619289600, 5608996789983⟩ :=
  bank_ok 2696 3758 839 u 603210619289600 5608996789983 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2886_4023_895 (u : ℕ) : P3_7_1.BankOK ⟨⟨2886, 4023, 895, u⟩, 737905395892224, 7345212936152⟩ :=
  bank_ok 2886 4023 895 u 737905395892224 7345212936152 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2867_3996_898 (u : ℕ) : P3_7_1.BankOK ⟨⟨2867, 3996, 898, u⟩, 728906715365376, 7206307441208⟩ :=
  bank_ok 2867 3996 898 u 728906715365376 7206307441208 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2770_3860_868 (u : ℕ) : P3_7_1.BankOK ⟨⟨2770, 3860, 868, u⟩, 657654213246976, 6277841676857⟩ :=
  bank_ok 2770 3860 868 u 657654213246976 6277841676857 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2660_3706_820 (u : ℕ) : P3_7_1.BankOK ⟨⟨2660, 3706, 820, u⟩, 575240614707200, 5268227713550⟩ :=
  bank_ok 2660 3706 820 u 575240614707200 5268227713550 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2715_3783_842 (u : ℕ) : P3_7_1.BankOK ⟨⟨2715, 3783, 842, u⟩, 614437027840000, 5745980704525⟩ :=
  bank_ok 2715 3783 842 u 614437027840000 5745980704525 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2437_3394_761 (u : ℕ) : P3_7_1.BankOK ⟨⟨2437, 3394, 761, u⟩, 446767523430400, 3745058930785⟩ :=
  bank_ok 2437 3394 761 u 446767523430400 3745058930785 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2605_3629_807 (u : ℕ) : P3_7_1.BankOK ⟨⟨2605, 3629, 807, u⟩, 542327523246080, 4863005327985⟩ :=
  bank_ok 2605 3629 807 u 542327523246080 4863005327985 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4013_896 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4013, 896, u⟩, 735093911977984, 7292893804610⟩ :=
  bank_ok 2880 4013 896 u 735093911977984 7292893804610 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2440_3399_759 (u : ℕ) : P3_7_1.BankOK ⟨⟨2440, 3399, 759, u⟩, 447109414256640, 3755177491631⟩ :=
  bank_ok 2440 3399 759 u 447109414256640 3755177491631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2909_4053_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2909, 4053, 900, u⟩, 754324391854080, 7555733962577⟩ :=
  bank_ok 2909 4053 900 u 754324391854080 7555733962577 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2824_3935_869 (u : ℕ) : P3_7_1.BankOK ⟨⟨2824, 3935, 869, u⟩, 687328810762240, 6685235983423⟩ :=
  bank_ok 2824 3935 869 u 687328810762240 6685235983423 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2880_4015_888 (u : ℕ) : P3_7_1.BankOK ⟨⟨2880, 4015, 888, u⟩, 730113592262656, 7253858448438⟩ :=
  bank_ok 2880 4015 888 u 730113592262656 7253858448438 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2385_3322_736 (u : ℕ) : P3_7_1.BankOK ⟨⟨2385, 3322, 736, u⟩, 415054346584064, 3405628779479⟩ :=
  bank_ok 2385 3322 736 u 415054346584064 3405628779479 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2770_3860_856 (u : ℕ) : P3_7_1.BankOK ⟨⟨2770, 3860, 856, u⟩, 650756801429504, 6210314584593⟩ :=
  bank_ok 2770 3860 856 u 650756801429504 6210314584593 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2770_3861_856 (u : ℕ) : P3_7_1.BankOK ⟨⟨2770, 3861, 856, u⟩, 650756801429504, 6215497267240⟩ :=
  bank_ok 2770 3861 856 u 650756801429504 6215497267240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2972_4139_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2972, 4139, 900, u⟩, 791390670815232, 8084168142502⟩ :=
  bank_ok 2972 4139 900 u 791390670815232 8084168142502 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2973_4140_900 (u : ℕ) : P3_7_1.BankOK ⟨⟨2973, 4140, 900, u⟩, 791986582585344, 8090456239522⟩ :=
  bank_ok 2973 4140 900 u 791986582585344 8090456239522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2605_3635_807 (u : ℕ) : P3_7_1.BankOK ⟨⟨2605, 3635, 807, u⟩, 542327523246080, 4888946246765⟩ :=
  bank_ok 2605 3635 807 u 542327523246080 4888946246765 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_ex44 (u : ℕ) : P3_7_1.BankOK ⟨⟨2886, 4025, 900, u⟩, 741025851899904, 7388895963767⟩ :=
  bank_ok 2886 4025 900 u 741025851899904 7388895963767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex44 : Request := ⟨⟨⟨2886, 4025, 900, 39624⟩, 741025851899904, 7388895963767⟩, 41, 4, 1, 514239, 44⟩
def src_ex44 : Source env 2368 2511 := .tri req_ex44 ⟨bank_ex44 39624, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private theorem bank_ex46 (u : ℕ) : P3_7_1.BankOK ⟨⟨2876, 4011, 897, u⟩, 733427024527360, 7287504628019⟩ :=
  bank_ok 2876 4011 897 u 733427024527360 7287504628019 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex46 : Request := ⟨⟨⟨2876, 4011, 897, 37348⟩, 733427024527360, 7287504628019⟩, 44, 4, 1, 514239, 46⟩
def src_ex46 : Source env 2368 2511 := .tri req_ex46 ⟨bank_ex46 37348, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private theorem bank_ex58 (u : ℕ) : P3_7_1.BankOK ⟨⟨2878, 4013, 898, u⟩, 735190552412160, 7305535879647⟩ :=
  bank_ok 2878 4013 898 u 735190552412160 7305535879647 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex58 : Request := ⟨⟨⟨2878, 4013, 898, 35752⟩, 735190552412160, 7305535879647⟩, 66, 4, 1, 514239, 58⟩
def src_ex58 : Source env 2368 2511 := .tri req_ex58 ⟨bank_ex58 35752, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private theorem bank_ex48 (u : ℕ) : P3_7_1.BankOK ⟨⟨2879, 4015, 899, u⟩, 736383388876800, 7323598590340⟩ :=
  bank_ok 2879 4015 899 u 736383388876800 7323598590340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex48 : Request := ⟨⟨⟨2879, 4015, 899, 36864⟩, 736383388876800, 7323598590340⟩, 48, 4, 1, 514239, 48⟩
def src_ex48 : Source env 2368 2511 := .tri req_ex48 ⟨bank_ex48 36864, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private theorem bank_ex54 (u : ℕ) : P3_7_1.BankOK ⟨⟨2870, 4002, 895, u⟩, 728769463582720, 7222430081496⟩ :=
  bank_ok 2870 4002 895 u 728769463582720 7222430081496 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex54 : Request := ⟨⟨⟨2870, 4002, 895, 36029⟩, 728769463582720, 7222430081496⟩, 59, 4, 1, 514239, 54⟩
def src_ex54 : Source env 2368 2511 := .tri req_ex54 ⟨bank_ex54 36029, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private theorem bank_ex56 (u : ℕ) : P3_7_1.BankOK ⟨⟨2878, 4013, 897, u⟩, 734570623533056, 7299216040046⟩ :=
  bank_ok 2878 4013 897 u 734570623533056 7299216040046 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private def req_ex56 : Request := ⟨⟨⟨2878, 4013, 897, 36423⟩, 734570623533056, 7299216040046⟩, 63, 4, 1, 514239, 56⟩
def src_ex56 : Source env 2368 2511 := .tri req_ex56 ⟨bank_ex56 36423, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_55_2715_3775_852_43_30000_0 : Request := ⟨⟨⟨2715, 3775, 852, 30000⟩, 619953250631680, 5759489503894⟩, 42, 2, 1, 257119, 55⟩
def src_2_55_2715_3775_852_43_30000_0 : Source env 2368 2511 := .tri req_2_55_2715_3775_852_43_30000_0 ⟨bank_2715_3775_852 30000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2396, 2468, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_55_2880_4005_900_77_300000_10000 : Request := ⟨⟨⟨2880, 4013, 900, 416000⟩, 737577216245760, 7318168391797⟩, 77, 2, 1, 257119, 28⟩
def src_2_55_2880_4005_900_77_300000_10000 : Source env 2368 2511 := .rect req_2_55_2880_4005_900_77_300000_10000 10000 ⟨bank_2880_4013_900 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_61_2770_3852_868_55_30000_0 : Request := ⟨⟨⟨2770, 3852, 868, 30000⟩, 657654213246976, 6236019890873⟩, 54, 2, 1, 257119, 61⟩
def src_2_61_2770_3852_868_55_30000_0 : Source env 2368 2511 := .tri req_2_61_2770_3852_868_55_30000_0 ⟨bank_2770_3852_868 30000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_61_2825_3928_884_87_300000_10000 : Request := ⟨⟨⟨2829, 3944, 888, 416000⟩, 701458021089280, 6848743285594⟩, 87, 2, 1, 257119, 31⟩
def src_2_61_2825_3928_884_87_300000_10000 : Source env 2368 2511 := .rect req_2_61_2825_3928_884_87_300000_10000 10000 ⟨bank_2829_3944_888 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_91_2440_3391_759_85_30000_0 : Request := ⟨⟨⟨2440, 3391, 759, 30000⟩, 447109414256640, 3726784063391⟩, 84, 2, 1, 257119, 91⟩
def src_2_91_2440_3391_759_85_30000_0 : Source env 2368 2511 := .tri req_2_91_2440_3391_759_85_30000_0 ⟨bank_2440_3391_759 30000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2375, 2401, 2486, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_91_2880_4005_900_130_375000_12500 : Request := ⟨⟨⟨2880, 4014, 900, 416000⟩, 737577216245760, 7324044673252⟩, 129, 2, 1, 257119, 46⟩
def src_2_91_2880_4005_900_130_375000_12500 : Source env 2368 2511 := .rect req_2_91_2880_4005_900_130_375000_12500 12500 ⟨bank_2880_4014_900 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2389, 2444, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_51_2715_3778_845_69_375000_8928 : Request := ⟨⟨⟨2707, 3772, 839, 416000⟩, 608739314892800, 5676576087643⟩, 68, 3, 1, 385679, 26⟩
def src_3_51_2715_3778_845_69_375000_8928 : Source env 2368 2511 := .rect req_3_51_2715_3778_845_69_375000_8928 9820 ⟨bank_2707_3772_839 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_51_2848_3963_890_46_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 45, 3, 1, 385679, 51⟩
def src_3_51_2848_3963_890_46_36000_0 : Source env 2368 2511 := .tri req_3_51_2848_3963_890_46_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2393, 2458, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_53_2563_3566_805_69_375000_8928 : Request := ⟨⟨⟨2783, 3877, 873, 416000⟩, 667487706808320, 6395803398300⟩, 75, 3, 1, 385679, 27⟩
def src_3_53_2563_3566_805_69_375000_8928 : Source env 2368 2511 := .rect req_3_53_2563_3566_805_69_375000_8928 9820 ⟨bank_2783_3877_873 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2414, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_53_2848_3963_896_48_32000_0 : Request := ⟨⟨⟨2848, 3963, 896, 32000⟩, 716910761082880, 7004191162785⟩, 47, 3, 1, 385679, 53⟩
def src_3_53_2848_3963_896_48_32000_0 : Source env 2368 2511 := .tri req_3_53_2848_3963_896_48_32000_0 ⟨bank_2848_3963_896 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_55_2582_3592_805_73_375000_8928 : Request := ⟨⟨⟨2573, 3584, 799, 416000⟩, 523547915059200, 4635430385524⟩, 72, 3, 1, 385679, 28⟩
def src_3_55_2582_3592_805_73_375000_8928 : Source env 2368 2511 := .rect req_3_55_2582_3592_805_73_375000_8928 8928 ⟨bank_2573_3584_799 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2414, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_55_2772_3857_868_51_32000_0 : Request := ⟨⟨⟨2772, 3857, 868, 32000⟩, 658719192907776, 6262136195538⟩, 50, 3, 1, 385679, 55⟩
def src_3_55_2772_3857_868_51_32000_0 : Source env 2368 2511 := .tri req_3_55_2772_3857_868_51_32000_0 ⟨bank_2772_3857_868 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2389, 2444, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_57_2696_3751_845_80_375000_8928 : Request := ⟨⟨⟨2696, 3757, 841, 416000⟩, 604299045634048, 5614564161293⟩, 79, 3, 1, 385679, 29⟩
def src_3_57_2696_3751_845_80_375000_8928 : Source env 2368 2511 := .rect req_3_57_2696_3751_845_80_375000_8928 8928 ⟨bank_2696_3757_841 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2369, 2375, 2395, 2460, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_57_2791_3884_873_55_32000_0 : Request := ⟨⟨⟨2791, 3884, 873, 32000⟩, 671796880211968, 6433081320590⟩, 54, 3, 1, 385679, 57⟩
def src_3_57_2791_3884_873_55_32000_0 : Source env 2368 2511 := .tri req_3_57_2791_3884_873_55_32000_0 ⟨bank_2791_3884_873 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_59_2582_3592_811_80_375000_8928 : Request := ⟨⟨⟨2581, 3595, 802, 416000⟩, 528701161472000, 4695059027705⟩, 79, 3, 1, 385679, 30⟩
def src_3_59_2582_3592_811_80_375000_8928 : Source env 2368 2511 := .rect req_3_59_2582_3592_811_80_375000_8928 8928 ⟨bank_2581_3595_802 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_59_2829_3937_885_59_32000_0 : Request := ⟨⟨⟨2829, 3937, 885, 32000⟩, 699664577331200, 6791795509358⟩, 58, 3, 1, 385679, 59⟩
def src_3_59_2829_3937_885_59_32000_0 : Source env 2368 2511 := .tri req_3_59_2829_3937_885_59_32000_0 ⟨bank_2829_3937_885 32000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_63_2582_3592_811_86_375000_8928 : Request := ⟨⟨⟨2614, 3641, 819, 416000⟩, 552677752176640, 4971659768409⟩, 87, 3, 1, 385679, 32⟩
def src_3_63_2582_3592_811_86_375000_8928 : Source env 2368 2511 := .rect req_3_63_2582_3592_811_86_375000_8928 9820 ⟨bank_2614_3641_819 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_63_2848_3963_890_69_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 68, 3, 1, 385679, 63⟩
def src_3_63_2848_3963_890_69_36000_0 : Source env 2368 2511 := .tri req_3_63_2848_3963_890_69_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2392, 2454, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_65_2848_3963_884_72_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 71, 3, 1, 385679, 65⟩
def src_3_65_2848_3963_884_72_36000_0 : Source env 2368 2511 := .tri req_3_65_2848_3963_884_72_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2441, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_65_2848_3963_890_98_300000_11111 : Request := ⟨⟨⟨2848, 3970, 890, 416000⟩, 713276449357824, 7007490352714⟩, 97, 3, 1, 385679, 33⟩
def src_3_65_2848_3963_890_98_300000_11111 : Source env 2368 2511 := .rect req_3_65_2848_3963_890_98_300000_11111 11111 ⟨bank_2848_3970_890 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2405, 2500, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_67_2867_3990_896_76_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 75, 3, 1, 385679, 67⟩
def src_3_67_2867_3990_896_76_36000_0 : Source env 2368 2511 := .tri req_3_67_2867_3990_896_76_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_67_2867_3990_896_102_300000_11111 : Request := ⟨⟨⟨2867, 3997, 896, 416000⟩, 727677966745600, 7199644279930⟩, 101, 3, 1, 385679, 34⟩
def src_3_67_2867_3990_896_102_300000_11111 : Source env 2368 2511 := .rect req_3_67_2867_3990_896_102_300000_11111 11111 ⟨bank_2867_3997_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2375, 2401, 2486, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_69_2867_3990_896_79_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 78, 3, 1, 385679, 69⟩
def src_3_69_2867_3990_896_79_36000_0 : Source env 2368 2511 := .tri req_3_69_2867_3990_896_79_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_69_2867_3990_896_105_300000_11111 : Request := ⟨⟨⟨2867, 3997, 896, 416000⟩, 727677966745600, 7199644279930⟩, 105, 3, 1, 385679, 35⟩
def src_3_69_2867_3990_896_105_300000_11111 : Source env 2368 2511 := .rect req_3_69_2867_3990_896_105_300000_11111 11111 ⟨bank_2867_3997_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2369, 2375, 2394, 2456, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_79_2810_3910_879_116_300000_11111 : Request := ⟨⟨⟨2810, 3917, 879, 416000⟩, 685636342251520, 6646077817628⟩, 115, 3, 1, 385679, 40⟩
def src_3_79_2810_3910_879_116_300000_11111 : Source env 2368 2511 := .rect req_3_79_2810_3910_879_116_300000_11111 11111 ⟨bank_2810_3917_879 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2405, 2500, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_79_2848_3963_890_92_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 91, 3, 1, 385679, 79⟩
def src_3_79_2848_3963_890_92_36000_0 : Source env 2368 2511 := .tri req_3_79_2848_3963_890_92_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_43_2696_3751_845_57_375000_8928 : Request := ⟨⟨⟨2704, 3768, 851, 416000⟩, 613790237851648, 5719936110479⟩, 57, 4, 1, 514239, 22⟩
def src_4_43_2696_3751_845_57_375000_8928 : Source env 2368 2511 := .rect req_4_43_2696_3751_845_57_375000_8928 9820 ⟨bank_2704_3768_851 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_43_2867_3990_896_40_40000_0 : Request := ⟨⟨⟨2867, 3990, 896, 40000⟩, 727677966745600, 7159104169683⟩, 39, 4, 1, 514239, 43⟩
def src_4_43_2867_3990_896_40_40000_0 : Source env 2368 2511 := .tri req_4_43_2867_3990_896_40_40000_0 ⟨bank_2867_3990_896 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2426, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_45_2582_3592_811_59_375000_8928 : Request := ⟨⟨⟨2639, 3676, 828, 416000⟩, 569284598169600, 5170951107440⟩, 60, 4, 1, 514239, 23⟩
def src_4_45_2582_3592_811_59_375000_8928 : Source env 2368 2511 := .rect req_4_45_2582_3592_811_59_375000_8928 9820 ⟨bank_2639_3676_828 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_45_2848_3963_890_42_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 41, 4, 1, 514239, 45⟩
def src_4_45_2848_3963_890_42_36000_0 : Source env 2368 2511 := .tri req_4_45_2848_3963_890_42_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_47_2544_3539_794_62_375000_8928 : Request := ⟨⟨⟨2821, 3930, 883, 416000⟩, 694047906725888, 6741118815219⟩, 69, 4, 1, 514239, 24⟩
def src_4_47_2544_3539_794_62_375000_8928 : Source env 2368 2511 := .rect req_4_47_2544_3539_794_62_375000_8928 9820 ⟨bank_2821_3930_883 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_47_2829_3937_885_46_36000_0 : Request := ⟨⟨⟨2829, 3937, 885, 36000⟩, 699664577331200, 6791795509358⟩, 45, 4, 1, 514239, 47⟩
def src_4_47_2829_3937_885_46_36000_0 : Source env 2368 2511 := .tri req_4_47_2829_3937_885_46_36000_0 ⟨bank_2829_3937_885 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_49_2582_3592_811_67_375000_8928 : Request := ⟨⟨⟨2629, 3662, 826, 416000⟩, 563428109058048, 5098194736909⟩, 68, 4, 1, 514239, 25⟩
def src_4_49_2582_3592_811_67_375000_8928 : Source env 2368 2511 := .rect req_4_49_2582_3592_811_67_375000_8928 9820 ⟨bank_2629_3662_826 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_49_2848_3963_884_50_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 49, 4, 1, 514239, 49⟩
def src_4_49_2848_3963_884_50_36000_0 : Source env 2368 2511 := .tri req_4_49_2848_3963_884_50_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_51_2487_3460_783_68_375000_8928 : Request := ⟨⟨⟨2486, 3463, 772, 416000⟩, 472253347921920, 4040660465056⟩, 67, 4, 1, 514239, 26⟩
def src_4_51_2487_3460_783_68_375000_8928 : Source env 2368 2511 := .rect req_4_51_2487_3460_783_68_375000_8928 8928 ⟨bank_2486_3463_772 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2414, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_51_2848_3963_884_54_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 53, 4, 1, 514239, 51⟩
def src_4_51_2848_3963_884_54_36000_0 : Source env 2368 2511 := .tri req_4_51_2848_3963_884_54_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_53_2582_3592_805_74_375000_8928 : Request := ⟨⟨⟨2582, 3599, 798, 416000⟩, 527158991650816, 4693630379555⟩, 73, 4, 1, 514239, 27⟩
def src_4_53_2582_3592_805_74_375000_8928 : Source env 2368 2511 := .rect req_4_53_2582_3592_805_74_375000_8928 9820 ⟨bank_2582_3599_798 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_53_2848_3963_890_58_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 57, 4, 1, 514239, 53⟩
def src_4_53_2848_3963_890_58_36000_0 : Source env 2368 2511 := .tri req_4_53_2848_3963_890_58_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2441, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_55_2468_3433_771_74_375000_8928 : Request := ⟨⟨⟨2541, 3540, 796, 416000⟩, 507619811524608, 4441614182446⟩, 76, 4, 1, 514239, 28⟩
def src_4_55_2468_3433_771_74_375000_8928 : Source env 2368 2511 := .rect req_4_55_2468_3433_771_74_375000_8928 9820 ⟨bank_2541_3540_796 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_55_2867_3990_896_62_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 61, 4, 1, 514239, 55⟩
def src_4_55_2867_3990_896_62_36000_0 : Source env 2368 2511 := .tri req_4_55_2867_3990_896_62_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2385, 2430, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_57_2848_3963_890_65_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 64, 4, 1, 514239, 57⟩
def src_4_57_2848_3963_890_65_36000_0 : Source env 2368 2511 := .tri req_4_57_2848_3963_890_65_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2393, 2458, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_57_2867_3990_896_90_300000_11111 : Request := ⟨⟨⟨2867, 3997, 896, 416000⟩, 727677966745600, 7199644279930⟩, 90, 4, 1, 514239, 29⟩
def src_4_57_2867_3990_896_90_300000_11111 : Source env 2368 2511 := .rect req_4_57_2867_3990_896_90_300000_11111 11111 ⟨bank_2867_3997_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2372, 2384, 2423, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_59_2848_3963_884_68_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 67, 4, 1, 514239, 59⟩
def src_4_59_2848_3963_884_68_36000_0 : Source env 2368 2511 := .tri req_4_59_2848_3963_884_68_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2393, 2458, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_59_2848_3963_896_93_300000_11111 : Request := ⟨⟨⟨2848, 3971, 896, 416000⟩, 716910761082880, 7049850824885⟩, 93, 4, 1, 514239, 30⟩
def src_4_59_2848_3963_896_93_300000_11111 : Source env 2368 2511 := .rect req_4_59_2848_3963_896_93_300000_11111 11111 ⟨bank_2848_3971_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_61_2848_3963_890_96_300000_11111 : Request := ⟨⟨⟨2848, 3971, 890, 416000⟩, 713276449357824, 7013178044680⟩, 96, 4, 1, 514239, 31⟩
def src_4_61_2848_3963_890_96_300000_11111 : Source env 2368 2511 := .rect req_4_61_2848_3963_890_96_300000_11111 11111 ⟨bank_2848_3971_890 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2369, 2376, 2398, 2470, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_61_2848_3963_896_72_36000_0 : Request := ⟨⟨⟨2848, 3963, 896, 36000⟩, 716910761082880, 7004191162785⟩, 71, 4, 1, 514239, 61⟩
def src_4_61_2848_3963_896_72_36000_0 : Source env 2368 2511 := .tri req_4_61_2848_3963_896_72_36000_0 ⟨bank_2848_3963_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_63_2848_3963_890_75_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 74, 4, 1, 514239, 63⟩
def src_4_63_2848_3963_890_75_36000_0 : Source env 2368 2511 := .tri req_4_63_2848_3963_890_75_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_63_2867_3990_896_100_300000_11111 : Request := ⟨⟨⟨2867, 3997, 896, 416000⟩, 727677966745600, 7199644279930⟩, 99, 4, 1, 514239, 32⟩
def src_4_63_2867_3990_896_100_300000_11111 : Source env 2368 2511 := .rect req_4_63_2867_3990_896_100_300000_11111 11111 ⟨bank_2867_3997_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2405, 2499, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_65_2810_3910_879_101_300000_11111 : Request := ⟨⟨⟨2810, 3917, 879, 416000⟩, 685636342251520, 6646077817628⟩, 100, 4, 1, 514239, 33⟩
def src_4_65_2810_3910_879_101_300000_11111 : Source env 2368 2511 := .rect req_4_65_2810_3910_879_101_300000_11111 11111 ⟨bank_2810_3917_879 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2376, 2405, 2500, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_65_2848_3963_896_78_36000_0 : Request := ⟨⟨⟨2848, 3963, 896, 36000⟩, 716910761082880, 7004191162785⟩, 77, 4, 1, 514239, 65⟩
def src_4_65_2848_3963_896_78_36000_0 : Source env 2368 2511 := .tri req_4_65_2848_3963_896_78_36000_0 ⟨bank_2848_3963_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_67_2810_3910_879_104_300000_11111 : Request := ⟨⟨⟨2810, 3917, 879, 416000⟩, 685636342251520, 6646077817628⟩, 104, 4, 1, 514239, 34⟩
def src_4_67_2810_3910_879_104_300000_11111 : Source env 2368 2511 := .rect req_4_67_2810_3910_879_104_300000_11111 11111 ⟨bank_2810_3917_879 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_67_2848_3963_896_81_36000_0 : Request := ⟨⟨⟨2848, 3963, 896, 36000⟩, 716910761082880, 7004191162785⟩, 80, 4, 1, 514239, 67⟩
def src_4_67_2848_3963_896_81_36000_0 : Source env 2368 2511 := .tri req_4_67_2848_3963_896_81_36000_0 ⟨bank_2848_3963_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_69_2791_3884_873_106_300000_11111 : Request := ⟨⟨⟨2791, 3891, 873, 416000⟩, 671796880211968, 6470506928341⟩, 106, 4, 1, 514239, 35⟩
def src_4_69_2791_3884_873_106_300000_11111 : Source env 2368 2511 := .rect req_4_69_2791_3884_873_106_300000_11111 11111 ⟨bank_2791_3891_873 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_69_2867_3990_896_84_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 83, 4, 1, 514239, 69⟩
def src_4_69_2867_3990_896_84_36000_0 : Source env 2368 2511 := .tri req_4_69_2867_3990_896_84_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_71_2810_3910_873_85_36000_0 : Request := ⟨⟨⟨2810, 3910, 873, 36000⟩, 682089934749696, 6572837550749⟩, 84, 4, 1, 514239, 71⟩
def src_4_71_2810_3910_873_85_36000_0 : Source env 2368 2511 := .tri req_4_71_2810_3910_873_85_36000_0 ⟨bank_2810_3910_873 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_71_2886_4016_896_112_300000_11111 : Request := ⟨⟨⟨2886, 4023, 896, 416000⟩, 738530059091968, 7351590355575⟩, 111, 4, 1, 514239, 36⟩
def src_4_71_2886_4016_896_112_300000_11111 : Source env 2368 2511 := .rect req_4_71_2886_4016_896_112_300000_11111 11111 ⟨bank_2886_4023_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2375, 2401, 2486, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_73_2810_3910_879_88_36000_0 : Request := ⟨⟨⟨2810, 3910, 879, 36000⟩, 685636342251520, 6607891069028⟩, 87, 4, 1, 514239, 73⟩
def src_4_73_2810_3910_879_88_36000_0 : Source env 2368 2511 := .tri req_4_73_2810_3910_879_88_36000_0 ⟨bank_2810_3910_879 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_73_2810_3910_879_112_300000_11111 : Request := ⟨⟨⟨2810, 3916, 879, 416000⟩, 685636342251520, 6640613391628⟩, 112, 4, 1, 514239, 37⟩
def src_4_73_2810_3910_879_112_300000_11111 : Source env 2368 2511 := .rect req_4_73_2810_3910_879_112_300000_11111 11111 ⟨bank_2810_3916_879 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2369, 2376, 2398, 2470, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_77_2772_3857_862_115_300000_11111 : Request := ⟨⟨⟨2772, 3864, 862, 416000⟩, 655269422170112, 6264983604944⟩, 115, 4, 1, 514239, 39⟩
def src_4_77_2772_3857_862_115_300000_11111 : Source env 2368 2511 := .rect req_4_77_2772_3857_862_115_300000_11111 11111 ⟨bank_2772_3864_862 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_77_2867_3990_896_94_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 93, 4, 1, 514239, 77⟩
def src_4_77_2867_3990_896_94_36000_0 : Source env 2368 2511 := .tri req_4_77_2867_3990_896_94_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2441, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_79_2734_3804_856_116_300000_11111 : Request := ⟨⟨⟨2734, 3811, 856, 416000⟩, 631957020213248, 5959950386915⟩, 115, 4, 1, 514239, 40⟩
def src_4_79_2734_3804_856_116_300000_11111 : Source env 2368 2511 := .rect req_4_79_2734_3804_856_116_300000_11111 11111 ⟨bank_2734_3811_856 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2375, 2401, 2486, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_79_2848_3963_890_96_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 95, 4, 1, 514239, 79⟩
def src_4_79_2848_3963_890_96_36000_0 : Source env 2368 2511 := .tri req_4_79_2848_3963_890_96_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_83_2810_3910_873_99_36000_0 : Request := ⟨⟨⟨2810, 3910, 873, 36000⟩, 682089934749696, 6572837550749⟩, 98, 4, 1, 514239, 83⟩
def src_4_83_2810_3910_873_99_36000_0 : Source env 2368 2511 := .tri req_4_83_2810_3910_873_99_36000_0 ⟨bank_2810_3910_873 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_83_2867_3990_896_126_375000_13888 : Request := ⟨⟨⟨2867, 3996, 896, 416000⟩, 727677966745600, 7193843289735⟩, 126, 4, 1, 514239, 42⟩
def src_4_83_2867_3990_896_126_375000_13888 : Source env 2368 2511 := .rect req_4_83_2867_3990_896_126_375000_13888 12499 ⟨bank_2867_3996_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2388, 2440, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_91_2880_4005_887_112_42000_0 : Request := ⟨⟨⟨2880, 4005, 887, 42000⟩, 729489756651520, 7189536910513⟩, 112, 4, 1, 514239, 91⟩
def src_4_91_2880_4005_887_112_42000_0 : Source env 2368 2511 := .tri req_4_91_2880_4005_887_112_42000_0 ⟨bank_2880_4005_887 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2414, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_91_2880_4005_900_136_375000_12500 : Request := ⟨⟨⟨2880, 4005, 900, 375000⟩, 737577216245760, 7271273666377⟩, 135, 4, 1, 514239, 46⟩
def src_4_91_2880_4005_900_136_375000_12500 : Source env 2368 2511 := .rect req_4_91_2880_4005_900_136_375000_12500 12500 ⟨bank_2880_4005_900 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2393, 2458, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_97_2825_3928_884_139_375000_12500 : Request := ⟨⟨⟨2825, 3937, 884, 416000⟩, 696852489175040, 6785837047517⟩, 137, 4, 1, 514239, 49⟩
def src_4_97_2825_3928_884_139_375000_12500 : Source env 2368 2511 := .rect req_4_97_2825_3928_884_139_375000_12500 12500 ⟨bank_2825_3937_884 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2378, 2414, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_97_2880_4005_887_118_42000_0 : Request := ⟨⟨⟨2880, 4005, 887, 42000⟩, 729489756651520, 7189536910513⟩, 117, 4, 1, 514239, 97⟩
def src_4_97_2880_4005_887_118_42000_0 : Source env 2368 2511 := .tri req_4_97_2880_4005_887_118_42000_0 ⟨bank_2880_4005_887 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2392, 2454, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_137_2495_3468_775_146_375000_12500 : Request := ⟨⟨⟨2495, 3476, 775, 416000⟩, 477493502935040, 4102059408553⟩, 145, 4, 1, 514239, 69⟩
def src_4_137_2495_3468_775_146_375000_12500 : Source env 2368 2511 := .rect req_4_137_2495_3468_775_146_375000_12500 12500 ⟨bank_2495_3476_775 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2392, 2454, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_137_2825_3928_884_145_42000_0 : Request := ⟨⟨⟨2825, 3928, 884, 42000⟩, 696852489175040, 6735988405652⟩, 144, 4, 1, 514239, 137⟩
def src_4_137_2825_3928_884_145_42000_0 : Source env 2368 2511 := .tri req_4_137_2825_3928_884_145_42000_0 ⟨bank_2825_3928_884 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_153_2495_3468_775_153_375000_12500 : Request := ⟨⟨⟨2495, 3476, 775, 416000⟩, 477493502935040, 4102059408553⟩, 152, 4, 1, 514239, 77⟩
def src_4_153_2495_3468_775_153_375000_12500 : Source env 2368 2511 := .rect req_4_153_2495_3468_775_153_375000_12500 12500 ⟨bank_2495_3476_775 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2392, 2454, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_153_2880_4005_900_155_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 154, 4, 1, 514239, 153⟩
def src_4_153_2880_4005_900_155_42000_0 : Source env 2368 2511 := .tri req_4_153_2880_4005_900_155_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2426, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_39_2825_3928_871_61_300000_0 : Request := ⟨⟨⟨2873, 4003, 889, 416000⟩, 726764484034560, 7190561793036⟩, 62, 5, 1, 642799, 39⟩
def src_5_39_2825_3928_871_61_300000_0 : Source env 2368 2511 := .tri req_5_39_2825_3928_871_61_300000_0 ⟨bank_2873_4003_889 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_39_2867_3990_896_48_45000_0 : Request := ⟨⟨⟨2867, 3990, 896, 45000⟩, 727677966745600, 7159104169683⟩, 47, 5, 1, 642799, 39⟩
def src_5_39_2867_3990_896_48_45000_0 : Source env 2368 2511 := .tri req_5_39_2867_3990_896_48_45000_0 ⟨bank_2867_3990_896 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_41_2848_3963_890_65_375000_13888 : Request := ⟨⟨⟨2848, 3963, 890, 375000⟩, 713276449357824, 6967764425704⟩, 64, 5, 1, 642799, 21⟩
def src_5_41_2848_3963_890_65_375000_13888 : Source env 2368 2511 := .rect req_5_41_2848_3963_890_65_375000_13888 13888 ⟨bank_2848_3963_890 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2384, 2426, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_41_2880_4005_900_50_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 49, 5, 1, 642799, 41⟩
def src_5_41_2880_4005_900_50_42000_0 : Source env 2368 2511 := .tri req_5_41_2880_4005_900_50_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_43_2825_3928_884_53_42000_0 : Request := ⟨⟨⟨2825, 3928, 884, 42000⟩, 696852489175040, 6735988405652⟩, 52, 5, 1, 642799, 43⟩
def src_5_43_2825_3928_884_53_42000_0 : Source env 2368 2511 := .tri req_5_43_2825_3928_884_53_42000_0 ⟨bank_2825_3928_884 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2389, 2444, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_43_2825_3928_884_69_375000_12500 : Request := ⟨⟨⟨2825, 3928, 884, 375000⟩, 696852489175040, 6735988405652⟩, 68, 5, 1, 642799, 22⟩
def src_5_43_2825_3928_884_69_375000_12500 : Source env 2368 2511 := .rect req_5_43_2825_3928_884_69_375000_12500 12500 ⟨bank_2825_3928_884 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2388, 2440, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_45_2825_3928_884_73_375000_12500 : Request := ⟨⟨⟨2825, 3928, 884, 375000⟩, 696852489175040, 6735988405652⟩, 72, 5, 1, 642799, 23⟩
def src_5_45_2825_3928_884_73_375000_12500 : Source env 2368 2511 := .rect req_5_45_2825_3928_884_73_375000_12500 12500 ⟨bank_2825_3928_884 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2388, 2440, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_45_2880_4005_900_57_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 56, 5, 1, 642799, 45⟩
def src_5_45_2880_4005_900_57_42000_0 : Source env 2368 2511 := .tri req_5_45_2880_4005_900_57_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2397, 2472, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_47_2825_3928_884_77_375000_12500 : Request := ⟨⟨⟨2825, 3928, 884, 375000⟩, 696852489175040, 6735988405652⟩, 76, 5, 1, 642799, 24⟩
def src_5_47_2825_3928_884_77_375000_12500 : Source env 2368 2511 := .rect req_5_47_2825_3928_884_77_375000_12500 12500 ⟨bank_2825_3928_884 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2384, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_47_2867_3990_896_59_40000_0 : Request := ⟨⟨⟨2867, 3990, 896, 40000⟩, 727677966745600, 7159104169683⟩, 58, 5, 1, 642799, 47⟩
def src_5_47_2867_3990_896_59_40000_0 : Source env 2368 2511 := .tri req_5_47_2867_3990_896_59_40000_0 ⟨bank_2867_3990_896 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2389, 2444, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_49_2770_3852_868_79_375000_12500 : Request := ⟨⟨⟨2781, 3875, 871, 416000⟩, 665257590652928, 6373823065525⟩, 79, 5, 1, 642799, 25⟩
def src_5_49_2770_3852_868_79_375000_12500 : Source env 2368 2511 := .rect req_5_49_2770_3852_868_79_375000_12500 11250 ⟨bank_2781_3875_871 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_49_2848_3963_884_62_40000_0 : Request := ⟨⟨⟨2848, 3963, 884, 40000⟩, 709632068157440, 6931254268752⟩, 61, 5, 1, 642799, 49⟩
def src_5_49_2848_3963_884_62_40000_0 : Source env 2368 2511 := .tri req_5_49_2848_3963_884_62_40000_0 ⟨bank_2848_3963_884 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_51_2867_3990_896_66_40000_0 : Request := ⟨⟨⟨2867, 3990, 896, 40000⟩, 727677966745600, 7159104169683⟩, 65, 5, 1, 642799, 51⟩
def src_5_51_2867_3990_896_66_40000_0 : Source env 2368 2511 := .tri req_5_51_2867_3990_896_66_40000_0 ⟨bank_2867_3990_896 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_51_2880_4005_900_86_375000_12500 : Request := ⟨⟨⟨2873, 4003, 891, 416000⟩, 728003421143040, 7203132439723⟩, 85, 5, 1, 642799, 26⟩
def src_5_51_2880_4005_900_86_375000_12500 : Source env 2368 2511 := .rect req_5_51_2880_4005_900_86_375000_12500 12500 ⟨bank_2873_4003_891 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_53_2848_3963_890_69_40000_0 : Request := ⟨⟨⟨2848, 3963, 890, 40000⟩, 713276449357824, 6967764425704⟩, 68, 5, 1, 642799, 53⟩
def src_5_53_2848_3963_890_69_40000_0 : Source env 2368 2511 := .tri req_5_53_2848_3963_890_69_40000_0 ⟨bank_2848_3963_890 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_53_2880_4005_900_90_375000_12500 : Request := ⟨⟨⟨2880, 4005, 900, 375000⟩, 737577216245760, 7271273666377⟩, 89, 5, 1, 642799, 27⟩
def src_5_53_2880_4005_900_90_375000_12500 : Source env 2368 2511 := .rect req_5_53_2880_4005_900_90_375000_12500 12500 ⟨bank_2880_4005_900 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2384, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_55_2791_3884_873_68_36000_0 : Request := ⟨⟨⟨2791, 3884, 873, 36000⟩, 671796880211968, 6433081320590⟩, 67, 5, 1, 642799, 55⟩
def src_5_55_2791_3884_873_68_36000_0 : Source env 2368 2511 := .tri req_5_55_2791_3884_873_68_36000_0 ⟨bank_2791_3884_873 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_55_2880_4005_900_93_375000_12500 : Request := ⟨⟨⟨2880, 4005, 900, 375000⟩, 737577216245760, 7271273666377⟩, 93, 5, 1, 642799, 28⟩
def src_5_55_2880_4005_900_93_375000_12500 : Source env 2368 2511 := .rect req_5_55_2880_4005_900_93_375000_12500 12500 ⟨bank_2880_4005_900 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_57_2772_3857_862_92_300000_11111 : Request := ⟨⟨⟨2772, 3865, 863, 416000⟩, 655845067063296, 6275857885680⟩, 92, 5, 1, 642799, 29⟩
def src_5_57_2772_3857_862_92_300000_11111 : Source env 2368 2511 := .rect req_5_57_2772_3857_862_92_300000_11111 11111 ⟨bank_2772_3865_863 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_57_2848_3963_890_72_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 71, 5, 1, 642799, 57⟩
def src_5_57_2848_3963_890_72_36000_0 : Source env 2368 2511 := .tri req_5_57_2848_3963_890_72_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_59_2848_3963_890_75_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 74, 5, 1, 642799, 59⟩
def src_5_59_2848_3963_890_75_36000_0 : Source env 2368 2511 := .tri req_5_59_2848_3963_890_75_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_59_2848_3963_890_98_300000_11111 : Request := ⟨⟨⟨2848, 3970, 888, 416000⟩, 712062780047360, 6995257754058⟩, 98, 5, 1, 642799, 30⟩
def src_5_59_2848_3963_890_98_300000_11111 : Source env 2368 2511 := .rect req_5_59_2848_3963_890_98_300000_11111 11111 ⟨bank_2848_3970_888 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_61_2848_3963_890_101_300000_11111 : Request := ⟨⟨⟨2848, 3970, 890, 416000⟩, 713276449357824, 7007490352714⟩, 101, 5, 1, 642799, 31⟩
def src_5_61_2848_3963_890_101_300000_11111 : Source env 2368 2511 := .rect req_5_61_2848_3963_890_101_300000_11111 11111 ⟨bank_2848_3970_890 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2369, 2375, 2395, 2460, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_61_2848_3963_896_78_36000_0 : Request := ⟨⟨⟨2848, 3963, 896, 36000⟩, 716910761082880, 7004191162785⟩, 77, 5, 1, 642799, 61⟩
def src_5_61_2848_3963_896_78_36000_0 : Source env 2368 2511 := .tri req_5_61_2848_3963_896_78_36000_0 ⟨bank_2848_3963_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_63_2772_3857_862_101_300000_11111 : Request := ⟨⟨⟨2772, 3864, 862, 416000⟩, 655269422170112, 6264983604944⟩, 101, 5, 1, 642799, 32⟩
def src_5_63_2772_3857_862_101_300000_11111 : Source env 2368 2511 := .rect req_5_63_2772_3857_862_101_300000_11111 11111 ⟨bank_2772_3864_862 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_63_2867_3990_896_81_36000_0 : Request := ⟨⟨⟨2867, 3990, 896, 36000⟩, 727677966745600, 7159104169683⟩, 80, 5, 1, 642799, 63⟩
def src_5_63_2867_3990_896_81_36000_0 : Source env 2368 2511 := .tri req_5_63_2867_3990_896_81_36000_0 ⟨bank_2867_3990_896 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65_2848_3963_884_83_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 82, 5, 1, 642799, 65⟩
def src_5_65_2848_3963_884_83_36000_0 : Source env 2368 2511 := .tri req_5_65_2848_3963_884_83_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65_2886_4016_896_108_375000_13888 : Request := ⟨⟨⟨2886, 4023, 896, 416000⟩, 738530059091968, 7351590355575⟩, 108, 5, 1, 642799, 33⟩
def src_5_65_2886_4016_896_108_375000_13888 : Source env 2368 2511 := .rect req_5_65_2886_4016_896_108_375000_13888 12499 ⟨bank_2886_4023_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370, 2380, 2412, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_67_2848_3963_890_86_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 85, 5, 1, 642799, 67⟩
def src_5_67_2848_3963_890_86_36000_0 : Source env 2368 2511 := .tri req_5_67_2848_3963_890_86_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_67_2880_4005_900_112_375000_12500 : Request := ⟨⟨⟨2880, 4015, 900, 416000⟩, 737577216245760, 7329924166772⟩, 111, 5, 1, 642799, 34⟩
def src_5_67_2880_4005_900_112_375000_12500 : Source env 2368 2511 := .rect req_5_67_2880_4005_900_112_375000_12500 12500 ⟨bank_2880_4015_900 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370, 2379, 2408, 2503, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_69_2696_3751_839_106_300000_11111 : Request := ⟨⟨⟨2696, 3758, 839, 416000⟩, 603210619289600, 5608996789983⟩, 106, 5, 1, 642799, 35⟩
def src_5_69_2696_3751_839_106_300000_11111 : Source env 2368 2511 := .rect req_5_69_2696_3751_839_106_300000_11111 11111 ⟨bank_2696_3758_839 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_69_2848_3963_884_88_36000_0 : Request := ⟨⟨⟨2848, 3963, 884, 36000⟩, 709632068157440, 6931254268752⟩, 87, 5, 1, 642799, 69⟩
def src_5_69_2848_3963_884_88_36000_0 : Source env 2368 2511 := .tri req_5_69_2848_3963_884_88_36000_0 ⟨bank_2848_3963_884 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2441, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_71_2848_3963_890_91_36000_0 : Request := ⟨⟨⟨2848, 3963, 890, 36000⟩, 713276449357824, 6967764425704⟩, 90, 5, 1, 642799, 71⟩
def src_5_71_2848_3963_890_91_36000_0 : Source env 2368 2511 := .tri req_5_71_2848_3963_890_91_36000_0 ⟨bank_2848_3963_890 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_71_2886_4016_896_116_375000_13888 : Request := ⟨⟨⟨2886, 4023, 895, 416000⟩, 737905395892224, 7345212936152⟩, 116, 5, 1, 642799, 36⟩
def src_5_71_2886_4016_896_116_375000_13888 : Source env 2368 2511 := .rect req_5_71_2886_4016_896_116_375000_13888 12499 ⟨bank_2886_4023_895 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370, 2380, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_73_2791_3884_873_92_36000_0 : Request := ⟨⟨⟨2791, 3884, 873, 36000⟩, 671796880211968, 6433081320590⟩, 91, 5, 1, 642799, 73⟩
def src_5_73_2791_3884_873_92_36000_0 : Source env 2368 2511 := .tri req_5_73_2791_3884_873_92_36000_0 ⟨bank_2791_3884_873 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_73_2880_4005_900_120_375000_12500 : Request := ⟨⟨⟨2880, 4005, 900, 375000⟩, 737577216245760, 7271273666377⟩, 119, 5, 1, 642799, 37⟩
def src_5_73_2880_4005_900_120_375000_12500 : Source env 2368 2511 := .rect req_5_73_2880_4005_900_120_375000_12500 12500 ⟨bank_2880_4005_900 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2384, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_81_2810_3910_879_101_36000_0 : Request := ⟨⟨⟨2810, 3910, 879, 36000⟩, 685636342251520, 6607891069028⟩, 100, 5, 1, 642799, 81⟩
def src_5_81_2810_3910_879_101_36000_0 : Source env 2368 2511 := .tri req_5_81_2810_3910_879_101_36000_0 ⟨bank_2810_3910_879 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_81_2867_3990_896_128_375000_13888 : Request := ⟨⟨⟨2867, 3996, 898, 416000⟩, 728906715365376, 7206307441208⟩, 128, 5, 1, 642799, 41⟩
def src_5_81_2867_3990_896_128_375000_13888 : Source env 2368 2511 := .rect req_5_81_2867_3990_896_128_375000_13888 12499 ⟨bank_2867_3996_898 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_83_2810_3910_879_103_36000_0 : Request := ⟨⟨⟨2810, 3910, 879, 36000⟩, 685636342251520, 6607891069028⟩, 102, 5, 1, 642799, 83⟩
def src_5_83_2810_3910_879_103_36000_0 : Source env 2368 2511 := .tri req_5_83_2810_3910_879_103_36000_0 ⟨bank_2810_3910_879 36000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_83_2867_3990_896_130_375000_13888 : Request := ⟨⟨⟨2867, 3996, 896, 416000⟩, 727677966745600, 7193843289735⟩, 130, 5, 1, 642799, 42⟩
def src_5_83_2867_3990_896_130_375000_13888 : Source env 2368 2511 := .rect req_5_83_2867_3990_896_130_375000_13888 12499 ⟨bank_2867_3996_896 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_85_2880_4005_900_112_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 111, 5, 1, 642799, 85⟩
def src_5_85_2880_4005_900_112_42000_0 : Source env 2368 2511 := .tri req_5_85_2880_4005_900_112_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_85_2880_4005_900_133_375000_12500 : Request := ⟨⟨⟨2880, 4005, 900, 375000⟩, 737577216245760, 7271273666377⟩, 133, 5, 1, 642799, 43⟩
def src_5_85_2880_4005_900_133_375000_12500 : Source env 2368 2511 := .rect req_5_85_2880_4005_900_133_375000_12500 12500 ⟨bank_2880_4005_900 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_91_2880_4005_887_116_42000_0 : Request := ⟨⟨⟨2880, 4005, 887, 42000⟩, 729489756651520, 7189536910513⟩, 116, 5, 1, 642799, 91⟩
def src_5_91_2880_4005_887_116_42000_0 : Source env 2368 2511 := .tri req_5_91_2880_4005_887_116_42000_0 ⟨bank_2880_4005_887 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2413, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_91_2880_4005_900_139_375000_12500 : Request := ⟨⟨⟨2880, 4014, 900, 416000⟩, 737577216245760, 7324044673252⟩, 138, 5, 1, 642799, 46⟩
def src_5_91_2880_4005_900_139_375000_12500 : Source env 2368 2511 := .rect req_5_91_2880_4005_900_139_375000_12500 12500 ⟨bank_2880_4014_900 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2371, 2384, 2426, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_97_2770_3852_868_139_375000_12500 : Request := ⟨⟨⟨2770, 3860, 868, 416000⟩, 657654213246976, 6277841676857⟩, 138, 5, 1, 642799, 49⟩
def src_5_97_2770_3852_868_139_375000_12500 : Source env 2368 2511 := .rect req_5_97_2770_3852_868_139_375000_12500 12500 ⟨bank_2770_3860_868 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370, 2380, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_97_2880_4005_900_123_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 122, 5, 1, 642799, 97⟩
def src_5_97_2880_4005_900_123_42000_0 : Source env 2368 2511 := .tri req_5_97_2880_4005_900_123_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_103_2660_3698_823_137_375000_12500 : Request := ⟨⟨⟨2660, 3706, 820, 416000⟩, 575240614707200, 5268227713550⟩, 136, 5, 1, 642799, 52⟩
def src_5_103_2660_3698_823_137_375000_12500 : Source env 2368 2511 := .rect req_5_103_2660_3698_823_137_375000_12500 12500 ⟨bank_2660_3706_820 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2372, 2385, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_103_2880_4005_887_126_42000_0 : Request := ⟨⟨⟨2880, 4005, 887, 42000⟩, 729489756651520, 7189536910513⟩, 126, 5, 1, 642799, 103⟩
def src_5_103_2880_4005_887_126_42000_0 : Source env 2368 2511 := .tri req_5_103_2880_4005_887_126_42000_0 ⟨bank_2880_4005_887 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2414, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_115_2715_3775_839_148_375000_12500 : Request := ⟨⟨⟨2715, 3783, 842, 416000⟩, 614437027840000, 5745980704525⟩, 148, 5, 1, 642799, 58⟩
def src_5_115_2715_3775_839_148_375000_12500 : Source env 2368 2511 := .rect req_5_115_2715_3775_839_148_375000_12500 13750 ⟨bank_2715_3783_842 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2413, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_115_2880_4005_887_135_42000_0 : Request := ⟨⟨⟨2880, 4005, 887, 42000⟩, 729489756651520, 7189536910513⟩, 134, 5, 1, 642799, 115⟩
def src_5_115_2880_4005_887_135_42000_0 : Source env 2368 2511 := .tri req_5_115_2880_4005_887_135_42000_0 ⟨bank_2880_4005_887 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2440, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_121_2385_3314_743_133_375000_12500 : Request := ⟨⟨⟨2437, 3394, 761, 416000⟩, 446767523430400, 3745058930785⟩, 136, 5, 1, 642799, 61⟩
def src_5_121_2385_3314_743_133_375000_12500 : Source env 2368 2511 := .rect req_5_121_2385_3314_743_133_375000_12500 12500 ⟨bank_2437_3394_761 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2371, 2381, 2414, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_121_2880_4005_900_140_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 139, 5, 1, 642799, 121⟩
def src_5_121_2880_4005_900_140_42000_0 : Source env 2368 2511 := .tri req_5_121_2880_4005_900_140_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2393, 2458, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_137_2605_3621_807_154_375000_12500 : Request := ⟨⟨⟨2605, 3629, 807, 416000⟩, 542327523246080, 4863005327985⟩, 152, 5, 1, 642799, 69⟩
def src_5_137_2605_3621_807_154_375000_12500 : Source env 2368 2511 := .rect req_5_137_2605_3621_807_154_375000_12500 12500 ⟨bank_2605_3629_807 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2379, 2418, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_137_2880_4005_900_149_42000_0 : Request := ⟨⟨⟨2880, 4013, 896, 44770⟩, 735093911977984, 7292893804610⟩, 150, 5, 1, 642799, 137⟩
def src_5_137_2880_4005_900_149_42000_0 : Source env 2368 2511 := .tri req_5_137_2880_4005_900_149_42000_0 ⟨bank_2880_4013_896 44770, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2413, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_153_2440_3391_759_151_375000_12500 : Request := ⟨⟨⟨2440, 3399, 759, 416000⟩, 447109414256640, 3755177491631⟩, 149, 5, 1, 642799, 77⟩
def src_5_153_2440_3391_759_151_375000_12500 : Source env 2368 2511 := .rect req_5_153_2440_3391_759_151_375000_12500 12500 ⟨bank_2440_3399_759 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2381, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_153_2880_4005_887_155_42000_0 : Request := ⟨⟨⟨2909, 4053, 900, 45399⟩, 754324391854080, 7555733962577⟩, 159, 5, 1, 642799, 153⟩
def src_5_153_2880_4005_887_155_42000_0 : Source env 2368 2511 := .tri req_5_153_2880_4005_887_155_42000_0 ⟨bank_2909_4053_900 45399, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2413, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_37_2825_3928_884_91_375000_0 : Request := ⟨⟨⟨2824, 3935, 869, 416000⟩, 687328810762240, 6685235983423⟩, 90, 6, 1, 771359, 37⟩
def src_6_37_2825_3928_884_91_375000_0 : Source env 2368 2511 := .tri req_6_37_2825_3928_884_91_375000_0 ⟨bank_2824_3935_869 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2414, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_37_2880_4005_900_68_55000_0 : Request := ⟨⟨⟨2880, 4005, 900, 55000⟩, 737577216245760, 7271273666377⟩, 67, 6, 1, 771359, 37⟩
def src_6_37_2880_4005_900_68_55000_0 : Source env 2368 2511 := .tri req_6_37_2880_4005_900_68_55000_0 ⟨bank_2880_4005_900 55000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2371, 2384, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_41_2880_4005_887_93_375000_0 : Request := ⟨⟨⟨2880, 4015, 888, 416000⟩, 730113592262656, 7253858448438⟩, 93, 6, 1, 771359, 41⟩
def src_6_41_2880_4005_887_93_375000_0 : Source env 2368 2511 := .tri req_6_41_2880_4005_887_93_375000_0 ⟨bank_2880_4015_888 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2380, 2410, 2507, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_43_2880_4005_900_66_42000_0 : Request := ⟨⟨⟨2880, 4005, 900, 42000⟩, 737577216245760, 7271273666377⟩, 65, 6, 1, 771359, 43⟩
def src_6_43_2880_4005_900_66_42000_0 : Source env 2368 2511 := .tri req_6_43_2880_4005_900_66_42000_0 ⟨bank_2880_4005_900 42000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2392, 2454, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_153_2385_3314_743_149_375000_12500 : Request := ⟨⟨⟨2385, 3322, 736, 416000⟩, 415054346584064, 3405628779479⟩, 148, 6, 1, 771359, 77⟩
def src_6_153_2385_3314_743_149_375000_12500 : Source env 2368 2511 := .rect req_6_153_2385_3314_743_149_375000_12500 13750 ⟨bank_2385_3322_736 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2368, 2372, 2385, 2427, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_153_2770_3852_855_152_42000_0 : Request := ⟨⟨⟨2770, 3860, 856, 45526⟩, 650756801429504, 6210314584593⟩, 154, 6, 1, 771359, 153⟩
def src_6_153_2770_3852_855_152_42000_0 : Source env 2368 2511 := .tri req_6_153_2770_3852_855_152_42000_0 ⟨bank_2770_3860_856 45526, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2372, 2385, 2427, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_35_2770_3852_855_113_375000_0 : Request := ⟨⟨⟨2770, 3861, 856, 416000⟩, 650756801429504, 6215497267240⟩, 113, 7, 1, 899919, 35⟩
def src_7_35_2770_3852_855_113_375000_0 : Source env 2368 2511 := .tri req_7_35_2770_3852_855_113_375000_0 ⟨bank_2770_3861_856 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2413, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_35_2880_4005_900_82_55000_0 : Request := ⟨⟨⟨2880, 4005, 900, 55000⟩, 737577216245760, 7271273666377⟩, 81, 7, 1, 899919, 35⟩
def src_7_35_2880_4005_900_82_55000_0 : Source env 2368 2511 := .tri req_7_35_2880_4005_900_82_55000_0 ⟨bank_2880_4005_900 55000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2389, 2444, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_37_2880_4005_900_84_55000_0 : Request := ⟨⟨⟨2880, 4005, 900, 55000⟩, 737577216245760, 7271273666377⟩, 83, 7, 1, 899919, 37⟩
def src_7_37_2880_4005_900_84_55000_0 : Source env 2368 2511 := .tri req_7_37_2880_4005_900_84_55000_0 ⟨bank_2880_4005_900 55000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2373, 2393, 2458, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_39_2880_4005_900_86_55000_0 : Request := ⟨⟨⟨2880, 4005, 900, 55000⟩, 737577216245760, 7271273666377⟩, 85, 7, 1, 899919, 39⟩
def src_7_39_2880_4005_900_86_55000_0 : Source env 2368 2511 := .tri req_7_39_2880_4005_900_86_55000_0 ⟨bank_2880_4005_900 55000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2374, 2396, 2468, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_369_2880_4005_887_233_375000_23437 : Request := ⟨⟨⟨2880, 4005, 887, 375000⟩, 729489756651520, 7189536910513⟩, 232, 7, 1, 899919, 185⟩
def src_7_369_2880_4005_887_233_375000_23437 : Source env 2368 2511 := .rect req_7_369_2880_4005_887_233_375000_23437 23437 ⟨bank_2880_4005_887 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2373, 2393, 2458, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_409_2930_4078_891_222_60000_0 : Request := ⟨⟨⟨2972, 4139, 900, 63937⟩, 791390670815232, 8084168142502⟩, 225, 7, 1, 899919, 409⟩
def src_7_409_2930_4078_891_222_60000_0 : Source env 2368 2511 := .tri req_7_409_2930_4078_891_222_60000_0 ⟨bank_2972_4139_900 63937, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2372, 2388, 2441, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_449_2880_4005_887_242_375000_23437 : Request := ⟨⟨⟨2973, 4140, 900, 416000⟩, 791986582585344, 8090456239522⟩, 244, 7, 1, 899919, 225⟩
def src_7_449_2880_4005_887_242_375000_23437 : Source env 2368 2511 := .rect req_7_449_2880_4005_887_242_375000_23437 23437 ⟨bank_2973_4140_900 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2382, 2432, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_449_2935_4082_890_230_70000_0 : Request := ⟨⟨⟨2935, 4082, 890, 70000⟩, 763000997806080, 7664249063938⟩, 230, 7, 1, 899919, 449⟩
def src_7_449_2935_4082_890_230_70000_0 : Source env 2368 2511 := .tri req_7_449_2935_4082_890_230_70000_0 ⟨bank_2935_4082_890 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2369, 2376, 2399, 2474, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_479_2872_3997_885_244_375000_28846 : Request := ⟨⟨⟨2872, 3997, 885, 375000⟩, 723718657277952, 7130864107768⟩, 243, 7, 1, 899919, 240⟩
def src_7_479_2872_3997_885_244_375000_28846 : Source env 2368 2511 := .rect req_7_479_2872_3997_885_244_375000_28846 28846 ⟨bank_2872_3997_885 375000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2372, 2388, 2441, 2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_479_2959_4118_899_235_70000_0 : Request := ⟨⟨⟨2973, 4140, 900, 73223⟩, 791986582585344, 8090456239522⟩, 236, 7, 1, 899919, 479⟩
def src_7_479_2959_4118_899_235_70000_0 : Source env 2368 2511 := .tri req_7_479_2959_4118_899_235_70000_0 ⟨bank_2973_4140_900 73223, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2369, 2375, 2395, 2461, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_489_2935_4082_890_234_70000_0 : Request := ⟨⟨⟨2973, 4140, 900, 76508⟩, 791986582585344, 8090456239522⟩, 238, 7, 1, 899919, 489⟩
def src_7_489_2935_4082_890_234_70000_0 : Source env 2368 2511 := .tri req_7_489_2935_4082_890_234_70000_0 ⟨bank_2973_4140_900 76508, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2414, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_529_2935_4082_890_237_70000_0 : Request := ⟨⟨⟨2973, 4140, 900, 76317⟩, 791986582585344, 8090456239522⟩, 241, 7, 1, 899919, 529⟩
def src_7_529_2935_4082_890_237_70000_0 : Source env 2368 2511 := .tri req_7_529_2935_4082_890_237_70000_0 ⟨bank_2973_4140_900 76317, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2369, 2375, 2395, 2461, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_549_2872_3997_873_234_70000_0 : Request := ⟨⟨⟨2973, 4140, 900, 75293⟩, 791986582585344, 8090456239522⟩, 242, 7, 1, 899919, 549⟩
def src_7_549_2872_3997_873_234_70000_0 : Source env 2368 2511 := .tri req_7_549_2872_3997_873_234_70000_0 ⟨bank_2973_4140_900 75293, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2369, 2376, 2399, 2474, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_569_2605_3621_807_228_375000_23437 : Request := ⟨⟨⟨2605, 3635, 807, 416000⟩, 542327523246080, 4888946246765⟩, 0, 7, 1, 899919, 285⟩
def src_7_569_2605_3621_807_228_375000_23437 : Source env 2368 2511 := .rect req_7_569_2605_3621_807_228_375000_23437 23437 ⟨bank_2605_3635_807 416000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2511], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_569_2935_4082_890_239_70000_0 : Request := ⟨⟨⟨2935, 4082, 890, 70000⟩, 763000997806080, 7664249063938⟩, 239, 7, 1, 899919, 569⟩
def src_7_569_2935_4082_890_239_70000_0 : Source env 2368 2511 := .tri req_7_569_2935_4082_890_239_70000_0 ⟨bank_2935_4082_890 70000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2368, 2371, 2381, 2414, 2511], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
end Koala6978.Mid80.OrdSources
