import ProximityPrize.SubmissionLower.Z6970PoleFormulaBound
import ProximityPrize.SubmissionLower.Z6969FastTri
import ProximityPrize.SubmissionLower.Z6969Pack0591
import ProximityPrize.SubmissionLower.Z6969Pack0592
import ProximityPrize.SubmissionLower.Z6969Pack0593
import ProximityPrize.SubmissionLower.Z6969Pack0594
import ProximityPrize.SubmissionLower.Z6969Pack0595
import ProximityPrize.SubmissionLower.Z6969Pack0596
import ProximityPrize.SubmissionLower.Z6969Pack0597
import ProximityPrize.SubmissionLower.Z6969Pack0598
import ProximityPrize.SubmissionLower.Z6969Pack0599
import ProximityPrize.SubmissionLower.Z6969Pack0600
import ProximityPrize.SubmissionLower.Z6969Pack0601
import ProximityPrize.SubmissionLower.Z6969Pack0603
import ProximityPrize.SubmissionLower.Z6969Pack0604
import ProximityPrize.SubmissionLower.Z6969Pack0606
import ProximityPrize.SubmissionLower.Z6969Pack0607
import ProximityPrize.SubmissionLower.Z6969Pack0608
import ProximityPrize.SubmissionLower.Z6969Pack0609
import ProximityPrize.SubmissionLower.Z6969Pack0610
import ProximityPrize.SubmissionLower.Z6969Pack0611
import ProximityPrize.SubmissionLower.Z6969Pack0612
import ProximityPrize.SubmissionLower.Z6969Pack0613
import ProximityPrize.SubmissionLower.Z6969Pack0615
import ProximityPrize.SubmissionLower.Z6969Pack0616
import ProximityPrize.SubmissionLower.Z6969Pack0618
import ProximityPrize.SubmissionLower.Z6969Pack0619
import ProximityPrize.SubmissionLower.Z6969Pack0620
import ProximityPrize.SubmissionLower.Z6969Pack0621
import ProximityPrize.SubmissionLower.Z6969Pack0625
import ProximityPrize.SubmissionLower.Z6969Pack0626
import ProximityPrize.SubmissionLower.Z6969Pack0632
import ProximityPrize.SubmissionLower.Z6969Pack0643
import ProximityPrize.SubmissionLower.Z6969Pack0644
import ProximityPrize.SubmissionLower.Z6969Pack0645
import ProximityPrize.SubmissionLower.Z6969Pack0646
import ProximityPrize.SubmissionLower.Z6969Pack0647
import ProximityPrize.SubmissionLower.Z6969Pack0648
import ProximityPrize.SubmissionLower.Z6969Pack0649
import ProximityPrize.SubmissionLower.Z6969Pack0650
import ProximityPrize.SubmissionLower.Z6969Pack0652
import ProximityPrize.SubmissionLower.Z6969Pack0655
import ProximityPrize.SubmissionLower.Z6969Pack0666

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical

private theorem bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩

private theorem pole_2930_632 :
    P1_7_1.groupedPoleMoment 2930 632 ≤ 2019119590628 :=
  Research6969.PackedRanks.PackedRanks252To254.moment2930_632

private theorem pole_3201_702 :
    P1_7_1.groupedPoleMoment 3201 702 ≤ 2912992731804 :=
  Research6969.PackedRanks.TerminalRanks20To23.moment3201_702





private theorem pole_3206_724 :
    P1_7_1.groupedPoleMoment 3206 724 ≤ 2998712046218 :=
  Research6969.PackedRanks.TerminalRanks28To31.moment3206_724

private theorem pole_3207_702 :
    P1_7_1.groupedPoleMoment 3207 702 ≤ 2930605494152 :=
  Research6969.PackedRanks.TerminalRanks28To31.moment3207_702

private theorem pole_3207_724 :
    P1_7_1.groupedPoleMoment 3207 724 ≤ 3001726552718 :=
  Research6969.PackedRanks.TerminalRanks32To35.moment3207_724


private theorem pole_3208_724 :
    P1_7_1.groupedPoleMoment 3208 724 ≤ 3004743122568 :=
  Research6969.PackedRanks.TerminalRanks32To35.moment3208_724





private theorem pole_3623_793 :
    P1_7_1.groupedPoleMoment 3623 793 ≤ 4771760428124 :=
  Research6969.PackedRanks.TerminalRanks40To43.moment3623_793

private theorem pole_3623_819 :
    P1_7_1.groupedPoleMoment 3623 819 ≤ 4892906717079 :=
  Research6969.PackedRanks.PackedRanks258To260.moment3623_819


private theorem pole_3625_793 :
    P1_7_1.groupedPoleMoment 3625 793 ≤ 4780245027563 :=
  Research6969.PackedRanks.TerminalRanks44To47.moment3625_793

private theorem pole_3625_819 :
    P1_7_1.groupedPoleMoment 3625 819 ≤ 4901614794409 :=
  Research6969.PackedRanks.PackedRanks261To263.moment3625_819

private theorem pole_3626_793 :
    P1_7_1.groupedPoleMoment 3626 793 ≤ 4784491173220 :=
  Research6969.PackedRanks.TerminalRanks48To51.moment3626_793




private theorem pole_3628_781 :
    P1_7_1.groupedPoleMoment 3628 781 ≤ 4736360367482 :=
  _root_.PoleAffine6970.certified 3628 781 4736360367482 (by decide) (by decide +kernel)













private theorem pole_3902_854 :
    P1_7_1.groupedPoleMoment 3902 854 ≤ 6418829718882 :=
  Research6969.PackedRanks.TerminalRanks60To63.moment3902_854





private theorem pole_3905_882 :
    P1_7_1.groupedPoleMoment 3905 882 ≤ 6598128215989 :=
  Research6969.PackedRanks.TerminalRanks64To67.moment3905_882

private theorem pole_3906_854 :
    P1_7_1.groupedPoleMoment 3906 854 ≤ 6440035562832 :=
  Research6969.PackedRanks.TerminalRanks68To71.moment3906_854

private theorem pole_3906_882 :
    P1_7_1.groupedPoleMoment 3906 882 ≤ 6603573924229 :=
  Research6969.PackedRanks.TerminalRanks68To71.moment3906_882




















private theorem pole_4465_963 :
    P1_7_1.groupedPoleMoment 4465 963 ≤ 10877088344236 :=
  Research6969.PackedRanks.PackedRanks303To305.moment4465_963





private theorem pole_5512_1189 :
    P1_7_1.groupedPoleMoment 5512 1189 ≤ 25255771038451 :=
  Research6969.PackedRanks.PackedRanks315To317.moment5512_1189












private theorem pole_7952_1716 :
    P1_7_1.groupedPoleMoment 7952 1716 ≤ 109384694947514 :=
  Research6969.PackedRanks.PackedRanks342To344.moment7952_1716


private theorem pole_7954_1716 :
    P1_7_1.groupedPoleMoment 7954 1716 ≤ 109473260530676 :=
  Research6969.PackedRanks.PackedRanks345To347.moment7954_1716




















theorem bank_2801_3905_882 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2801,3905,882,u⟩,682478913454080,6598128215989⟩ :=
  bank_checked 2801 3905 882 u 682478913454080 6598128215989
    (by decide) (by decide) (by decide) (by decide) pole_3905_882

theorem bank_2801_3906_882 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2801,3906,882,u⟩,682478913454080,6603573924229⟩ :=
  bank_checked 2801 3906 882 u 682478913454080 6603573924229
    (by decide) (by decide) (by decide) (by decide) pole_3906_882


theorem bank_2301_3208_724 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2301,3208,724,u⟩,378271924224000,3004743122568⟩ :=
  bank_checked 2301 3208 724 u 378271924224000 3004743122568
    (by decide) (by decide) (by decide) (by decide) pole_3208_724

theorem bank_2601_3625_793 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3625,793,u⟩,533334139076608,4780245027563⟩ :=
  bank_checked 2601 3625 793 u 533334139076608 4780245027563
    (by decide) (by decide) (by decide) (by decide) pole_3625_793

theorem bank_2301_3207_724 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2301,3207,724,u⟩,378271924224000,3001726552718⟩ :=
  bank_checked 2301 3207 724 u 378271924224000 3001726552718
    (by decide) (by decide) (by decide) (by decide) pole_3207_724




theorem bank_2601_3625_819 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3625,819,u⟩,546534142771200,4901614794409⟩ :=
  bank_checked 2601 3625 819 u 546534142771200 4901614794409
    (by decide) (by decide) (by decide) (by decide) pole_3625_819



theorem bank_2301_3207_702 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2301,3207,702,u⟩,369529993297920,2930605494152⟩ :=
  bank_checked 2301 3207 702 u 369529993297920 2930605494152
    (by decide) (by decide) (by decide) (by decide) pole_3207_702


theorem bank_2601_3623_819 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3623,819,u⟩,546534142771200,4892906717079⟩ :=
  bank_checked 2601 3623 819 u 546534142771200 4892906717079
    (by decide) (by decide) (by decide) (by decide) pole_3623_819






theorem bank_2802_3906_854 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2802,3906,854,u⟩,666526325145600,6440035562832⟩ :=
  bank_checked 2802 3906 854 u 666526325145600 6440035562832
    (by decide) (by decide) (by decide) (by decide) pole_3906_854












theorem bank_2601_3623_793 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3623,793,u⟩,533334139076608,4771760428124⟩ :=
  bank_checked 2601 3623 793 u 533334139076608 4771760428124
    (by decide) (by decide) (by decide) (by decide) pole_3623_793






theorem bank_2601_3626_793 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3626,793,u⟩,533334139076608,4784491173220⟩ :=
  bank_checked 2601 3626 793 u 533334139076608 4784491173220
    (by decide) (by decide) (by decide) (by decide) pole_3626_793












theorem bank_2301_3206_724 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2301,3206,724,u⟩,378271924224000,2998712046218⟩ :=
  bank_checked 2301 3206 724 u 378271924224000 2998712046218
    (by decide) (by decide) (by decide) (by decide) pole_3206_724


theorem bank_2301_3201_702 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2301,3201,702,u⟩,369529993297920,2912992731804⟩ :=
  bank_checked 2301 3201 702 u 369529993297920 2912992731804
    (by decide) (by decide) (by decide) (by decide) pole_3201_702
























theorem bank_2101_2930_632 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2101,2930,632,u⟩,278356530298880,2019119590628⟩ :=
  bank_checked 2101 2930 632 u 278356530298880 2019119590628
    (by decide) (by decide) (by decide) (by decide) pole_2930_632







theorem bank_2601_3628_781 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2601,3628,781,u⟩,527181781925888,4736360367482⟩ :=
  bank_checked 2601 3628 781 u 527181781925888 4736360367482
    (by decide) (by decide) (by decide) (by decide) pole_3628_781



theorem bank_5703_7954_1716 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨5703,7954,1716,u⟩,5560379779317760,109473260530676⟩ :=
  bank_checked 5703 7954 1716 u 5560379779317760 109473260530676
    (by decide) (by decide) (by decide) (by decide) pole_7954_1716

theorem bank_3201_4465_963 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨3201,4465,963,u⟩,983737851445248,10877088344236⟩ :=
  bank_checked 3201 4465 963 u 983737851445248 10877088344236
    (by decide) (by decide) (by decide) (by decide) pole_4465_963

theorem bank_3952_5512_1189 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨3952,5512,1189,u⟩,1850839393894400,25255771038451⟩ :=
  bank_checked 3952 5512 1189 u 1850839393894400 25255771038451
    (by decide) (by decide) (by decide) (by decide) pole_5512_1189

theorem bank_5708_7952_1716 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨5708,7952,1716,u⟩,5571290233569280,109384694947514⟩ :=
  bank_checked 5708 7952 1716 u 5571290233569280 109384694947514
    (by decide) (by decide) (by decide) (by decide) pole_7952_1716











theorem bank_2801_3902_854 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2801,3902,854,u⟩,665994008985600,6418829718882⟩ :=
  bank_checked 2801 3902 854 u 665994008985600 6418829718882
    (by decide) (by decide) (by decide) (by decide) pole_3902_854









end Research6970.Height2313.Physical
