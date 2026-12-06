import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.Z6969FastCeil_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry_73
import ProximityPrize.SubmissionLower.Z6969Pack0632_73
import ProximityPrize.SubmissionLower.Z6969Pack0648_73
import ProximityPrize.SubmissionLower.Z6969Pack0649_73
import ProximityPrize.SubmissionLower.Z6969Pack0650_73
import ProximityPrize.SubmissionLower.Z6969Pack0652_73
import ProximityPrize.SubmissionLower.Z6969Pack0655_73
import ProximityPrize.SubmissionLower.Z6969Pack0666_73
import ProximityPrize.SubmissionLower.R6970PhysicalRequestCompact_73
import ProximityPrize.SubmissionLower.Bundle6970_260481f54d2fe368_73
import ProximityPrize.SubmissionLower.Bundle6970_ec9790ff7fc8ae2f_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks31_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks38_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks41_73
import ProximityPrize.SubmissionLower.Bundle6970_6ed322075960e0ab_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks47_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks54_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Bundle6970_adf41cb1614b9a70_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks50_73
import ProximityPrize.SubmissionLower.Bundle6970_c51a423b59d0dd6b_73
import ProximityPrize.SubmissionLower.Bundle6970_fa0707633ba569a9_73
import ProximityPrize.SubmissionLower.Z6969Pack0559_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks64_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks77_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks27_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks60_73
import ProximityPrize.SubmissionLower.Bundle6970_ceea66e6500ee0de_73
import ProximityPrize.SubmissionLower.Z6969Pack0558_73
import ProximityPrize.SubmissionLower.Bundle6970_fa78e5af1890b063_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks65_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks68_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks72_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks73_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks78_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks56_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks63_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks67_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks61_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks71_73

section ZMerged_R6970Height2313SourceRanks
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

end ZMerged_R6970Height2313SourceRanks

section ZMerged_Bundle6970_828b5b46b549b06d
section Pack_R6970Height2313CommonSources00

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def ord0 : Request := ⟨⟨⟨2801,3906,882,28173⟩,682478913454080,6603573924229⟩,32,1,1,128595,36⟩

theorem rankOrd0 : P3_7_1.BankOK ord0.bank := 
  _root_.Research6970.Height2313.Physical.bank_2801_3906_882 28173

theorem widthOrd0 : Lower6960.HelperSource.WidthGuard ord0.bank 179701 2372 ord0.reserve := requestWidth (by decide)

def endsOrd0 : List ℕ := [2372, 2373, 2377]





theorem coverOrd0 : Cover (Triangular ord0) 2377 2372 endsOrd0 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord1 : Request := ⟨⟨⟨2600,3626,793,28173⟩,532875289296896,4784491173220⟩,63,1,1,128595,48⟩

theorem rankOrd1 : P3_7_1.BankOK ord1.bank := by
  simpa only [ord1, _root_.Research6969.TerminalAuxBanks.bank48] using _root_.Research6969.PackedRanks.TerminalRanks48To51.rank48 28173

theorem widthOrd1 : Lower6960.HelperSource.WidthGuard ord1.bank 179701 2372 ord1.reserve := requestWidth (by decide)

def endsOrd1 : List ℕ := [2372, 2377]




theorem coverOrd1 : Cover (Triangular ord1) 2377 2372 endsOrd1 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord101 : Request := ⟨⟨⟨2300,3208,702,64247⟩,369170633195520,2933547980091⟩,45,5,1,642979,1⟩

theorem rankOrd101 : P3_7_1.BankOK ord101.bank := by
  simpa only [ord101, _root_.Research6969.TerminalAuxBanks.bank33] using _root_.Research6969.PackedRanks.TerminalRanks32To35.rank33 64247

theorem widthOrd101 : Lower6960.HelperSource.WidthGuard ord101.bank 179701 2372 ord101.reserve := requestWidth (by decide)

def endsOrd101 : List ℕ := [2372, 2373, 2377]





theorem coverOrd101 : Cover (Triangular ord101) 2377 2372 endsOrd101 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord102 : Request := ⟨⟨⟨2767,3841,854,81398⟩,648028618752000,6101300343282⟩,63,5,1,642979,3⟩

theorem rankOrd102 : P3_7_1.BankOK ord102.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2767_3841_854 81398

theorem widthOrd102 : Lower6960.HelperSource.WidthGuard ord102.bank 179701 2372 ord102.reserve := requestWidth (by decide)

def endsOrd102 : List ℕ := [2372, 2373, 2377]





theorem coverOrd102 : Cover (Triangular ord102) 2377 2372 endsOrd102 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord103 : Request := ⟨⟨⟨2300,3208,702,57109⟩,369170633195520,2933547980091⟩,45,5,1,642979,6⟩

theorem rankOrd103 : P3_7_1.BankOK ord103.bank := by
  simpa only [ord103, _root_.Research6969.TerminalAuxBanks.bank33] using _root_.Research6969.PackedRanks.TerminalRanks32To35.rank33 57109

theorem widthOrd103 : Lower6960.HelperSource.WidthGuard ord103.bank 179701 2372 ord103.reserve := requestWidth (by decide)

def endsOrd103 : List ℕ := [2377]



theorem coverOrd103 : Cover (Triangular ord103) 2377 2372 endsOrd103 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord104 : Request := ⟨⟨⟨2600,3626,793,72277⟩,532875289296896,4784491173220⟩,63,5,1,642979,10⟩

theorem rankOrd104 : P3_7_1.BankOK ord104.bank := by
  simpa only [ord104, _root_.Research6969.TerminalAuxBanks.bank48] using _root_.Research6969.PackedRanks.TerminalRanks48To51.rank48 72277

theorem widthOrd104 : Lower6960.HelperSource.WidthGuard ord104.bank 179701 2372 ord104.reserve := requestWidth (by decide)

def endsOrd104 : List ℕ := [2372, 2377]




theorem coverOrd104 : Cover (Triangular ord104) 2377 2372 endsOrd104 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord105 : Request := ⟨⟨⟨2809,3901,854,57078⟩,670258813992960,6413535689982⟩,63,5,1,642979,15⟩

theorem rankOrd105 : P3_7_1.BankOK ord105.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3901_854 57078

theorem widthOrd105 : Lower6960.HelperSource.WidthGuard ord105.bank 179701 2372 ord105.reserve := requestWidth (by decide)

def endsOrd105 : List ℕ := [2372, 2373, 2377]





theorem coverOrd105 : Cover (Triangular ord105) 2377 2372 endsOrd105 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord106 : Request := ⟨⟨⟨2789,3873,854,44903⟩,659623697448960,6266506033362⟩,63,5,1,642979,21⟩

theorem rankOrd106 : P3_7_1.BankOK ord106.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2789_3873_854 44903

theorem widthOrd106 : Lower6960.HelperSource.WidthGuard ord106.bank 179701 2372 ord106.reserve := requestWidth (by decide)

def endsOrd106 : List ℕ := [2372, 2373, 2377]





theorem coverOrd106 : Cover (Triangular ord106) 2377 2372 endsOrd106 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord107 : Request := ⟨⟨⟨2607,3626,819,35655⟩,549365140684800,4905972788959⟩,63,5,1,642979,27⟩

theorem rankOrd107 : P3_7_1.BankOK ord107.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3626_819 35655

theorem widthOrd107 : Lower6960.HelperSource.WidthGuard ord107.bank 179701 2372 ord107.reserve := requestWidth (by decide)

def endsOrd107 : List ℕ := [2372, 2373, 2377]





theorem coverOrd107 : Cover (Triangular ord107) 2377 2372 endsOrd107 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord108 : Request := ⟨⟨⟨2810,3905,882,35655⟩,687405819494400,6598128215989⟩,85,5,1,642979,36⟩

theorem rankOrd108 : P3_7_1.BankOK ord108.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2810_3905_882 35655

theorem widthOrd108 : Lower6960.HelperSource.WidthGuard ord108.bank 179701 2372 ord108.reserve := requestWidth (by decide)

def endsOrd108 : List ℕ := [2372, 2373, 2377]





theorem coverOrd108 : Cover (Triangular ord108) 2377 2372 endsOrd108 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord109 : Request := ⟨⟨⟨2303,3207,724,28173⟩,379009525350400,3001726552718⟩,85,5,1,642979,48⟩

theorem rankOrd109 : P3_7_1.BankOK ord109.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2303_3207_724 28173

theorem widthOrd109 : Lower6960.HelperSource.WidthGuard ord109.bank 179701 2372 ord109.reserve := requestWidth (by decide)

def endsOrd109 : List ℕ := [2372, 2373, 2377]





theorem coverOrd109 : Cover (Triangular ord109) 2377 2372 endsOrd109 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord110 : Request := ⟨⟨⟨2600,3624,819,28173⟩,546063062138880,4897259437389⟩,115,5,1,642979,65⟩

theorem rankOrd110 : P3_7_1.BankOK ord110.bank := by
  simpa only [ord110, _root_.Research6969.TerminalAuxBanks.bank44] using _root_.Research6969.PackedRanks.TerminalRanks44To47.rank44 28173

theorem widthOrd110 : Lower6960.HelperSource.WidthGuard ord110.bank 179701 2372 ord110.reserve := requestWidth (by decide)

def endsOrd110 : List ℕ := [2372, 2377]




theorem coverOrd110 : Cover (Triangular ord110) 2377 2372 endsOrd110 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord111 : Request := ⟨⟨⟨2600,3623,793,35655⟩,532875289296896,4771760428124⟩,150,5,1,642979,97⟩

theorem rankOrd111 : P3_7_1.BankOK ord111.bank := by
  simpa only [ord111, _root_.Research6969.TerminalAuxBanks.bank40] using _root_.Research6969.PackedRanks.TerminalRanks40To43.rank40 35655

theorem widthOrd111 : Lower6960.HelperSource.WidthGuard ord111.bank 179701 2372 ord111.reserve := requestWidth (by decide)

def endsOrd111 : List ℕ := [2377]



theorem coverOrd111 : Cover (Triangular ord111) 2377 2372 endsOrd111 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord112 : Request := ⟨⟨⟨2800,3901,834,40072⟩,653560508579840,6296101689637⟩,195,5,1,642979,161⟩

theorem rankOrd112 : P3_7_1.BankOK ord112.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3901_834 40072

theorem widthOrd112 : Lower6960.HelperSource.WidthGuard ord112.bank 179701 2372 ord112.reserve := requestWidth (by decide)

def endsOrd112 : List ℕ := [2372, 2377]




theorem coverOrd112 : Cover (Triangular ord112) 2377 2372 endsOrd112 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord113 : Request := ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,5,1,642979,257⟩

theorem rankOrd113 : P3_7_1.BankOK ord113.bank := by
  simpa only [ord113, _root_.Research6969.TerminalAuxBanks.bank75] using _root_.Research6969.PackedRanks.TerminalRanks72To75.rank75 57109

theorem widthOrd113 : Lower6960.HelperSource.WidthGuard ord113.bank 179701 2372 ord113.reserve := requestWidth (by decide)

def endsOrd113 : List ℕ := [2372, 2373, 2377]





theorem coverOrd113 : Cover (Triangular ord113) 2377 2372 endsOrd113 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord115 : Request := ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,5,1,642979,513⟩

theorem rankOrd115 : P3_7_1.BankOK ord115.bank := by
  simpa only [ord115, _root_.Research6969.TerminalAuxBanks.bank38] using _root_.Research6969.PackedRanks.TerminalRanks36To39.rank38 63811

theorem widthOrd115 : Lower6960.HelperSource.WidthGuard ord115.bank 179701 2372 ord115.reserve := requestWidth (by decide)

def endsOrd115 : List ℕ := [2372, 2377]




theorem coverOrd115 : Cover (Triangular ord115) 2377 2372 endsOrd115 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord116 : Request := ⟨⟨⟨3002,4175,897,113694⟩,807312748183552,8291009592869⟩,325,5,1,643469,1025⟩

theorem rankOrd116 : P3_7_1.BankOK ord116.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3002_4175_897 113694

theorem widthOrd116 : Lower6960.HelperSource.WidthGuard ord116.bank 179701 2372 ord116.reserve := requestWidth (by decide)

def endsOrd116 : List ℕ := [2372, 2373, 2377]





theorem coverOrd116 : Cover (Triangular ord116) 2377 2372 endsOrd116 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord119 : Request := ⟨⟨⟨2000,2782,598,190194⟩,239038181933056,1636863891369⟩,250,5,1,642979,16385⟩

theorem rankOrd119 : P3_7_1.BankOK ord119.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2000_2782_598 190194

theorem widthOrd119 : Lower6960.HelperSource.WidthGuard ord119.bank 179701 2372 ord119.reserve := requestWidth (by decide)

def endsOrd119 : List ℕ := [2372, 2373, 2377]





theorem coverOrd119 : Cover (Triangular ord119) 2377 2372 endsOrd119 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord121 : Request := ⟨⟨⟨2789,3873,854,72161⟩,659623697448960,6266506033362⟩,85,6,1,771575,1⟩

theorem rankOrd121 : P3_7_1.BankOK ord121.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2789_3873_854 72161

theorem widthOrd121 : Lower6960.HelperSource.WidthGuard ord121.bank 179701 2372 ord121.reserve := requestWidth (by decide)

def endsOrd121 : List ℕ := [2372, 2373, 2377]





theorem coverOrd121 : Cover (Triangular ord121) 2377 2372 endsOrd121 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord122 : Request := ⟨⟨⟨2306,3207,724,50764⟩,380117352448000,3001726552718⟩,63,6,1,771575,3⟩

theorem rankOrd122 : P3_7_1.BankOK ord122.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2306_3207_724 50764

theorem widthOrd122 : Lower6960.HelperSource.WidthGuard ord122.bank 179701 2372 ord122.reserve := requestWidth (by decide)

def endsOrd122 : List ℕ := [2372, 2373, 2377]





theorem coverOrd122 : Cover (Triangular ord122) 2377 2372 endsOrd122 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord123 : Request := ⟨⟨⟨2804,3905,882,64247⟩,684119132209152,6598128215989⟩,85,6,1,771575,6⟩

theorem rankOrd123 : P3_7_1.BankOK ord123.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2804_3905_882 64247

theorem widthOrd123 : Lower6960.HelperSource.WidthGuard ord123.bank 179701 2372 ord123.reserve := requestWidth (by decide)

def endsOrd123 : List ℕ := [2372, 2373, 2377]





theorem coverOrd123 : Cover (Triangular ord123) 2377 2372 endsOrd123 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord124 : Request := ⟨⟨⟨2302,3207,702,45124⟩,369889537687552,2930605494152⟩,63,6,1,771575,10⟩

theorem rankOrd124 : P3_7_1.BankOK ord124.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2302_3207_702 45124

theorem widthOrd124 : Lower6960.HelperSource.WidthGuard ord124.bank 179701 2372 ord124.reserve := requestWidth (by decide)

def endsOrd124 : List ℕ := [2372, 2373, 2377]





theorem coverOrd124 : Cover (Triangular ord124) 2377 2372 endsOrd124 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord125 : Request := ⟨⟨⟨2303,3207,702,40111⟩,370249266364416,2930605494152⟩,63,6,1,771575,15⟩

theorem rankOrd125 : P3_7_1.BankOK ord125.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2303_3207_702 40111

theorem widthOrd125 : Lower6960.HelperSource.WidthGuard ord125.bank 179701 2372 ord125.reserve := requestWidth (by decide)

def endsOrd125 : List ℕ := [2372, 2373, 2377]





theorem coverOrd125 : Cover (Triangular ord125) 2377 2372 endsOrd125 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord126 : Request := ⟨⟨⟨2800,3905,882,45124⟩,681932636815360,6598128215989⟩,85,6,1,771575,21⟩

theorem rankOrd126 : P3_7_1.BankOK ord126.bank := by
  simpa only [ord126, _root_.Research6969.TerminalAuxBanks.bank67] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank67 45124

theorem widthOrd126 : Lower6960.HelperSource.WidthGuard ord126.bank 179701 2372 ord126.reserve := requestWidth (by decide)

def endsOrd126 : List ℕ := [2372, 2373, 2377]





theorem coverOrd126 : Cover (Triangular ord126) 2377 2372 endsOrd126 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord127 : Request := ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,771575,27⟩

theorem rankOrd127 : P3_7_1.BankOK ord127.bank := by
  simpa only [ord127, _root_.Research6969.TransitionBanks.bank263] using _root_.Research6969.TransitionBanks.rank263 40111

theorem widthOrd127 : Lower6960.HelperSource.WidthGuard ord127.bank 179701 2372 ord127.reserve := requestWidth (by decide)

def endsOrd127 : List ℕ := [2372, 2373, 2377]





theorem coverOrd127 : Cover (Triangular ord127) 2377 2372 endsOrd127 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord128 : Request := ⟨⟨⟨2287,3175,702,35485⟩,364515722002432,2837502581224⟩,85,6,1,771575,36⟩

theorem rankOrd128 : P3_7_1.BankOK ord128.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2287_3175_702 35485

theorem widthOrd128 : Lower6960.HelperSource.WidthGuard ord128.bank 179701 2372 ord128.reserve := requestWidth (by decide)

def endsOrd128 : List ℕ := [2372, 2373, 2377]





theorem coverOrd128 : Cover (Triangular ord128) 2377 2372 endsOrd128 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord129 : Request := ⟨⟨⟨2800,3903,882,35655⟩,681932636815360,6587245977411⟩,115,6,1,771575,48⟩

theorem rankOrd129 : P3_7_1.BankOK ord129.bank := by
  simpa only [ord129, _root_.Research6969.TerminalAuxBanks.bank65] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank65 35655

theorem widthOrd129 : Lower6960.HelperSource.WidthGuard ord129.bank 179701 2372 ord129.reserve := requestWidth (by decide)

def endsOrd129 : List ℕ := [2372, 2377]




theorem coverOrd129 : Cover (Triangular ord129) 2377 2372 endsOrd129 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord13 : Request := ⟨⟨⟨722,1002,221,67510⟩,11495983022080,28253679740⟩,85,1,1,128595,16385⟩

theorem rankOrd13 : P3_7_1.BankOK ord13.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_722_1002_221 67510

theorem widthOrd13 : Lower6960.HelperSource.WidthGuard ord13.bank 179701 2372 ord13.reserve := requestWidth (by decide)

def endsOrd13 : List ℕ := [2372, 2373, 2377]





theorem coverOrd13 : Cover (Triangular ord13) 2377 2372 endsOrd13 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord130 : Request := ⟨⟨⟨2305,3206,724,31694⟩,379747886694400,2998712046218⟩,115,6,1,771575,65⟩

theorem rankOrd130 : P3_7_1.BankOK ord130.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3206_724 31694

theorem widthOrd130 : Lower6960.HelperSource.WidthGuard ord130.bank 179701 2372 ord130.reserve := requestWidth (by decide)

def endsOrd130 : List ℕ := [2372, 2373, 2377]





theorem coverOrd130 : Cover (Triangular ord130) 2377 2372 endsOrd130 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord131 : Request := ⟨⟨⟨2601,3623,793,31694⟩,533334139076608,4771760428124⟩,150,6,1,771575,97⟩

theorem rankOrd131 : P3_7_1.BankOK ord131.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3623_793 31694

theorem widthOrd131 : Lower6960.HelperSource.WidthGuard ord131.bank 179701 2372 ord131.reserve := requestWidth (by decide)

def endsOrd131 : List ℕ := [2372, 2373, 2377]





theorem coverOrd131 : Cover (Triangular ord131) 2377 2372 endsOrd131 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord132 : Request := ⟨⟨⟨2607,3621,793,45123⟩,536091608743936,4763286079225⟩,195,6,1,771575,161⟩

theorem rankOrd132 : P3_7_1.BankOK ord132.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3621_793 45123

theorem widthOrd132 : Lower6960.HelperSource.WidthGuard ord132.bank 179701 2372 ord132.reserve := requestWidth (by decide)

def endsOrd132 : List ℕ := [2372, 2373, 2377]





theorem coverOrd132 : Cover (Triangular ord132) 2377 2372 endsOrd132 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord133 : Request := ⟨⟨⟨3000,4178,894,57109⟩,804053213511680,8288484232853⟩,250,6,1,771575,257⟩

theorem rankOrd133 : P3_7_1.BankOK ord133.bank := by
  simpa only [ord133, _root_.Research6969.TerminalAuxBanks.bank75] using _root_.Research6969.PackedRanks.TerminalRanks72To75.rank75 57109

theorem widthOrd133 : Lower6960.HelperSource.WidthGuard ord133.bank 179701 2372 ord133.reserve := requestWidth (by decide)

def endsOrd133 : List ℕ := [2377]



theorem coverOrd133 : Cover (Triangular ord133) 2377 2372 endsOrd133 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources00

section Pack_R6970Height2313CommonSources01

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def ord134 : Request := ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,6,1,771575,513⟩

theorem rankOrd134 : P3_7_1.BankOK ord134.bank := by
  simpa only [ord134, _root_.Research6969.TerminalAuxBanks.bank38] using _root_.Research6969.PackedRanks.TerminalRanks36To39.rank38 63811

theorem widthOrd134 : Lower6960.HelperSource.WidthGuard ord134.bank 179701 2372 ord134.reserve := requestWidth (by decide)

def endsOrd134 : List ℕ := [2377]



theorem coverOrd134 : Cover (Triangular ord134) 2377 2372 endsOrd134 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord135 : Request := ⟨⟨⟨3000,4175,897,111809⟩,806110768660480,8291009592869⟩,325,6,1,771575,1025⟩

theorem rankOrd135 : P3_7_1.BankOK ord135.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3000_4175_897 111809

theorem widthOrd135 : Lower6960.HelperSource.WidthGuard ord135.bank 179701 2372 ord135.reserve := requestWidth (by decide)

def endsOrd135 : List ℕ := [2372, 2373, 2377]





theorem coverOrd135 : Cover (Triangular ord135) 2377 2372 endsOrd135 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord18 : Request := ⟨⟨⟨2816,3906,882,28173⟩,690700839813120,6603573924229⟩,32,2,1,257191,33⟩

theorem rankOrd18 : P3_7_1.BankOK ord18.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3906_882 28173

theorem widthOrd18 : Lower6960.HelperSource.WidthGuard ord18.bank 179701 2372 ord18.reserve := requestWidth (by decide)

def endsOrd18 : List ℕ := [2372, 2377]




theorem coverOrd18 : Cover (Triangular ord18) 2377 2372 endsOrd18 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord19 : Request := ⟨⟨⟨2808,3906,882,31694⟩,686309331173376,6603573924229⟩,45,2,1,257191,36⟩

theorem rankOrd19 : P3_7_1.BankOK ord19.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2808_3906_882 31694

theorem widthOrd19 : Lower6960.HelperSource.WidthGuard ord19.bank 179701 2372 ord19.reserve := requestWidth (by decide)

def endsOrd19 : List ℕ := [2372, 2373, 2377]





theorem coverOrd19 : Cover (Triangular ord19) 2377 2372 endsOrd19 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord2 : Request := ⟨⟨⟨2600,3626,819,25043⟩,546063062138880,4905972788959⟩,63,1,1,128595,48⟩

theorem rankOrd2 : P3_7_1.BankOK ord2.bank := by
  simpa only [ord2, _root_.Research6969.TransitionBanks.bank265] using _root_.Research6969.TransitionBanks.rank265 25043

theorem widthOrd2 : Lower6960.HelperSource.WidthGuard ord2.bank 179701 2372 ord2.reserve := requestWidth (by decide)

def endsOrd2 : List ℕ := [2372, 2373, 2377]





theorem coverOrd2 : Cover (Triangular ord2) 2377 2372 endsOrd2 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord21 : Request := ⟨⟨⟨2305,3208,724,22261⟩,379747886694400,3004743122568⟩,45,2,1,257191,41⟩

theorem rankOrd21 : P3_7_1.BankOK ord21.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3208_724 22261

theorem widthOrd21 : Lower6960.HelperSource.WidthGuard ord21.bank 179701 2372 ord21.reserve := requestWidth (by decide)

def endsOrd21 : List ℕ := [2373, 2377]




theorem coverOrd21 : Cover (Triangular ord21) 2377 2372 endsOrd21 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord23 : Request := ⟨⟨⟨2301,3207,724,25043⟩,378271924224000,3001726552718⟩,63,2,1,257191,48⟩

theorem rankOrd23 : P3_7_1.BankOK ord23.bank := 
  _root_.Research6970.Height2313.Physical.bank_2301_3207_724 25043

theorem widthOrd23 : Lower6960.HelperSource.WidthGuard ord23.bank 179701 2372 ord23.reserve := requestWidth (by decide)

def endsOrd23 : List ℕ := [2372, 2373, 2377]





theorem coverOrd23 : Cover (Triangular ord23) 2377 2372 endsOrd23 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord26 : Request := ⟨⟨⟨2600,3625,819,25043⟩,546063062138880,4901614794409⟩,85,2,1,257191,57⟩

theorem rankOrd26 : P3_7_1.BankOK ord26.bank := by
  simpa only [ord26, _root_.Research6969.TransitionBanks.bank263] using _root_.Research6969.TransitionBanks.rank263 25043

theorem widthOrd26 : Lower6960.HelperSource.WidthGuard ord26.bank 179701 2372 ord26.reserve := requestWidth (by decide)

def endsOrd26 : List ℕ := [2377]



theorem coverOrd26 : Cover (Triangular ord26) 2377 2372 endsOrd26 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord28 : Request := ⟨⟨⟨2300,3207,724,25043⟩,377903408742400,3001726552718⟩,85,2,1,257191,61⟩

theorem rankOrd28 : P3_7_1.BankOK ord28.bank := by
  simpa only [ord28, _root_.Research6969.TerminalAuxBanks.bank32] using _root_.Research6969.PackedRanks.TerminalRanks32To35.rank32 25043

theorem widthOrd28 : Lower6960.HelperSource.WidthGuard ord28.bank 179701 2372 ord28.reserve := requestWidth (by decide)

def endsOrd28 : List ℕ := [2373, 2377]




theorem coverOrd28 : Cover (Triangular ord28) 2377 2372 endsOrd28 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord30 : Request := ⟨⟨⟨2806,3903,882,31694⟩,685213768744960,6587245977411⟩,115,2,1,257191,65⟩

theorem rankOrd30 : P3_7_1.BankOK ord30.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2806_3903_882 31694

theorem widthOrd30 : Lower6960.HelperSource.WidthGuard ord30.bank 179701 2372 ord30.reserve := requestWidth (by decide)

def endsOrd30 : List ℕ := [2372, 2373, 2377]





theorem coverOrd30 : Cover (Triangular ord30) 2377 2372 endsOrd30 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord31 : Request := ⟨⟨⟨2308,3206,724,31694⟩,380856854118400,2998712046218⟩,115,2,1,257191,81⟩

theorem rankOrd31 : P3_7_1.BankOK ord31.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2308_3206_724 31694

theorem widthOrd31 : Lower6960.HelperSource.WidthGuard ord31.bank 179701 2372 ord31.reserve := requestWidth (by decide)

def endsOrd31 : List ℕ := [2372, 2373, 2377]





theorem coverOrd31 : Cover (Triangular ord31) 2377 2372 endsOrd31 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord33 : Request := ⟨⟨⟨2787,3870,854,31545⟩,658565116723200,6250890231282⟩,150,2,1,257191,97⟩

theorem rankOrd33 : P3_7_1.BankOK ord33.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2787_3870_854 31545

theorem widthOrd33 : Lower6960.HelperSource.WidthGuard ord33.bank 179701 2372 ord33.reserve := requestWidth (by decide)

def endsOrd33 : List ℕ := [2372, 2373, 2377]





theorem coverOrd33 : Cover (Triangular ord33) 2377 2372 endsOrd33 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord34 : Request := ⟨⟨⟨1437,1996,432,25043⟩,89114385580032,436582815793⟩,85,2,1,257387,121⟩

theorem rankOrd34 : P3_7_1.BankOK ord34.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1437_1996_432 25043

theorem widthOrd34 : Lower6960.HelperSource.WidthGuard ord34.bank 179701 2372 ord34.reserve := requestWidth (by decide)

def endsOrd34 : List ℕ := [2372, 2373, 2377]





theorem coverOrd34 : Cover (Triangular ord34) 2377 2372 endsOrd34 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord35 : Request := ⟨⟨⟨2600,3623,793,28173⟩,532875289296896,4771760428124⟩,150,2,1,257191,121⟩

theorem rankOrd35 : P3_7_1.BankOK ord35.bank := by
  simpa only [ord35, _root_.Research6969.TerminalAuxBanks.bank40] using _root_.Research6969.PackedRanks.TerminalRanks40To43.rank40 28173

theorem widthOrd35 : Lower6960.HelperSource.WidthGuard ord35.bank 179701 2372 ord35.reserve := requestWidth (by decide)

def endsOrd35 : List ℕ := [2373, 2377]




theorem coverOrd35 : Cover (Triangular ord35) 2377 2372 endsOrd35 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord36 : Request := ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,2,1,257191,161⟩

theorem rankOrd36 : P3_7_1.BankOK ord36.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3901_834 45081

theorem widthOrd36 : Lower6960.HelperSource.WidthGuard ord36.bank 179701 2372 ord36.reserve := requestWidth (by decide)

def endsOrd36 : List ℕ := [2373, 2377]




theorem coverOrd36 : Cover (Triangular ord36) 2377 2372 endsOrd36 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord38 : Request := ⟨⟨⟨2972,4130,894,64247⟩,787370403430400,7985976760333⟩,250,2,1,257387,257⟩

theorem rankOrd38 : P3_7_1.BankOK ord38.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2972_4130_894 64247

theorem widthOrd38 : Lower6960.HelperSource.WidthGuard ord38.bank 179701 2372 ord38.reserve := requestWidth (by decide)

def endsOrd38 : List ℕ := [2372, 2373, 2377]





theorem coverOrd38 : Cover (Triangular ord38) 2377 2372 endsOrd38 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord39 : Request := ⟨⟨⟨2581,3588,775,63697⟩,515124047642624,4542969264457⟩,250,2,1,257191,513⟩

theorem rankOrd39 : P3_7_1.BankOK ord39.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2581_3588_775 63697

theorem widthOrd39 : Lower6960.HelperSource.WidthGuard ord39.bank 179701 2372 ord39.reserve := requestWidth (by decide)

def endsOrd39 : List ℕ := [2372, 2373, 2377]





theorem coverOrd39 : Cover (Triangular ord39) 2377 2372 endsOrd39 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord41 : Request := ⟨⟨⟨3000,4175,898,127905⟩,806795987910656,8298222886581⟩,325,2,1,257387,1025⟩

theorem rankOrd41 : P3_7_1.BankOK ord41.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3000_4175_898 127905

theorem widthOrd41 : Lower6960.HelperSource.WidthGuard ord41.bank 179701 2372 ord41.reserve := requestWidth (by decide)

def endsOrd41 : List ℕ := [2372, 2373, 2377]





theorem coverOrd41 : Cover (Triangular ord41) 2377 2372 endsOrd41 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord45 : Request := ⟨⟨⟨1206,1673,378,117195⟩,54403284860928,222977190790⟩,150,2,1,257191,16385⟩

theorem rankOrd45 : P3_7_1.BankOK ord45.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1206_1673_378 117195

theorem widthOrd45 : Lower6960.HelperSource.WidthGuard ord45.bank 179701 2372 ord45.reserve := requestWidth (by decide)

def endsOrd45 : List ℕ := [2372, 2373, 2377]





theorem coverOrd45 : Cover (Triangular ord45) 2377 2372 endsOrd45 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord47 : Request := ⟨⟨⟨2899,4045,897,47057⟩,746635263475712,7488345307134⟩,22,2,1,299354,27⟩

theorem rankOrd47 : P3_7_1.BankOK ord47.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2899_4045_897 47057

theorem widthOrd47 : Lower6960.HelperSource.WidthGuard ord47.bank 179701 2372 ord47.reserve := requestWidth (by decide)

def endsOrd47 : List ℕ := [2372, 2373, 2377]





theorem coverOrd47 : Cover (Triangular ord47) 2377 2372 endsOrd47 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord48 : Request := ⟨⟨⟨2605,3628,793,49690⟩,535171619618816,4792991160379⟩,15,2,1,302619,25⟩

theorem rankOrd48 : P3_7_1.BankOK ord48.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3628_793 49690

theorem widthOrd48 : Lower6960.HelperSource.WidthGuard ord48.bank 179701 2372 ord48.reserve := requestWidth (by decide)

def endsOrd48 : List ℕ := [2372, 2373, 2377]





theorem coverOrd48 : Cover (Triangular ord48) 2377 2372 endsOrd48 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord49 : Request := ⟨⟨⟨2810,3907,854,137354⟩,670792923217920,6445344460182⟩,22,3,1,386081,10⟩

theorem rankOrd49 : P3_7_1.BankOK ord49.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2810_3907_854 137354

theorem widthOrd49 : Lower6960.HelperSource.WidthGuard ord49.bank 179701 2372 ord49.reserve := requestWidth (by decide)

def endsOrd49 : List ℕ := [2372, 2373, 2377]





theorem coverOrd49 : Cover (Triangular ord49) 2377 2372 endsOrd49 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord5 : Request := ⟨⟨⟨2754,3837,834,44726⟩,629792749649920,5969742006437⟩,195,1,1,128595,161⟩

theorem rankOrd5 : P3_7_1.BankOK ord5.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2754_3837_834 44726

theorem widthOrd5 : Lower6960.HelperSource.WidthGuard ord5.bank 179701 2372 ord5.reserve := requestWidth (by decide)

def endsOrd5 : List ℕ := [2372, 2373, 2377]





theorem coverOrd5 : Cover (Triangular ord5) 2377 2372 endsOrd5 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord50 : Request := ⟨⟨⟨2610,3628,793,119660⟩,537473153499136,4792991160379⟩,22,3,1,386081,13⟩

theorem rankOrd50 : P3_7_1.BankOK ord50.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_793 119660

theorem widthOrd50 : Lower6960.HelperSource.WidthGuard ord50.bank 179701 2372 ord50.reserve := requestWidth (by decide)

def endsOrd50 : List ℕ := [2372, 2373, 2377]





theorem coverOrd50 : Cover (Triangular ord50) 2377 2372 endsOrd50 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord51 : Request := ⟨⟨⟨2608,3628,793,102908⟩,536551915520000,4792991160379⟩,22,3,1,385787,15⟩

theorem rankOrd51 : P3_7_1.BankOK ord51.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2608_3628_793 102908

theorem widthOrd51 : Lower6960.HelperSource.WidthGuard ord51.bank 179701 2372 ord51.reserve := requestWidth (by decide)

def endsOrd51 : List ℕ := [2372, 2373, 2377]





theorem coverOrd51 : Cover (Triangular ord51) 2377 2372 endsOrd51 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord52 : Request := ⟨⟨⟨2610,3628,793,85920⟩,537473153499136,4792991160379⟩,22,3,1,386081,17⟩

theorem rankOrd52 : P3_7_1.BankOK ord52.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_793 85920

theorem widthOrd52 : Lower6960.HelperSource.WidthGuard ord52.bank 179701 2372 ord52.reserve := requestWidth (by decide)

def endsOrd52 : List ℕ := [2372, 2373, 2377]





theorem coverOrd52 : Cover (Triangular ord52) 2377 2372 endsOrd52 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord53 : Request := ⟨⟨⟨2811,3907,854,74060⟩,671327256576000,6445344460182⟩,22,3,1,386081,18⟩

theorem rankOrd53 : P3_7_1.BankOK ord53.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2811_3907_854 74060

theorem widthOrd53 : Lower6960.HelperSource.WidthGuard ord53.bank 179701 2372 ord53.reserve := requestWidth (by decide)

def endsOrd53 : List ℕ := [2372, 2373, 2377]





theorem coverOrd53 : Cover (Triangular ord53) 2377 2372 endsOrd53 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord54 : Request := ⟨⟨⟨2605,3628,793,57109⟩,535171619618816,4792991160379⟩,22,3,1,385787,21⟩

theorem rankOrd54 : P3_7_1.BankOK ord54.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3628_793 57109

theorem widthOrd54 : Lower6960.HelperSource.WidthGuard ord54.bank 179701 2372 ord54.reserve := requestWidth (by decide)

def endsOrd54 : List ℕ := [2372, 2373, 2377]





theorem coverOrd54 : Cover (Triangular ord54) 2377 2372 endsOrd54 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord55 : Request := ⟨⟨⟨2802,3906,854,64247⟩,666526325145600,6440035562832⟩,32,3,1,385787,24⟩

theorem rankOrd55 : P3_7_1.BankOK ord55.bank := 
  _root_.Research6970.Height2313.Physical.bank_2802_3906_854 64247

theorem widthOrd55 : Lower6960.HelperSource.WidthGuard ord55.bank 179701 2372 ord55.reserve := requestWidth (by decide)

def endsOrd55 : List ℕ := [2372, 2373, 2377]





theorem coverOrd55 : Cover (Triangular ord55) 2377 2372 endsOrd55 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord56 : Request := ⟨⟨⟨2808,3906,854,40111⟩,669724928901120,6440035562832⟩,32,3,1,385787,27⟩

theorem rankOrd56 : P3_7_1.BankOK ord56.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2808_3906_854 40111

theorem widthOrd56 : Lower6960.HelperSource.WidthGuard ord56.bank 179701 2372 ord56.reserve := requestWidth (by decide)

def endsOrd56 : List ℕ := [2372, 2373, 2377]





theorem coverOrd56 : Cover (Triangular ord56) 2377 2372 endsOrd56 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord57 : Request := ⟨⟨⟨2809,3902,854,35568⟩,670258813992960,6418829718882⟩,45,3,1,385787,32⟩

theorem rankOrd57 : P3_7_1.BankOK ord57.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3902_854 35568

theorem widthOrd57 : Lower6960.HelperSource.WidthGuard ord57.bank 179701 2372 ord57.reserve := requestWidth (by decide)

def endsOrd57 : List ℕ := [2372, 2373, 2377]





theorem coverOrd57 : Cover (Triangular ord57) 2377 2372 endsOrd57 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord58 : Request := ⟨⟨⟨2301,3208,724,28173⟩,378271924224000,3004743122568⟩,45,3,1,385787,36⟩

theorem rankOrd58 : P3_7_1.BankOK ord58.bank := 
  _root_.Research6970.Height2313.Physical.bank_2301_3208_724 28173

theorem widthOrd58 : Lower6960.HelperSource.WidthGuard ord58.bank 179701 2372 ord58.reserve := requestWidth (by decide)

def endsOrd58 : List ℕ := [2372, 2373, 2377]





theorem coverOrd58 : Cover (Triangular ord58) 2377 2372 endsOrd58 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources01

section Pack_R6970Height2313CommonSources02

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def ord59 : Request := ⟨⟨⟨2601,3626,793,28173⟩,533334139076608,4784491173220⟩,63,3,1,385787,42⟩

theorem rankOrd59 : P3_7_1.BankOK ord59.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3626_793 28173

theorem widthOrd59 : Lower6960.HelperSource.WidthGuard ord59.bank 179701 2372 ord59.reserve := requestWidth (by decide)

def endsOrd59 : List ℕ := [2372, 2373, 2377]





theorem coverOrd59 : Cover (Triangular ord59) 2377 2372 endsOrd59 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord60 : Request := ⟨⟨⟨2808,3905,854,31694⟩,669724928901120,6434729640882⟩,85,3,1,385787,48⟩

theorem rankOrd60 : P3_7_1.BankOK ord60.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2808_3905_854 31694

theorem widthOrd60 : Lower6960.HelperSource.WidthGuard ord60.bank 179701 2372 ord60.reserve := requestWidth (by decide)

def endsOrd60 : List ℕ := [2372, 2373, 2377]





theorem coverOrd60 : Cover (Triangular ord60) 2377 2372 endsOrd60 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord62 : Request := ⟨⟨⟨2800,3903,854,31694⟩,665461916958720,6424126719762⟩,115,3,1,385787,65⟩

theorem rankOrd62 : P3_7_1.BankOK ord62.bank := by
  simpa only [ord62, _root_.Research6969.TerminalAuxBanks.bank64] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank64 31694

theorem widthOrd62 : Lower6960.HelperSource.WidthGuard ord62.bank 179701 2372 ord62.reserve := requestWidth (by decide)

def endsOrd62 : List ℕ := [2372, 2377]




theorem coverOrd62 : Cover (Triangular ord62) 2377 2372 endsOrd62 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord64 : Request := ⟨⟨⟨2603,3623,819,35655⟩,547476948910080,4892906717079⟩,150,3,1,385787,97⟩

theorem rankOrd64 : P3_7_1.BankOK ord64.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3623_819 35655

theorem widthOrd64 : Lower6960.HelperSource.WidthGuard ord64.bank 179701 2372 ord64.reserve := requestWidth (by decide)

def endsOrd64 : List ℕ := [2373, 2377]




theorem coverOrd64 : Cover (Triangular ord64) 2377 2372 endsOrd64 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord65 : Request := ⟨⟨⟨2800,3901,834,45081⟩,653560508579840,6296101689637⟩,195,3,1,385787,161⟩

theorem rankOrd65 : P3_7_1.BankOK ord65.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3901_834 45081

theorem widthOrd65 : Lower6960.HelperSource.WidthGuard ord65.bank 179701 2372 ord65.reserve := requestWidth (by decide)

def endsOrd65 : List ℕ := [2377]



theorem coverOrd65 : Cover (Triangular ord65) 2377 2372 endsOrd65 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord67 : Request := ⟨⟨⟨3000,4178,894,64247⟩,804053213511680,8288484232853⟩,250,3,1,385787,257⟩

theorem rankOrd67 : P3_7_1.BankOK ord67.bank := by
  simpa only [ord67, _root_.Research6969.TerminalAuxBanks.bank75] using _root_.Research6969.PackedRanks.TerminalRanks72To75.rank75 64247

theorem widthOrd67 : Lower6960.HelperSource.WidthGuard ord67.bank 179701 2372 ord67.reserve := requestWidth (by decide)

def endsOrd67 : List ℕ := [2373, 2377]




theorem coverOrd67 : Cover (Triangular ord67) 2377 2372 endsOrd67 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord68 : Request := ⟨⟨⟨2604,3620,775,63811⟩,525443022192640,4674619806217⟩,250,3,1,385787,513⟩

theorem rankOrd68 : P3_7_1.BankOK ord68.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3620_775 63811

theorem widthOrd68 : Lower6960.HelperSource.WidthGuard ord68.bank 179701 2372 ord68.reserve := requestWidth (by decide)

def endsOrd68 : List ℕ := [2372, 2373, 2377]





theorem coverOrd68 : Cover (Triangular ord68) 2377 2372 endsOrd68 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord70 : Request := ⟨⟨⟨3000,4175,897,127905⟩,806110768660480,8291009592869⟩,325,3,1,386081,1025⟩

theorem rankOrd70 : P3_7_1.BankOK ord70.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3000_4175_897 127905

theorem widthOrd70 : Lower6960.HelperSource.WidthGuard ord70.bank 179701 2372 ord70.reserve := requestWidth (by decide)

def endsOrd70 : List ℕ := [2372, 2373, 2377]





theorem coverOrd70 : Cover (Triangular ord70) 2377 2372 endsOrd70 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord74 : Request := ⟨⟨⟨2000,2782,598,190413⟩,239038181933056,1636863891369⟩,250,3,1,385787,16385⟩

theorem rankOrd74 : P3_7_1.BankOK ord74.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2000_2782_598 190413

theorem widthOrd74 : Lower6960.HelperSource.WidthGuard ord74.bank 179701 2372 ord74.reserve := requestWidth (by decide)

def endsOrd74 : List ℕ := [2372, 2373, 2377]





theorem coverOrd74 : Cover (Triangular ord74) 2377 2372 endsOrd74 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord76 : Request := ⟨⟨⟨2809,3906,854,133229⟩,670258813992960,6440035562832⟩,45,4,1,514775,1⟩

theorem rankOrd76 : P3_7_1.BankOK ord76.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3906_854 133229

theorem widthOrd76 : Lower6960.HelperSource.WidthGuard ord76.bank 179701 2372 ord76.reserve := requestWidth (by decide)

def endsOrd76 : List ℕ := [2372, 2373, 2377]





theorem coverOrd76 : Cover (Triangular ord76) 2377 2372 endsOrd76 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord77 : Request := ⟨⟨⟨2307,3209,702,91474⟩,371690023944192,2936492475204⟩,32,4,1,514383,3⟩

theorem rankOrd77 : P3_7_1.BankOK ord77.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3209_702 91474

theorem widthOrd77 : Lower6960.HelperSource.WidthGuard ord77.bank 179701 2372 ord77.reserve := requestWidth (by decide)

def endsOrd77 : List ℕ := [2372, 2373, 2377]





theorem coverOrd77 : Cover (Triangular ord77) 2377 2372 endsOrd77 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord78 : Request := ⟨⟨⟨2309,3208,703,81633⟩,372814653685760,2936800480322⟩,32,4,1,514383,6⟩

theorem rankOrd78 : P3_7_1.BankOK ord78.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2309_3208_703 81633

theorem widthOrd78 : Lower6960.HelperSource.WidthGuard ord78.bank 179701 2372 ord78.reserve := requestWidth (by decide)

def endsOrd78 : List ℕ := [2372, 2373, 2377]





theorem coverOrd78 : Cover (Triangular ord78) 2377 2372 endsOrd78 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord79 : Request := ⟨⟨⟨2810,3902,858,93737⟩,673179779465216,6442222859746⟩,45,4,1,514383,10⟩

theorem rankOrd79 : P3_7_1.BankOK ord79.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2810_3902_858 93737

theorem widthOrd79 : Lower6960.HelperSource.WidthGuard ord79.bank 179701 2372 ord79.reserve := requestWidth (by decide)

def endsOrd79 : List ℕ := [2372, 2373, 2377]





theorem coverOrd79 : Cover (Triangular ord79) 2377 2372 endsOrd79 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord8 : Request := ⟨⟨⟨2604,3620,777,63706⟩,526477262323712,4684034271577⟩,250,1,1,128595,513⟩

theorem rankOrd8 : P3_7_1.BankOK ord8.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3620_777 63706

theorem widthOrd8 : Lower6960.HelperSource.WidthGuard ord8.bank 179701 2372 ord8.reserve := requestWidth (by decide)

def endsOrd8 : List ℕ := [2372, 2373, 2377]





theorem coverOrd8 : Cover (Triangular ord8) 2377 2372 endsOrd8 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord80 : Request := ⟨⟨⟨2813,3906,862,72765⟩,677178014171136,6486944896419⟩,45,4,1,514383,15⟩

theorem rankOrd80 : P3_7_1.BankOK ord80.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2813_3906_862 72765

theorem widthOrd80 : Lower6960.HelperSource.WidthGuard ord80.bank 179701 2372 ord80.reserve := requestWidth (by decide)

def endsOrd80 : List ℕ := [2372, 2373, 2377]





theorem coverOrd80 : Cover (Triangular ord80) 2377 2372 endsOrd80 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord81 : Request := ⟨⟨⟨2768,3842,854,50673⟩,648553314385920,6106417618032⟩,45,4,1,514383,21⟩

theorem rankOrd81 : P3_7_1.BankOK ord81.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2768_3842_854 50673

theorem widthOrd81 : Lower6960.HelperSource.WidthGuard ord81.bank 179701 2372 ord81.reserve := requestWidth (by decide)

def endsOrd81 : List ℕ := [2372, 2373, 2377]





theorem coverOrd81 : Cover (Triangular ord81) 2377 2372 endsOrd81 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord82 : Request := ⟨⟨⟨2600,3611,793,35602⟩,532875289296896,4721067870510⟩,45,4,1,514383,27⟩

theorem rankOrd82 : P3_7_1.BankOK ord82.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3611_793 35602

theorem widthOrd82 : Lower6960.HelperSource.WidthGuard ord82.bank 179701 2372 ord82.reserve := requestWidth (by decide)

def endsOrd82 : List ℕ := [2372, 2373, 2377]





theorem coverOrd82 : Cover (Triangular ord82) 2377 2372 endsOrd82 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord83 : Request := ⟨⟨⟨2588,3594,793,31404⟩,527385327042560,4649882428564⟩,63,4,1,514383,36⟩

theorem rankOrd83 : P3_7_1.BankOK ord83.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2588_3594_793 31404

theorem widthOrd83 : Lower6960.HelperSource.WidthGuard ord83.bank 179701 2372 ord83.reserve := requestWidth (by decide)

def endsOrd83 : List ℕ := [2372, 2373, 2377]





theorem coverOrd83 : Cover (Triangular ord83) 2377 2372 endsOrd83 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord84 : Request := ⟨⟨⟨2600,3625,819,28173⟩,546063062138880,4901614794409⟩,85,4,1,514383,48⟩

theorem rankOrd84 : P3_7_1.BankOK ord84.bank := by
  simpa only [ord84, _root_.Research6969.TransitionBanks.bank263] using _root_.Research6969.TransitionBanks.rank263 28173

theorem widthOrd84 : Lower6960.HelperSource.WidthGuard ord84.bank 179701 2372 ord84.reserve := requestWidth (by decide)

def endsOrd84 : List ℕ := [2372, 2373, 2377]





theorem coverOrd84 : Cover (Triangular ord84) 2377 2372 endsOrd84 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord85 : Request := ⟨⟨⟨2600,3624,819,31694⟩,546063062138880,4897259437389⟩,115,4,1,514383,65⟩

theorem rankOrd85 : P3_7_1.BankOK ord85.bank := by
  simpa only [ord85, _root_.Research6969.TerminalAuxBanks.bank44] using _root_.Research6969.PackedRanks.TerminalRanks44To47.rank44 31694

theorem widthOrd85 : Lower6960.HelperSource.WidthGuard ord85.bank 179701 2372 ord85.reserve := requestWidth (by decide)

def endsOrd85 : List ℕ := [2377]



theorem coverOrd85 : Cover (Triangular ord85) 2377 2372 endsOrd85 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord87 : Request := ⟨⟨⟨2604,3623,793,35655⟩,534711937269760,4771760428124⟩,150,4,1,514383,97⟩

theorem rankOrd87 : P3_7_1.BankOK ord87.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3623_793 35655

theorem widthOrd87 : Lower6960.HelperSource.WidthGuard ord87.bank 179701 2372 ord87.reserve := requestWidth (by decide)

def endsOrd87 : List ℕ := [2372, 2373, 2377]





theorem coverOrd87 : Cover (Triangular ord87) 2377 2372 endsOrd87 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord88 : Request := ⟨⟨⟨2609,3621,819,45081⟩,550310526320640,4884209183309⟩,195,4,1,514383,161⟩

theorem rankOrd88 : P3_7_1.BankOK ord88.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2609_3621_819 45081

theorem widthOrd88 : Lower6960.HelperSource.WidthGuard ord88.bank 179701 2372 ord88.reserve := requestWidth (by decide)

def endsOrd88 : List ℕ := [2372, 2373, 2377]





theorem coverOrd88 : Cover (Triangular ord88) 2377 2372 endsOrd88 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord89 : Request := ⟨⟨⟨2794,3885,834,40042⟩,650434099281920,6213402888837⟩,195,4,1,514383,161⟩

theorem rankOrd89 : P3_7_1.BankOK ord89.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2794_3885_834 40042

theorem widthOrd89 : Lower6960.HelperSource.WidthGuard ord89.bank 179701 2372 ord89.reserve := requestWidth (by decide)

def endsOrd89 : List ℕ := [2372, 2373, 2377]





theorem coverOrd89 : Cover (Triangular ord89) 2377 2372 endsOrd89 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord91 : Request := ⟨⟨⟨2983,4146,894,56954⟩,793902427668480,8085963618533⟩,250,4,1,514383,257⟩

theorem rankOrd91 : P3_7_1.BankOK ord91.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2983_4146_894 56954

theorem widthOrd91 : Lower6960.HelperSource.WidthGuard ord91.bank 179701 2372 ord91.reserve := requestWidth (by decide)

def endsOrd91 : List ℕ := [2372, 2373, 2377]





theorem coverOrd91 : Cover (Triangular ord91) 2377 2372 endsOrd91 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord93 : Request := ⟨⟨⟨2600,3620,775,63811⟩,523640687820800,4674619806217⟩,250,4,1,514383,513⟩

theorem rankOrd93 : P3_7_1.BankOK ord93.bank := by
  simpa only [ord93, _root_.Research6969.TerminalAuxBanks.bank38] using _root_.Research6969.PackedRanks.TerminalRanks36To39.rank38 63811

theorem widthOrd93 : Lower6960.HelperSource.WidthGuard ord93.bank 179701 2372 ord93.reserve := requestWidth (by decide)

def endsOrd93 : List ℕ := [2373, 2377]




theorem coverOrd93 : Cover (Triangular ord93) 2377 2372 endsOrd93 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord95 : Request := ⟨⟨⟨2987,4151,898,112852⟩,798998930128896,8145701898053⟩,325,4,1,514383,1025⟩

theorem rankOrd95 : P3_7_1.BankOK ord95.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2987_4151_898 112852

theorem widthOrd95 : Lower6960.HelperSource.WidthGuard ord95.bank 179701 2372 ord95.reserve := requestWidth (by decide)

def endsOrd95 : List ℕ := [2372, 2373, 2377]





theorem coverOrd95 : Cover (Triangular ord95) 2377 2372 endsOrd95 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def ord99 : Request := ⟨⟨⟨1205,1671,378,121786⟩,54302243291136,222119852616⟩,150,4,1,514383,16385⟩

theorem rankOrd99 : P3_7_1.BankOK ord99.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1671_378 121786

theorem widthOrd99 : Lower6960.HelperSource.WidthGuard ord99.bank 179701 2372 ord99.reserve := requestWidth (by decide)

def endsOrd99 : List ℕ := [2372, 2373, 2377]





theorem coverOrd99 : Cover (Triangular ord99) 2377 2372 endsOrd99 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src0 : Request := ⟨⟨⟨2796,3883,854,31300⟩,663335790182400,6318750403662⟩,4,1,1,128693,29⟩

theorem rank0 : P3_7_1.BankOK src0.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2796_3883_854 31300

theorem width0 : Lower6960.HelperSource.WidthGuard src0.bank 179701 2372 src0.reserve := requestWidth (by decide)

def ends0 : List ℕ := [2372, 2373, 2377]

theorem inside0 : Research6966.TerminalBanks.inside src0.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover0 : Cover (Triangular src0) 2377 2372 ends0 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1 : Request := ⟨⟨⟨2307,3205,702,24928⟩,371690023944192,2924726546984⟩,15,1,1,128595,33⟩

theorem rank1 : P3_7_1.BankOK src1.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3205_702 24928

theorem width1 : Lower6960.HelperSource.WidthGuard src1.bank 179701 2372 src1.reserve := requestWidth (by decide)

def ends1 : List ℕ := [2372, 2373, 2377]

theorem inside1 : Research6966.TerminalBanks.inside src1.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1 : Cover (Triangular src1) 2377 2372 ends1 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src10 : Request := ⟨⟨⟨2814,3902,882,30856⟩,689601573814272,6581809445307⟩,150,1,1,128595,97⟩

theorem rank10 : P3_7_1.BankOK src10.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2814_3902_882 30856

theorem width10 : Lower6960.HelperSource.WidthGuard src10.bank 179701 2372 src10.reserve := requestWidth (by decide)

def ends10 : List ℕ := [2372, 2373, 2377]

theorem inside10 : Research6966.TerminalBanks.inside src10.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover10 : Cover (Triangular src10) 2377 2372 ends10 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src100 : Request := ⟨⟨⟨1000,1391,304,58257⟩,30330999275520,103947228761⟩,115,2,1,257191,4097⟩

theorem rank100 : P3_7_1.BankOK src100.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_304 58257

theorem width100 : Lower6960.HelperSource.WidthGuard src100.bank 179701 2372 src100.reserve := requestWidth (by decide)

def ends100 : List ℕ := [2372, 2373, 2377]





theorem cover100 : Cover (Triangular src100) 2377 2372 ends100 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1000 : Request := ⟨⟨⟨828,1151,253,12355⟩,17301502689280,49010625289⟩,6,3,1,385787,31⟩

theorem rank1000 : P3_7_1.BankOK src1000.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_828_1151_253 12355







end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources02

section Pack_R6970Height2313CommonSources21

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1520 : Request := ⟨⟨⟨5680,7884,1750,64074⟩,5593163081973760,108040693109459⟩,190,5,1,642979,41⟩

theorem rank1520 : P3_7_1.BankOK src1520.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5680_7884_1750 64074







def src1521 : Request := ⟨⟨⟨5732,7991,1754,334168⟩,5718400951910400,113035233942686⟩,237,5,1,643469,41⟩

theorem rank1521 : P3_7_1.BankOK src1521.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5732_7991_1754 334168


def ends1521 : List ℕ := [2377]


theorem cover1521 : Cover (Triangular src1521) 2377 2372 ends1521 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



















def src1524 : Request := ⟨⟨⟨2600,3624,775,35655⟩,523640687820800,4691256264577⟩,115,5,1,642979,65⟩

theorem rank1524 : P3_7_1.BankOK src1524.bank := by
  simpa only [src1524, _root_.Research6969.TerminalAuxBanks.bank42] using _root_.Research6969.PackedRanks.TerminalRanks40To43.rank42 35655

theorem width1524 : Lower6960.HelperSource.WidthGuard src1524.bank 179701 2372 src1524.reserve := requestWidth (by decide)

def ends1524 : List ℕ := [2377]

theorem inside1524 : Research6966.TerminalBanks.inside src1524.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover1524 : Cover (Triangular src1524) 2377 2372 ends1524 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



















def src1527 : Request := ⟨⟨⟨2612,3623,818,30506⟩,551220579926016,4888271640312⟩,150,5,1,642979,97⟩

theorem rank1527 : P3_7_1.BankOK src1527.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3623_818 30506

theorem width1527 : Lower6960.HelperSource.WidthGuard src1527.bank 179701 2372 src1527.reserve := requestWidth (by decide)

def ends1527 : List ℕ := [2372, 2373, 2377]

theorem inside1527 : Research6966.TerminalBanks.inside src1527.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1527 : Cover (Triangular src1527) 2377 2372 ends1527 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1528 : Request := ⟨⟨⟨2813,3905,878,44104⟩,686686358732800,6574894765364⟩,195,5,1,642979,129⟩

theorem rank1528 : P3_7_1.BankOK src1528.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2813_3905_878 44104

theorem width1528 : Lower6960.HelperSource.WidthGuard src1528.bank 179701 2372 src1528.reserve := requestWidth (by decide)

def ends1528 : List ℕ := [2372, 2373, 2377]

theorem inside1528 : Research6966.TerminalBanks.inside src1528.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1528 : Cover (Triangular src1528) 2377 2372 ends1528 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src153 : Request := ⟨⟨⟨2100,2913,645,19772⟩,282396798484480,2013318131288⟩,40,2,1,295957,41⟩

theorem rank153 : P3_7_1.BankOK src153.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2100_2913_645 19772


def ends153 : List ℕ := [2372, 2373, 2377]





theorem cover153 : Cover (Triangular src153) 2377 2372 ends153 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1531 : Request := ⟨⟨⟨2957,4108,894,54250⟩,778508848332800,7849872303328⟩,250,5,1,642979,257⟩

theorem rank1531 : P3_7_1.BankOK src1531.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2957_4108_894 54250

theorem width1531 : Lower6960.HelperSource.WidthGuard src1531.bank 179701 2372 src1531.reserve := requestWidth (by decide)

def ends1531 : List ℕ := [2372, 2373, 2377]

theorem inside1531 : Research6966.TerminalBanks.inside src1531.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1531 : Cover (Triangular src1531) 2377 2372 ends1531 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1532 : Request := ⟨⟨⟨2000,2784,610,50419⟩,242679148707840,1666247886835⟩,195,5,1,642979,513⟩

theorem rank1532 : P3_7_1.BankOK src1532.bank := by
  simpa only [src1532, _root_.Research6969.TerminalAuxBanks.bank16] using _root_.Research6969.PackedRanks.TerminalRanks16To19.rank16 50419

theorem width1532 : Lower6960.HelperSource.WidthGuard src1532.bank 179701 2372 src1532.reserve := requestWidth (by decide)

def ends1532 : List ℕ := [2373, 2377]

theorem inside1532 : Research6966.TerminalBanks.inside src1532.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1532 : Cover (Triangular src1532) 2377 2372 ends1532 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1533 : Request := ⟨⟨⟨2593,3604,775,59113⟩,520494434484224,4608474947497⟩,249,5,1,642979,513⟩

theorem rank1533 : P3_7_1.BankOK src1533.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2593_3604_775 59113

theorem width1533 : Lower6960.HelperSource.WidthGuard src1533.bank 179701 2372 src1533.reserve := requestWidth (by decide)

def ends1533 : List ℕ := [2372, 2373, 2377]

theorem inside1533 : Research6966.TerminalBanks.inside src1533.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1533 : Cover (Triangular src1533) 2377 2372 ends1533 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1534 : Request := ⟨⟨⟨2301,3201,702,79852⟩,369529993297920,2912992731804⟩,250,5,1,642979,1025⟩

theorem rank1534 : P3_7_1.BankOK src1534.bank := 
  _root_.Research6970.Height2313.Physical.bank_2301_3201_702 79852

theorem width1534 : Lower6960.HelperSource.WidthGuard src1534.bank 179701 2372 src1534.reserve := requestWidth (by decide)

def ends1534 : List ℕ := [2372, 2373, 2377]

theorem inside1534 : Research6966.TerminalBanks.inside src1534.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1534 : Cover (Triangular src1534) 2377 2372 ends1534 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1535 : Request := ⟨⟨⟨3001,4171,898,109942⟩,807397411258368,8272669034533⟩,325,5,1,643469,1025⟩

theorem rank1535 : P3_7_1.BankOK src1535.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3001_4171_898 109942

theorem width1535 : Lower6960.HelperSource.WidthGuard src1535.bank 179701 2372 src1535.reserve := requestWidth (by decide)

def ends1535 : List ℕ := [2372, 2373, 2377]

theorem inside1535 : Research6966.TerminalBanks.inside src1535.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1535 : Cover (Triangular src1535) 2377 2372 ends1535 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)





































def src154 : Request := ⟨⟨⟨4800,6695,1474,50764⟩,3367547627110400,55837558620681⟩,110,2,1,295957,41⟩

theorem rank154 : P3_7_1.BankOK src154.bank := by
  simpa only [src154, _root_.Research6969.TransitionBanks.bank324] using _root_.Research6969.TransitionBanks.rank324 50764


def ends154 : List ℕ := [2373, 2377]



theorem cover154 : Cover (Triangular src154) 2377 2372 ends154 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1540 : Request := ⟨⟨⟨2748,3824,812,150758⟩,614083158081536,5782986158433⟩,325,5,1,642979,4097⟩

theorem rank1540 : P3_7_1.BankOK src1540.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2748_3824_812 150758

theorem width1540 : Lower6960.HelperSource.WidthGuard src1540.bank 179701 2372 src1540.reserve := requestWidth (by decide)

def ends1540 : List ℕ := [2372, 2373, 2377]

theorem inside1540 : Research6966.TerminalBanks.inside src1540.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1540 : Cover (Triangular src1540) 2377 2372 ends1540 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1541 : Request := ⟨⟨⟨2754,3832,812,151666⟩,617082439073792,5821985239441⟩,325,5,1,642979,4097⟩

theorem rank1541 : P3_7_1.BankOK src1541.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2754_3832_812 151666

theorem width1541 : Lower6960.HelperSource.WidthGuard src1541.bank 179701 2372 src1541.reserve := requestWidth (by decide)

def ends1541 : List ℕ := [2372, 2373, 2377]





theorem cover1541 : Cover (Triangular src1541) 2377 2372 ends1541 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1542 : Request := ⟨⟨⟨2003,2782,610,195029⟩,243494574096384,1662397981334⟩,250,5,1,642979,8193⟩

theorem rank1542 : P3_7_1.BankOK src1542.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2003_2782_610 195029

theorem width1542 : Lower6960.HelperSource.WidthGuard src1542.bank 179701 2372 src1542.reserve := requestWidth (by decide)

def ends1542 : List ℕ := [2372, 2373, 2377]





theorem cover1542 : Cover (Triangular src1542) 2377 2372 ends1542 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1543 : Request := ⟨⟨⟨1202,1670,365,139374⟩,52587979866112,215752938462⟩,150,5,1,642979,32769⟩

theorem rank1543 : P3_7_1.BankOK src1543.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1670_365 139374

theorem width1543 : Lower6960.HelperSource.WidthGuard src1543.bank 179701 2372 src1543.reserve := requestWidth (by decide)

def ends1543 : List ℕ := [2372, 2373, 2377]





theorem cover1543 : Cover (Triangular src1543) 2377 2372 ends1543 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)























































end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources21

section Pack_R6970Height2313CommonSources30

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1780 : Request := ⟨⟨⟨2800,3905,882,530820⟩,681932636815360,6598128215989⟩,63,2,1,257191,17⟩

theorem rank1780 : P3_7_1.BankOK src1780.bank := by
  simpa only [src1780, _root_.Research6969.TerminalAuxBanks.bank67] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank67 530820

theorem width1780 : Lower6960.HelperSource.WidthGuard src1780.bank 179701 2372 src1780.reserve := requestWidth (by decide)

def ends1780 : List ℕ := [2372, 2377]

theorem inside1780 : Research6966.TerminalBanks.inside src1780.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1780 : Cover (Rectangle src1780 7207) 2377 2372 ends1780 := rectangleCover (by decide +kernel)

def src1781 : Request := ⟨⟨⟨2606,3626,793,530820⟩,535631510110208,4784491173220⟩,63,2,1,257191,18⟩

theorem rank1781 : P3_7_1.BankOK src1781.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3626_793 530820

theorem width1781 : Lower6960.HelperSource.WidthGuard src1781.bank 179701 2372 src1781.reserve := requestWidth (by decide)

def ends1781 : List ℕ := [2372, 2373, 2377]

theorem inside1781 : Research6966.TerminalBanks.inside src1781.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1781 : Cover (Rectangle src1781 6653) 2377 2372 ends1781 := rectangleCover (by decide +kernel)

def src1782 : Request := ⟨⟨⟨2302,3207,724,530820⟩,378640629760000,3001726552718⟩,63,2,1,257191,19⟩

theorem rank1782 : P3_7_1.BankOK src1782.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2302_3207_724 530820

theorem width1782 : Lower6960.HelperSource.WidthGuard src1782.bank 179701 2372 src1782.reserve := requestWidth (by decide)

def ends1782 : List ℕ := [2373, 2377]

theorem inside1782 : Research6966.TerminalBanks.inside src1782.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1782 : Cover (Rectangle src1782 6142) 2377 2372 ends1782 := rectangleCover (by decide +kernel)

def src1783 : Request := ⟨⟨⟨2816,3905,882,530820⟩,690700839813120,6598128215989⟩,85,2,1,257191,20⟩

theorem rank1783 : P3_7_1.BankOK src1783.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3905_882 530820

theorem width1783 : Lower6960.HelperSource.WidthGuard src1783.bank 179701 2372 src1783.reserve := requestWidth (by decide)

def ends1783 : List ℕ := [2372, 2377]

theorem inside1783 : Research6966.TerminalBanks.inside src1783.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1783 : Cover (Rectangle src1783 7207) 2377 2372 ends1783 := rectangleCover (by decide +kernel)

def src1784 : Request := ⟨⟨⟨2605,3625,819,530820⟩,548420614881280,4901614794409⟩,85,2,1,257191,21⟩

theorem rank1784 : P3_7_1.BankOK src1784.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3625_819 530820

theorem width1784 : Lower6960.HelperSource.WidthGuard src1784.bank 179701 2372 src1784.reserve := requestWidth (by decide)

def ends1784 : List ℕ := [2372, 2373, 2377]

theorem inside1784 : Research6966.TerminalBanks.inside src1784.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1784 : Cover (Rectangle src1784 7207) 2377 2372 ends1784 := rectangleCover (by decide +kernel)

def src1785 : Request := ⟨⟨⟨2608,3625,793,530820⟩,536551915520000,4780245027563⟩,85,2,1,257191,22⟩

theorem rank1785 : P3_7_1.BankOK src1785.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2608_3625_793 530820

theorem width1785 : Lower6960.HelperSource.WidthGuard src1785.bank 179701 2372 src1785.reserve := requestWidth (by decide)

def ends1785 : List ℕ := [2372, 2373, 2377]

theorem inside1785 : Research6966.TerminalBanks.inside src1785.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1785 : Cover (Rectangle src1785 6653) 2377 2372 ends1785 := rectangleCover (by decide +kernel)

def src1786 : Request := ⟨⟨⟨2601,3625,793,530820⟩,533334139076608,4780245027563⟩,85,2,1,257191,23⟩

theorem rank1786 : P3_7_1.BankOK src1786.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3625_793 530820

theorem width1786 : Lower6960.HelperSource.WidthGuard src1786.bank 179701 2372 src1786.reserve := requestWidth (by decide)

def ends1786 : List ℕ := [2372, 2373, 2377]

theorem inside1786 : Research6966.TerminalBanks.inside src1786.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1786 : Cover (Rectangle src1786 6142) 2377 2372 ends1786 := rectangleCover (by decide +kernel)

def src1787 : Request := ⟨⟨⟨2303,3207,702,530820⟩,370249266364416,2930605494152⟩,85,2,1,257191,24⟩

theorem rank1787 : P3_7_1.BankOK src1787.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2303_3207_702 530820

theorem width1787 : Lower6960.HelperSource.WidthGuard src1787.bank 179701 2372 src1787.reserve := requestWidth (by decide)

def ends1787 : List ℕ := [2372, 2373, 2377]

theorem inside1787 : Research6966.TerminalBanks.inside src1787.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1787 : Cover (Rectangle src1787 6653) 2377 2372 ends1787 := rectangleCover (by decide +kernel)

def src1788 : Request := ⟨⟨⟨2809,3903,882,530820⟩,686857459597312,6587245977411⟩,115,2,1,257191,25⟩

theorem rank1788 : P3_7_1.BankOK src1788.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3903_882 530820

theorem width1788 : Lower6960.HelperSource.WidthGuard src1788.bank 179701 2372 src1788.reserve := requestWidth (by decide)

def ends1788 : List ℕ := [2372, 2373, 2377]

theorem inside1788 : Research6966.TerminalBanks.inside src1788.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1788 : Cover (Rectangle src1788 9161) 2377 2372 ends1788 := rectangleCover (by decide +kernel)

def src1789 : Request := ⟨⟨⟨2803,3903,854,530820⟩,667058865438720,6424126719762⟩,115,2,1,257191,26⟩

theorem rank1789 : P3_7_1.BankOK src1789.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2803_3903_854 530820

theorem width1789 : Lower6960.HelperSource.WidthGuard src1789.bank 179701 2372 src1789.reserve := requestWidth (by decide)

def ends1789 : List ℕ := [2372, 2373, 2377]

theorem inside1789 : Research6966.TerminalBanks.inside src1789.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1789 : Cover (Rectangle src1789 8457) 2377 2372 ends1789 := rectangleCover (by decide +kernel)

def src179 : Request := ⟨⟨⟨562,781,176,5419⟩,5526256353280,10627925923⟩,3,2,1,303556,40⟩

theorem rank179 : P3_7_1.BankOK src179.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_176 5419


def ends179 : List ℕ := [2372, 2373, 2377]





theorem cover179 : Cover (Triangular src179) 2377 2372 ends179 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1790 : Request := ⟨⟨⟨2800,3903,854,530820⟩,665461916958720,6424126719762⟩,115,2,1,257191,27⟩

theorem rank1790 : P3_7_1.BankOK src1790.bank := by
  simpa only [src1790, _root_.Research6969.TerminalAuxBanks.bank64] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank64 530820

theorem width1790 : Lower6960.HelperSource.WidthGuard src1790.bank 179701 2372 src1790.reserve := requestWidth (by decide)

def ends1790 : List ℕ := [2377]

theorem inside1790 : Research6966.TerminalBanks.inside src1790.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover1790 : Cover (Rectangle src1790 7807) 2377 2372 ends1790 := rectangleCover (by decide +kernel)

def src1791 : Request := ⟨⟨⟨2608,3624,819,530820⟩,549837726023680,4897259437389⟩,115,2,1,257191,28⟩

theorem rank1791 : P3_7_1.BankOK src1791.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2608_3624_819 530820

theorem width1791 : Lower6960.HelperSource.WidthGuard src1791.bank 179701 2372 src1791.reserve := requestWidth (by decide)

def ends1791 : List ℕ := [2372, 2373, 2377]

theorem inside1791 : Research6966.TerminalBanks.inside src1791.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1791 : Cover (Rectangle src1791 7207) 2377 2372 ends1791 := rectangleCover (by decide +kernel)

def src1792 : Request := ⟨⟨⟨2605,3618,793,530820⟩,535171619618816,4750593761744⟩,115,2,1,257387,29⟩

theorem rank1792 : P3_7_1.BankOK src1792.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3618_793 530820

theorem width1792 : Lower6960.HelperSource.WidthGuard src1792.bank 179701 2372 src1792.reserve := requestWidth (by decide)

def ends1792 : List ℕ := [2372, 2373, 2377]

theorem inside1792 : Research6966.TerminalBanks.inside src1792.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1792 : Cover (Rectangle src1792 7207) 2377 2372 ends1792 := rectangleCover (by decide +kernel)

def src1793 : Request := ⟨⟨⟨2600,3618,775,530820⟩,523640687820800,4666316635317⟩,115,2,1,257387,30⟩

theorem rank1793 : P3_7_1.BankOK src1793.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3618_775 530820

theorem width1793 : Lower6960.HelperSource.WidthGuard src1793.bank 179701 2372 src1793.reserve := requestWidth (by decide)

def ends1793 : List ℕ := [2372, 2373, 2377]

theorem inside1793 : Research6966.TerminalBanks.inside src1793.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1793 : Cover (Rectangle src1793 7807) 2377 2372 ends1793 := rectangleCover (by decide +kernel)

def src1794 : Request := ⟨⟨⟨2600,3620,775,530820⟩,523640687820800,4674619806217⟩,115,2,1,257387,31⟩

theorem rank1794 : P3_7_1.BankOK src1794.bank := by
  simpa only [src1794, _root_.Research6969.TerminalAuxBanks.bank38] using _root_.Research6969.PackedRanks.TerminalRanks36To39.rank38 530820

theorem width1794 : Lower6960.HelperSource.WidthGuard src1794.bank 179701 2372 src1794.reserve := requestWidth (by decide)

def ends1794 : List ℕ := [2372, 2373, 2377]

theorem inside1794 : Research6966.TerminalBanks.inside src1794.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1794 : Cover (Rectangle src1794 7207) 2377 2372 ends1794 := rectangleCover (by decide +kernel)

def src1795 : Request := ⟨⟨⟨2302,3206,724,530820⟩,378640629760000,2998712046218⟩,115,2,1,257191,32⟩

theorem rank1795 : P3_7_1.BankOK src1795.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2302_3206_724 530820

theorem width1795 : Lower6960.HelperSource.WidthGuard src1795.bank 179701 2372 src1795.reserve := requestWidth (by decide)

def ends1795 : List ℕ := [2372, 2373, 2377]

theorem inside1795 : Research6966.TerminalBanks.inside src1795.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1795 : Cover (Rectangle src1795 7807) 2377 2372 ends1795 := rectangleCover (by decide +kernel)

def src1796 : Request := ⟨⟨⟨2308,3206,710,503502⟩,375265883848704,2953586856669⟩,116,2,1,257191,33⟩

theorem rank1796 : P3_7_1.BankOK src1796.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2308_3206_710 503502

theorem width1796 : Lower6960.HelperSource.WidthGuard src1796.bank 179701 2372 src1796.reserve := requestWidth (by decide)

def ends1796 : List ℕ := [2372, 2373, 2377]

theorem inside1796 : Research6966.TerminalBanks.inside src1796.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1796 : Cover (Rectangle src1796 7207) 2377 2372 ends1796 := rectangleCover (by decide +kernel)

def src1797 : Request := ⟨⟨⟨2292,3182,702,530820⟩,366302386716672,2857694270952⟩,115,2,1,257387,34⟩

theorem rank1797 : P3_7_1.BankOK src1797.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2292_3182_702 530820

theorem width1797 : Lower6960.HelperSource.WidthGuard src1797.bank 179701 2372 src1797.reserve := requestWidth (by decide)

def ends1797 : List ℕ := [2372, 2373, 2377]

theorem inside1797 : Research6966.TerminalBanks.inside src1797.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1797 : Cover (Rectangle src1797 6653) 2377 2372 ends1797 := rectangleCover (by decide +kernel)

def src1798 : Request := ⟨⟨⟨2800,3902,882,530820⟩,681932636815360,6581809445307⟩,150,2,1,257191,35⟩

theorem rank1798 : P3_7_1.BankOK src1798.bank := by
  simpa only [src1798, _root_.Research6969.TerminalAuxBanks.bank63] using _root_.Research6969.PackedRanks.TerminalRanks60To63.rank63 530820

theorem width1798 : Lower6960.HelperSource.WidthGuard src1798.bank 179701 2372 src1798.reserve := requestWidth (by decide)

def ends1798 : List ℕ := [2373, 2377]

theorem inside1798 : Research6966.TerminalBanks.inside src1798.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1798 : Cover (Rectangle src1798 9161) 2377 2372 ends1798 := rectangleCover (by decide +kernel)

def src1799 : Request := ⟨⟨⟨2802,3902,854,530820⟩,666526325145600,6418829718882⟩,150,2,1,257191,36⟩

theorem rank1799 : P3_7_1.BankOK src1799.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2802_3902_854 530820

theorem width1799 : Lower6960.HelperSource.WidthGuard src1799.bank 179701 2372 src1799.reserve := requestWidth (by decide)

def ends1799 : List ℕ := [2372, 2373, 2377]

theorem inside1799 : Research6966.TerminalBanks.inside src1799.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1799 : Cover (Rectangle src1799 9161) 2377 2372 ends1799 := rectangleCover (by decide +kernel)

def src18 : Request := ⟨⟨⟨2300,3201,702,77987⟩,369170633195520,2912992731804⟩,249,1,1,128595,1025⟩

theorem rank18 : P3_7_1.BankOK src18.bank := by
  simpa only [src18, _root_.Research6969.TerminalAuxBanks.bank23] using _root_.Research6969.PackedRanks.TerminalRanks20To23.rank23 77987

theorem width18 : Lower6960.HelperSource.WidthGuard src18.bank 179701 2372 src18.reserve := requestWidth (by decide)

def ends18 : List ℕ := [2372, 2373, 2377]

theorem inside18 : Research6966.TerminalBanks.inside src18.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover18 : Cover (Triangular src18) 2377 2372 ends18 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src180 : Request := ⟨⟨⟨562,781,173,6858⟩,5455101034496,10487621483⟩,4,2,1,303556,40⟩

theorem rank180 : P3_7_1.BankOK src180.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_173 6858


def ends180 : List ℕ := [2372, 2373, 2377]





theorem cover180 : Cover (Triangular src180) 2377 2372 ends180 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1800 : Request := ⟨⟨⟨2802,3902,854,530820⟩,666526325145600,6418829718882⟩,150,2,1,257191,37⟩

theorem rank1800 : P3_7_1.BankOK src1800.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2802_3902_854 530820

theorem width1800 : Lower6960.HelperSource.WidthGuard src1800.bank 179701 2372 src1800.reserve := requestWidth (by decide)

def ends1800 : List ℕ := [2372, 2373, 2377]

theorem inside1800 : Research6966.TerminalBanks.inside src1800.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1800 : Cover (Rectangle src1800 8457) 2377 2372 ends1800 := rectangleCover (by decide +kernel)










def src1802 : Request := ⟨⟨⟨2602,3623,819,530820⟩,547005438361600,4892906717079⟩,150,2,1,257191,39⟩

theorem rank1802 : P3_7_1.BankOK src1802.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3623_819 530820

theorem width1802 : Lower6960.HelperSource.WidthGuard src1802.bank 179701 2372 src1802.reserve := requestWidth (by decide)

def ends1802 : List ℕ := [2372, 2373, 2377]

theorem inside1802 : Research6966.TerminalBanks.inside src1802.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1802 : Cover (Rectangle src1802 9161) 2377 2372 ends1802 := rectangleCover (by decide +kernel)

def src1803 : Request := ⟨⟨⟨2609,3623,795,530820⟩,538041673318400,4781126977761⟩,150,2,1,257387,40⟩

theorem rank1803 : P3_7_1.BankOK src1803.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2609_3623_795 530820

theorem width1803 : Lower6960.HelperSource.WidthGuard src1803.bank 179701 2372 src1803.reserve := requestWidth (by decide)

def ends1803 : List ℕ := [2373, 2377]

theorem inside1803 : Research6966.TerminalBanks.inside src1803.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1803 : Cover (Rectangle src1803 9161) 2377 2372 ends1803 := rectangleCover (by decide +kernel)

def src1804 : Request := ⟨⟨⟨2604,3617,793,530820⟩,534711937269760,4746368107639⟩,150,2,1,257387,41⟩

theorem rank1804 : P3_7_1.BankOK src1804.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3617_793 530820

theorem width1804 : Lower6960.HelperSource.WidthGuard src1804.bank 179701 2372 src1804.reserve := requestWidth (by decide)

def ends1804 : List ℕ := [2372, 2373, 2377]

theorem inside1804 : Research6966.TerminalBanks.inside src1804.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1804 : Cover (Rectangle src1804 8457) 2377 2372 ends1804 := rectangleCover (by decide +kernel)








def src1806 : Request := ⟨⟨⟨2602,3623,793,530820⟩,533793196998656,4771760428124⟩,150,2,1,257191,43⟩

theorem rank1806 : P3_7_1.BankOK src1806.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3623_793 530820

theorem width1806 : Lower6960.HelperSource.WidthGuard src1806.bank 179701 2372 src1806.reserve := requestWidth (by decide)

def ends1806 : List ℕ := [2372, 2373, 2377]

theorem inside1806 : Research6966.TerminalBanks.inside src1806.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1806 : Cover (Rectangle src1806 7807) 2377 2372 ends1806 := rectangleCover (by decide +kernel)

def src1807 : Request := ⟨⟨⟨2600,3611,775,530820⟩,523640687820800,4637334487213⟩,150,2,1,257387,44⟩

theorem rank1807 : P3_7_1.BankOK src1807.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3611_775 530820

theorem width1807 : Lower6960.HelperSource.WidthGuard src1807.bank 179701 2372 src1807.reserve := requestWidth (by decide)

def ends1807 : List ℕ := [2372, 2373, 2377]

theorem inside1807 : Research6966.TerminalBanks.inside src1807.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1807 : Cover (Rectangle src1807 8457) 2377 2372 ends1807 := rectangleCover (by decide +kernel)

def src1808 : Request := ⟨⟨⟨2586,3591,793,530820⟩,526473247326208,4637396591180⟩,150,2,1,257387,45⟩

theorem rank1808 : P3_7_1.BankOK src1808.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2586_3591_793 530820

theorem width1808 : Lower6960.HelperSource.WidthGuard src1808.bank 179701 2372 src1808.reserve := requestWidth (by decide)

def ends1808 : List ℕ := [2372, 2373, 2377]

theorem inside1808 : Research6966.TerminalBanks.inside src1808.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1808 : Cover (Rectangle src1808 7207) 2377 2372 ends1808 := rectangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources30

section Pack_R6970Height2313CommonSources31

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1809 : Request := ⟨⟨⟨2595,3607,775,530820⟩,521392346890240,4620828325461⟩,150,2,1,257387,46⟩

theorem rank1809 : P3_7_1.BankOK src1809.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2595_3607_775 530820

theorem width1809 : Lower6960.HelperSource.WidthGuard src1809.bank 179701 2372 src1809.reserve := requestWidth (by decide)

def ends1809 : List ℕ := [2373, 2377]

theorem inside1809 : Research6966.TerminalBanks.inside src1809.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1809 : Cover (Rectangle src1809 7807) 2377 2372 ends1809 := rectangleCover (by decide +kernel)

def src181 : Request := ⟨⟨⟨691,962,212,6858⟩,10098434375680,23997864317⟩,6,2,1,303556,40⟩

theorem rank181 : P3_7_1.BankOK src181.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_212 6858


def ends181 : List ℕ := [2372, 2373, 2377]





theorem cover181 : Cover (Triangular src181) 2377 2372 ends181 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)









def src1811 : Request := ⟨⟨⟨1438,1996,442,530820⟩,90817910276096,444422784858⟩,85,2,1,257387,48⟩

theorem rank1811 : P3_7_1.BankOK src1811.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1438_1996_442 530820

theorem width1811 : Lower6960.HelperSource.WidthGuard src1811.bank 179701 2372 src1811.reserve := requestWidth (by decide)

def ends1811 : List ℕ := [2372, 2373, 2377]

theorem inside1811 : Research6966.TerminalBanks.inside src1811.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1811 : Cover (Rectangle src1811 4461) 2377 2372 ends1811 := rectangleCover (by decide +kernel)

def src1812 : Request := ⟨⟨⟨2312,3207,724,530820⟩,382338138112000,3001726552718⟩,150,2,1,257387,49⟩

theorem rank1812 : P3_7_1.BankOK src1812.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3207_724 530820

theorem width1812 : Lower6960.HelperSource.WidthGuard src1812.bank 179701 2372 src1812.reserve := requestWidth (by decide)

def ends1812 : List ℕ := [2372, 2373, 2377]

theorem inside1812 : Research6966.TerminalBanks.inside src1812.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1812 : Cover (Rectangle src1812 8457) 2377 2372 ends1812 := rectangleCover (by decide +kernel)

def src1813 : Request := ⟨⟨⟨2304,3204,706,530820⟩,372211941900288,2934736528158⟩,150,2,1,257387,50⟩

theorem rank1813 : P3_7_1.BankOK src1813.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2304_3204_706 530820

theorem width1813 : Lower6960.HelperSource.WidthGuard src1813.bank 179701 2372 src1813.reserve := requestWidth (by decide)

def ends1813 : List ℕ := [2372, 2373, 2377]

theorem inside1813 : Research6966.TerminalBanks.inside src1813.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1813 : Cover (Rectangle src1813 9161) 2377 2372 ends1813 := rectangleCover (by decide +kernel)

def src1814 : Request := ⟨⟨⟨2306,3202,704,530820⟩,372133088460800,2922386046475⟩,150,2,1,257387,51⟩

theorem rank1814 : P3_7_1.BankOK src1814.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2306_3202_704 530820

theorem width1814 : Lower6960.HelperSource.WidthGuard src1814.bank 179701 2372 src1814.reserve := requestWidth (by decide)

def ends1814 : List ℕ := [2372, 2373, 2377]

theorem inside1814 : Research6966.TerminalBanks.inside src1814.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1814 : Cover (Rectangle src1814 8457) 2377 2372 ends1814 := rectangleCover (by decide +kernel)

def src1815 : Request := ⟨⟨⟨2300,3204,702,530820⟩,369170633195520,2921790084349⟩,150,2,1,257191,52⟩

theorem rank1815 : P3_7_1.BankOK src1815.bank := by
  simpa only [src1815, _root_.Research6969.TerminalAuxBanks.bank26] using _root_.Research6969.PackedRanks.TerminalRanks24To27.rank26 530820

theorem width1815 : Lower6960.HelperSource.WidthGuard src1815.bank 179701 2372 src1815.reserve := requestWidth (by decide)

def ends1815 : List ℕ := [2372, 2377]

theorem inside1815 : Research6966.TerminalBanks.inside src1815.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1815 : Cover (Rectangle src1815 8457) 2377 2372 ends1815 := rectangleCover (by decide +kernel)

def src1816 : Request := ⟨⟨⟨2290,3180,702,530820⟩,365587167969280,2851915272809⟩,150,2,1,257387,53⟩

theorem rank1816 : P3_7_1.BankOK src1816.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2290_3180_702 530820

theorem width1816 : Lower6960.HelperSource.WidthGuard src1816.bank 179701 2372 src1816.reserve := requestWidth (by decide)

def ends1816 : List ℕ := [2372, 2373, 2377]

theorem inside1816 : Research6966.TerminalBanks.inside src1816.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1816 : Cover (Rectangle src1816 7807) 2377 2372 ends1816 := rectangleCover (by decide +kernel)

def src1817 : Request := ⟨⟨⟨2998,4168,894,530820⟩,802855484129280,8224830503778⟩,195,2,1,257387,54⟩

theorem rank1817 : P3_7_1.BankOK src1817.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2998_4168_894 530820

theorem width1817 : Lower6960.HelperSource.WidthGuard src1817.bank 179701 2372 src1817.reserve := requestWidth (by decide)

def ends1817 : List ℕ := [2372, 2373, 2377]

theorem inside1817 : Research6966.TerminalBanks.inside src1817.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1817 : Cover (Rectangle src1817 10751) 2377 2372 ends1817 := rectangleCover (by decide +kernel)









def src1819 : Request := ⟨⟨⟨2802,3901,882,530820⟩,683025421565952,6576375970149⟩,195,2,1,257191,56⟩

theorem rank1819 : P3_7_1.BankOK src1819.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2802_3901_882 530820

theorem width1819 : Lower6960.HelperSource.WidthGuard src1819.bank 179701 2372 src1819.reserve := requestWidth (by decide)

def ends1819 : List ℕ := [2372, 2373, 2377]

theorem inside1819 : Research6966.TerminalBanks.inside src1819.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1819 : Cover (Rectangle src1819 10751) 2377 2372 ends1819 := rectangleCover (by decide +kernel)

def src182 : Request := ⟨⟨⟨826,1151,260,8679⟩,17566568546304,50057971890⟩,10,2,1,303556,40⟩

theorem rank182 : P3_7_1.BankOK src182.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_260 8679


def ends182 : List ℕ := [2372, 2373, 2377]





theorem cover182 : Cover (Triangular src182) 2377 2372 ends182 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1820 : Request := ⟨⟨⟨2809,3901,855,530820⟩,670855447183360,6419382474065⟩,195,2,1,257387,57⟩

theorem rank1820 : P3_7_1.BankOK src1820.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3901_855 530820

theorem width1820 : Lower6960.HelperSource.WidthGuard src1820.bank 179701 2372 src1820.reserve := requestWidth (by decide)

def ends1820 : List ℕ := [2372, 2373, 2377]

theorem inside1820 : Research6966.TerminalBanks.inside src1820.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1820 : Cover (Rectangle src1820 11646) 2377 2372 ends1820 := rectangleCover (by decide +kernel)

def src1821 : Request := ⟨⟨⟨2800,3907,835,521881⟩,654158360739840,6333230515528⟩,21,3,1,385787,0⟩

theorem rank1821 : P3_7_1.BankOK src1821.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3907_835 521881

theorem width1821 : Lower6960.HelperSource.WidthGuard src1821.bank 179701 2372 src1821.reserve := requestWidth (by decide)

def ends1821 : List ℕ := [2372, 2373, 2377]

theorem inside1821 : Research6966.TerminalBanks.inside src1821.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1821 : Cover (Rectangle src1821 62519) 2377 2372 ends1821 := rectangleCover (by decide +kernel)

def src1822 : Request := ⟨⟨⟨2800,3907,835,525046⟩,654158360739840,6333230515528⟩,21,3,1,385787,1⟩

theorem rank1822 : P3_7_1.BankOK src1822.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3907_835 525046

theorem width1822 : Lower6960.HelperSource.WidthGuard src1822.bank 179701 2372 src1822.reserve := requestWidth (by decide)

def ends1822 : List ℕ := [2372, 2373, 2377]

theorem inside1822 : Research6966.TerminalBanks.inside src1822.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1822 : Cover (Rectangle src1822 57710) 2377 2372 ends1822 := rectangleCover (by decide +kernel)

def src1823 : Request := ⟨⟨⟨2623,3644,793,529939⟩,543481494241280,4861361182339⟩,21,3,1,385787,2⟩

theorem rank1823 : P3_7_1.BankOK src1823.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2623_3644_793 529939

theorem width1823 : Lower6960.HelperSource.WidthGuard src1823.bank 179701 2372 src1823.reserve := requestWidth (by decide)

def ends1823 : List ℕ := [2372, 2373, 2377]

theorem inside1823 : Research6966.TerminalBanks.inside src1823.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1823 : Cover (Rectangle src1823 53271) 2377 2372 ends1823 := rectangleCover (by decide +kernel)

def src1824 : Request := ⟨⟨⟨2965,4120,898,455656⟩,785894641238016,7951531802886⟩,21,3,1,386081,3⟩

theorem rank1824 : P3_7_1.BankOK src1824.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2965_4120_898 455656

theorem width1824 : Lower6960.HelperSource.WidthGuard src1824.bank 179701 2372 src1824.reserve := requestWidth (by decide)

def ends1824 : List ℕ := [2372, 2373, 2377]

theorem inside1824 : Research6966.TerminalBanks.inside src1824.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1824 : Cover (Rectangle src1824 45392) 2377 2372 ends1824 := rectangleCover (by decide +kernel)

def src1825 : Request := ⟨⟨⟨2965,4120,900,528770⟩,787225901793280,7965324963082⟩,22,3,1,386081,4⟩

theorem rank1825 : P3_7_1.BankOK src1825.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2965_4120_900 528770

theorem width1825 : Lower6960.HelperSource.WidthGuard src1825.bank 179701 2372 src1825.reserve := requestWidth (by decide)

def ends1825 : List ℕ := [2372, 2373, 2377]

theorem inside1825 : Research6966.TerminalBanks.inside src1825.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1825 : Cover (Rectangle src1825 41901) 2377 2372 ends1825 := rectangleCover (by decide +kernel)

def src1826 : Request := ⟨⟨⟨2612,3628,793,521695⟩,538395224047616,4792991160379⟩,21,3,1,385787,5⟩

theorem rank1826 : P3_7_1.BankOK src1826.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_793 521695

theorem width1826 : Lower6960.HelperSource.WidthGuard src1826.bank 179701 2372 src1826.reserve := requestWidth (by decide)

def ends1826 : List ℕ := [2372, 2373, 2377]

theorem inside1826 : Research6966.TerminalBanks.inside src1826.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1826 : Cover (Rectangle src1826 38678) 2377 2372 ends1826 := rectangleCover (by decide +kernel)

def src1827 : Request := ⟨⟨⟨2941,4102,896,530820⟩,770422526967808,7826642207395⟩,22,3,1,386081,6⟩

theorem rank1827 : P3_7_1.BankOK src1827.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2941_4102_896 530820

theorem width1827 : Lower6960.HelperSource.WidthGuard src1827.bank 179701 2372 src1827.reserve := requestWidth (by decide)

def ends1827 : List ℕ := [2372, 2373, 2377]

theorem inside1827 : Research6966.TerminalBanks.inside src1827.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1827 : Cover (Rectangle src1827 32957) 2377 2372 ends1827 := rectangleCover (by decide +kernel)

def src1828 : Request := ⟨⟨⟨2942,4102,896,530820⟩,771008974028800,7826642207395⟩,22,3,1,386081,7⟩

theorem rank1828 : P3_7_1.BankOK src1828.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2942_4102_896 530820

theorem width1828 : Lower6960.HelperSource.WidthGuard src1828.bank 179701 2372 src1828.reserve := requestWidth (by decide)

def ends1828 : List ℕ := [2372, 2373, 2377]

theorem inside1828 : Research6966.TerminalBanks.inside src1828.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1828 : Cover (Rectangle src1828 28082) 2377 2372 ends1828 := rectangleCover (by decide +kernel)

def src1829 : Request := ⟨⟨⟨2612,3628,793,496556⟩,538395224047616,4792991160379⟩,21,3,1,385787,8⟩

theorem rank1829 : P3_7_1.BankOK src1829.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_793 496556

theorem width1829 : Lower6960.HelperSource.WidthGuard src1829.bank 179701 2372 src1829.reserve := requestWidth (by decide)

def ends1829 : List ℕ := [2372, 2373, 2377]

theorem inside1829 : Research6966.TerminalBanks.inside src1829.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1829 : Cover (Rectangle src1829 23928) 2377 2372 ends1829 := rectangleCover (by decide +kernel)

def src183 : Request := ⟨⟨⟨1194,1658,368,13766⟩,52130505031680,212148065594⟩,20,2,1,303556,40⟩

theorem rank183 : P3_7_1.BankOK src183.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1194_1658_368 13766


def ends183 : List ℕ := [2372, 2373, 2377]





theorem cover183 : Cover (Triangular src183) 2377 2372 ends183 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1830 : Request := ⟨⟨⟨2612,3628,793,521863⟩,538395224047616,4792991160379⟩,21,3,1,385787,9⟩

theorem rank1830 : P3_7_1.BankOK src1830.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_793 521863

theorem width1830 : Lower6960.HelperSource.WidthGuard src1830.bank 179701 2372 src1830.reserve := requestWidth (by decide)

def ends1830 : List ℕ := [2372, 2373, 2377]

theorem inside1830 : Research6966.TerminalBanks.inside src1830.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1830 : Cover (Rectangle src1830 18821) 2377 2372 ends1830 := rectangleCover (by decide +kernel)

def src1831 : Request := ⟨⟨⟨2800,3891,854,530820⟩,665461916958720,6360758671782⟩,22,3,1,386081,10⟩

theorem rank1831 : P3_7_1.BankOK src1831.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3891_854 530820

theorem width1831 : Lower6960.HelperSource.WidthGuard src1831.bank 179701 2372 src1831.reserve := requestWidth (by decide)

def ends1831 : List ℕ := [2372, 2373, 2377]

theorem inside1831 : Research6966.TerminalBanks.inside src1831.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1831 : Cover (Rectangle src1831 13667) 2377 2372 ends1831 := rectangleCover (by decide +kernel)

def src1832 : Request := ⟨⟨⟨2590,3596,793,530820⟩,528298239328256,4658219016875⟩,22,3,1,386081,11⟩

theorem rank1832 : P3_7_1.BankOK src1832.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2590_3596_793 530820

theorem width1832 : Lower6960.HelperSource.WidthGuard src1832.bank 179701 2372 src1832.reserve := requestWidth (by decide)

def ends1832 : List ℕ := [2372, 2373, 2377]

theorem inside1832 : Research6966.TerminalBanks.inside src1832.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1832 : Cover (Rectangle src1832 9161) 2377 2372 ends1832 := rectangleCover (by decide +kernel)

def src1833 : Request := ⟨⟨⟨2806,3906,882,530820⟩,685213768744960,6603573924229⟩,32,3,1,385787,12⟩

theorem rank1833 : P3_7_1.BankOK src1833.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2806_3906_882 530820

theorem width1833 : Lower6960.HelperSource.WidthGuard src1833.bank 179701 2372 src1833.reserve := requestWidth (by decide)

def ends1833 : List ℕ := [2372, 2373, 2377]

theorem inside1833 : Research6966.TerminalBanks.inside src1833.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1833 : Cover (Rectangle src1833 8457) 2377 2372 ends1833 := rectangleCover (by decide +kernel)

def src1834 : Request := ⟨⟨⟨2304,3209,724,530820⟩,379378610995200,3007761756493⟩,32,3,1,385787,13⟩

theorem rank1834 : P3_7_1.BankOK src1834.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2304_3209_724 530820

theorem width1834 : Lower6960.HelperSource.WidthGuard src1834.bank 179701 2372 src1834.reserve := requestWidth (by decide)

def ends1834 : List ℕ := [2372, 2373, 2377]

theorem inside1834 : Research6966.TerminalBanks.inside src1834.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1834 : Cover (Rectangle src1834 6653) 2377 2372 ends1834 := rectangleCover (by decide +kernel)

def src1835 : Request := ⟨⟨⟨2604,3627,819,530820⟩,547948674416640,4910333421859⟩,45,3,1,385787,14⟩

theorem rank1835 : P3_7_1.BankOK src1835.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3627_819 530820

theorem width1835 : Lower6960.HelperSource.WidthGuard src1835.bank 179701 2372 src1835.reserve := requestWidth (by decide)

def ends1835 : List ℕ := [2373, 2377]

theorem inside1835 : Research6966.TerminalBanks.inside src1835.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1835 : Cover (Rectangle src1835 7207) 2377 2372 ends1835 := rectangleCover (by decide +kernel)

def src1836 : Request := ⟨⟨⟨2303,3208,724,530820⟩,379009525350400,3004743122568⟩,45,3,1,385787,15⟩

theorem rank1836 : P3_7_1.BankOK src1836.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2303_3208_724 530820

theorem width1836 : Lower6960.HelperSource.WidthGuard src1836.bank 179701 2372 src1836.reserve := requestWidth (by decide)

def ends1836 : List ℕ := [2373, 2377]

theorem inside1836 : Research6966.TerminalBanks.inside src1836.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1836 : Cover (Rectangle src1836 6142) 2377 2372 ends1836 := rectangleCover (by decide +kernel)

def src1837 : Request := ⟨⟨⟨2801,3905,882,530820⟩,682478913454080,6598128215989⟩,63,3,1,385787,16⟩

theorem rank1837 : P3_7_1.BankOK src1837.bank := 
  _root_.Research6970.Height2313.Physical.bank_2801_3905_882 530820

theorem width1837 : Lower6960.HelperSource.WidthGuard src1837.bank 179701 2372 src1837.reserve := requestWidth (by decide)

def ends1837 : List ℕ := [2372, 2373, 2377]

theorem inside1837 : Research6966.TerminalBanks.inside src1837.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1837 : Cover (Rectangle src1837 7207) 2377 2372 ends1837 := rectangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources31

section Pack_R6970Height2313CommonSources32

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1838 : Request := ⟨⟨⟨2600,3614,793,530820⟩,532875289296896,4733706489374⟩,63,3,1,386081,17⟩

theorem rank1838 : P3_7_1.BankOK src1838.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3614_793 530820

theorem width1838 : Lower6960.HelperSource.WidthGuard src1838.bank 179701 2372 src1838.reserve := requestWidth (by decide)

def ends1838 : List ℕ := [2372, 2373, 2377]

theorem inside1838 : Research6966.TerminalBanks.inside src1838.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1838 : Cover (Rectangle src1838 6653) 2377 2372 ends1838 := rectangleCover (by decide +kernel)

def src1839 : Request := ⟨⟨⟨2303,3207,724,530820⟩,379009525350400,3001726552718⟩,63,3,1,385787,18⟩

theorem rank1839 : P3_7_1.BankOK src1839.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2303_3207_724 530820

theorem width1839 : Lower6960.HelperSource.WidthGuard src1839.bank 179701 2372 src1839.reserve := requestWidth (by decide)

def ends1839 : List ℕ := [2372, 2373, 2377]

theorem inside1839 : Research6966.TerminalBanks.inside src1839.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1839 : Cover (Rectangle src1839 6142) 2377 2372 ends1839 := rectangleCover (by decide +kernel)

def src184 : Request := ⟨⟨⟨2605,3627,798,25043⟩,537733229182976,4812227595495⟩,50,2,1,303556,40⟩

theorem rank184 : P3_7_1.BankOK src184.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3627_798 25043


def ends184 : List ℕ := [2372, 2373, 2377]





theorem cover184 : Cover (Triangular src184) 2377 2372 ends184 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1840 : Request := ⟨⟨⟨2800,3905,882,530820⟩,681932636815360,6598128215989⟩,85,3,1,385787,19⟩

theorem rank1840 : P3_7_1.BankOK src1840.bank := by
  simpa only [src1840, _root_.Research6969.TerminalAuxBanks.bank67] using _root_.Research6969.PackedRanks.TerminalRanks64To67.rank67 530820

theorem width1840 : Lower6960.HelperSource.WidthGuard src1840.bank 179701 2372 src1840.reserve := requestWidth (by decide)

def ends1840 : List ℕ := [2373, 2377]

theorem inside1840 : Research6966.TerminalBanks.inside src1840.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1840 : Cover (Rectangle src1840 7807) 2377 2372 ends1840 := rectangleCover (by decide +kernel)

def src1841 : Request := ⟨⟨⟨2607,3625,819,530820⟩,549365140684800,4901614794409⟩,85,3,1,385787,20⟩

theorem rank1841 : P3_7_1.BankOK src1841.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3625_819 530820

theorem width1841 : Lower6960.HelperSource.WidthGuard src1841.bank 179701 2372 src1841.reserve := requestWidth (by decide)

def ends1841 : List ℕ := [2372, 2373, 2377]

theorem inside1841 : Research6966.TerminalBanks.inside src1841.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1841 : Cover (Rectangle src1841 7207) 2377 2372 ends1841 := rectangleCover (by decide +kernel)

def src1842 : Request := ⟨⟨⟨2600,3625,793,530820⟩,532875289296896,4780245027563⟩,85,3,1,385787,21⟩

theorem rank1842 : P3_7_1.BankOK src1842.bank := by
  simpa only [src1842, _root_.Research6969.TerminalAuxBanks.bank46] using _root_.Research6969.PackedRanks.TerminalRanks44To47.rank46 530820

theorem width1842 : Lower6960.HelperSource.WidthGuard src1842.bank 179701 2372 src1842.reserve := requestWidth (by decide)

def ends1842 : List ℕ := [2377]

theorem inside1842 : Research6966.TerminalBanks.inside src1842.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover1842 : Cover (Rectangle src1842 7207) 2377 2372 ends1842 := rectangleCover (by decide +kernel)

def src1843 : Request := ⟨⟨⟨2308,3207,724,530820⟩,380856854118400,3001726552718⟩,85,3,1,385787,22⟩

theorem rank1843 : P3_7_1.BankOK src1843.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2308_3207_724 530820

theorem width1843 : Lower6960.HelperSource.WidthGuard src1843.bank 179701 2372 src1843.reserve := requestWidth (by decide)

def ends1843 : List ℕ := [2372, 2373, 2377]

theorem inside1843 : Research6966.TerminalBanks.inside src1843.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1843 : Cover (Rectangle src1843 7207) 2377 2372 ends1843 := rectangleCover (by decide +kernel)

def src1844 : Request := ⟨⟨⟨2305,3207,702,530820⟩,370969276579840,2930605494152⟩,85,3,1,385787,23⟩

theorem rank1844 : P3_7_1.BankOK src1844.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3207_702 530820

theorem width1844 : Lower6960.HelperSource.WidthGuard src1844.bank 179701 2372 src1844.reserve := requestWidth (by decide)

def ends1844 : List ℕ := [2372, 2373, 2377]

theorem inside1844 : Research6966.TerminalBanks.inside src1844.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1844 : Cover (Rectangle src1844 6653) 2377 2372 ends1844 := rectangleCover (by decide +kernel)

def src1845 : Request := ⟨⟨⟨2805,3903,882,530820⟩,684666334740480,6587245977411⟩,115,3,1,385787,24⟩

theorem rank1845 : P3_7_1.BankOK src1845.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2805_3903_882 530820

theorem width1845 : Lower6960.HelperSource.WidthGuard src1845.bank 179701 2372 src1845.reserve := requestWidth (by decide)

def ends1845 : List ℕ := [2372, 2373, 2377]

theorem inside1845 : Research6966.TerminalBanks.inside src1845.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1845 : Cover (Rectangle src1845 9161) 2377 2372 ends1845 := rectangleCover (by decide +kernel)

def src1846 : Request := ⟨⟨⟨2803,3903,854,530820⟩,667058865438720,6424126719762⟩,115,3,1,385787,25⟩

theorem rank1846 : P3_7_1.BankOK src1846.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2803_3903_854 530820

theorem width1846 : Lower6960.HelperSource.WidthGuard src1846.bank 179701 2372 src1846.reserve := requestWidth (by decide)

def ends1846 : List ℕ := [2372, 2373, 2377]

theorem inside1846 : Research6966.TerminalBanks.inside src1846.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1846 : Cover (Rectangle src1846 8457) 2377 2372 ends1846 := rectangleCover (by decide +kernel)

def src1847 : Request := ⟨⟨⟨2613,3624,819,530820⟩,552203877089280,4897259437389⟩,115,3,1,385787,26⟩

theorem rank1847 : P3_7_1.BankOK src1847.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2613_3624_819 530820

theorem width1847 : Lower6960.HelperSource.WidthGuard src1847.bank 179701 2372 src1847.reserve := requestWidth (by decide)

def ends1847 : List ℕ := [2372, 2373, 2377]

theorem inside1847 : Research6966.TerminalBanks.inside src1847.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1847 : Cover (Rectangle src1847 8457) 2377 2372 ends1847 := rectangleCover (by decide +kernel)

def src1848 : Request := ⟨⟨⟨2603,3624,793,530820⟩,534252463063040,4776001446129⟩,115,3,1,385787,27⟩

theorem rank1848 : P3_7_1.BankOK src1848.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3624_793 530820

theorem width1848 : Lower6960.HelperSource.WidthGuard src1848.bank 179701 2372 src1848.reserve := requestWidth (by decide)

def ends1848 : List ℕ := [2372, 2373, 2377]

theorem inside1848 : Research6966.TerminalBanks.inside src1848.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1848 : Cover (Rectangle src1848 8457) 2377 2372 ends1848 := rectangleCover (by decide +kernel)

def src1849 : Request := ⟨⟨⟨2593,3600,793,530820⟩,529669168824320,4674922694213⟩,115,3,1,386081,28⟩

theorem rank1849 : P3_7_1.BankOK src1849.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2593_3600_793 530820

theorem width1849 : Lower6960.HelperSource.WidthGuard src1849.bank 179701 2372 src1849.reserve := requestWidth (by decide)

def ends1849 : List ℕ := [2373, 2377]

theorem inside1849 : Research6966.TerminalBanks.inside src1849.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1849 : Cover (Rectangle src1849 7207) 2377 2372 ends1849 := rectangleCover (by decide +kernel)

def src185 : Request := ⟨⟨⟨4820,6695,1512,50764⟩,3465298803425280,56953438854149⟩,110,2,1,303556,40⟩

theorem rank185 : P3_7_1.BankOK src185.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4820_6695_1512 50764


def ends185 : List ℕ := [2372, 2377]



theorem cover185 : Cover (Triangular src185) 2377 2372 ends185 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)








def src1851 : Request := ⟨⟨⟨2600,3616,775,530820⟩,523640687820800,4658023494993⟩,115,3,1,386081,30⟩

theorem rank1851 : P3_7_1.BankOK src1851.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3616_775 530820

theorem width1851 : Lower6960.HelperSource.WidthGuard src1851.bank 179701 2372 src1851.reserve := requestWidth (by decide)

def ends1851 : List ℕ := [2372, 2373, 2377]

theorem inside1851 : Research6966.TerminalBanks.inside src1851.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1851 : Cover (Rectangle src1851 7207) 2377 2372 ends1851 := rectangleCover (by decide +kernel)

def src1852 : Request := ⟨⟨⟨2301,3206,724,530820⟩,378271924224000,2998712046218⟩,115,3,1,385787,31⟩

theorem rank1852 : P3_7_1.BankOK src1852.bank := 
  _root_.Research6970.Height2313.Physical.bank_2301_3206_724 530820

theorem width1852 : Lower6960.HelperSource.WidthGuard src1852.bank 179701 2372 src1852.reserve := requestWidth (by decide)

def ends1852 : List ℕ := [2373, 2377]

theorem inside1852 : Research6966.TerminalBanks.inside src1852.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1852 : Cover (Rectangle src1852 7807) 2377 2372 ends1852 := rectangleCover (by decide +kernel)

def src1853 : Request := ⟨⟨⟨2308,3206,710,504934⟩,375265883848704,2953586856669⟩,116,3,1,385787,32⟩

theorem rank1853 : P3_7_1.BankOK src1853.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2308_3206_710 504934

theorem width1853 : Lower6960.HelperSource.WidthGuard src1853.bank 179701 2372 src1853.reserve := requestWidth (by decide)

def ends1853 : List ℕ := [2372, 2373, 2377]

theorem inside1853 : Research6966.TerminalBanks.inside src1853.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1853 : Cover (Rectangle src1853 7207) 2377 2372 ends1853 := rectangleCover (by decide +kernel)

def src1854 : Request := ⟨⟨⟨2809,3902,882,530820⟩,686857459597312,6581809445307⟩,150,3,1,385787,33⟩

theorem rank1854 : P3_7_1.BankOK src1854.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3902_882 530820

theorem width1854 : Lower6960.HelperSource.WidthGuard src1854.bank 179701 2372 src1854.reserve := requestWidth (by decide)

def ends1854 : List ℕ := [2372, 2373, 2377]

theorem inside1854 : Research6966.TerminalBanks.inside src1854.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1854 : Cover (Rectangle src1854 9924) 2377 2372 ends1854 := rectangleCover (by decide +kernel)

def src1855 : Request := ⟨⟨⟨2809,3902,857,530820⟩,672047850586112,6436378078562⟩,150,3,1,386081,34⟩

theorem rank1855 : P3_7_1.BankOK src1855.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3902_857 530820

theorem width1855 : Lower6960.HelperSource.WidthGuard src1855.bank 179701 2372 src1855.reserve := requestWidth (by decide)

def ends1855 : List ℕ := [2372, 2373, 2377]

theorem inside1855 : Research6966.TerminalBanks.inside src1855.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1855 : Cover (Rectangle src1855 9924) 2377 2372 ends1855 := rectangleCover (by decide +kernel)

def src1856 : Request := ⟨⟨⟨2801,3902,854,530820⟩,665994008985600,6418829718882⟩,150,3,1,385787,35⟩

theorem rank1856 : P3_7_1.BankOK src1856.bank := 
  _root_.Research6970.Height2313.Physical.bank_2801_3902_854 530820

theorem width1856 : Lower6960.HelperSource.WidthGuard src1856.bank 179701 2372 src1856.reserve := requestWidth (by decide)

def ends1856 : List ℕ := [2372, 2373, 2377]

theorem inside1856 : Research6966.TerminalBanks.inside src1856.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1856 : Cover (Rectangle src1856 9161) 2377 2372 ends1856 := rectangleCover (by decide +kernel)

def src1857 : Request := ⟨⟨⟨2804,3902,854,530820⟩,667591629864960,6418829718882⟩,150,3,1,385787,36⟩

theorem rank1857 : P3_7_1.BankOK src1857.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2804_3902_854 530820

theorem width1857 : Lower6960.HelperSource.WidthGuard src1857.bank 179701 2372 src1857.reserve := requestWidth (by decide)

def ends1857 : List ℕ := [2372, 2373, 2377]

theorem inside1857 : Research6966.TerminalBanks.inside src1857.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1857 : Cover (Rectangle src1857 8457) 2377 2372 ends1857 := rectangleCover (by decide +kernel)

def src1858 : Request := ⟨⟨⟨2790,3878,834,530820⟩,648354204221440,6177455542647⟩,150,3,1,386081,37⟩

theorem rank1858 : P3_7_1.BankOK src1858.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2790_3878_834 530820

theorem width1858 : Lower6960.HelperSource.WidthGuard src1858.bank 179701 2372 src1858.reserve := requestWidth (by decide)

def ends1858 : List ℕ := [2373, 2377]

theorem inside1858 : Research6966.TerminalBanks.inside src1858.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1858 : Cover (Rectangle src1858 9161) 2377 2372 ends1858 := rectangleCover (by decide +kernel)

def src1859 : Request := ⟨⟨⟨2601,3623,819,530820⟩,546534142771200,4892906717079⟩,150,3,1,385787,38⟩

theorem rank1859 : P3_7_1.BankOK src1859.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3623_819 530820

theorem width1859 : Lower6960.HelperSource.WidthGuard src1859.bank 179701 2372 src1859.reserve := requestWidth (by decide)

def ends1859 : List ℕ := [2372, 2373, 2377]

theorem inside1859 : Research6966.TerminalBanks.inside src1859.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1859 : Cover (Rectangle src1859 9161) 2377 2372 ends1859 := rectangleCover (by decide +kernel)

def src186 : Request := ⟨⟨⟨10045,13948,3086,117355⟩,30857543399768064,1055246105378606⟩,245,2,1,303556,40⟩

theorem rank186 : P3_7_1.BankOK src186.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10045_13948_3086 117355


def ends186 : List ℕ := [2372, 2373, 2377]




theorem cover186 : Cover (Triangular src186) 2377 2372 ends186 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1860 : Request := ⟨⟨⟨2603,3615,793,530820⟩,534252463063040,4737924472248⟩,150,3,1,386081,39⟩

theorem rank1860 : P3_7_1.BankOK src1860.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3615_793 530820

theorem width1860 : Lower6960.HelperSource.WidthGuard src1860.bank 179701 2372 src1860.reserve := requestWidth (by decide)

def ends1860 : List ℕ := [2372, 2373, 2377]

theorem inside1860 : Research6966.TerminalBanks.inside src1860.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1860 : Cover (Rectangle src1860 9161) 2377 2372 ends1860 := rectangleCover (by decide +kernel)














































def src190 : Request := ⟨⟨⟨2311,3207,722,24246⟩,381169062379520,2995291656973⟩,63,2,1,303746,47⟩

theorem rank190 : P3_7_1.BankOK src190.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2311_3207_722 24246

theorem width190 : Lower6960.HelperSource.WidthGuard src190.bank 179701 2372 src190.reserve := requestWidth (by decide)

def ends190 : List ℕ := [2372, 2373, 2377]

theorem inside190 : Research6966.TerminalBanks.inside src190.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover190 : Cover (Triangular src190) 2377 2372 ends190 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources32

section Pack_R6970Height2313CommonSources33

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src191 : Request := ⟨⟨⟨2265,3143,702,23659⟩,356709130567680,2746433306696⟩,63,2,1,303746,48⟩

theorem rank191 : P3_7_1.BankOK src191.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2265_3143_702 23659

theorem width191 : Lower6960.HelperSource.WidthGuard src191.bank 179701 2372 src191.reserve := requestWidth (by decide)

def ends191 : List ℕ := [2372, 2373, 2377]

theorem inside191 : Research6966.TerminalBanks.inside src191.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover191 : Cover (Triangular src191) 2377 2372 ends191 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src193 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,2,1,303790,39⟩

theorem rank193 : P3_7_1.BankOK src193.bank := by
  simpa only [src193, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 4817


def ends193 : List ℕ := [2377]



theorem cover193 : Cover (Triangular src193) 2377 2372 ends193 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src194 : Request := ⟨⟨⟨561,781,176,4817⟩,5504262995968,10627925923⟩,1,2,1,303790,39⟩

theorem rank194 : P3_7_1.BankOK src194.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_781_176 4817


def ends194 : List ℕ := [2372, 2377]




theorem cover194 : Cover (Triangular src194) 2377 2372 ends194 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src195 : Request := ⟨⟨⟨561,781,172,5419⟩,5409683537920,10440670587⟩,2,2,1,303790,39⟩

theorem rank195 : P3_7_1.BankOK src195.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_781_172 5419


def ends195 : List ℕ := [2372, 2377]




theorem cover195 : Cover (Triangular src195) 2377 2372 ends195 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src196 : Request := ⟨⟨⟨557,773,172,6084⟩,5323788910592,10100663999⟩,3,2,1,303790,39⟩

theorem rank196 : P3_7_1.BankOK src196.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_557_773_172 6084


def ends196 : List ℕ := [2372, 2373, 2377]





theorem cover196 : Cover (Triangular src196) 2377 2372 ends196 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src197 : Request := ⟨⟨⟨690,958,212,6086⟩,10065769922560,23678394421⟩,4,2,1,303790,39⟩

theorem rank197 : P3_7_1.BankOK src197.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_690_958_212 6086


def ends197 : List ℕ := [2372, 2373, 2377]





theorem cover197 : Cover (Triangular src197) 2377 2372 ends197 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src198 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,6,2,1,303790,39⟩

theorem rank198 : P3_7_1.BankOK src198.bank := by
  simpa only [src198, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 7715


def ends198 : List ℕ := [2373, 2377]




theorem cover198 : Cover (Triangular src198) 2377 2372 ends198 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src199 : Request := ⟨⟨⟨828,1151,260,9763⟩,17662013865984,50057971890⟩,10,2,1,303790,39⟩

theorem rank199 : P3_7_1.BankOK src199.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_828_1151_260 9763


def ends199 : List ℕ := [2372, 2373, 2377]





theorem cover199 : Cover (Triangular src199) 2377 2372 ends199 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src2 : Request := ⟨⟨⟨2314,3209,724,22209⟩,383079920435200,3007761756493⟩,15,1,1,128595,33⟩

theorem rank2 : P3_7_1.BankOK src2.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2314_3209_724 22209

theorem width2 : Lower6960.HelperSource.WidthGuard src2.bank 179701 2372 src2.reserve := requestWidth (by decide)

def ends2 : List ℕ := [2372, 2377]

theorem inside2 : Research6966.TerminalBanks.inside src2.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover2 : Cover (Triangular src2) 2377 2372 ends2 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src20 : Request := ⟨⟨⟨2805,3896,852,118148⟩,666934584279040,6375459527244⟩,325,1,1,128595,2049⟩

theorem rank20 : P3_7_1.BankOK src20.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2805_3896_852 118148

theorem width20 : Lower6960.HelperSource.WidthGuard src20.bank 179701 2372 src20.reserve := requestWidth (by decide)

def ends20 : List ℕ := [2372, 2373, 2377]

theorem inside20 : Research6966.TerminalBanks.inside src20.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover20 : Cover (Triangular src20) 2377 2372 ends20 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src200 : Request := ⟨⟨⟨1454,2022,445,17590⟩,93574192168960,465769321795⟩,25,2,1,303790,39⟩

theorem rank200 : P3_7_1.BankOK src200.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2022_445 17590


def ends200 : List ℕ := [2372, 2373, 2377]





theorem cover200 : Cover (Triangular src200) 2377 2372 ends200 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src201 : Request := ⟨⟨⟨2105,2929,662,22261⟩,289553542021120,2090961110089⟩,40,2,1,303790,39⟩

theorem rank201 : P3_7_1.BankOK src201.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2929_662 22261


def ends201 : List ℕ := [2372, 2373, 2377]





theorem cover201 : Cover (Triangular src201) 2377 2372 ends201 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src202 : Request := ⟨⟨⟨3950,5494,1213,44645⟩,1877062482395136,25383464767379⟩,85,2,1,303790,39⟩

theorem rank202 : P3_7_1.BankOK src202.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3950_5494_1213 44645


def ends202 : List ℕ := [2372, 2373, 2377]




theorem cover202 : Cover (Triangular src202) 2377 2372 ends202 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src203 : Request := ⟨⟨⟨8338,11577,2564,91769⟩,17662430167695360,501284470461675⟩,190,2,1,303790,39⟩

theorem rank203 : P3_7_1.BankOK src203.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8338_11577_2564 91769


def ends203 : List ℕ := [2372, 2373, 2377]




theorem cover203 : Cover (Triangular src203) 2377 2372 ends203 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src204 : Request := ⟨⟨⟨469,651,144,4798⟩,3169461207040,5068091922⟩,0,2,1,304018,38⟩

theorem rank204 : P3_7_1.BankOK src204.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_469_651_144 4798


def ends204 : List ℕ := [2372, 2373, 2377]





theorem cover204 : Cover (Triangular src204) 2377 2372 ends204 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src205 : Request := ⟨⟨⟨560,779,169,5407⟩,5316921262080,10214741280⟩,1,2,1,304018,38⟩

theorem rank205 : P3_7_1.BankOK src205.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_560_779_169 5407


def ends205 : List ℕ := [2372, 2373, 2377]





theorem cover205 : Cover (Triangular src205) 2377 2372 ends205 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src206 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,2,2,1,304018,38⟩

theorem rank206 : P3_7_1.BankOK src206.bank := by
  simpa only [src206, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 6096


def ends206 : List ℕ := [2377]



theorem cover206 : Cover (Triangular src206) 2377 2372 ends206 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src207 : Request := ⟨⟨⟨690,962,212,6096⟩,10065769922560,23997864317⟩,3,2,1,304018,38⟩

theorem rank207 : P3_7_1.BankOK src207.bank := by
  simpa only [src207, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 6096


def ends207 : List ℕ := [2372, 2373, 2377]





theorem cover207 : Cover (Triangular src207) 2377 2372 ends207 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src208 : Request := ⟨⟨⟨684,954,208,6845⟩,9729817968640,23019418180⟩,4,2,1,304018,38⟩

theorem rank208 : P3_7_1.BankOK src208.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_684_954_208 6845


def ends208 : List ℕ := [2372, 2373, 2377]





theorem cover208 : Cover (Triangular src208) 2377 2372 ends208 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src209 : Request := ⟨⟨⟨692,962,214,8755⟩,10203306393600,24173060093⟩,6,2,1,304018,38⟩

theorem rank209 : P3_7_1.BankOK src209.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_692_962_214 8755


def ends209 : List ℕ := [2372, 2373, 2377]





theorem cover209 : Cover (Triangular src209) 2377 2372 ends209 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src21 : Request := ⟨⟨⟨1000,1391,304,58418⟩,30330999275520,103947228761⟩,115,1,1,128595,4097⟩

theorem rank21 : P3_7_1.BankOK src21.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_304 58418

theorem width21 : Lower6960.HelperSource.WidthGuard src21.bank 179701 2372 src21.reserve := requestWidth (by decide)

def ends21 : List ℕ := [2372, 2373, 2377]





theorem cover21 : Cover (Triangular src21) 2377 2372 ends21 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src210 : Request := ⟨⟨⟨828,1150,253,8676⟩,17301502689280,48873782027⟩,8,2,1,304018,38⟩

theorem rank210 : P3_7_1.BankOK src210.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_828_1150_253 8676


def ends210 : List ℕ := [2372, 2373, 2377]





theorem cover210 : Cover (Triangular src210) 2377 2372 ends210 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src211 : Request := ⟨⟨⟨1203,1674,368,12355⟩,53014143959040,218807905514⟩,16,2,1,304018,38⟩

theorem rank211 : P3_7_1.BankOK src211.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_368 12355


def ends211 : List ℕ := [2372, 2373, 2377]





theorem cover211 : Cover (Triangular src211) 2377 2372 ends211 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src212 : Request := ⟨⟨⟨1752,2441,551,15636⟩,167023156920320,1008217465165⟩,25,2,1,304018,38⟩

theorem rank212 : P3_7_1.BankOK src212.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2441_551 15636


def ends212 : List ℕ := [2373, 2377]




theorem cover212 : Cover (Triangular src212) 2377 2372 ends212 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src213 : Request := ⟨⟨⟨2611,3627,819,28173⟩,551256771788800,4910333421859⟩,50,2,1,304018,38⟩

theorem rank213 : P3_7_1.BankOK src213.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2611_3627_819 28173


def ends213 : List ℕ := [2372, 2373, 2377]





theorem cover213 : Cover (Triangular src213) 2377 2372 ends213 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src214 : Request := ⟨⟨⟨6887,9561,2118,72545⟩,9954899935625216,233269354849936⟩,145,2,1,304018,38⟩

theorem rank214 : P3_7_1.BankOK src214.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6887_9561_2118 72545


def ends214 : List ℕ := [2372, 2373, 2377]




theorem cover214 : Cover (Triangular src214) 2377 2372 ends214 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src215 : Request := ⟨⟨⟨2803,3904,854,75039⟩,667058865438720,6429426693477⟩,15,2,1,304030,23⟩

theorem rank215 : P3_7_1.BankOK src215.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2803_3904_854 75039

theorem width215 : Lower6960.HelperSource.WidthGuard src215.bank 179701 2372 src215.reserve := requestWidth (by decide)

def ends215 : List ℕ := [2372, 2373, 2377]

theorem inside215 : Research6966.TerminalBanks.inside src215.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover215 : Cover (Triangular src215) 2377 2372 ends215 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src216 : Request := ⟨⟨⟨3000,4184,900,176076⟩,808165480857600,8370437628682⟩,20,2,1,304030,23⟩

theorem rank216 : P3_7_1.BankOK src216.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3000_4184_900 176076

theorem width216 : Lower6960.HelperSource.WidthGuard src216.bank 179701 2372 src216.reserve := requestWidth (by decide)

def ends216 : List ℕ := [2372, 2373, 2377]

theorem inside216 : Research6966.TerminalBanks.inside src216.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover216 : Cover (Triangular src216) 2377 2372 ends216 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src218 : Request := ⟨⟨⟨2989,4168,900,158252⟩,801553292984320,8267876438282⟩,21,2,1,304030,24⟩

theorem rank218 : P3_7_1.BankOK src218.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2989_4168_900 158252

theorem width218 : Lower6960.HelperSource.WidthGuard src218.bank 179701 2372 src218.reserve := requestWidth (by decide)

def ends218 : List ℕ := [2372, 2373, 2377]

theorem inside218 : Research6966.TerminalBanks.inside src218.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover218 : Cover (Triangular src218) 2377 2372 ends218 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src219 : Request := ⟨⟨⟨472,655,145,5426⟩,3231793283072,5196592961⟩,0,2,1,304240,37⟩

theorem rank219 : P3_7_1.BankOK src219.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_472_655_145 5426


def ends219 : List ℕ := [2372, 2373, 2377]





theorem cover219 : Cover (Triangular src219) 2377 2372 ends219 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources33

section Pack_R6970Height2313CommonSources41

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src421 : Request := ⟨⟨⟨4811,6710,1445,832876⟩,3334049849933824,55376741286063⟩,40,2,1,307109,20⟩

theorem rank421 : P3_7_1.BankOK src421.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4811_6710_1445 832876


def ends421 : List ℕ := [2372, 2373, 2377]




theorem cover421 : Cover (Triangular src421) 2377 2372 ends421 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src422 : Request := ⟨⟨⟨6874,9581,2077,202138⟩,9766584394186752,231294349662262⟩,40,2,1,307109,20⟩

theorem rank422 : P3_7_1.BankOK src422.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6874_9581_2077 202138


def ends422 : List ℕ := [2372, 2373, 2377]




theorem cover422 : Cover (Triangular src422) 2377 2372 ends422 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src423 : Request := ⟨⟨⟨7040,9820,2118,2045341⟩,10456759507091456,254233369236069⟩,65,2,1,307109,20⟩

theorem rank423 : P3_7_1.BankOK src423.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7040_9820_2118 2045341


def ends423 : List ℕ := [2372, 2373, 2377]




theorem cover423 : Cover (Triangular src423) 2377 2372 ends423 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src424 : Request := ⟨⟨⟨10008,13955,3010,314542⟩,30028351888687104,1036603432174989⟩,65,2,1,307109,20⟩

theorem rank424 : P3_7_1.BankOK src424.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10008_13955_3010 314542


def ends424 : List ℕ := [2372, 2373, 2377]




theorem cover424 : Cover (Triangular src424) 2377 2372 ends424 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src425 : Request := ⟨⟨⟨2950,4109,900,70269⟩,778340368384000,7897067162757⟩,16,2,1,307152,23⟩

theorem rank425 : P3_7_1.BankOK src425.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2950_4109_900 70269

theorem width425 : Lower6960.HelperSource.WidthGuard src425.bank 179701 2372 src425.reserve := requestWidth (by decide)

def ends425 : List ℕ := [2372, 2373, 2377]

theorem inside425 : Research6966.TerminalBanks.inside src425.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover425 : Cover (Triangular src425) 2377 2372 ends425 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)





































def src43 : Request := ⟨⟨⟨2615,3627,819,31694⟩,553151842222080,4910333421859⟩,32,2,1,257191,33⟩

theorem rank43 : P3_7_1.BankOK src43.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2615_3627_819 31694

theorem width43 : Lower6960.HelperSource.WidthGuard src43.bank 179701 2372 src43.reserve := requestWidth (by decide)

def ends43 : List ℕ := [2373, 2377]

theorem inside43 : Research6966.TerminalBanks.inside src43.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover43 : Cover (Triangular src43) 2377 2372 ends43 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)




























def src433 : Request := ⟨⟨⟨1451,2023,436,49432⟩,91708090482688,459151377566⟩,0,2,1,307225,19⟩

theorem rank433 : P3_7_1.BankOK src433.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2023_436 49432


def ends433 : List ℕ := [2372, 2373, 2377]





theorem cover433 : Cover (Triangular src433) 2377 2372 ends433 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src434 : Request := ⟨⟨⟨1741,2426,527,50769⟩,159218359336960,954787561062⟩,1,2,1,307225,19⟩

theorem rank434 : P3_7_1.BankOK src434.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1741_2426_527 50769


def ends434 : List ℕ := [2372, 2373, 2377]





theorem cover434 : Cover (Triangular src434) 2377 2372 ends434 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src435 : Request := ⟨⟨⟨2102,2930,632,60291⟩,278652894052352,2019119590628⟩,3,2,1,307225,19⟩

theorem rank435 : P3_7_1.BankOK src435.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2102_2930_632 60291


def ends435 : List ℕ := [2372, 2373, 2377]





theorem cover435 : Cover (Triangular src435) 2377 2372 ends435 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src436 : Request := ⟨⟨⟨2101,2929,633,65843⟩,278691788095488,2019390978963⟩,4,2,1,307225,19⟩

theorem rank436 : P3_7_1.BankOK src436.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2101_2929_633 65843


def ends436 : List ℕ := [2372, 2373, 2377]





theorem cover436 : Cover (Triangular src436) 2377 2372 ends436 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src437 : Request := ⟨⟨⟨2602,3628,783,85750⟩,528664175312896,4745819470168⟩,8,2,1,307225,19⟩

theorem rank437 : P3_7_1.BankOK src437.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 85750


def ends437 : List ℕ := [2372, 2373, 2377]





theorem cover437 : Cover (Triangular src437) 2377 2372 ends437 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src438 : Request := ⟨⟨⟨3202,4465,963,111578⟩,984425340338176,10877088344236⟩,13,2,1,307225,19⟩

theorem rank438 : P3_7_1.BankOK src438.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4465_963 111578


def ends438 : List ℕ := [2372, 2373, 2377]




theorem cover438 : Cover (Triangular src438) 2377 2372 ends438 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src439 : Request := ⟨⟨⟨5705,7954,1716,204012⟩,5564742610714624,109473260530676⟩,32,2,1,307225,19⟩

theorem rank439 : P3_7_1.BankOK src439.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5705_7954_1716 204012


def ends439 : List ℕ := [2372, 2373, 2377]




theorem cover439 : Cover (Triangular src439) 2377 2372 ends439 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src44 : Request := ⟨⟨⟨2816,3906,882,28077⟩,690700839813120,6603573924229⟩,32,2,1,257191,33⟩

theorem rank44 : P3_7_1.BankOK src44.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3906_882 28077

theorem width44 : Lower6960.HelperSource.WidthGuard src44.bank 179701 2372 src44.reserve := requestWidth (by decide)

def ends44 : List ℕ := [2372, 2377]

theorem inside44 : Research6966.TerminalBanks.inside src44.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover44 : Cover (Triangular src44) 2377 2372 ends44 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src440 : Request := ⟨⟨⟨7040,9820,2118,2469358⟩,10456759507091456,254233369236069⟩,65,2,1,307225,19⟩

theorem rank440 : P3_7_1.BankOK src440.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7040_9820_2118 2469358


def ends440 : List ℕ := [2372, 2373, 2377]




theorem cover440 : Cover (Triangular src440) 2377 2372 ends440 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src441 : Request := ⟨⟨⟨8289,11558,2498,517209⟩,17088464500817920,488607506616833⟩,65,2,1,307225,19⟩

theorem rank441 : P3_7_1.BankOK src441.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8289_11558_2498 517209


def ends441 : List ℕ := [2372, 2373, 2377]




theorem cover441 : Cover (Triangular src441) 2377 2372 ends441 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src442 : Request := ⟨⟨⟨10008,13955,3010,366775⟩,30028351888687104,1036603432174989⟩,65,2,1,307225,19⟩

theorem rank442 : P3_7_1.BankOK src442.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10008_13955_3010 366775


def ends442 : List ℕ := [2372, 2373, 2377]




theorem cover442 : Cover (Triangular src442) 2377 2372 ends442 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src443 : Request := ⟨⟨⟨1449,2020,439,56158⟩,91903628410880,459411585633⟩,0,2,1,307334,18⟩

theorem rank443 : P3_7_1.BankOK src443.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1449_2020_439 56158


def ends443 : List ℕ := [2372, 2373, 2377]





theorem cover443 : Cover (Triangular src443) 2377 2372 ends443 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src444 : Request := ⟨⟨⟨1751,2441,528,58528⟩,161503828246528,975351973888⟩,1,2,1,307334,18⟩

theorem rank444 : P3_7_1.BankOK src444.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2441_528 58528


def ends444 : List ℕ := [2372, 2373, 2377]





theorem cover444 : Cover (Triangular src444) 2377 2372 ends444 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src445 : Request := ⟨⟨⟨1752,2442,527,66681⟩,161477036081152,975196209190⟩,2,2,1,307334,18⟩

theorem rank445 : P3_7_1.BankOK src445.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2442_527 66681


def ends445 : List ℕ := [2372, 2373, 2377]





theorem cover445 : Cover (Triangular src445) 2377 2372 ends445 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src446 : Request := ⟨⟨⟨2101,2930,636,67965⟩,279696251813888,2029073656181⟩,3,2,1,307334,18⟩

theorem rank446 : P3_7_1.BankOK src446.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2101_2930_636 67965


def ends446 : List ℕ := [2372, 2373, 2377]





theorem cover446 : Cover (Triangular src446) 2377 2372 ends446 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src447 : Request := ⟨⟨⟨1751,2442,527,91853⟩,161271009771520,975196209190⟩,4,2,1,307334,18⟩

theorem rank447 : P3_7_1.BankOK src447.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 91853


def ends447 : List ℕ := [2372, 2373, 2377]





theorem cover447 : Cover (Triangular src447) 2377 2372 ends447 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src448 : Request := ⟨⟨⟨2102,2930,632,75935⟩,278652894052352,2019119590628⟩,4,2,1,307334,18⟩

theorem rank448 : P3_7_1.BankOK src448.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2102_2930_632 75935


def ends448 : List ℕ := [2372, 2373, 2377]





theorem cover448 : Cover (Triangular src448) 2377 2372 ends448 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src449 : Request := ⟨⟨⟨2602,3628,783,98401⟩,528664175312896,4745819470168⟩,8,2,1,307334,18⟩

theorem rank449 : P3_7_1.BankOK src449.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 98401


def ends449 : List ℕ := [2372, 2373, 2377]





theorem cover449 : Cover (Triangular src449) 2377 2372 ends449 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src45 : Request := ⟨⟨⟨2006,2790,630,25043⟩,250358324527104,1720419448636⟩,32,2,1,257191,37⟩

theorem rank45 : P3_7_1.BankOK src45.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2006_2790_630 25043

theorem width45 : Lower6960.HelperSource.WidthGuard src45.bank 179701 2372 src45.reserve := requestWidth (by decide)

def ends45 : List ℕ := [2372, 2373, 2377]

theorem inside45 : Research6966.TerminalBanks.inside src45.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover45 : Cover (Triangular src45) 2377 2372 ends45 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources41

section Pack_R6970Height2313CommonSources42

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src450 : Request := ⟨⟨⟨3179,4433,963,103143⟩,968677030625280,10628202307532⟩,10,2,1,307334,18⟩

theorem rank450 : P3_7_1.BankOK src450.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3179_4433_963 103143


def ends450 : List ℕ := [2372, 2373, 2377]




theorem cover450 : Cover (Triangular src450) 2377 2372 ends450 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src451 : Request := ⟨⟨⟨3200,4462,963,127997⟩,983050615259136,10853588681502⟩,13,2,1,307334,18⟩

theorem rank451 : P3_7_1.BankOK src451.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4462_963 127997


def ends451 : List ℕ := [2372, 2373, 2377]




theorem cover451 : Cover (Triangular src451) 2377 2372 ends451 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src452 : Request := ⟨⟨⟨4798,6690,1445,312747⟩,3313932176195584,54847307041873⟩,32,2,1,307334,18⟩

theorem rank452 : P3_7_1.BankOK src452.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4798_6690_1445 312747


def ends452 : List ℕ := [2372, 2373, 2377]




theorem cover452 : Cover (Triangular src452) 2377 2372 ends452 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src453 : Request := ⟨⟨⟨5672,7906,1716,233236⟩,5492986119454720,107361107788084⟩,32,2,1,307334,18⟩

theorem rank453 : P3_7_1.BankOK src453.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5672_7906_1716 233236


def ends453 : List ℕ := [2372, 2373, 2377]




theorem cover453 : Cover (Triangular src453) 2377 2372 ends453 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src454 : Request := ⟨⟨⟨1752,2442,527,59574⟩,161477036081152,975196209190⟩,0,2,1,307438,17⟩

theorem rank454 : P3_7_1.BankOK src454.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2442_527 59574


def ends454 : List ℕ := [2372, 2373, 2377]





theorem cover454 : Cover (Triangular src454) 2377 2372 ends454 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src455 : Request := ⟨⟨⟨1751,2442,527,66600⟩,161271009771520,975196209190⟩,1,2,1,307438,17⟩

theorem rank455 : P3_7_1.BankOK src455.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 66600


def ends455 : List ℕ := [2372, 2373, 2377]





theorem cover455 : Cover (Triangular src455) 2377 2372 ends455 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src456 : Request := ⟨⟨⟨1751,2442,527,75654⟩,161271009771520,975196209190⟩,2,2,1,307438,17⟩

theorem rank456 : P3_7_1.BankOK src456.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 75654


def ends456 : List ℕ := [2372, 2373, 2377]





theorem cover456 : Cover (Triangular src456) 2377 2372 ends456 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src457 : Request := ⟨⟨⟨1751,2442,527,87792⟩,161271009771520,975196209190⟩,3,2,1,307438,17⟩

theorem rank457 : P3_7_1.BankOK src457.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 87792


def ends457 : List ℕ := [2372, 2373, 2377]





theorem cover457 : Cover (Triangular src457) 2377 2372 ends457 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src458 : Request := ⟨⟨⟨1751,2442,527,104914⟩,161271009771520,975196209190⟩,4,2,1,307438,17⟩

theorem rank458 : P3_7_1.BankOK src458.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 104914


def ends458 : List ℕ := [2372, 2373, 2377]





theorem cover458 : Cover (Triangular src458) 2377 2372 ends458 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src459 : Request := ⟨⟨⟨2101,2930,632,109903⟩,278356530298880,2019119590628⟩,6,2,1,307438,17⟩

theorem rank459 : P3_7_1.BankOK src459.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 109903


def ends459 : List ℕ := [2372, 2373, 2377]





theorem cover459 : Cover (Triangular src459) 2377 2372 ends459 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src46 : Request := ⟨⟨⟨2816,3906,882,27046⟩,690700839813120,6603573924229⟩,45,2,1,257191,37⟩

theorem rank46 : P3_7_1.BankOK src46.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3906_882 27046

theorem width46 : Lower6960.HelperSource.WidthGuard src46.bank 179701 2372 src46.reserve := requestWidth (by decide)

def ends46 : List ℕ := [2372, 2377]

theorem inside46 : Research6966.TerminalBanks.inside src46.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover46 : Cover (Triangular src46) 2377 2372 ends46 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src460 : Request := ⟨⟨⟨2602,3628,783,111602⟩,528664175312896,4745819470168⟩,8,2,1,307438,17⟩

theorem rank460 : P3_7_1.BankOK src460.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 111602


def ends460 : List ℕ := [2372, 2373, 2377]





theorem cover460 : Cover (Triangular src460) 2377 2372 ends460 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src461 : Request := ⟨⟨⟨3200,4461,967,116809⟩,986158795325440,10880883913449⟩,10,2,1,307438,17⟩

theorem rank461 : P3_7_1.BankOK src461.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4461_967 116809


def ends461 : List ℕ := [2372, 2373, 2377]




theorem cover461 : Cover (Triangular src461) 2377 2372 ends461 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src462 : Request := ⟨⟨⟨3186,4441,963,145091⟩,973455842869248,10690056802628⟩,13,2,1,307438,17⟩

theorem rank462 : P3_7_1.BankOK src462.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3186_4441_963 145091


def ends462 : List ℕ := [2372, 2373, 2377]




theorem cover462 : Cover (Triangular src462) 2377 2372 ends462 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src463 : Request := ⟨⟨⟨4802,6698,1446,174697⟩,3321866325852160,55088401876903⟩,20,2,1,307438,17⟩

theorem rank463 : P3_7_1.BankOK src463.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4802_6698_1446 174697


def ends463 : List ℕ := [2372, 2373, 2377]




theorem cover463 : Cover (Triangular src463) 2377 2372 ends463 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src464 : Request := ⟨⟨⟨5682,7922,1716,265686⟩,5514678749102080,108062050923124⟩,32,2,1,307438,17⟩

theorem rank464 : P3_7_1.BankOK src464.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5682_7922_1716 265686


def ends464 : List ℕ := [2372, 2373, 2377]




theorem cover464 : Cover (Triangular src464) 2377 2372 ends464 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src465 : Request := ⟨⟨⟨1450,2021,438,72000⟩,91886136590336,459327400936⟩,0,2,1,307536,16⟩

theorem rank465 : P3_7_1.BankOK src465.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1450_2021_438 72000


def ends465 : List ℕ := [2372, 2373, 2377]





theorem cover465 : Cover (Triangular src465) 2377 2372 ends465 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src466 : Request := ⟨⟨⟨1751,2442,527,74563⟩,161271009771520,975196209190⟩,1,2,1,307536,16⟩

theorem rank466 : P3_7_1.BankOK src466.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 74563


def ends466 : List ℕ := [2372, 2373, 2377]





theorem cover466 : Cover (Triangular src466) 2377 2372 ends466 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src467 : Request := ⟨⟨⟨2085,2906,632,78812⟩,273637277696000,1966383525068⟩,2,2,1,307536,16⟩

theorem rank467 : P3_7_1.BankOK src467.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2085_2906_632 78812


def ends467 : List ℕ := [2372, 2373, 2377]





theorem cover467 : Cover (Triangular src467) 2377 2372 ends467 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src468 : Request := ⟨⟨⟨2101,2930,632,86929⟩,278356530298880,2019119590628⟩,3,2,1,307536,16⟩

theorem rank468 : P3_7_1.BankOK src468.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 86929


def ends468 : List ℕ := [2372, 2373, 2377]





theorem cover468 : Cover (Triangular src468) 2377 2372 ends468 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src469 : Request := ⟨⟨⟨1751,2442,527,118235⟩,161271009771520,975196209190⟩,4,2,1,307536,16⟩

theorem rank469 : P3_7_1.BankOK src469.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 118235


def ends469 : List ℕ := [2372, 2373, 2377]





theorem cover469 : Cover (Triangular src469) 2377 2372 ends469 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src47 : Request := ⟨⟨⟨2600,3611,775,31694⟩,523640687820800,4637334487213⟩,45,2,1,257387,39⟩

theorem rank47 : P3_7_1.BankOK src47.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3611_775 31694

theorem width47 : Lower6960.HelperSource.WidthGuard src47.bank 179701 2372 src47.reserve := requestWidth (by decide)

def ends47 : List ℕ := [2372, 2373, 2377]

theorem inside47 : Research6966.TerminalBanks.inside src47.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover47 : Cover (Triangular src47) 2377 2372 ends47 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src470 : Request := ⟨⟨⟨2101,2930,632,96364⟩,278356530298880,2019119590628⟩,4,2,1,307536,16⟩

theorem rank470 : P3_7_1.BankOK src470.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 96364


def ends470 : List ℕ := [2372, 2373, 2377]





theorem cover470 : Cover (Triangular src470) 2377 2372 ends470 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src471 : Request := ⟨⟨⟨2602,3628,783,125198⟩,528664175312896,4745819470168⟩,8,2,1,307536,16⟩

theorem rank471 : P3_7_1.BankOK src471.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 125198


def ends471 : List ℕ := [2372, 2373, 2377]





theorem cover471 : Cover (Triangular src471) 2377 2372 ends471 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src472 : Request := ⟨⟨⟨3191,4453,963,131796⟩,976876861390848,10783296850152⟩,10,2,1,307536,16⟩

theorem rank472 : P3_7_1.BankOK src472.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3191_4453_963 131796


def ends472 : List ℕ := [2372, 2373, 2377]




theorem cover472 : Cover (Triangular src472) 2377 2372 ends472 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src473 : Request := ⟨⟨⟨3191,4449,963,163078⟩,976876861390848,10752155644732⟩,13,2,1,307536,16⟩

theorem rank473 : P3_7_1.BankOK src473.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3191_4449_963 163078


def ends473 : List ℕ := [2372, 2373, 2377]




theorem cover473 : Cover (Triangular src473) 2377 2372 ends473 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src474 : Request := ⟨⟨⟨4803,6698,1445,195569⟩,3321662161813504,55058665830093⟩,20,2,1,307536,16⟩

theorem rank474 : P3_7_1.BankOK src474.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4803_6698_1445 195569


def ends474 : List ℕ := [2372, 2373, 2377]




theorem cover474 : Cover (Triangular src474) 2377 2372 ends474 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src475 : Request := ⟨⟨⟨5682,7922,1716,299038⟩,5514678749102080,108062050923124⟩,32,2,1,307536,16⟩

theorem rank475 : P3_7_1.BankOK src475.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5682_7922_1716 299038


def ends475 : List ℕ := [2372, 2373, 2377]




theorem cover475 : Cover (Triangular src475) 2377 2372 ends475 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src476 : Request := ⟨⟨⟨1450,2022,436,80235⟩,91566841790464,458421718666⟩,0,2,1,307626,15⟩

theorem rank476 : P3_7_1.BankOK src476.bank := by
  simpa only [src476, _root_.Research6969.TransitionBanks.bank232] using _root_.Research6969.TransitionBanks.rank232 80235


def ends476 : List ℕ := [2372, 2373, 2377]





theorem cover476 : Cover (Triangular src476) 2377 2372 ends476 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src477 : Request := ⟨⟨⟨1748,2439,526,82991⟩,160421722193920,969910301864⟩,1,2,1,307626,15⟩

theorem rank477 : P3_7_1.BankOK src477.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1748_2439_526 82991


def ends477 : List ℕ := [2372, 2373, 2377]





theorem cover477 : Cover (Triangular src477) 2377 2372 ends477 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src478 : Request := ⟨⟨⟨1751,2442,527,109852⟩,161271009771520,975196209190⟩,3,2,1,307626,15⟩

theorem rank478 : P3_7_1.BankOK src478.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 109852


def ends478 : List ℕ := [2372, 2373, 2377]





theorem cover478 : Cover (Triangular src478) 2377 2372 ends478 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src479 : Request := ⟨⟨⟨2101,2930,632,96375⟩,278356530298880,2019119590628⟩,3,2,1,307626,15⟩

theorem rank479 : P3_7_1.BankOK src479.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 96375


def ends479 : List ℕ := [2372, 2373, 2377]





theorem cover479 : Cover (Triangular src479) 2377 2372 ends479 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources42

section Pack_R6970Height2313CommonSources43

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src48 : Request := ⟨⟨⟨2615,3627,819,23874⟩,553151842222080,4910333421859⟩,45,2,1,257191,39⟩

theorem rank48 : P3_7_1.BankOK src48.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2615_3627_819 23874

theorem width48 : Lower6960.HelperSource.WidthGuard src48.bank 179701 2372 src48.reserve := requestWidth (by decide)

def ends48 : List ℕ := [2372, 2377]

theorem inside48 : Research6966.TerminalBanks.inside src48.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover48 : Cover (Triangular src48) 2377 2372 ends48 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src480 : Request := ⟨⟨⟨1751,2442,527,131739⟩,161271009771520,975196209190⟩,4,2,1,307626,15⟩

theorem rank480 : P3_7_1.BankOK src480.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 131739


def ends480 : List ℕ := [2372, 2373, 2377]





theorem cover480 : Cover (Triangular src480) 2377 2372 ends480 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src481 : Request := ⟨⟨⟨2091,2918,626,108977⟩,273408925892608,1977865107915⟩,4,2,1,307626,15⟩

theorem rank481 : P3_7_1.BankOK src481.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2091_2918_626 108977


def ends481 : List ℕ := [2372, 2373, 2377]





theorem cover481 : Cover (Triangular src481) 2377 2372 ends481 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src482 : Request := ⟨⟨⟨2602,3628,783,139083⟩,528664175312896,4745819470168⟩,8,2,1,307626,15⟩

theorem rank482 : P3_7_1.BankOK src482.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 139083


def ends482 : List ℕ := [2372, 2373, 2377]





theorem cover482 : Cover (Triangular src482) 2377 2372 ends482 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src483 : Request := ⟨⟨⟨3154,4401,947,147855⟩,939653185667072,10248469804329⟩,10,2,1,307626,15⟩

theorem rank483 : P3_7_1.BankOK src483.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3154_4401_947 147855


def ends483 : List ℕ := [2372, 2373, 2377]




theorem cover483 : Cover (Triangular src483) 2377 2372 ends483 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src484 : Request := ⟨⟨⟨3202,4465,963,181448⟩,984425340338176,10877088344236⟩,13,2,1,307626,15⟩

theorem rank484 : P3_7_1.BankOK src484.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4465_963 181448


def ends484 : List ℕ := [2372, 2373, 2377]




theorem cover484 : Cover (Triangular src484) 2377 2372 ends484 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src485 : Request := ⟨⟨⟨4803,6698,1445,216737⟩,3321662161813504,55058665830093⟩,20,2,1,307626,15⟩

theorem rank485 : P3_7_1.BankOK src485.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4803_6698_1445 216737


def ends485 : List ℕ := [2372, 2373, 2377]




theorem cover485 : Cover (Triangular src485) 2377 2372 ends485 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src486 : Request := ⟨⟨⟨5693,7938,1716,332426⟩,5538592628408320,108766099493044⟩,32,2,1,307626,15⟩

theorem rank486 : P3_7_1.BankOK src486.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5693_7938_1716 332426


def ends486 : List ℕ := [2372, 2373, 2377]




theorem cover486 : Cover (Triangular src486) 2377 2372 ends486 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src487 : Request := ⟨⟨⟨1451,2023,436,88410⟩,91708090482688,459151377566⟩,0,2,1,307708,14⟩

theorem rank487 : P3_7_1.BankOK src487.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2023_436 88410


def ends487 : List ℕ := [2372, 2373, 2377]





theorem cover487 : Cover (Triangular src487) 2377 2372 ends487 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src488 : Request := ⟨⟨⟨2091,2915,632,88168⟩,275402019307520,1986048372698⟩,1,2,1,307708,14⟩

theorem rank488 : P3_7_1.BankOK src488.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2091_2915_632 88168


def ends488 : List ℕ := [2372, 2373, 2377]





theorem cover488 : Cover (Triangular src488) 2377 2372 ends488 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src489 : Request := ⟨⟨⟨2101,2930,632,96426⟩,278356530298880,2019119590628⟩,2,2,1,307708,14⟩

theorem rank489 : P3_7_1.BankOK src489.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 96426


def ends489 : List ℕ := [2372, 2373, 2377]





theorem cover489 : Cover (Triangular src489) 2377 2372 ends489 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src49 : Request := ⟨⟨⟨2300,3208,702,25043⟩,369170633195520,2933547980091⟩,45,2,1,257191,41⟩

theorem rank49 : P3_7_1.BankOK src49.bank := by
  simpa only [src49, _root_.Research6969.TerminalAuxBanks.bank33] using _root_.Research6969.PackedRanks.TerminalRanks32To35.rank33 25043

theorem width49 : Lower6960.HelperSource.WidthGuard src49.bank 179701 2372 src49.reserve := requestWidth (by decide)

def ends49 : List ℕ := [2372, 2377]

theorem inside49 : Research6966.TerminalBanks.inside src49.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover49 : Cover (Triangular src49) 2377 2372 ends49 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src490 : Request := ⟨⟨⟨1748,2439,526,121571⟩,160421722193920,969910301864⟩,3,2,1,307708,14⟩

theorem rank490 : P3_7_1.BankOK src490.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1748_2439_526 121571


def ends490 : List ℕ := [2372, 2373, 2377]





theorem cover490 : Cover (Triangular src490) 2377 2372 ends490 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src491 : Request := ⟨⟨⟨2095,2924,626,108411⟩,274579528351744,1990976970162⟩,3,2,1,307708,14⟩

theorem rank491 : P3_7_1.BankOK src491.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2095_2924_626 108411


def ends491 : List ℕ := [2372, 2373, 2377]





theorem cover491 : Cover (Triangular src491) 2377 2372 ends491 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src492 : Request := ⟨⟨⟨2554,3564,770,129860⟩,500675730472960,4423526519142⟩,6,2,1,307708,14⟩

theorem rank492 : P3_7_1.BankOK src492.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2554_3564_770 129860


def ends492 : List ℕ := [2372, 2373, 2377]





theorem cover492 : Cover (Triangular src492) 2377 2372 ends492 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src493 : Request := ⟨⟨⟨2603,3630,783,189056⟩,529118684774400,4754242757152⟩,10,2,1,307708,14⟩

theorem rank493 : P3_7_1.BankOK src493.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3630_783 189056


def ends493 : List ℕ := [2372, 2373, 2377]





theorem cover493 : Cover (Triangular src493) 2377 2372 ends493 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src494 : Request := ⟨⟨⟨3191,4449,963,160462⟩,976876861390848,10752155644732⟩,10,2,1,307708,14⟩

theorem rank494 : P3_7_1.BankOK src494.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3191_4449_963 160462


def ends494 : List ℕ := [2372, 2373, 2377]




theorem cover494 : Cover (Triangular src494) 2377 2372 ends494 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src495 : Request := ⟨⟨⟨3936,5488,1189,180646⟩,1834118800998400,24903571529391⟩,13,2,1,307708,14⟩

theorem rank495 : P3_7_1.BankOK src495.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3936_5488_1189 180646


def ends495 : List ℕ := [2372, 2373, 2377]




theorem cover495 : Cover (Triangular src495) 2377 2372 ends495 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src496 : Request := ⟨⟨⟨5704,7954,1716,275808⟩,5562560969965568,109473260530676⟩,25,2,1,307708,14⟩

theorem rank496 : P3_7_1.BankOK src496.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5704_7954_1716 275808


def ends496 : List ℕ := [2372, 2373, 2377]




theorem cover496 : Cover (Triangular src496) 2377 2372 ends496 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src497 : Request := ⟨⟨⟨5703,7954,1716,366299⟩,5560379779317760,109473260530676⟩,32,2,1,307708,14⟩

theorem rank497 : P3_7_1.BankOK src497.bank := 
  _root_.Research6970.Height2313.Physical.bank_5703_7954_1716 366299


def ends497 : List ℕ := [2372, 2373, 2377]




theorem cover497 : Cover (Triangular src497) 2377 2372 ends497 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src498 : Request := ⟨⟨⟨1751,2441,528,88417⟩,161503828246528,975351973888⟩,0,2,1,307784,13⟩

theorem rank498 : P3_7_1.BankOK src498.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2441_528 88417


def ends498 : List ℕ := [2372, 2373, 2377]





theorem cover498 : Cover (Triangular src498) 2377 2372 ends498 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src499 : Request := ⟨⟨⟨1751,2442,527,99437⟩,161271009771520,975196209190⟩,1,2,1,307784,13⟩

theorem rank499 : P3_7_1.BankOK src499.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 99437


def ends499 : List ℕ := [2372, 2373, 2377]





theorem cover499 : Cover (Triangular src499) 2377 2372 ends499 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src5 : Request := ⟨⟨⟨2600,3610,775,31694⟩,523640687820800,4633204195397⟩,63,1,1,128693,49⟩

theorem rank5 : P3_7_1.BankOK src5.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2600_3610_775 31694

theorem width5 : Lower6960.HelperSource.WidthGuard src5.bank 179701 2372 src5.reserve := requestWidth (by decide)

def ends5 : List ℕ := [2372, 2373, 2377]

theorem inside5 : Research6966.TerminalBanks.inside src5.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover5 : Cover (Triangular src5) 2377 2372 ends5 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src50 : Request := ⟨⟨⟨2313,3208,724,21939⟩,382708934246400,3004743122568⟩,45,2,1,257191,41⟩

theorem rank50 : P3_7_1.BankOK src50.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2313_3208_724 21939

theorem width50 : Lower6960.HelperSource.WidthGuard src50.bank 179701 2372 src50.reserve := requestWidth (by decide)

def ends50 : List ℕ := [2372, 2377]

theorem inside50 : Research6966.TerminalBanks.inside src50.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover50 : Cover (Triangular src50) 2377 2372 ends50 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src500 : Request := ⟨⟨⟨1751,2442,527,113567⟩,161271009771520,975196209190⟩,2,2,1,307784,13⟩

theorem rank500 : P3_7_1.BankOK src500.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 113567


def ends500 : List ℕ := [2372, 2373, 2377]





theorem cover500 : Cover (Triangular src500) 2377 2372 ends500 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src501 : Request := ⟨⟨⟨2101,2930,633,128558⟩,278691788095488,2021610130172⟩,4,2,1,307784,13⟩

theorem rank501 : P3_7_1.BankOK src501.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2101_2930_633 128558


def ends501 : List ℕ := [2372, 2373, 2377]





theorem cover501 : Cover (Triangular src501) 2377 2372 ends501 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src502 : Request := ⟨⟨⟨2101,2930,632,165857⟩,278356530298880,2019119590628⟩,6,2,1,307784,13⟩

theorem rank502 : P3_7_1.BankOK src502.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 165857


def ends502 : List ℕ := [2372, 2373, 2377]





theorem cover502 : Cover (Triangular src502) 2377 2372 ends502 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src503 : Request := ⟨⟨⟨3202,4465,963,175468⟩,984425340338176,10877088344236⟩,10,2,1,307784,13⟩

theorem rank503 : P3_7_1.BankOK src503.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4465_963 175468


def ends503 : List ℕ := [2372, 2373, 2377]




theorem cover503 : Cover (Triangular src503) 2377 2372 ends503 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src504 : Request := ⟨⟨⟨2610,3640,783,318691⟩,532306005590016,4796511703592⟩,13,2,1,307784,13⟩

theorem rank504 : P3_7_1.BankOK src504.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3640_783 318691


def ends504 : List ℕ := [2372, 2373, 2377]





theorem cover504 : Cover (Triangular src504) 2377 2372 ends504 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src505 : Request := ⟨⟨⟨3944,5500,1189,231071⟩,1842469115002880,25079250895001⟩,16,2,1,307784,13⟩

theorem rank505 : P3_7_1.BankOK src505.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3944_5500_1189 231071


def ends505 : List ℕ := [2372, 2373, 2377]




theorem cover505 : Cover (Triangular src505) 2377 2372 ends505 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src506 : Request := ⟨⟨⟨4792,6682,1445,259944⟩,3304668702441472,54636500602517⟩,20,2,1,307784,13⟩

theorem rank506 : P3_7_1.BankOK src506.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4792_6682_1445 259944


def ends506 : List ℕ := [2372, 2373, 2377]




theorem cover506 : Cover (Triangular src506) 2377 2372 ends506 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src507 : Request := ⟨⟨⟨3926,5479,1169,511708⟩,1800277308211200,24446475358504⟩,25,2,1,307784,13⟩

theorem rank507 : P3_7_1.BankOK src507.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3926_5479_1169 511708


def ends507 : List ℕ := [2372, 2373, 2377]




theorem cover507 : Cover (Triangular src507) 2377 2372 ends507 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources43

section Pack_R6970Height2313CommonSources44

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src508 : Request := ⟨⟨⟨1751,2442,527,95994⟩,161271009771520,975196209190⟩,0,2,1,307855,12⟩

theorem rank508 : P3_7_1.BankOK src508.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 95994


def ends508 : List ℕ := [2372, 2373, 2377]





theorem cover508 : Cover (Triangular src508) 2377 2372 ends508 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src509 : Request := ⟨⟨⟨1751,2442,527,107928⟩,161271009771520,975196209190⟩,1,2,1,307855,12⟩

theorem rank509 : P3_7_1.BankOK src509.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 107928


def ends509 : List ℕ := [2372, 2373, 2377]





theorem cover509 : Cover (Triangular src509) 2377 2372 ends509 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src51 : Request := ⟨⟨⟨2007,2789,630,22261⟩,250638203092992,1718433691636⟩,45,2,1,257191,43⟩

theorem rank51 : P3_7_1.BankOK src51.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2007_2789_630 22261

theorem width51 : Lower6960.HelperSource.WidthGuard src51.bank 179701 2372 src51.reserve := requestWidth (by decide)

def ends51 : List ℕ := [2372, 2373, 2377]

theorem inside51 : Research6966.TerminalBanks.inside src51.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover51 : Cover (Triangular src51) 2377 2372 ends51 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src510 : Request := ⟨⟨⟨1751,2442,527,123322⟩,161271009771520,975196209190⟩,2,2,1,307855,12⟩

theorem rank510 : P3_7_1.BankOK src510.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 123322


def ends510 : List ℕ := [2372, 2373, 2377]





theorem cover510 : Cover (Triangular src510) 2377 2372 ends510 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src511 : Request := ⟨⟨⟨1751,2442,527,143924⟩,161271009771520,975196209190⟩,3,2,1,307855,12⟩

theorem rank511 : P3_7_1.BankOK src511.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 143924


def ends511 : List ℕ := [2372, 2373, 2377]





theorem cover511 : Cover (Triangular src511) 2377 2372 ends511 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src512 : Request := ⟨⟨⟨1785,2490,537,166911⟩,170783777751040,1053541809432⟩,4,2,1,307855,12⟩

theorem rank512 : P3_7_1.BankOK src512.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1785_2490_537 166911


def ends512 : List ℕ := [2372, 2373, 2377]





theorem cover512 : Cover (Triangular src512) 2377 2372 ends512 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src513 : Request := ⟨⟨⟨2101,2930,632,180155⟩,278356530298880,2019119590628⟩,6,2,1,307855,12⟩

theorem rank513 : P3_7_1.BankOK src513.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 180155


def ends513 : List ℕ := [2372, 2373, 2377]





theorem cover513 : Cover (Triangular src513) 2377 2372 ends513 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src514 : Request := ⟨⟨⟨2602,3628,783,181807⟩,528664175312896,4745819470168⟩,8,2,1,307855,12⟩

theorem rank514 : P3_7_1.BankOK src514.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 181807


def ends514 : List ℕ := [2372, 2373, 2377]





theorem cover514 : Cover (Triangular src514) 2377 2372 ends514 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src515 : Request := ⟨⟨⟨3197,4461,955,193767⟩,974772100923392,10775370705171⟩,10,2,1,307855,12⟩

theorem rank515 : P3_7_1.BankOK src515.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3197_4461_955 193767


def ends515 : List ℕ := [2372, 2373, 2377]




theorem cover515 : Cover (Triangular src515) 2377 2372 ends515 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src516 : Request := ⟨⟨⟨3203,4467,963,237105⟩,985113081937920,10892773989742⟩,13,2,1,307855,12⟩

theorem rank516 : P3_7_1.BankOK src516.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3203_4467_963 237105


def ends516 : List ℕ := [2372, 2373, 2377]




theorem cover516 : Cover (Triangular src516) 2377 2372 ends516 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src517 : Request := ⟨⟨⟨3952,5512,1189,324805⟩,1850839393894400,25255771038451⟩,20,2,1,307855,12⟩

theorem rank517 : P3_7_1.BankOK src517.bank := 
  _root_.Research6970.Height2313.Physical.bank_3952_5512_1189 324805


def ends517 : List ℕ := [2372, 2373, 2377]




theorem cover517 : Cover (Triangular src517) 2377 2372 ends517 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src518 : Request := ⟨⟨⟨5692,7938,1716,326422⟩,5536416388874240,108766099493044⟩,25,2,1,307855,12⟩

theorem rank518 : P3_7_1.BankOK src518.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5692_7938_1716 326422


def ends518 : List ℕ := [2372, 2373, 2377]




theorem cover518 : Cover (Triangular src518) 2377 2372 ends518 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src519 : Request := ⟨⟨⟨1451,2023,436,113229⟩,91708090482688,459151377566⟩,0,2,1,307920,11⟩

theorem rank519 : P3_7_1.BankOK src519.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2023_436 113229


def ends519 : List ℕ := [2372, 2373, 2377]





theorem cover519 : Cover (Triangular src519) 2377 2372 ends519 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src52 : Request := ⟨⟨⟨2816,3905,882,26837⟩,690700839813120,6598128215989⟩,63,2,1,257191,43⟩

theorem rank52 : P3_7_1.BankOK src52.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3905_882 26837

theorem width52 : Lower6960.HelperSource.WidthGuard src52.bank 179701 2372 src52.reserve := requestWidth (by decide)

def ends52 : List ℕ := [2372, 2377]

theorem inside52 : Research6966.TerminalBanks.inside src52.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover52 : Cover (Triangular src52) 2377 2372 ends52 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src520 : Request := ⟨⟨⟨1747,2438,522,118200⟩,159287868915712,962882398143⟩,1,2,1,307920,11⟩

theorem rank520 : P3_7_1.BankOK src520.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1747_2438_522 118200


def ends520 : List ℕ := [2372, 2373, 2377]





theorem cover520 : Cover (Triangular src520) 2377 2372 ends520 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src521 : Request := ⟨⟨⟨1748,2439,519,163386⟩,158792317665280,959825484853⟩,3,2,1,307920,11⟩

theorem rank521 : P3_7_1.BankOK src521.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1748_2439_519 163386


def ends521 : List ℕ := [2372, 2373, 2377]





theorem cover521 : Cover (Triangular src521) 2377 2372 ends521 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src522 : Request := ⟨⟨⟨2098,2927,626,138004⟩,275459206021120,1997555002095⟩,3,2,1,307920,11⟩

theorem rank522 : P3_7_1.BankOK src522.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2098_2927_626 138004


def ends522 : List ℕ := [2372, 2373, 2377]





theorem cover522 : Cover (Triangular src522) 2377 2372 ends522 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src523 : Request := ⟨⟨⟨1751,2442,527,186669⟩,161271009771520,975196209190⟩,4,2,1,307920,11⟩

theorem rank523 : P3_7_1.BankOK src523.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 186669


def ends523 : List ℕ := [2372, 2373, 2377]





theorem cover523 : Cover (Triangular src523) 2377 2372 ends523 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src524 : Request := ⟨⟨⟨2653,3700,798,236272⟩,560158111170560,5130982725704⟩,10,2,1,307920,11⟩

theorem rank524 : P3_7_1.BankOK src524.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2653_3700_798 236272


def ends524 : List ℕ := [2372, 2373, 2377]





theorem cover524 : Cover (Triangular src524) 2377 2372 ends524 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src525 : Request := ⟨⟨⟨3199,4461,963,205372⟩,982363631779840,10845763138208⟩,10,2,1,307920,11⟩

theorem rank525 : P3_7_1.BankOK src525.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3199_4461_963 205372


def ends525 : List ℕ := [2372, 2373, 2377]




theorem cover525 : Cover (Triangular src525) 2377 2372 ends525 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src526 : Request := ⟨⟨⟨3201,4465,963,340025⟩,983737851445248,10877088344236⟩,16,2,1,307920,11⟩

theorem rank526 : P3_7_1.BankOK src526.bank := 
  _root_.Research6970.Height2313.Physical.bank_3201_4465_963 340025


def ends526 : List ℕ := [2372, 2373, 2377]




theorem cover526 : Cover (Triangular src526) 2377 2372 ends526 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src527 : Request := ⟨⟨⟨3950,5512,1177,278054⟩,1834497685585920,25056506437126⟩,16,2,1,307920,11⟩

theorem rank527 : P3_7_1.BankOK src527.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3950_5512_1177 278054


def ends527 : List ℕ := [2372, 2373, 2377]




theorem cover527 : Cover (Triangular src527) 2377 2372 ends527 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src528 : Request := ⟨⟨⟨4823,6729,1453,304200⟩,3366818370027520,56124300799930⟩,20,2,1,307920,11⟩

theorem rank528 : P3_7_1.BankOK src528.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4823_6729_1453 304200


def ends528 : List ℕ := [2372, 2373, 2377]




theorem cover528 : Cover (Triangular src528) 2377 2372 ends528 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src529 : Request := ⟨⟨⟨5703,7954,1716,352297⟩,5560379779317760,109473260530676⟩,25,2,1,307920,11⟩

theorem rank529 : P3_7_1.BankOK src529.bank := 
  _root_.Research6970.Height2313.Physical.bank_5703_7954_1716 352297


def ends529 : List ℕ := [2372, 2373, 2377]




theorem cover529 : Cover (Triangular src529) 2377 2372 ends529 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src530 : Request := ⟨⟨⟨1751,2442,527,111192⟩,161271009771520,975196209190⟩,0,2,1,307979,10⟩

theorem rank530 : P3_7_1.BankOK src530.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 111192


def ends530 : List ℕ := [2372, 2373, 2377]





theorem cover530 : Cover (Triangular src530) 2377 2372 ends530 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src531 : Request := ⟨⟨⟨1751,2442,527,125150⟩,161271009771520,975196209190⟩,1,2,1,307979,10⟩

theorem rank531 : P3_7_1.BankOK src531.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 125150


def ends531 : List ℕ := [2372, 2373, 2377]





theorem cover531 : Cover (Triangular src531) 2377 2372 ends531 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src532 : Request := ⟨⟨⟨1751,2442,527,143067⟩,161271009771520,975196209190⟩,2,2,1,307979,10⟩

theorem rank532 : P3_7_1.BankOK src532.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 143067


def ends532 : List ℕ := [2372, 2373, 2377]





theorem cover532 : Cover (Triangular src532) 2377 2372 ends532 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src533 : Request := ⟨⟨⟨2103,2932,632,161843⟩,278949423742976,2023557179736⟩,4,2,1,307979,10⟩

theorem rank533 : P3_7_1.BankOK src533.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2103_2932_632 161843


def ends533 : List ℕ := [2372, 2373, 2377]





theorem cover533 : Cover (Triangular src533) 2377 2372 ends533 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src534 : Request := ⟨⟨⟨2101,2930,632,208787⟩,278356530298880,2019119590628⟩,6,2,1,307979,10⟩

theorem rank534 : P3_7_1.BankOK src534.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 208787


def ends534 : List ℕ := [2372, 2373, 2377]





theorem cover534 : Cover (Triangular src534) 2377 2372 ends534 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src535 : Request := ⟨⟨⟨2602,3628,783,176970⟩,528664175312896,4745819470168⟩,6,2,1,307979,10⟩

theorem rank535 : P3_7_1.BankOK src535.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 176970


def ends535 : List ℕ := [2372, 2373, 2377]





theorem cover535 : Cover (Triangular src535) 2377 2372 ends535 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src536 : Request := ⟨⟨⟨3201,4465,963,220508⟩,983737851445248,10877088344236⟩,10,2,1,307979,10⟩

theorem rank536 : P3_7_1.BankOK src536.bank := 
  _root_.Research6970.Height2313.Physical.bank_3201_4465_963 220508


def ends536 : List ℕ := [2372, 2373, 2377]




theorem cover536 : Cover (Triangular src536) 2377 2372 ends536 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources44

section Pack_R6970Height2313CommonSources45

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src537 : Request := ⟨⟨⟨2604,3632,783,402656⟩,529573399756800,4762676203208⟩,13,2,1,307979,10⟩

theorem rank537 : P3_7_1.BankOK src537.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3632_783 402656


def ends537 : List ℕ := [2372, 2373, 2377]





theorem cover537 : Cover (Triangular src537) 2377 2372 ends537 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src538 : Request := ⟨⟨⟨3952,5512,1189,248182⟩,1850839393894400,25255771038451⟩,13,2,1,307979,10⟩

theorem rank538 : P3_7_1.BankOK src538.bank := 
  _root_.Research6970.Height2313.Physical.bank_3952_5512_1189 248182


def ends538 : List ℕ := [2372, 2373, 2377]




theorem cover538 : Cover (Triangular src538) 2377 2372 ends538 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src539 : Request := ⟨⟨⟨3953,5513,1189,290549⟩,1851887082536960,25270519066641⟩,16,2,1,307979,10⟩

theorem rank539 : P3_7_1.BankOK src539.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3953_5513_1189 290549


def ends539 : List ℕ := [2372, 2373, 2377]




theorem cover539 : Cover (Triangular src539) 2377 2372 ends539 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src540 : Request := ⟨⟨⟨4800,6694,1445,326939⟩,3317023033262080,54952917346103⟩,20,2,1,307979,10⟩

theorem rank540 : P3_7_1.BankOK src540.bank := by
  simpa only [src540, _root_.Research6969.TransitionBanks.bank321] using _root_.Research6969.TransitionBanks.rank321 326939


def ends540 : List ℕ := [2372, 2373, 2377]




theorem cover540 : Cover (Triangular src540) 2377 2372 ends540 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src541 : Request := ⟨⟨⟨1451,2024,436,129947⟩,91708090482688,459881825688⟩,0,2,1,308033,9⟩

theorem rank541 : P3_7_1.BankOK src541.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2024_436 129947


def ends541 : List ℕ := [2372, 2373, 2377]





theorem cover541 : Cover (Triangular src541) 2377 2372 ends541 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src542 : Request := ⟨⟨⟨1749,2440,520,137644⟩,159229006315520,962537056707⟩,1,2,1,308033,9⟩

theorem rank542 : P3_7_1.BankOK src542.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1749_2440_520 137644


def ends542 : List ℕ := [2372, 2373, 2377]





theorem cover542 : Cover (Triangular src542) 2377 2372 ends542 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src543 : Request := ⟨⟨⟨2100,2929,632,141299⟩,278060332482560,2016903279333⟩,2,2,1,308033,9⟩

theorem rank543 : P3_7_1.BankOK src543.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2100_2929_632 141299


def ends543 : List ℕ := [2372, 2373, 2377]





theorem cover543 : Cover (Triangular src543) 2377 2372 ends543 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src544 : Request := ⟨⟨⟨2101,2930,632,155558⟩,278356530298880,2019119590628⟩,3,2,1,308033,9⟩

theorem rank544 : P3_7_1.BankOK src544.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 155558


def ends544 : List ℕ := [2372, 2373, 2377]





theorem cover544 : Cover (Triangular src544) 2377 2372 ends544 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src545 : Request := ⟨⟨⟨1753,2445,527,213730⟩,161683200802816,979055562622⟩,4,2,1,308033,9⟩

theorem rank545 : P3_7_1.BankOK src545.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1753_2445_527 213730


def ends545 : List ℕ := [2372, 2373, 2377]





theorem cover545 : Cover (Triangular src545) 2377 2372 ends545 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src546 : Request := ⟨⟨⟨2099,2929,630,173456⟩,277094667386880,2011923818496⟩,4,2,1,308033,9⟩

theorem rank546 : P3_7_1.BankOK src546.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2099_2929_630 173456


def ends546 : List ℕ := [2372, 2373, 2377]





theorem cover546 : Cover (Triangular src546) 2377 2372 ends546 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src547 : Request := ⟨⟨⟨2601,3628,783,225366⟩,528209871372288,4745819470168⟩,8,2,1,308033,9⟩

theorem rank547 : P3_7_1.BankOK src547.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3628_783 225366


def ends547 : List ℕ := [2372, 2373, 2377]





theorem cover547 : Cover (Triangular src547) 2377 2372 ends547 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src548 : Request := ⟨⟨⟨3200,4465,955,239317⟩,976818203525120,10806484661095⟩,10,2,1,308033,9⟩

theorem rank548 : P3_7_1.BankOK src548.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4465_955 239317


def ends548 : List ℕ := [2372, 2373, 2377]




theorem cover548 : Cover (Triangular src548) 2377 2372 ends548 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src549 : Request := ⟨⟨⟨3201,4465,963,293853⟩,983737851445248,10877088344236⟩,13,2,1,308033,9⟩

theorem rank549 : P3_7_1.BankOK src549.bank := 
  _root_.Research6970.Height2313.Physical.bank_3201_4465_963 293853


def ends549 : List ℕ := [2372, 2373, 2377]




theorem cover549 : Cover (Triangular src549) 2377 2372 ends549 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src55 : Request := ⟨⟨⟨2713,3764,846,31417⟩,615629136855040,5674388321050⟩,70,2,1,257387,45⟩

theorem rank55 : P3_7_1.BankOK src55.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2713_3764_846 31417

theorem width55 : Lower6960.HelperSource.WidthGuard src55.bank 179701 2372 src55.reserve := requestWidth (by decide)

def ends55 : List ℕ := [2372, 2377]

theorem inside55 : Research6966.TerminalBanks.inside src55.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover55 : Cover (Triangular src55) 2377 2372 ends55 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src550 : Request := ⟨⟨⟨3207,4473,963,389117⟩,987866575405056,10939923188772⟩,16,2,1,308033,9⟩

theorem rank550 : P3_7_1.BankOK src550.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3207_4473_963 389117


def ends550 : List ℕ := [2372, 2373, 2377]




theorem cover550 : Cover (Triangular src550) 2377 2372 ends550 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src551 : Request := ⟨⟨⟨5502,7674,1657,443278⟩,4996490915479552,94920001073870⟩,27,2,1,308033,9⟩

theorem rank551 : P3_7_1.BankOK src551.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5502_7674_1657 443278


def ends551 : List ℕ := [2372, 2373, 2377]




theorem cover551 : Cover (Triangular src551) 2377 2372 ends551 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src552 : Request := ⟨⟨⟨1751,2442,527,126605⟩,161271009771520,975196209190⟩,0,2,1,308081,8⟩

theorem rank552 : P3_7_1.BankOK src552.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 126605


def ends552 : List ℕ := [2372, 2373, 2377]





theorem cover552 : Cover (Triangular src552) 2377 2372 ends552 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src553 : Request := ⟨⟨⟨1751,2442,527,142460⟩,161271009771520,975196209190⟩,1,2,1,308081,8⟩

theorem rank553 : P3_7_1.BankOK src553.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_527 142460


def ends553 : List ℕ := [2372, 2373, 2377]





theorem cover553 : Cover (Triangular src553) 2377 2372 ends553 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src554 : Request := ⟨⟨⟨1753,2445,527,162619⟩,161683200802816,979055562622⟩,2,2,1,308081,8⟩

theorem rank554 : P3_7_1.BankOK src554.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1753_2445_527 162619


def ends554 : List ℕ := [2372, 2373, 2377]





theorem cover554 : Cover (Triangular src554) 2377 2372 ends554 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src555 : Request := ⟨⟨⟨2102,2932,632,184183⟩,278652894052352,2023557179736⟩,4,2,1,308081,8⟩

theorem rank555 : P3_7_1.BankOK src555.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2102_2932_632 184183


def ends555 : List ℕ := [2372, 2373, 2377]





theorem cover555 : Cover (Triangular src555) 2377 2372 ends555 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src556 : Request := ⟨⟨⟨2105,2936,632,237104⟩,279542980935680,2032452241748⟩,6,2,1,308081,8⟩

theorem rank556 : P3_7_1.BankOK src556.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2936_632 237104


def ends556 : List ℕ := [2372, 2373, 2377]





theorem cover556 : Cover (Triangular src556) 2377 2372 ends556 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src557 : Request := ⟨⟨⟨2601,3628,783,201477⟩,528209871372288,4745819470168⟩,6,2,1,308081,8⟩

theorem rank557 : P3_7_1.BankOK src557.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3628_783 201477


def ends557 : List ℕ := [2372, 2373, 2377]





theorem cover557 : Cover (Triangular src557) 2377 2372 ends557 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src558 : Request := ⟨⟨⟨2607,3636,783,295705⟩,530938777829376,4779573597624⟩,10,2,1,308081,8⟩

theorem rank558 : P3_7_1.BankOK src558.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3636_783 295705


def ends558 : List ℕ := [2372, 2373, 2377]





theorem cover558 : Cover (Triangular src558) 2377 2372 ends558 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src559 : Request := ⟨⟨⟨3201,4465,963,250967⟩,983737851445248,10877088344236⟩,10,2,1,308081,8⟩

theorem rank559 : P3_7_1.BankOK src559.bank := 
  _root_.Research6970.Height2313.Physical.bank_3201_4465_963 250967


def ends559 : List ℕ := [2372, 2373, 2377]




theorem cover559 : Cover (Triangular src559) 2377 2372 ends559 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src56 : Request := ⟨⟨⟨2821,3913,876,28703⟩,689878117122048,6606676994431⟩,71,2,1,257191,45⟩

theorem rank56 : P3_7_1.BankOK src56.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2821_3913_876 28703

theorem width56 : Lower6960.HelperSource.WidthGuard src56.bank 179701 2372 src56.reserve := requestWidth (by decide)

def ends56 : List ℕ := [2372, 2373, 2377]

theorem inside56 : Research6966.TerminalBanks.inside src56.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover56 : Cover (Triangular src56) 2377 2372 ends56 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src560 : Request := ⟨⟨⟨3952,5512,1189,282426⟩,1850839393894400,25255771038451⟩,13,2,1,308081,8⟩

theorem rank560 : P3_7_1.BankOK src560.bank := 
  _root_.Research6970.Height2313.Physical.bank_3952_5512_1189 282426


def ends560 : List ℕ := [2372, 2373, 2377]




theorem cover560 : Cover (Triangular src560) 2377 2372 ends560 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src561 : Request := ⟨⟨⟨3956,5518,1189,330621⟩,1855032020172800,25344347044466⟩,16,2,1,308081,8⟩

theorem rank561 : P3_7_1.BankOK src561.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3956_5518_1189 330621


def ends561 : List ℕ := [2372, 2373, 2377]




theorem cover561 : Cover (Triangular src561) 2377 2372 ends561 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src562 : Request := ⟨⟨⟨4805,6702,1445,372019⟩,3324756809482240,55164552586387⟩,20,2,1,308081,8⟩

theorem rank562 : P3_7_1.BankOK src562.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4805_6702_1445 372019


def ends562 : List ℕ := [2372, 2373, 2377]




theorem cover562 : Cover (Triangular src562) 2377 2372 ends562 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src563 : Request := ⟨⟨⟨1479,2063,444,144506⟩,97045462384640,495976619495⟩,0,2,1,308123,7⟩

theorem rank563 : P3_7_1.BankOK src563.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1479_2063_444 144506


def ends563 : List ℕ := [2372, 2373, 2377]





theorem cover563 : Cover (Triangular src563) 2377 2372 ends563 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src564 : Request := ⟨⟨⟨1749,2440,520,154960⟩,159229006315520,962537056707⟩,1,2,1,308123,7⟩

theorem rank564 : P3_7_1.BankOK src564.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1749_2440_520 154960


def ends564 : List ℕ := [2372, 2373, 2377]





theorem cover564 : Cover (Triangular src564) 2377 2372 ends564 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src565 : Request := ⟨⟨⟨2101,2930,632,159627⟩,278356530298880,2019119590628⟩,2,2,1,308123,7⟩

theorem rank565 : P3_7_1.BankOK src565.bank := 
  _root_.Research6970.Height2313.Physical.bank_2101_2930_632 159627


def ends565 : List ℕ := [2372, 2373, 2377]





theorem cover565 : Cover (Triangular src565) 2377 2372 ends565 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources45

section Pack_R6970Height2313CommonSources47

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src595 : Request := ⟨⟨⟨6473,9030,1946,621116⟩,8124203203297280,181672708620125⟩,32,2,1,308191,5⟩

theorem rank595 : P3_7_1.BankOK src595.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6473_9030_1946 621116


def ends595 : List ℕ := [2372, 2373, 2377]




theorem cover595 : Cover (Triangular src595) 2377 2372 ends595 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src596 : Request := ⟨⟨⟨1778,2480,534,157253⟩,168569368739840,1035458553608⟩,0,2,1,308216,4⟩

theorem rank596 : P3_7_1.BankOK src596.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1778_2480_534 157253


def ends596 : List ℕ := [2372, 2373, 2377]





theorem cover596 : Cover (Triangular src596) 2377 2372 ends596 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src597 : Request := ⟨⟨⟨1751,2442,526,177334⟩,161038008844288,973753382962⟩,1,2,1,308216,4⟩

theorem rank597 : P3_7_1.BankOK src597.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_526 177334


def ends597 : List ℕ := [2372, 2373, 2377]





theorem cover597 : Cover (Triangular src597) 2377 2372 ends597 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src598 : Request := ⟨⟨⟨1755,2448,527,202236⟩,162095945482240,982925287294⟩,2,2,1,308216,4⟩

theorem rank598 : P3_7_1.BankOK src598.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 202236


def ends598 : List ℕ := [2372, 2373, 2377]





theorem cover598 : Cover (Triangular src598) 2377 2372 ends598 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src599 : Request := ⟨⟨⟨2105,2936,632,229103⟩,279542980935680,2032452241748⟩,4,2,1,308216,4⟩

theorem rank599 : P3_7_1.BankOK src599.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2936_632 229103


def ends599 : List ℕ := [2372, 2373, 2377]





theorem cover599 : Cover (Triangular src599) 2377 2372 ends599 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src6 : Request := ⟨⟨⟨2599,3610,793,24142⟩,532416647659520,4716860104828⟩,63,1,1,128595,49⟩

theorem rank6 : P3_7_1.BankOK src6.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2599_3610_793 24142

theorem width6 : Lower6960.HelperSource.WidthGuard src6.bank 179701 2372 src6.reserve := requestWidth (by decide)

def ends6 : List ℕ := [2372, 2373, 2377]

theorem inside6 : Research6966.TerminalBanks.inside src6.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover6 : Cover (Triangular src6) 2377 2372 ends6 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src60 : Request := ⟨⟨⟨2307,3207,702,28173⟩,371690023944192,2930605494152⟩,63,2,1,257191,48⟩

theorem rank60 : P3_7_1.BankOK src60.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3207_702 28173

theorem width60 : Lower6960.HelperSource.WidthGuard src60.bank 179701 2372 src60.reserve := requestWidth (by decide)

def ends60 : List ℕ := [2372, 2373, 2377]

theorem inside60 : Research6966.TerminalBanks.inside src60.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover60 : Cover (Triangular src60) 2377 2372 ends60 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src600 : Request := ⟨⟨⟨2142,2988,644,288468⟩,294843626291200,2182334193151⟩,6,2,1,308216,4⟩

theorem rank600 : P3_7_1.BankOK src600.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 288468


def ends600 : List ℕ := [2372, 2373, 2377]





theorem cover600 : Cover (Triangular src600) 2377 2372 ends600 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src601 : Request := ⟨⟨⟨2604,3632,783,250768⟩,529573399756800,4762676203208⟩,6,2,1,308216,4⟩

theorem rank601 : P3_7_1.BankOK src601.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3632_783 250768


def ends601 : List ℕ := [2372, 2373, 2377]





theorem cover601 : Cover (Triangular src601) 2377 2372 ends601 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src602 : Request := ⟨⟨⟨3204,4469,963,312366⟩,985801076244480,10908475007192⟩,10,2,1,308216,4⟩

theorem rank602 : P3_7_1.BankOK src602.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3204_4469_963 312366


def ends602 : List ℕ := [2372, 2373, 2377]




theorem cover602 : Cover (Triangular src602) 2377 2372 ends602 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src603 : Request := ⟨⟨⟨2653,3700,797,537785⟩,559623274233856,5125966017010⟩,13,2,1,308216,4⟩

theorem rank603 : P3_7_1.BankOK src603.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2653_3700_797 537785


def ends603 : List ℕ := [2372, 2373, 2377]




theorem cover603 : Cover (Triangular src603) 2377 2372 ends603 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src604 : Request := ⟨⟨⟨3952,5513,1188,351669⟩,1849652950859776,25253930148456⟩,13,2,1,308216,4⟩

theorem rank604 : P3_7_1.BankOK src604.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3952_5513_1188 351669


def ends604 : List ℕ := [2372, 2373, 2377]




theorem cover604 : Cover (Triangular src604) 2377 2372 ends604 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src605 : Request := ⟨⟨⟨3960,5524,1189,411383⟩,1859229637672960,25433134016061⟩,16,2,1,308216,4⟩

theorem rank605 : P3_7_1.BankOK src605.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3960_5524_1189 411383


def ends605 : List ℕ := [2372, 2373, 2377]




theorem cover605 : Cover (Triangular src605) 2377 2372 ends605 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src606 : Request := ⟨⟨⟨5575,7776,1675,583343⟩,5188554299801600,99879364782516⟩,27,2,1,308216,4⟩

theorem rank606 : P3_7_1.BankOK src606.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5575_7776_1675 583343


def ends606 : List ℕ := [2372, 2373, 2377]




theorem cover606 : Cover (Triangular src606) 2377 2372 ends606 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src607 : Request := ⟨⟨⟨1795,2504,539,164861⟩,173420665896960,1075830269751⟩,0,2,1,308236,3⟩

theorem rank607 : P3_7_1.BankOK src607.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1795_2504_539 164861


def ends607 : List ℕ := [2372, 2373, 2377]





theorem cover607 : Cover (Triangular src607) 2377 2372 ends607 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src608 : Request := ⟨⟨⟨1755,2448,527,185895⟩,162095945482240,982925287294⟩,1,2,1,308236,3⟩

theorem rank608 : P3_7_1.BankOK src608.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 185895


def ends608 : List ℕ := [2372, 2373, 2377]





theorem cover608 : Cover (Triangular src608) 2377 2372 ends608 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src609 : Request := ⟨⟨⟨1755,2448,527,212252⟩,162095945482240,982925287294⟩,2,2,1,308236,3⟩

theorem rank609 : P3_7_1.BankOK src609.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 212252


def ends609 : List ℕ := [2372, 2373, 2377]





theorem cover609 : Cover (Triangular src609) 2377 2372 ends609 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src61 : Request := ⟨⟨⟨2312,3207,724,23869⟩,382338138112000,3001726552718⟩,63,2,1,257191,48⟩

theorem rank61 : P3_7_1.BankOK src61.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3207_724 23869

theorem width61 : Lower6960.HelperSource.WidthGuard src61.bank 179701 2372 src61.reserve := requestWidth (by decide)

def ends61 : List ℕ := [2373, 2377]

theorem inside61 : Research6966.TerminalBanks.inside src61.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover61 : Cover (Triangular src61) 2377 2372 ends61 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src610 : Request := ⟨⟨⟨2105,2936,632,240448⟩,279542980935680,2032452241748⟩,4,2,1,308236,3⟩

theorem rank610 : P3_7_1.BankOK src610.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2936_632 240448


def ends610 : List ℕ := [2372, 2373, 2377]





theorem cover610 : Cover (Triangular src610) 2377 2372 ends610 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src611 : Request := ⟨⟨⟨2142,2988,644,302767⟩,294843626291200,2182334193151⟩,6,2,1,308236,3⟩

theorem rank611 : P3_7_1.BankOK src611.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 302767


def ends611 : List ℕ := [2372, 2373, 2377]





theorem cover611 : Cover (Triangular src611) 2377 2372 ends611 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src612 : Request := ⟨⟨⟨2601,3628,781,263232⟩,527181781925888,4736360367482⟩,6,2,1,308236,3⟩

theorem rank612 : P3_7_1.BankOK src612.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3628_781 263232


def ends612 : List ℕ := [2372, 2373, 2377]





theorem cover612 : Cover (Triangular src612) 2377 2372 ends612 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src613 : Request := ⟨⟨⟨2653,3700,797,377345⟩,559623274233856,5125966017010⟩,10,2,1,308236,3⟩

theorem rank613 : P3_7_1.BankOK src613.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2653_3700_797 377345


def ends613 : List ℕ := [2372, 2373, 2377]





theorem cover613 : Cover (Triangular src613) 2377 2372 ends613 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src614 : Request := ⟨⟨⟨3204,4469,963,327861⟩,985801076244480,10908475007192⟩,10,2,1,308236,3⟩

theorem rank614 : P3_7_1.BankOK src614.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3204_4469_963 327861


def ends614 : List ℕ := [2372, 2373, 2377]




theorem cover614 : Cover (Triangular src614) 2377 2372 ends614 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src615 : Request := ⟨⟨⟨3953,5514,1187,369091⟩,1849512334196736,25252070181474⟩,13,2,1,308236,3⟩

theorem rank615 : P3_7_1.BankOK src615.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3953_5514_1187 369091


def ends615 : List ℕ := [2372, 2373, 2377]




theorem cover615 : Cover (Triangular src615) 2377 2372 ends615 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src616 : Request := ⟨⟨⟨3960,5524,1189,431728⟩,1859229637672960,25433134016061⟩,16,2,1,308236,3⟩

theorem rank616 : P3_7_1.BankOK src616.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3960_5524_1189 431728


def ends616 : List ℕ := [2372, 2373, 2377]




theorem cover616 : Cover (Triangular src616) 2377 2372 ends616 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src617 : Request := ⟨⟨⟨5574,7775,1674,612285⟩,5184111810969600,99791494771586⟩,27,2,1,308236,3⟩

theorem rank617 : P3_7_1.BankOK src617.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5574_7775_1674 612285


def ends617 : List ℕ := [2372, 2373, 2377]




theorem cover617 : Cover (Triangular src617) 2377 2372 ends617 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src618 : Request := ⟨⟨⟨1796,2505,539,172662⟩,173636753817600,1077212992491⟩,0,2,1,308250,2⟩

theorem rank618 : P3_7_1.BankOK src618.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1796_2505_539 172662


def ends618 : List ℕ := [2372, 2373, 2377]





theorem cover618 : Cover (Triangular src618) 2377 2372 ends618 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src619 : Request := ⟨⟨⟨1755,2448,527,194704⟩,162095945482240,982925287294⟩,1,2,1,308250,2⟩

theorem rank619 : P3_7_1.BankOK src619.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 194704


def ends619 : List ℕ := [2372, 2373, 2377]





theorem cover619 : Cover (Triangular src619) 2377 2372 ends619 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src62 : Request := ⟨⟨⟨2287,3175,702,23574⟩,364515722002432,2837502581224⟩,63,2,1,257191,49⟩

theorem rank62 : P3_7_1.BankOK src62.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2287_3175_702 23574

theorem width62 : Lower6960.HelperSource.WidthGuard src62.bank 179701 2372 src62.reserve := requestWidth (by decide)

def ends62 : List ℕ := [2372, 2373, 2377]

theorem inside62 : Research6966.TerminalBanks.inside src62.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover62 : Cover (Triangular src62) 2377 2372 ends62 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src620 : Request := ⟨⟨⟨1785,2490,537,219841⟩,170783777751040,1053541809432⟩,2,2,1,308250,2⟩

theorem rank620 : P3_7_1.BankOK src620.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1785_2490_537 219841


def ends620 : List ℕ := [2372, 2373, 2377]





theorem cover620 : Cover (Triangular src620) 2377 2372 ends620 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src621 : Request := ⟨⟨⟨2105,2936,632,251833⟩,279542980935680,2032452241748⟩,4,2,1,308250,2⟩

theorem rank621 : P3_7_1.BankOK src621.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2936_632 251833


def ends621 : List ℕ := [2372, 2373, 2377]





theorem cover621 : Cover (Triangular src621) 2377 2372 ends621 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src622 : Request := ⟨⟨⟨2142,2988,644,317124⟩,294843626291200,2182334193151⟩,6,2,1,308250,2⟩

theorem rank622 : P3_7_1.BankOK src622.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 317124


def ends622 : List ℕ := [2372, 2373, 2377]





theorem cover622 : Cover (Triangular src622) 2377 2372 ends622 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources47

section Pack_R6970Height2313CommonSources48

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src623 : Request := ⟨⟨⟨2605,3634,782,275557⟩,529512502394880,4766365110730⟩,6,2,1,308250,2⟩

theorem rank623 : P3_7_1.BankOK src623.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3634_782 275557


def ends623 : List ℕ := [2372, 2373, 2377]





theorem cover623 : Cover (Triangular src623) 2377 2372 ends623 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src624 : Request := ⟨⟨⟨2653,3700,797,395215⟩,559623274233856,5125966017010⟩,10,2,1,308250,2⟩

theorem rank624 : P3_7_1.BankOK src624.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2653_3700_797 395215


def ends624 : List ℕ := [2372, 2373, 2377]





theorem cover624 : Cover (Triangular src624) 2377 2372 ends624 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src625 : Request := ⟨⟨⟨3204,4469,963,343413⟩,985801076244480,10908475007192⟩,10,2,1,308250,2⟩

theorem rank625 : P3_7_1.BankOK src625.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3204_4469_963 343413


def ends625 : List ℕ := [2372, 2373, 2377]




theorem cover625 : Cover (Triangular src625) 2377 2372 ends625 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src626 : Request := ⟨⟨⟨3953,5514,1187,386560⟩,1849512334196736,25252070181474⟩,13,2,1,308250,2⟩

theorem rank626 : P3_7_1.BankOK src626.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3953_5514_1187 386560


def ends626 : List ℕ := [2372, 2373, 2377]




theorem cover626 : Cover (Triangular src626) 2377 2372 ends626 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src627 : Request := ⟨⟨⟨3960,5524,1189,452148⟩,1859229637672960,25433134016061⟩,16,2,1,308250,2⟩

theorem rank627 : P3_7_1.BankOK src627.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3960_5524_1189 452148


def ends627 : List ℕ := [2372, 2373, 2377]




theorem cover627 : Cover (Triangular src627) 2377 2372 ends627 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src628 : Request := ⟨⟨⟨5574,7775,1674,641254⟩,5184111810969600,99791494771586⟩,27,2,1,308250,2⟩

theorem rank628 : P3_7_1.BankOK src628.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5574_7775_1674 641254


def ends628 : List ℕ := [2372, 2373, 2377]




theorem cover628 : Cover (Triangular src628) 2377 2372 ends628 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src629 : Request := ⟨⟨⟨1800,2511,540,180454⟩,174749067509760,1087105140167⟩,0,2,1,308257,1⟩

theorem rank629 : P3_7_1.BankOK src629.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1800_2511_540 180454


def ends629 : List ℕ := [2372, 2373, 2377]





theorem cover629 : Cover (Triangular src629) 2377 2372 ends629 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src63 : Request := ⟨⟨⟨2301,3207,702,25043⟩,369529993297920,2930605494152⟩,63,2,1,257191,49⟩

theorem rank63 : P3_7_1.BankOK src63.bank := 
  _root_.Research6970.Height2313.Physical.bank_2301_3207_702 25043

theorem width63 : Lower6960.HelperSource.WidthGuard src63.bank 179701 2372 src63.reserve := requestWidth (by decide)

def ends63 : List ℕ := [2372, 2373, 2377]

theorem inside63 : Research6966.TerminalBanks.inside src63.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover63 : Cover (Triangular src63) 2377 2372 ends63 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src630 : Request := ⟨⟨⟨1752,2444,525,203747⟩,161010208735232,974873455884⟩,1,2,1,308257,1⟩

theorem rank630 : P3_7_1.BankOK src630.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2444_525 203747


def ends630 : List ℕ := [2372, 2373, 2377]





theorem cover630 : Cover (Triangular src630) 2377 2372 ends630 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src631 : Request := ⟨⟨⟨1785,2490,537,229860⟩,170783777751040,1053541809432⟩,2,2,1,308257,1⟩

theorem rank631 : P3_7_1.BankOK src631.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1785_2490_537 229860


def ends631 : List ℕ := [2372, 2373, 2377]





theorem cover631 : Cover (Triangular src631) 2377 2372 ends631 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src632 : Request := ⟨⟨⟨2088,2914,622,240534⟩,271204194451456,1959329457697⟩,3,2,1,308257,1⟩

theorem rank632 : P3_7_1.BankOK src632.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2088_2914_622 240534


def ends632 : List ℕ := [2372, 2373, 2377]





theorem cover632 : Cover (Triangular src632) 2377 2372 ends632 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src633 : Request := ⟨⟨⟨2109,2942,632,263053⟩,280732086566912,2045844620216⟩,4,2,1,308257,1⟩

theorem rank633 : P3_7_1.BankOK src633.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2109_2942_632 263053


def ends633 : List ℕ := [2372, 2373, 2377]





theorem cover633 : Cover (Triangular src633) 2377 2372 ends633 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src634 : Request := ⟨⟨⟨2142,2988,644,331546⟩,294843626291200,2182334193151⟩,6,2,1,308257,1⟩

theorem rank634 : P3_7_1.BankOK src634.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 331546


def ends634 : List ℕ := [2372, 2373, 2377]





theorem cover634 : Cover (Triangular src634) 2377 2372 ends634 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src635 : Request := ⟨⟨⟨2653,3700,797,413169⟩,559623274233856,5125966017010⟩,10,2,1,308257,1⟩

theorem rank635 : P3_7_1.BankOK src635.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2653_3700_797 413169


def ends635 : List ℕ := [2372, 2373, 2377]





theorem cover635 : Cover (Triangular src635) 2377 2372 ends635 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src636 : Request := ⟨⟨⟨3202,4467,961,359019⟩,982866902384640,10875115635131⟩,10,2,1,308257,1⟩

theorem rank636 : P3_7_1.BankOK src636.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4467_961 359019


def ends636 : List ℕ := [2372, 2373, 2377]




theorem cover636 : Cover (Triangular src636) 2377 2372 ends636 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src637 : Request := ⟨⟨⟨3176,4432,947,456586⟩,954371090677760,10482540453677⟩,13,2,1,308257,1⟩

theorem rank637 : P3_7_1.BankOK src637.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3176_4432_947 456586


def ends637 : List ℕ := [2372, 2373, 2377]




theorem cover637 : Cover (Triangular src637) 2377 2372 ends637 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src638 : Request := ⟨⟨⟨3953,5514,1187,404101⟩,1849512334196736,25252070181474⟩,13,2,1,308257,1⟩

theorem rank638 : P3_7_1.BankOK src638.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3953_5514_1187 404101


def ends638 : List ℕ := [2372, 2373, 2377]




theorem cover638 : Cover (Triangular src638) 2377 2372 ends638 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src639 : Request := ⟨⟨⟨4730,6599,1420,588021⟩,3167380985610240,51772293031740⟩,22,2,1,308257,1⟩

theorem rank639 : P3_7_1.BankOK src639.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4730_6599_1420 588021


def ends639 : List ℕ := [2372, 2373, 2377]




theorem cover639 : Cover (Triangular src639) 2377 2372 ends639 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src64 : Request := ⟨⟨⟨2816,3905,882,30467⟩,690700839813120,6598128215989⟩,85,2,1,257191,50⟩

theorem rank64 : P3_7_1.BankOK src64.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3905_882 30467

theorem width64 : Lower6960.HelperSource.WidthGuard src64.bank 179701 2372 src64.reserve := requestWidth (by decide)

def ends64 : List ℕ := [2372, 2377]

theorem inside64 : Research6966.TerminalBanks.inside src64.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover64 : Cover (Triangular src64) 2377 2372 ends64 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src640 : Request := ⟨⟨⟨1002,1395,301,66320⟩,30238219960320,104105680031⟩,0,3,1,386081,1⟩

theorem rank640 : P3_7_1.BankOK src640.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 66320


def ends640 : List ℕ := [2372, 2373, 2377]





theorem cover640 : Cover (Triangular src640) 2377 2372 ends640 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src641 : Request := ⟨⟨⟨1002,1395,301,75732⟩,30238219960320,104105680031⟩,1,3,1,386081,1⟩

theorem rank641 : P3_7_1.BankOK src641.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 75732


def ends641 : List ℕ := [2372, 2373, 2377]





theorem cover641 : Cover (Triangular src641) 2377 2372 ends641 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src642 : Request := ⟨⟨⟨989,1379,296,91143⟩,28996793008128,99015216989⟩,2,3,1,385787,1⟩

theorem rank642 : P3_7_1.BankOK src642.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_989_1379_296 91143








def src643 : Request := ⟨⟨⟨1188,1658,355,102818⟩,50157848100864,206296069946⟩,4,3,1,385787,1⟩

theorem rank643 : P3_7_1.BankOK src643.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1188_1658_355 102818








def src644 : Request := ⟨⟨⟨1453,2023,436,108268⟩,91990931537920,459151377566⟩,6,3,1,386081,1⟩

theorem rank644 : P3_7_1.BankOK src644.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_436 108268


def ends644 : List ℕ := [2372, 2373, 2377]





theorem cover644 : Cover (Triangular src644) 2377 2372 ends644 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src645 : Request := ⟨⟨⟨1757,2442,529,116922⟩,162978555494400,978079044011⟩,8,3,1,385787,1⟩

theorem rank645 : P3_7_1.BankOK src645.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1757_2442_529 116922








def src646 : Request := ⟨⟨⟨1754,2442,527,136727⟩,161889503936512,975196209190⟩,10,3,1,386081,1⟩

theorem rank646 : P3_7_1.BankOK src646.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_527 136727


def ends646 : List ℕ := [2372, 2373, 2377]





theorem cover646 : Cover (Triangular src646) 2377 2372 ends646 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src647 : Request := ⟨⟨⟨2104,2930,632,152563⟩,279246119370752,2019119590628⟩,13,3,1,386081,1⟩

theorem rank647 : P3_7_1.BankOK src647.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2104_2930_632 152563


def ends647 : List ℕ := [2372, 2373, 2377]





theorem cover647 : Cover (Triangular src647) 2377 2372 ends647 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src648 : Request := ⟨⟨⟨3207,4465,963,189662⟩,987866575405056,10877088344236⟩,20,3,1,386081,1⟩

theorem rank648 : P3_7_1.BankOK src648.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3207_4465_963 189662


def ends648 : List ℕ := [2372, 2373, 2377]




theorem cover648 : Cover (Triangular src648) 2377 2372 ends648 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src649 : Request := ⟨⟨⟨2998,4178,897,230760⟩,804909730758656,8310192816141⟩,24,3,1,386081,1⟩

theorem rank649 : P3_7_1.BankOK src649.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2998_4178_897 230760

theorem width649 : Lower6960.HelperSource.WidthGuard src649.bank 179701 2372 src649.reserve := requestWidth (by decide)

def ends649 : List ℕ := [2372, 2373, 2377]

theorem inside649 : Research6966.TerminalBanks.inside src649.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover649 : Cover (Triangular src649) 2377 2372 ends649 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src65 : Request := ⟨⟨⟨2804,3905,882,31694⟩,684119132209152,6598128215989⟩,85,2,1,257191,50⟩

theorem rank65 : P3_7_1.BankOK src65.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2804_3905_882 31694
















def src651 : Request := ⟨⟨⟨5714,7953,1716,383816⟩,5584397632012288,109428971647179⟩,50,3,1,386081,1⟩

theorem rank651 : P3_7_1.BankOK src651.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5714_7953_1716 383816


def ends651 : List ℕ := [2372, 2373, 2377]




theorem cover651 : Cover (Triangular src651) 2377 2372 ends651 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources48

section Pack_R6970Height2313CommonSources50

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src681 : Request := ⟨⟨⟨1203,1674,362,111892⟩,52356525326336,216028185312⟩,6,3,1,386081,5⟩

theorem rank681 : P3_7_1.BankOK src681.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_362 111892


def ends681 : List ℕ := [2372, 2373, 2377]





theorem cover681 : Cover (Triangular src681) 2377 2372 ends681 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src682 : Request := ⟨⟨⟨1739,2426,518,102704⟩,156740461527040,942050892054⟩,8,3,1,385787,5⟩

theorem rank682 : P3_7_1.BankOK src682.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1739_2426_518 102704








def src683 : Request := ⟨⟨⟨1749,2436,522,118471⟩,159695745318912,960344122766⟩,10,3,1,385787,5⟩

theorem rank683 : P3_7_1.BankOK src683.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1749_2436_522 118471








def src684 : Request := ⟨⟨⟨2105,2930,632,107648⟩,279542980935680,2019119590628⟩,10,3,1,386081,5⟩

theorem rank684 : P3_7_1.BankOK src684.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2930_632 107648


def ends684 : List ℕ := [2372, 2373, 2377]





theorem cover684 : Cover (Triangular src684) 2377 2372 ends684 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src685 : Request := ⟨⟨⟨3207,4465,963,193465⟩,987866575405056,10877088344236⟩,25,3,1,386081,5⟩

theorem rank685 : P3_7_1.BankOK src685.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3207_4465_963 193465


def ends685 : List ℕ := [2372, 2373, 2377]




theorem cover685 : Cover (Triangular src685) 2377 2372 ends685 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src686 : Request := ⟨⟨⟨9988,13890,3010,496995⟩,29894270850433024,1021142236441759⟩,85,3,1,386081,5⟩

theorem rank686 : P3_7_1.BankOK src686.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_9988_13890_3010 496995


def ends686 : List ℕ := [2372, 2373, 2377]




theorem cover686 : Cover (Triangular src686) 2377 2372 ends686 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src687 : Request := ⟨⟨⟨1002,1395,301,53282⟩,30238219960320,104105680031⟩,0,3,1,386081,6⟩

theorem rank687 : P3_7_1.BankOK src687.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 53282


def ends687 : List ℕ := [2372, 2373, 2377]





theorem cover687 : Cover (Triangular src687) 2377 2372 ends687 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src688 : Request := ⟨⟨⟨1193,1658,361,57031⟩,51280444129280,209005943830⟩,1,3,1,385787,6⟩

theorem rank688 : P3_7_1.BankOK src688.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 57031








def src689 : Request := ⟨⟨⟨1177,1642,355,64022⟩,49125646139392,199962033930⟩,2,3,1,385787,6⟩

theorem rank689 : P3_7_1.BankOK src689.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1177_1642_355 64022








def src69 : Request := ⟨⟨⟨2816,3905,882,27027⟩,690700839813120,6598128215989⟩,85,2,1,257191,52⟩

theorem rank69 : P3_7_1.BankOK src69.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3905_882 27027

theorem width69 : Lower6960.HelperSource.WidthGuard src69.bank 179701 2372 src69.reserve := requestWidth (by decide)

def ends69 : List ℕ := [2372, 2377]

theorem inside69 : Research6966.TerminalBanks.inside src69.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover69 : Cover (Triangular src69) 2377 2372 ends69 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src690 : Request := ⟨⟨⟨1177,1642,355,71727⟩,49125646139392,199962033930⟩,3,3,1,385787,6⟩

theorem rank690 : P3_7_1.BankOK src690.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1177_1642_355 71727








def src691 : Request := ⟨⟨⟨1181,1642,355,80973⟩,49499685781504,199962033930⟩,4,3,1,385787,6⟩

theorem rank691 : P3_7_1.BankOK src691.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1181_1642_355 80973








def src692 : Request := ⟨⟨⟨1744,2426,527,109230⟩,159832701140992,954787561062⟩,10,3,1,386081,6⟩

theorem rank692 : P3_7_1.BankOK src692.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1744_2426_527 109230


def ends692 : List ℕ := [2372, 2373, 2377]





theorem cover692 : Cover (Triangular src692) 2377 2372 ends692 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src693 : Request := ⟨⟨⟨3208,4465,963,152535⟩,988555580538880,10877088344236⟩,20,3,1,386081,6⟩

theorem rank693 : P3_7_1.BankOK src693.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3208_4465_963 152535


def ends693 : List ℕ := [2372, 2373, 2377]




theorem cover693 : Cover (Triangular src693) 2377 2372 ends693 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src694 : Request := ⟨⟨⟨3959,5512,1189,217915⟩,1858179765370880,25255771038451⟩,32,3,1,386081,6⟩

theorem rank694 : P3_7_1.BankOK src694.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3959_5512_1189 217915


def ends694 : List ℕ := [2372, 2373, 2377]




theorem cover694 : Cover (Triangular src694) 2377 2372 ends694 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src695 : Request := ⟨⟨⟨3205,4460,967,490796⟩,989609234268160,10873035897009⟩,40,3,1,386081,6⟩

theorem rank695 : P3_7_1.BankOK src695.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3205_4460_967 490796


def ends695 : List ℕ := [2372, 2373, 2377]




theorem cover695 : Cover (Triangular src695) 2377 2372 ends695 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src696 : Request := ⟨⟨⟨5714,7953,1716,308552⟩,5584397632012288,109428971647179⟩,50,3,1,386081,6⟩

theorem rank696 : P3_7_1.BankOK src696.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5714_7953_1716 308552


def ends696 : List ℕ := [2372, 2373, 2377]




theorem cover696 : Cover (Triangular src696) 2377 2372 ends696 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src697 : Request := ⟨⟨⟨8281,11517,2498,502855⟩,17051587732307968,483050333667183⟩,85,3,1,386081,6⟩

theorem rank697 : P3_7_1.BankOK src697.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8281_11517_2498 502855


def ends697 : List ℕ := [2372, 2373, 2377]




theorem cover697 : Cover (Triangular src697) 2377 2372 ends697 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src698 : Request := ⟨⟨⟨1002,1395,301,50764⟩,30238219960320,104105680031⟩,0,3,1,386081,7⟩

theorem rank698 : P3_7_1.BankOK src698.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 50764


def ends698 : List ℕ := [2372, 2373, 2377]





theorem cover698 : Cover (Triangular src698) 2377 2372 ends698 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src699 : Request := ⟨⟨⟨1200,1670,361,60066⟩,51955677528064,213911086908⟩,2,3,1,386081,7⟩

theorem rank699 : P3_7_1.BankOK src699.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1200_1670_361 60066


def ends699 : List ℕ := [2372, 2373, 2377]





theorem cover699 : Cover (Triangular src699) 2377 2372 ends699 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src7 : Request := ⟨⟨⟨2287,3175,702,23764⟩,364515722002432,2837502581224⟩,85,1,1,128595,65⟩

theorem rank7 : P3_7_1.BankOK src7.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2287_3175_702 23764

theorem width7 : Lower6960.HelperSource.WidthGuard src7.bank 179701 2372 src7.reserve := requestWidth (by decide)

def ends7 : List ℕ := [2372, 2373, 2377]

theorem inside7 : Research6966.TerminalBanks.inside src7.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover7 : Cover (Triangular src7) 2377 2372 ends7 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src70 : Request := ⟨⟨⟨2601,3625,819,31694⟩,546534142771200,4901614794409⟩,85,2,1,257191,53⟩

theorem rank70 : P3_7_1.BankOK src70.bank := 
  _root_.Research6970.Height2313.Physical.bank_2601_3625_819 31694

theorem width70 : Lower6960.HelperSource.WidthGuard src70.bank 179701 2372 src70.reserve := requestWidth (by decide)

def ends70 : List ℕ := [2372, 2373, 2377]

theorem inside70 : Research6966.TerminalBanks.inside src70.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover70 : Cover (Triangular src70) 2377 2372 ends70 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src700 : Request := ⟨⟨⟨1203,1674,361,75859⟩,52246486712320,215563369662⟩,4,3,1,386081,7⟩

theorem rank700 : P3_7_1.BankOK src700.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_361 75859


def ends700 : List ℕ := [2372, 2373, 2377]





theorem cover700 : Cover (Triangular src700) 2377 2372 ends700 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src701 : Request := ⟨⟨⟨1755,2440,529,103927⟩,162563969515520,975504013836⟩,10,3,1,385787,7⟩

theorem rank701 : P3_7_1.BankOK src701.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2440_529 103927








def src702 : Request := ⟨⟨⟨2554,3564,770,128447⟩,500675730472960,4423526519142⟩,16,3,1,385787,7⟩

theorem rank702 : P3_7_1.BankOK src702.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2554_3564_770 128447








def src703 : Request := ⟨⟨⟨3176,4417,963,173949⟩,966632758837248,10505224384092⟩,25,3,1,386081,7⟩

theorem rank703 : P3_7_1.BankOK src703.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3176_4417_963 173949


def ends703 : List ℕ := [2372, 2373, 2377]




theorem cover703 : Cover (Triangular src703) 2377 2372 ends703 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src704 : Request := ⟨⟨⟨3212,4464,967,471331⟩,994450506514432,10904451073769⟩,40,3,1,385787,7⟩

theorem rank704 : P3_7_1.BankOK src704.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3212_4464_967 471331







def src705 : Request := ⟨⟨⟨6871,9588,2058,379665⟩,9688932169023488,230181280555220⟩,65,3,1,385787,7⟩

theorem rank705 : P3_7_1.BankOK src705.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6871_9588_2058 379665







def src706 : Request := ⟨⟨⟨10031,13953,3010,630139⟩,30182935399235584,1036125345444439⟩,110,3,1,386081,7⟩

theorem rank706 : P3_7_1.BankOK src706.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10031_13953_3010 630139


def ends706 : List ℕ := [2372, 2373, 2377]




theorem cover706 : Cover (Triangular src706) 2377 2372 ends706 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src707 : Request := ⟨⟨⟨994,1387,296,50233⟩,29325348569088,100873788737⟩,0,3,1,385787,8⟩

theorem rank707 : P3_7_1.BankOK src707.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_994_1387_296 50233








def src708 : Request := ⟨⟨⟨1203,1674,361,51961⟩,52246486712320,215563369662⟩,1,3,1,386081,8⟩

theorem rank708 : P3_7_1.BankOK src708.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_361 51961


def ends708 : List ℕ := [2372, 2373, 2377]





theorem cover708 : Cover (Triangular src708) 2377 2372 ends708 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src709 : Request := ⟨⟨⟨1199,1666,361,57003⟩,51858930925568,212267437130⟩,2,3,1,385787,8⟩

theorem rank709 : P3_7_1.BankOK src709.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1199_1666_361 57003








end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources50

section Pack_R6970Height2313CommonSources52

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src739 : Request := ⟨⟨⟨10041,13954,3018,385246⟩,30311585010679808,1038514136880293⟩,85,3,1,385787,10⟩

theorem rank739 : P3_7_1.BankOK src739.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10041_13954_3018 385246







def src74 : Request := ⟨⟨⟨2588,3593,793,27186⟩,527385327042560,4645717944219⟩,85,2,1,257191,55⟩

theorem rank74 : P3_7_1.BankOK src74.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2588_3593_793 27186

theorem width74 : Lower6960.HelperSource.WidthGuard src74.bank 179701 2372 src74.reserve := requestWidth (by decide)

def ends74 : List ℕ := [2372, 2373, 2377]

theorem inside74 : Research6966.TerminalBanks.inside src74.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover74 : Cover (Triangular src74) 2377 2372 ends74 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src740 : Request := ⟨⟨⟨992,1379,301,40093⟩,29567671336960,100313940775⟩,0,3,1,385787,11⟩

theorem rank740 : P3_7_1.BankOK src740.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 40093








def src741 : Request := ⟨⟨⟨1002,1395,301,46222⟩,30238219960320,104105680031⟩,1,3,1,386081,11⟩

theorem rank741 : P3_7_1.BankOK src741.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 46222


def ends741 : List ℕ := [2372, 2373, 2377]





theorem cover741 : Cover (Triangular src741) 2377 2372 ends741 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src742 : Request := ⟨⟨⟨1002,1395,301,53780⟩,30238219960320,104105680031⟩,2,3,1,386081,11⟩

theorem rank742 : P3_7_1.BankOK src742.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 53780


def ends742 : List ℕ := [2372, 2373, 2377]





theorem cover742 : Cover (Triangular src742) 2377 2372 ends742 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src743 : Request := ⟨⟨⟨1204,1674,362,60253⟩,52453872238592,216028185312⟩,4,3,1,385787,11⟩

theorem rank743 : P3_7_1.BankOK src743.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1204_1674_362 60253








def src744 : Request := ⟨⟨⟨1757,2442,528,83328⟩,162743991402496,976638095087⟩,10,3,1,385787,11⟩

theorem rank744 : P3_7_1.BankOK src744.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1757_2442_528 83328








def src745 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,16,3,1,385787,11⟩

theorem rank745 : P3_7_1.BankOK src745.bank := by
  simpa only [src745, _root_.Research6969.TransitionBanks.bank270] using _root_.Research6969.TransitionBanks.rank270 102908








def src746 : Request := ⟨⟨⟨3961,5504,1197,133477⟩,1869808724869120,25269814668608⟩,25,3,1,385787,11⟩

theorem rank746 : P3_7_1.BankOK src746.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3961_5504_1197 133477







def src747 : Request := ⟨⟨⟨4802,6682,1445,194495⟩,3320115406569472,54636500602517⟩,40,3,1,386081,11⟩

theorem rank747 : P3_7_1.BankOK src747.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4802_6682_1445 194495


def ends747 : List ℕ := [2372, 2373, 2377]




theorem cover747 : Cover (Triangular src747) 2377 2372 ends747 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src748 : Request := ⟨⟨⟨5708,7952,1716,1036553⟩,5571290233569280,109384694947514⟩,85,3,1,386081,11⟩

theorem rank748 : P3_7_1.BankOK src748.bank := 
  _root_.Research6970.Height2313.Physical.bank_5708_7952_1716 1036553


def ends748 : List ℕ := [2372, 2373, 2377]




theorem cover748 : Cover (Triangular src748) 2377 2372 ends748 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src749 : Request := ⟨⟨⟨6908,9626,2077,2090426⟩,9874987794825216,234809190715807⟩,110,3,1,386081,11⟩

theorem rank749 : P3_7_1.BankOK src749.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6908_9626_2077 2090426


def ends749 : List ℕ := [2372, 2373, 2377]




theorem cover749 : Cover (Triangular src749) 2377 2372 ends749 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src75 : Request := ⟨⟨⟨2606,3625,793,28173⟩,535631510110208,4780245027563⟩,85,2,1,257191,55⟩

theorem rank75 : P3_7_1.BankOK src75.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3625_793 28173








def src750 : Request := ⟨⟨⟨10031,13953,3010,503328⟩,30182935399235584,1036125345444439⟩,110,3,1,386081,11⟩

theorem rank750 : P3_7_1.BankOK src750.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10031_13953_3010 503328


def ends750 : List ℕ := [2372, 2373, 2377]




theorem cover750 : Cover (Triangular src750) 2377 2372 ends750 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src751 : Request := ⟨⟨⟨994,1387,296,39985⟩,29325348569088,100873788737⟩,0,3,1,385787,12⟩

theorem rank751 : P3_7_1.BankOK src751.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_994_1387_296 39985








def src752 : Request := ⟨⟨⟨1193,1658,361,40476⟩,51280444129280,209005943830⟩,1,3,1,385787,12⟩

theorem rank752 : P3_7_1.BankOK src752.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 40476








def src753 : Request := ⟨⟨⟨1201,1670,361,45113⟩,52052519026688,213911086908⟩,2,3,1,385787,12⟩

theorem rank753 : P3_7_1.BankOK src753.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1670_361 45113








def src754 : Request := ⟨⟨⟨1202,1674,361,57109⟩,52149455421440,215563369662⟩,4,3,1,385787,12⟩

theorem rank754 : P3_7_1.BankOK src754.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_361 57109








def src755 : Request := ⟨⟨⟨1455,2023,437,76426⟩,92435285278720,459971681523⟩,8,3,1,385787,12⟩

theorem rank755 : P3_7_1.BankOK src755.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1455_2023_437 76426








def src756 : Request := ⟨⟨⟨2086,2898,632,72186⟩,273930986455040,1949015201860⟩,10,3,1,385787,12⟩

theorem rank756 : P3_7_1.BankOK src756.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2086_2898_632 72186








def src757 : Request := ⟨⟨⟨2610,3628,791,93755⟩,536441886081024,4783573219221⟩,16,3,1,385787,12⟩

theorem rank757 : P3_7_1.BankOK src757.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_791 93755








def src758 : Request := ⟨⟨⟨3967,5512,1213,152623⟩,1895199936086016,25652240151764⟩,32,3,1,386081,12⟩

theorem rank758 : P3_7_1.BankOK src758.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3967_5512_1213 152623


def ends758 : List ℕ := [2372, 2373, 2377]




theorem cover758 : Cover (Triangular src758) 2377 2372 ends758 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src759 : Request := ⟨⟨⟨6907,9612,2077,277325⟩,9871790471380992,233711820700520⟩,65,3,1,386081,12⟩

theorem rank759 : P3_7_1.BankOK src759.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6907_9612_2077 277325


def ends759 : List ℕ := [2372, 2373, 2377]




theorem cover759 : Cover (Triangular src759) 2377 2372 ends759 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src76 : Request := ⟨⟨⟨2590,3601,775,31694⟩,519149091553280,4596144040553⟩,85,2,1,257387,56⟩

theorem rank76 : P3_7_1.BankOK src76.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2590_3601_775 31694

theorem width76 : Lower6960.HelperSource.WidthGuard src76.bank 179701 2372 src76.reserve := requestWidth (by decide)

def ends76 : List ℕ := [2373, 2377]

theorem inside76 : Research6966.TerminalBanks.inside src76.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover76 : Cover (Triangular src76) 2377 2372 ends76 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src760 : Request := ⟨⟨⟨5717,7952,1732,929481⟩,5630634927849472,110179534728296⟩,85,3,1,386081,12⟩

theorem rank760 : P3_7_1.BankOK src760.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5717_7952_1732 929481


def ends760 : List ℕ := [2372, 2373, 2377]




theorem cover760 : Cover (Triangular src760) 2377 2372 ends760 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src761 : Request := ⟨⟨⟨10032,13954,3010,342400⟩,30189665893220352,1036364370066239⟩,85,3,1,386081,12⟩

theorem rank761 : P3_7_1.BankOK src761.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10032_13954_3010 342400


def ends761 : List ℕ := [2372, 2373, 2377]




theorem cover761 : Cover (Triangular src761) 2377 2372 ends761 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src762 : Request := ⟨⟨⟨1003,1395,301,35655⟩,30305710243840,104105680031⟩,0,3,1,385787,13⟩

theorem rank762 : P3_7_1.BankOK src762.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1395_301 35655








def src763 : Request := ⟨⟨⟨992,1379,301,40050⟩,29567671336960,100313940775⟩,1,3,1,385787,13⟩

theorem rank763 : P3_7_1.BankOK src763.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 40050








def src764 : Request := ⟨⟨⟨1205,1674,368,41487⟩,53211572207616,218807905514⟩,2,3,1,386081,13⟩

theorem rank764 : P3_7_1.BankOK src764.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_368 41487


def ends764 : List ℕ := [2372, 2373, 2377]





theorem cover764 : Cover (Triangular src764) 2377 2372 ends764 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src765 : Request := ⟨⟨⟨1205,1674,365,46147⟩,52882002411520,217419999532⟩,3,3,1,385787,13⟩

theorem rank765 : P3_7_1.BankOK src765.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_365 46147








def src766 : Request := ⟨⟨⟨1444,2007,436,57255⟩,90721755332608,447571244646⟩,6,3,1,385787,13⟩

theorem rank766 : P3_7_1.BankOK src766.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1444_2007_436 57255








def src767 : Request := ⟨⟨⟨1735,2410,527,72320⟩,157993412853760,934671348902⟩,10,3,1,385787,13⟩

theorem rank767 : P3_7_1.BankOK src767.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1735_2410_527 72320








end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources52

section Pack_R6970Height2313CommonSources53

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src768 : Request := ⟨⟨⟨2604,3624,783,108744⟩,529573399756800,4729003348328⟩,20,3,1,386081,13⟩

theorem rank768 : P3_7_1.BankOK src768.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3624_783 108744


def ends768 : List ℕ := [2372, 2373, 2377]





theorem cover768 : Cover (Triangular src768) 2377 2372 ends768 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src77 : Request := ⟨⟨⟨2614,3625,819,24753⟩,552677752176640,4901614794409⟩,85,2,1,257191,56⟩

theorem rank77 : P3_7_1.BankOK src77.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2614_3625_819 24753

theorem width77 : Lower6960.HelperSource.WidthGuard src77.bank 179701 2372 src77.reserve := requestWidth (by decide)

def ends77 : List ℕ := [2373, 2377]

theorem inside77 : Research6966.TerminalBanks.inside src77.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover77 : Cover (Triangular src77) 2377 2372 ends77 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src770 : Request := ⟨⟨⟨2953,4105,897,120358⟩,778135319085056,7851902147204⟩,24,3,1,386081,13⟩

theorem rank770 : P3_7_1.BankOK src770.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2953_4105_897 120358

theorem width770 : Lower6960.HelperSource.WidthGuard src770.bank 179701 2372 src770.reserve := requestWidth (by decide)

def ends770 : List ℕ := [2372, 2373, 2377]

theorem inside770 : Research6966.TerminalBanks.inside src770.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover770 : Cover (Triangular src770) 2377 2372 ends770 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src772 : Request := ⟨⟨⟨3226,4481,979,168323⟩,1013646399897600,11145301432991⟩,32,3,1,385787,13⟩

theorem rank772 : P3_7_1.BankOK src772.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3226_4481_979 168323







def src773 : Request := ⟨⟨⟨2868,4001,866,493259⟩,709662672158720,7033975845920⟩,38,3,1,386081,13⟩

theorem rank773 : P3_7_1.BankOK src773.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2868_4001_866 493259

theorem width773 : Lower6960.HelperSource.WidthGuard src773.bank 179701 2372 src773.reserve := requestWidth (by decide)

def ends773 : List ℕ := [2372, 2373, 2377]

theorem inside773 : Research6966.TerminalBanks.inside src773.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover773 : Cover (Triangular src773) 2377 2372 ends773 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src774 : Request := ⟨⟨⟨4822,6698,1461,168085⟩,3379359256412160,55533598470879⟩,40,3,1,385787,13⟩

theorem rank774 : P3_7_1.BankOK src774.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4822_6698_1461 168085







def src775 : Request := ⟨⟨⟨5708,7952,1716,903339⟩,5571290233569280,109384694947514⟩,85,3,1,386081,13⟩

theorem rank775 : P3_7_1.BankOK src775.bank := 
  _root_.Research6970.Height2313.Physical.bank_5708_7952_1716 903339


def ends775 : List ℕ := [2372, 2373, 2377]




theorem cover775 : Cover (Triangular src775) 2377 2372 ends775 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src776 : Request := ⟨⟨⟨10044,13953,3042,430651⟩,30515504591142912,1044710637160035⟩,110,3,1,385787,13⟩

theorem rank776 : P3_7_1.BankOK src776.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10044_13953_3042 430651







def src777 : Request := ⟨⟨⟨1004,1395,305,32422⟩,30679368990720,105179950418⟩,0,3,1,385787,14⟩

theorem rank777 : P3_7_1.BankOK src777.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_305 32422








def src778 : Request := ⟨⟨⟨1003,1395,301,37725⟩,30305710243840,104105680031⟩,1,3,1,386081,14⟩

theorem rank778 : P3_7_1.BankOK src778.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1395_301 37725


def ends778 : List ℕ := [2372, 2373, 2377]





theorem cover778 : Cover (Triangular src778) 2377 2372 ends778 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src779 : Request := ⟨⟨⟨1456,2023,445,41082⟩,93862507577344,466511127281⟩,3,3,1,386081,14⟩

theorem rank779 : P3_7_1.BankOK src779.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 41082


def ends779 : List ℕ := [2372, 2373, 2377]





theorem cover779 : Cover (Triangular src779) 2377 2372 ends779 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src78 : Request := ⟨⟨⟨2600,3625,775,31694⟩,523640687820800,4695421657977⟩,85,2,1,257191,57⟩

theorem rank78 : P3_7_1.BankOK src78.bank := by
  simpa only [src78, _root_.Research6969.TerminalAuxBanks.bank45] using _root_.Research6969.PackedRanks.TerminalRanks44To47.rank45 31694

theorem width78 : Lower6960.HelperSource.WidthGuard src78.bank 179701 2372 src78.reserve := requestWidth (by decide)

def ends78 : List ℕ := [2372, 2377]

theorem inside78 : Research6966.TerminalBanks.inside src78.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover78 : Cover (Triangular src78) 2377 2372 ends78 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src780 : Request := ⟨⟨⟨1456,2023,445,52658⟩,93862507577344,466511127281⟩,6,3,1,386081,14⟩

theorem rank780 : P3_7_1.BankOK src780.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 52658


def ends780 : List ℕ := [2372, 2373, 2377]





theorem cover780 : Cover (Triangular src780) 2377 2372 ends780 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src781 : Request := ⟨⟨⟨1753,2439,527,67901⟩,161683200802816,971347212742⟩,10,3,1,386081,14⟩

theorem rank781 : P3_7_1.BankOK src781.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1753_2439_527 67901


def ends781 : List ℕ := [2372, 2373, 2377]





theorem cover781 : Cover (Triangular src781) 2377 2372 ends781 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src782 : Request := ⟨⟨⟨2104,2928,632,76109⟩,279246119370752,2014688622700⟩,13,3,1,386081,14⟩

theorem rank782 : P3_7_1.BankOK src782.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2104_2928_632 76109


def ends782 : List ℕ := [2372, 2373, 2377]





theorem cover782 : Cover (Triangular src782) 2377 2372 ends782 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src783 : Request := ⟨⟨⟨2114,2938,640,133319⟩,284938289807360,2056978448546⟩,20,3,1,385787,14⟩

theorem rank783 : P3_7_1.BankOK src783.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2114_2938_640 133319








def src784 : Request := ⟨⟨⟨3212,4465,971,93547⟩,997581528760320,10947490647200⟩,20,3,1,385787,14⟩

theorem rank784 : P3_7_1.BankOK src784.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3212_4465_971 93547







def src785 : Request := ⟨⟨⟨2811,3907,854,104562⟩,671327256576000,6445344460182⟩,22,3,1,386081,14⟩

theorem rank785 : P3_7_1.BankOK src785.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2811_3907_854 104562

theorem width785 : Lower6960.HelperSource.WidthGuard src785.bank 179701 2372 src785.reserve := requestWidth (by decide)

def ends785 : List ℕ := [2372, 2373, 2377]

theorem inside785 : Research6966.TerminalBanks.inside src785.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover785 : Cover (Triangular src785) 2377 2372 ends785 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src787 : Request := ⟨⟨⟨5722,7953,1724,190021⟩,5621799092224000,109826875558354⟩,50,3,1,385787,14⟩

theorem rank787 : P3_7_1.BankOK src787.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5722_7953_1724 190021







def src788 : Request := ⟨⟨⟨5710,7949,1719,824260⟩,5583086713569280,109400975585001⟩,85,3,1,386081,14⟩

theorem rank788 : P3_7_1.BankOK src788.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5710_7949_1719 824260


def ends788 : List ℕ := [2372, 2373, 2377]




theorem cover788 : Cover (Triangular src788) 2377 2372 ends788 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src789 : Request := ⟨⟨⟨8306,11557,2498,313104⟩,17166966842195968,488471451219103⟩,85,3,1,386081,14⟩

theorem rank789 : P3_7_1.BankOK src789.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8306_11557_2498 313104


def ends789 : List ℕ := [2372, 2373, 2377]




theorem cover789 : Cover (Triangular src789) 2377 2372 ends789 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src79 : Request := ⟨⟨⟨2614,3625,819,24021⟩,552677752176640,4901614794409⟩,85,2,1,257191,57⟩

theorem rank79 : P3_7_1.BankOK src79.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2614_3625_819 24021

theorem width79 : Lower6960.HelperSource.WidthGuard src79.bank 179701 2372 src79.reserve := requestWidth (by decide)

def ends79 : List ℕ := [2373, 2377]

theorem inside79 : Research6966.TerminalBanks.inside src79.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover79 : Cover (Triangular src79) 2377 2372 ends79 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src790 : Request := ⟨⟨⟨987,1377,296,31599⟩,28865915781120,98554239032⟩,0,3,1,385787,15⟩

theorem rank790 : P3_7_1.BankOK src790.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_987_1377_296 31599








def src791 : Request := ⟨⟨⟨1205,1674,368,32391⟩,53211572207616,218807905514⟩,1,3,1,386081,15⟩

theorem rank791 : P3_7_1.BankOK src791.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_368 32391


def ends791 : List ℕ := [2372, 2373, 2377]





theorem cover791 : Cover (Triangular src791) 2377 2372 ends791 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src792 : Request := ⟨⟨⟨1193,1658,361,35899⟩,51280444129280,209005943830⟩,2,3,1,385787,15⟩

theorem rank792 : P3_7_1.BankOK src792.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 35899








def src793 : Request := ⟨⟨⟨1193,1658,361,44997⟩,51280444129280,209005943830⟩,4,3,1,385787,15⟩

theorem rank793 : P3_7_1.BankOK src793.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 44997








def src794 : Request := ⟨⟨⟨1456,2023,445,59915⟩,93862507577344,466511127281⟩,8,3,1,386081,15⟩

theorem rank794 : P3_7_1.BankOK src794.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 59915


def ends794 : List ℕ := [2372, 2373, 2377]





theorem cover794 : Cover (Triangular src794) 2377 2372 ends794 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src795 : Request := ⟨⟨⟨2106,2926,636,58467⟩,281187434364928,2020172992773⟩,10,3,1,385787,15⟩

theorem rank795 : P3_7_1.BankOK src795.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2106_2926_636 58467








def src796 : Request := ⟨⟨⟨2104,2924,634,86036⟩,279918727659520,2010792257808⟩,16,3,1,385787,15⟩

theorem rank796 : P3_7_1.BankOK src796.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2104_2924_634 86036








end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources53

end ZMerged_Bundle6970_828b5b46b549b06d
