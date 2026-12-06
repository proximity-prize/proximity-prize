import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.R6970PhysicalRequestCompact_73
import ProximityPrize.SubmissionLower.Bundle6970_260481f54d2fe368_73
import ProximityPrize.SubmissionLower.Bundle6970_adf41cb1614b9a70_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks27_73
import ProximityPrize.SubmissionLower.Bundle6970_6ed322075960e0ab_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks60_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks64_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks68_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks73_73
import ProximityPrize.SubmissionLower.Bundle6970_ceea66e6500ee0de_73
import ProximityPrize.SubmissionLower.Z6969Pack0559_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Z6969FastCeil_73
import ProximityPrize.SubmissionLower.Z6969Pack0652_73
import ProximityPrize.SubmissionLower.Bundle6970_ec9790ff7fc8ae2f_73
import ProximityPrize.SubmissionLower.Bundle6970_fa0707633ba569a9_73
import ProximityPrize.SubmissionLower.Bundle6970_c51a423b59d0dd6b_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks47_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks50_73
import ProximityPrize.SubmissionLower.Z6969Pack0655_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks38_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks41_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks61_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks71_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks77_73
import ProximityPrize.SubmissionLower.Z6969Pack0558_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks56_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks31_73
import ProximityPrize.SubmissionLower.Bundle6970_fa78e5af1890b063_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks72_73
import ProximityPrize.SubmissionLower.Z6969Pack0648_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks63_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks54_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks65_73
import ProximityPrize.SubmissionLower.Z6969Pack0632_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks67_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks78_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks79_73

section Pack_R6970Height2313CommonSources03

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1001 : Request := ⟨⟨⟨1001,1395,307,12355⟩,30626026618880,105715278267⟩,8,3,1,385787,31⟩

theorem rank1001 : P3_7_1.BankOK src1001.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1001_1395_307 12355








def src1002 : Request := ⟨⟨⟨1452,2023,445,17590⟩,93286344425472,466511127281⟩,16,3,1,385787,31⟩

theorem rank1002 : P3_7_1.BankOK src1002.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1452_2023_445 17590







def src1003 : Request := ⟨⟨⟨2110,2929,647,31864⟩,286087808286720,2054078646343⟩,32,3,1,385787,31⟩

theorem rank1003 : P3_7_1.BankOK src1003.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2110_2929_647 31864
















def src1005 : Request := ⟨⟨⟨2768,3842,854,39931⟩,648553314385920,6106417618032⟩,45,3,1,385787,31⟩

theorem rank1005 : P3_7_1.BankOK src1005.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2768_3842_854 39931

theorem width1005 : Lower6960.HelperSource.WidthGuard src1005.bank 179701 2372 src1005.reserve := requestWidth (by decide)

def ends1005 : List ℕ := [2372, 2373, 2377]

theorem inside1005 : Research6966.TerminalBanks.inside src1005.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1005 : Cover (Triangular src1005) 2377 2372 ends1005 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1006 : Request := ⟨⟨⟨3963,5502,1213,50706⟩,1890924025610240,25502682687359⟩,65,3,1,385787,31⟩

theorem rank1006 : P3_7_1.BankOK src1006.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3963_5502_1213 50706







def src1007 : Request := ⟨⟨⟨5841,8110,1785,115771⟩,6044716112543744,120174411265203⟩,110,3,1,386081,31⟩

theorem rank1007 : P3_7_1.BankOK src1007.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5841_8110_1785 115771


def ends1007 : List ℕ := [2372, 2377]



theorem cover1007 : Cover (Triangular src1007) 2377 2372 ends1007 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1008 : Request := ⟨⟨⟨8333,11579,2548,102908⟩,17555013069701120,499124969898998⟩,145,3,1,385787,31⟩

theorem rank1008 : P3_7_1.BankOK src1008.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8333_11579_2548 102908







def src1009 : Request := ⟨⟨⟨562,781,176,6096⟩,5526256353280,10627925923⟩,0,3,1,385787,32⟩

theorem rank1009 : P3_7_1.BankOK src1009.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_176 6096


def ends1009 : List ℕ := [2372, 2377]




theorem cover1009 : Cover (Triangular src1009) 2377 2372 ends1009 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src101 : Request := ⟨⟨⟨2748,3824,812,151700⟩,614083158081536,5782986158433⟩,325,2,1,257191,4097⟩

theorem rank101 : P3_7_1.BankOK src101.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2748_3824_812 151700








def src1010 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,1,3,1,385787,32⟩

theorem rank1010 : P3_7_1.BankOK src1010.bank := by
  simpa only [src1010, _root_.Research6969.TransitionBanks.bank196] using _root_.Research6969.TransitionBanks.rank196 6858


def ends1010 : List ℕ := [2373, 2377]




theorem cover1010 : Cover (Triangular src1010) 2377 2372 ends1010 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1011 : Request := ⟨⟨⟨690,958,208,7696⟩,9921631092736,23331166760⟩,2,3,1,385787,32⟩

theorem rank1011 : P3_7_1.BankOK src1011.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_690_958_208 7696


def ends1011 : List ℕ := [2372, 2373, 2377]





theorem cover1011 : Cover (Triangular src1011) 2377 2372 ends1011 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1012 : Request := ⟨⟨⟨693,962,213,9689⟩,10200167219200,24085532067⟩,4,3,1,385787,32⟩

theorem rank1012 : P3_7_1.BankOK src1012.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_213 9689


def ends1012 : List ℕ := [2372, 2373, 2377]





theorem cover1012 : Cover (Triangular src1012) 2377 2372 ends1012 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1013 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,6,3,1,385787,32⟩

theorem rank1013 : P3_7_1.BankOK src1013.bank := by
  simpa only [src1013, _root_.Research6969.TransitionBanks.bank204] using _root_.Research6969.TransitionBanks.rank204 10983


def ends1013 : List ℕ := [2373, 2377]




theorem cover1013 : Cover (Triangular src1013) 2377 2372 ends1013 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1014 : Request := ⟨⟨⟨1001,1395,307,13899⟩,30626026618880,105715278267⟩,10,3,1,385787,32⟩

theorem rank1014 : P3_7_1.BankOK src1014.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1001_1395_307 13899


def ends1014 : List ℕ := [2372, 2373, 2377]





theorem cover1014 : Cover (Triangular src1014) 2377 2372 ends1014 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1015 : Request := ⟨⟨⟨1736,2409,537,22157⟩,160469647360000,947161992087⟩,25,3,1,385787,32⟩

theorem rank1015 : P3_7_1.BankOK src1015.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1736_2409_537 22157


def ends1015 : List ℕ := [2372, 2373, 2377]





theorem cover1015 : Cover (Triangular src1015) 2377 2372 ends1015 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1016 : Request := ⟨⟨⟨3965,5506,1213,45109⟩,1893061344362496,25562434272925⟩,65,3,1,385787,32⟩

theorem rank1016 : P3_7_1.BankOK src1016.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3965_5506_1213 45109


def ends1016 : List ℕ := [2372, 2373, 2377]




theorem cover1016 : Cover (Triangular src1016) 2377 2372 ends1016 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1017 : Request := ⟨⟨⟨4828,6696,1512,57109⟩,3478208117211136,56980856955989⟩,85,3,1,385787,32⟩

theorem rank1017 : P3_7_1.BankOK src1017.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4828_6696_1512 57109


def ends1017 : List ℕ := [2373, 2377]



theorem cover1017 : Cover (Triangular src1017) 2377 2372 ends1017 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1018 : Request := ⟨⟨⟨5707,7951,1750,91474⟩,5652886789292032,111025751789870⟩,110,3,1,385787,32⟩

theorem rank1018 : P3_7_1.BankOK src1018.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5707_7951_1750 91474


def ends1018 : List ℕ := [2372, 2373, 2377]




theorem cover1018 : Cover (Triangular src1018) 2377 2372 ends1018 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1019 : Request := ⟨⟨⟨8317,11547,2548,91400⟩,17479623502462976,494696176813958⟩,145,3,1,385787,32⟩

theorem rank1019 : P3_7_1.BankOK src1019.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8317_11547_2548 91400


def ends1019 : List ℕ := [2372, 2373, 2377]




theorem cover1019 : Cover (Triangular src1019) 2377 2372 ends1019 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src102 : Request := ⟨⟨⟨2000,2782,610,166218⟩,242679148707840,1662397981334⟩,249,2,1,257191,8193⟩

theorem rank102 : P3_7_1.BankOK src102.bank := by
  simpa only [src102, _root_.Research6969.TerminalAuxBanks.bank15] using _root_.Research6969.PackedRanks.TerminalRanks12To15.rank15 166218

theorem width102 : Lower6960.HelperSource.WidthGuard src102.bank 179701 2372 src102.reserve := requestWidth (by decide)

def ends102 : List ℕ := [2372, 2373, 2377]





theorem cover102 : Cover (Triangular src102) 2377 2372 ends102 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1020 : Request := ⟨⟨⟨562,781,169,6096⟩,5359435776000,10299257375⟩,0,3,1,385787,33⟩

theorem rank1020 : P3_7_1.BankOK src1020.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_169 6096


def ends1020 : List ℕ := [2372, 2373, 2377]





theorem cover1020 : Cover (Triangular src1020) 2377 2372 ends1020 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1021 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,1,3,1,385787,33⟩

theorem rank1021 : P3_7_1.BankOK src1021.bank := by
  simpa only [src1021, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 6858


def ends1021 : List ℕ := [2372, 2377]




theorem cover1021 : Cover (Triangular src1021) 2377 2372 ends1021 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1022 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,2,3,1,385787,33⟩

theorem rank1022 : P3_7_1.BankOK src1022.bank := by
  simpa only [src1022, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 6858


def ends1022 : List ℕ := [2372, 2373, 2377]





theorem cover1022 : Cover (Triangular src1022) 2377 2372 ends1022 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1023 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,3,3,1,385787,33⟩

theorem rank1023 : P3_7_1.BankOK src1023.bank := by
  simpa only [src1023, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 7715


def ends1023 : List ℕ := [2372, 2377]




theorem cover1023 : Cover (Triangular src1023) 2377 2372 ends1023 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1024 : Request := ⟨⟨⟨691,962,212,8679⟩,10098434375680,23997864317⟩,4,3,1,385787,33⟩

theorem rank1024 : P3_7_1.BankOK src1024.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_212 8679


def ends1024 : List ℕ := [2373, 2377]




theorem cover1024 : Cover (Triangular src1024) 2377 2372 ends1024 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1025 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,6,3,1,385787,33⟩

theorem rank1025 : P3_7_1.BankOK src1025.bank := by
  simpa only [src1025, _root_.Research6969.TransitionBanks.bank204] using _root_.Research6969.TransitionBanks.rank204 9763


def ends1025 : List ℕ := [2372, 2377]




theorem cover1025 : Cover (Triangular src1025) 2377 2372 ends1025 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1026 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,10,3,1,385787,33⟩

theorem rank1026 : P3_7_1.BankOK src1026.bank := by
  simpa only [src1026, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 12355


def ends1026 : List ℕ := [2372, 2377]




theorem cover1026 : Cover (Triangular src1026) 2377 2372 ends1026 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1027 : Request := ⟨⟨⟨1747,2425,537,19710⟩,162755588390912,967567137727⟩,25,3,1,385787,33⟩

theorem rank1027 : P3_7_1.BankOK src1027.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1747_2425_537 19710


def ends1027 : List ℕ := [2372, 2373, 2377]





theorem cover1027 : Cover (Triangular src1027) 2377 2372 ends1027 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1028 : Request := ⟨⟨⟨2586,3595,775,50764⟩,517358148911104,4571549555917⟩,45,3,1,386081,33⟩

theorem rank1028 : P3_7_1.BankOK src1028.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2586_3595_775 50764

theorem width1028 : Lower6960.HelperSource.WidthGuard src1028.bank 179701 2372 src1028.reserve := requestWidth (by decide)

def ends1028 : List ℕ := [2373, 2377]

theorem inside1028 : Research6966.TerminalBanks.inside src1028.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1028 : Cover (Triangular src1028) 2377 2372 ends1028 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1029 : Request := ⟨⟨⟨2790,3874,854,30835⟩,660153324011520,6271717193952⟩,45,3,1,385787,33⟩

theorem rank1029 : P3_7_1.BankOK src1029.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2790_3874_854 30835

theorem width1029 : Lower6960.HelperSource.WidthGuard src1029.bank 179701 2372 src1029.reserve := requestWidth (by decide)

def ends1029 : List ℕ := [2372, 2373, 2377]

theorem inside1029 : Research6966.TerminalBanks.inside src1029.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1029 : Cover (Triangular src1029) 2377 2372 ends1029 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src103 : Request := ⟨⟨⟨1202,1670,365,139467⟩,52587979866112,215752938462⟩,150,2,1,257191,32769⟩

theorem rank103 : P3_7_1.BankOK src103.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1670_365 139467

theorem width103 : Lower6960.HelperSource.WidthGuard src103.bank 179701 2372 src103.reserve := requestWidth (by decide)

def ends103 : List ℕ := [2372, 2373, 2377]





theorem cover103 : Cover (Triangular src103) 2377 2372 ends103 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources03

section Pack_R6970Height2313CommonSources08

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1146 : Request := ⟨⟨⟨2002,2788,630,28173⟩,249240464392192,1716449496361⟩,85,3,1,385787,65⟩

theorem rank1146 : P3_7_1.BankOK src1146.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2002_2788_630 28173

theorem width1146 : Lower6960.HelperSource.WidthGuard src1146.bank 179701 2372 src1146.reserve := requestWidth (by decide)

def ends1146 : List ℕ := [2372, 2373, 2377]

theorem inside1146 : Research6966.TerminalBanks.inside src1146.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1146 : Cover (Triangular src1146) 2377 2372 ends1146 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1147 : Request := ⟨⟨⟨2788,3871,854,30059⟩,659094295019520,6256092552882⟩,115,3,1,385787,65⟩

theorem rank1147 : P3_7_1.BankOK src1147.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2788_3871_854 30059

theorem width1147 : Lower6960.HelperSource.WidthGuard src1147.bank 179701 2372 src1147.reserve := requestWidth (by decide)

def ends1147 : List ℕ := [2372, 2373, 2377]

theorem inside1147 : Research6966.TerminalBanks.inside src1147.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1147 : Cover (Triangular src1147) 2377 2372 ends1147 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1148 : Request := ⟨⟨⟨2009,2787,630,31694⟩,251198456463360,1714466862180⟩,115,3,1,385787,97⟩

theorem rank1148 : P3_7_1.BankOK src1148.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2009_2787_630 31694

theorem width1148 : Lower6960.HelperSource.WidthGuard src1148.bank 179701 2372 src1148.reserve := requestWidth (by decide)

def ends1148 : List ℕ := [2372, 2373, 2377]

theorem inside1148 : Research6966.TerminalBanks.inside src1148.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1148 : Cover (Triangular src1148) 2377 2372 ends1148 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1149 : Request := ⟨⟨⟨2612,3623,818,34273⟩,551220579926016,4888271640312⟩,150,3,1,385787,97⟩

theorem rank1149 : P3_7_1.BankOK src1149.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3623_818 34273

theorem width1149 : Lower6960.HelperSource.WidthGuard src1149.bank 179701 2372 src1149.reserve := requestWidth (by decide)

def ends1149 : List ℕ := [2372, 2373, 2377]

theorem inside1149 : Research6966.TerminalBanks.inside src1149.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1149 : Cover (Triangular src1149) 2377 2372 ends1149 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1150 : Request := ⟨⟨⟨1754,2438,551,28225⟩,167450900430848,1004231319985⟩,115,3,1,385787,129⟩

theorem rank1150 : P3_7_1.BankOK src1150.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2438_551 28225

theorem width1150 : Lower6960.HelperSource.WidthGuard src1150.bank 179701 2372 src1150.reserve := requestWidth (by decide)

def ends1150 : List ℕ := [2372, 2373, 2377]

theorem inside1150 : Research6966.TerminalBanks.inside src1150.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1150 : Cover (Triangular src1150) 2377 2372 ends1150 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1151 : Request := ⟨⟨⟨2307,3204,702,33552⟩,371690023944192,2921790084349⟩,150,3,1,385787,129⟩

theorem rank1151 : P3_7_1.BankOK src1151.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3204_702 33552

theorem width1151 : Lower6960.HelperSource.WidthGuard src1151.bank 179701 2372 src1151.reserve := requestWidth (by decide)

def ends1151 : List ℕ := [2372, 2373, 2377]

theorem inside1151 : Research6966.TerminalBanks.inside src1151.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1151 : Cover (Triangular src1151) 2377 2372 ends1151 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1152 : Request := ⟨⟨⟨2302,3203,702,50764⟩,369889537687552,2918855628076⟩,195,3,1,385787,257⟩

theorem rank1152 : P3_7_1.BankOK src1152.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2302_3203_702 50764

theorem width1152 : Lower6960.HelperSource.WidthGuard src1152.bank 179701 2372 src1152.reserve := requestWidth (by decide)

def ends1152 : List ℕ := [2372, 2373, 2377]

theorem inside1152 : Research6966.TerminalBanks.inside src1152.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1152 : Cover (Triangular src1152) 2377 2372 ends1152 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1153 : Request := ⟨⟨⟨2990,4156,894,57422⟩,798073951354880,8148885667208⟩,249,3,1,385787,257⟩

theorem rank1153 : P3_7_1.BankOK src1153.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2990_4156_894 57422

theorem width1153 : Lower6960.HelperSource.WidthGuard src1153.bank 179701 2372 src1153.reserve := requestWidth (by decide)

def ends1153 : List ℕ := [2372, 2373, 2377]

theorem inside1153 : Research6966.TerminalBanks.inside src1153.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1153 : Cover (Triangular src1153) 2377 2372 ends1153 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1154 : Request := ⟨⟨⟨1202,1670,378,35412⟩,53999714697216,221692026804⟩,115,3,1,385787,513⟩

theorem rank1154 : P3_7_1.BankOK src1154.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1670_378 35412

theorem width1154 : Lower6960.HelperSource.WidthGuard src1154.bank 179701 2372 src1154.reserve := requestWidth (by decide)

def ends1154 : List ℕ := [2373, 2377]

theorem inside1154 : Research6966.TerminalBanks.inside src1154.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1154 : Cover (Triangular src1154) 2377 2372 ends1154 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1155 : Request := ⟨⟨⟨2593,3604,775,60527⟩,520494434484224,4608474947497⟩,249,3,1,385787,513⟩

theorem rank1155 : P3_7_1.BankOK src1155.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2593_3604_775 60527

theorem width1155 : Lower6960.HelperSource.WidthGuard src1155.bank 179701 2372 src1155.reserve := requestWidth (by decide)

def ends1155 : List ℕ := [2372, 2373, 2377]

theorem inside1155 : Research6966.TerminalBanks.inside src1155.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1155 : Cover (Triangular src1155) 2377 2372 ends1155 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1156 : Request := ⟨⟨⟨2305,3201,702,80478⟩,370969276579840,2912992731804⟩,250,3,1,385787,1025⟩

theorem rank1156 : P3_7_1.BankOK src1156.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3201_702 80478

theorem width1156 : Lower6960.HelperSource.WidthGuard src1156.bank 179701 2372 src1156.reserve := requestWidth (by decide)

def ends1156 : List ℕ := [2372, 2373, 2377]

theorem inside1156 : Research6966.TerminalBanks.inside src1156.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1156 : Cover (Triangular src1156) 2377 2372 ends1156 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1157 : Request := ⟨⟨⟨3001,4171,898,115015⟩,807397411258368,8272669034533⟩,325,3,1,386081,1025⟩

theorem rank1157 : P3_7_1.BankOK src1157.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3001_4171_898 115015

theorem width1157 : Lower6960.HelperSource.WidthGuard src1157.bank 179701 2372 src1157.reserve := requestWidth (by decide)

def ends1157 : List ℕ := [2372, 2373, 2377]

theorem inside1157 : Research6966.TerminalBanks.inside src1157.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1157 : Cover (Triangular src1157) 2377 2372 ends1157 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1158 : Request := ⟨⟨⟨1750,2435,522,70068⟩,159899889172480,959076692411⟩,195,3,1,385787,2049⟩

theorem rank1158 : P3_7_1.BankOK src1158.bank := by
  simpa only [src1158, _root_.Research6969.TerminalAuxBanks.bank8] using _root_.Research6969.PackedRanks.TerminalRanks8To11.rank8 70068

theorem width1158 : Lower6960.HelperSource.WidthGuard src1158.bank 179701 2372 src1158.reserve := requestWidth (by decide)

def ends1158 : List ℕ := [2372, 2377]

theorem inside1158 : Research6966.TerminalBanks.inside src1158.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1158 : Cover (Triangular src1158) 2377 2372 ends1158 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src116 : Request := ⟨⟨⟨2604,3625,819,31694⟩,547948674416640,4901614794409⟩,85,2,1,288279,52⟩

theorem rank116 : P3_7_1.BankOK src116.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3625_819 31694

theorem width116 : Lower6960.HelperSource.WidthGuard src116.bank 179701 2372 src116.reserve := requestWidth (by decide)

def ends116 : List ℕ := [2372, 2373, 2377]

theorem inside116 : Research6966.TerminalBanks.inside src116.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover116 : Cover (Triangular src116) 2377 2372 ends116 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1160 : Request := ⟨⟨⟨2748,3824,812,151381⟩,614083158081536,5782986158433⟩,325,3,1,385787,4097⟩

theorem rank1160 : P3_7_1.BankOK src1160.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2748_3824_812 151381

theorem width1160 : Lower6960.HelperSource.WidthGuard src1160.bank 179701 2372 src1160.reserve := requestWidth (by decide)

def ends1160 : List ℕ := [2372, 2373, 2377]

theorem inside1160 : Research6966.TerminalBanks.inside src1160.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1160 : Cover (Triangular src1160) 2377 2372 ends1160 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1161 : Request := ⟨⟨⟨2754,3832,812,152303⟩,617082439073792,5821985239441⟩,325,3,1,385787,4097⟩

theorem rank1161 : P3_7_1.BankOK src1161.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2754_3832_812 152303

theorem width1161 : Lower6960.HelperSource.WidthGuard src1161.bank 179701 2372 src1161.reserve := requestWidth (by decide)

def ends1161 : List ℕ := [2372, 2373, 2377]

theorem inside1161 : Research6966.TerminalBanks.inside src1161.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1161 : Cover (Triangular src1161) 2377 2372 ends1161 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1162 : Request := ⟨⟨⟨2000,2776,604,187507⟩,240862397726720,1638230896114⟩,248,3,1,385787,8193⟩

theorem rank1162 : P3_7_1.BankOK src1162.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2000_2776_604 187507

theorem width1162 : Lower6960.HelperSource.WidthGuard src1162.bank 179701 2372 src1162.reserve := requestWidth (by decide)

def ends1162 : List ℕ := [2372, 2373, 2377]





theorem cover1162 : Cover (Triangular src1162) 2377 2372 ends1162 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1163 : Request := ⟨⟨⟨1202,1670,365,139436⟩,52587979866112,215752938462⟩,150,3,1,385787,32769⟩

theorem rank1163 : P3_7_1.BankOK src1163.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1670_365 139436

theorem width1163 : Lower6960.HelperSource.WidthGuard src1163.bank 179701 2372 src1163.reserve := requestWidth (by decide)

def ends1163 : List ℕ := [2372, 2373, 2377]





theorem cover1163 : Cover (Triangular src1163) 2377 2372 ends1163 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)























































def src117 : Request := ⟨⟨⟨2789,3873,854,27863⟩,659623697448960,6266506033362⟩,85,2,1,288279,52⟩

theorem rank117 : P3_7_1.BankOK src117.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2789_3873_854 27863

theorem width117 : Lower6960.HelperSource.WidthGuard src117.bank 179701 2372 src117.reserve := requestWidth (by decide)

def ends117 : List ℕ := [2372, 2373, 2377]

theorem inside117 : Research6966.TerminalBanks.inside src117.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover117 : Cover (Triangular src117) 2377 2372 ends117 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)














































end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources08

section Pack_R6970Height2313CommonSources13

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1290 : Request := ⟨⟨⟨827,1151,260,9763⟩,17614256996352,50057971890⟩,8,4,1,514383,30⟩

theorem rank1290 : P3_7_1.BankOK src1290.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_827_1151_260 9763







def src1291 : Request := ⟨⟨⟨1203,1674,378,13899⟩,54100458209280,223406703910⟩,16,4,1,514383,30⟩

theorem rank1291 : P3_7_1.BankOK src1291.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_378 13899







def src1292 : Request := ⟨⟨⟨2107,2929,645,28173⟩,284508615606272,2049139102608⟩,40,4,1,514383,30⟩

theorem rank1292 : P3_7_1.BankOK src1292.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2107_2929_645 28173








def src1293 : Request := ⟨⟨⟨3965,5509,1213,224917⟩,1893061344362496,25607310424524⟩,110,4,1,514775,30⟩

theorem rank1293 : P3_7_1.BankOK src1293.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3965_5509_1213 224917


def ends1293 : List ℕ := [2372, 2373, 2377]




theorem cover1293 : Cover (Triangular src1293) 2377 2372 ends1293 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1294 : Request := ⟨⟨⟨4800,6695,1474,72277⟩,3367547627110400,55837558620681⟩,110,4,1,514383,30⟩

theorem rank1294 : P3_7_1.BankOK src1294.bank := by
  simpa only [src1294, _root_.Research6969.TransitionBanks.bank324] using _root_.Research6969.TransitionBanks.rank324 72277







def src1295 : Request := ⟨⟨⟨8300,11577,2548,115771⟩,17399709518790656,498847383098023⟩,190,4,1,514383,30⟩

theorem rank1295 : P3_7_1.BankOK src1295.bank := by
  simpa only [src1295, _root_.Research6969.TransitionBanks.bank365] using _root_.Research6969.TransitionBanks.rank365 115771






def src1296 : Request := ⟨⟨⟨8328,11575,2548,718044⟩,17531435454300160,498569901356632⟩,245,4,1,514775,30⟩

theorem rank1296 : P3_7_1.BankOK src1296.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8328_11575_2548 718044


def ends1296 : List ℕ := [2372, 2373, 2377]




theorem cover1296 : Cover (Triangular src1296) 2377 2372 ends1296 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1297 : Request := ⟨⟨⟨1784,2488,544,115771⟩,172257669283840,1061475222728⟩,45,4,1,514775,33⟩

theorem rank1297 : P3_7_1.BankOK src1297.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1784_2488_544 115771

theorem width1297 : Lower6960.HelperSource.WidthGuard src1297.bank 179701 2372 src1297.reserve := requestWidth (by decide)

def ends1297 : List ℕ := [2373, 2377]

theorem inside1297 : Research6966.TerminalBanks.inside src1297.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1297 : Cover (Triangular src1297) 2377 2372 ends1297 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1298 : Request := ⟨⟨⟨2816,3905,882,34312⟩,690700839813120,6598128215989⟩,63,4,1,514383,33⟩

theorem rank1298 : P3_7_1.BankOK src1298.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2816_3905_882 34312

theorem width1298 : Lower6960.HelperSource.WidthGuard src1298.bank 179701 2372 src1298.reserve := requestWidth (by decide)

def ends1298 : List ℕ := [2373, 2377]

theorem inside1298 : Research6966.TerminalBanks.inside src1298.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1298 : Cover (Triangular src1298) 2377 2372 ends1298 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1299 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,4,1,514383,34⟩

theorem rank1299 : P3_7_1.BankOK src1299.bank := by
  simpa only [src1299, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4817


def ends1299 : List ℕ := [2372, 2373, 2377]





theorem cover1299 : Cover (Triangular src1299) 2377 2372 ends1299 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src13 : Request := ⟨⟨⟨2311,3205,722,44178⟩,381169062379520,2989278090495⟩,195,1,1,128595,257⟩

theorem rank13 : P3_7_1.BankOK src13.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2311_3205_722 44178

theorem width13 : Lower6960.HelperSource.WidthGuard src13.bank 179701 2372 src13.reserve := requestWidth (by decide)

def ends13 : List ℕ := [2372, 2373, 2377]

theorem inside13 : Research6966.TerminalBanks.inside src13.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover13 : Cover (Triangular src13) 2377 2372 ends13 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src130 : Request := ⟨⟨⟨400,557,120,3787⟩,1935519252480,2666981483⟩,2,2,1,292819,51⟩

theorem rank130 : P3_7_1.BankOK src130.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_400_557_120 3787


def ends130 : List ℕ := [2372, 2373, 2377]





theorem cover130 : Cover (Triangular src130) 2377 2372 ends130 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1300 : Request := ⟨⟨⟨471,655,141,5419⟩,3149225525248,5085275599⟩,1,4,1,514383,34⟩

theorem rank1300 : P3_7_1.BankOK src1300.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_141 5419


def ends1300 : List ℕ := [2372, 2373, 2377]





theorem cover1300 : Cover (Triangular src1300) 2377 2372 ends1300 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1301 : Request := ⟨⟨⟨470,655,144,6096⟩,3184589537280,5168862572⟩,2,4,1,514383,34⟩

theorem rank1301 : P3_7_1.BankOK src1301.bank := by
  simpa only [src1301, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 6096


def ends1301 : List ℕ := [2377]



theorem cover1301 : Cover (Triangular src1301) 2377 2372 ends1301 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1302 : Request := ⟨⟨⟨469,651,144,6824⟩,3169461207040,5068091922⟩,3,4,1,514383,34⟩

theorem rank1302 : P3_7_1.BankOK src1302.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_469_651_144 6824


def ends1302 : List ℕ := [2372, 2373, 2377]





theorem cover1302 : Cover (Triangular src1302) 2377 2372 ends1302 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1303 : Request := ⟨⟨⟨561,779,169,6849⟩,5338156236800,10214741280⟩,4,4,1,514383,34⟩

theorem rank1303 : P3_7_1.BankOK src1303.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_779_169 6849


def ends1303 : List ℕ := [2372, 2373, 2377]





theorem cover1303 : Cover (Triangular src1303) 2377 2372 ends1303 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1304 : Request := ⟨⟨⟨691,962,212,8679⟩,10098434375680,23997864317⟩,8,4,1,514383,34⟩

theorem rank1304 : P3_7_1.BankOK src1304.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_212 8679


def ends1304 : List ℕ := [2372, 2377]




theorem cover1304 : Cover (Triangular src1304) 2377 2372 ends1304 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1305 : Request := ⟨⟨⟨1205,1673,369,19728⟩,53321182740480,218848410398⟩,25,4,1,514383,34⟩

theorem rank1305 : P3_7_1.BankOK src1305.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1673_369 19728


def ends1305 : List ℕ := [2372, 2373, 2377]





theorem cover1305 : Cover (Triangular src1305) 2377 2372 ends1305 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1306 : Request := ⟨⟨⟨2606,3618,798,40012⟩,538195492077568,4773887316825⟩,65,4,1,514383,34⟩

theorem rank1306 : P3_7_1.BankOK src1306.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3618_798 40012


def ends1306 : List ℕ := [2372, 2373, 2377]





theorem cover1306 : Cover (Triangular src1306) 2377 2372 ends1306 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1307 : Request := ⟨⟨⟨6931,9623,2174,102908⟩,10299791048704000,243058712908678⟩,190,4,1,514383,34⟩

theorem rank1307 : P3_7_1.BankOK src1307.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6931_9623_2174 102908


def ends1307 : List ℕ := [2372, 2377]



theorem cover1307 : Cover (Triangular src1307) 2377 2372 ends1307 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1308 : Request := ⟨⟨⟨8347,11575,2607,164967⟩,17929957132992512,507525945959908⟩,245,4,1,514383,34⟩

theorem rank1308 : P3_7_1.BankOK src1308.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8347_11575_2607 164967


def ends1308 : List ℕ := [2372, 2373, 2377]




theorem cover1308 : Cover (Triangular src1308) 2377 2372 ends1308 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1309 : Request := ⟨⟨⟨10008,13948,3070,115771⟩,30482919842381824,1050983571587703⟩,245,4,1,514383,34⟩

theorem rank1309 : P3_7_1.BankOK src1309.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10008_13948_3070 115771


def ends1309 : List ℕ := [2372, 2373, 2377]




theorem cover1309 : Cover (Triangular src1309) 2377 2372 ends1309 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src131 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,2,1,292819,51⟩

theorem rank131 : P3_7_1.BankOK src131.bank := by
  simpa only [src131, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4282


def ends131 : List ℕ := [2377]



theorem cover131 : Cover (Triangular src131) 2377 2372 ends131 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1310 : Request := ⟨⟨⟨326,453,100,4817⟩,1068355026944,1193036697⟩,0,4,1,514383,38⟩

theorem rank1310 : P3_7_1.BankOK src1310.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 4817


def ends1310 : List ℕ := [2373, 2377]




theorem cover1310 : Cover (Triangular src1310) 2377 2372 ends1310 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1311 : Request := ⟨⟨⟨400,557,120,4803⟩,1935519252480,2666981483⟩,1,4,1,514383,38⟩

theorem rank1311 : P3_7_1.BankOK src1311.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_400_557_120 4803


def ends1311 : List ℕ := [2372, 2373, 2377]





theorem cover1311 : Cover (Triangular src1311) 2377 2372 ends1311 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1312 : Request := ⟨⟨⟨401,558,123,5419⟩,1982954733568,2734096379⟩,2,4,1,514383,38⟩

theorem rank1312 : P3_7_1.BankOK src1312.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_401_558_123 5419


def ends1312 : List ℕ := [2372, 2377]




theorem cover1312 : Cover (Triangular src1312) 2377 2372 ends1312 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1313 : Request := ⟨⟨⟨471,655,144,6096⟩,3199755878400,5168862572⟩,4,4,1,514383,38⟩

theorem rank1313 : P3_7_1.BankOK src1313.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_144 6096


def ends1313 : List ℕ := [2372, 2377]




theorem cover1313 : Cover (Triangular src1313) 2377 2372 ends1313 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1314 : Request := ⟨⟨⟨561,779,169,6853⟩,5338156236800,10214741280⟩,6,4,1,514383,38⟩

theorem rank1314 : P3_7_1.BankOK src1314.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_779_169 6853


def ends1314 : List ℕ := [2372, 2373, 2377]





theorem cover1314 : Cover (Triangular src1314) 2377 2372 ends1314 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1315 : Request := ⟨⟨⟨690,958,208,8650⟩,9921631092736,23331166760⟩,10,4,1,514383,38⟩

theorem rank1315 : P3_7_1.BankOK src1315.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_690_958_208 8650


def ends1315 : List ℕ := [2372, 2373, 2377]





theorem cover1315 : Cover (Triangular src1315) 2377 2372 ends1315 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1316 : Request := ⟨⟨⟨999,1387,307,12302⟩,30489252462592,103776832835⟩,20,4,1,514383,38⟩

theorem rank1316 : P3_7_1.BankOK src1316.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_999_1387_307 12302


def ends1316 : List ℕ := [2372, 2373, 2377]





theorem cover1316 : Cover (Triangular src1316) 2377 2372 ends1316 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1317 : Request := ⟨⟨⟨1752,2441,537,19788⟩,163800293834752,988269431527⟩,40,4,1,514383,38⟩

theorem rank1317 : P3_7_1.BankOK src1317.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2441_537 19788


def ends1317 : List ℕ := [2373, 2377]




theorem cover1317 : Cover (Triangular src1317) 2377 2372 ends1317 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1318 : Request := ⟨⟨⟨2607,3626,819,28173⟩,549365140684800,4905972788959⟩,65,4,1,514383,38⟩

theorem rank1318 : P3_7_1.BankOK src1318.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3626_819 28173


def ends1318 : List ℕ := [2372, 2373, 2377]





theorem cover1318 : Cover (Triangular src1318) 2377 2372 ends1318 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources13

section Pack_R6970Height2313CommonSources15

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1348 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,4,4,1,514383,49⟩

theorem rank1348 : P3_7_1.BankOK src1348.bank := by
  simpa only [src1348, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4282


def ends1348 : List ℕ := [2377]



theorem cover1348 : Cover (Triangular src1348) 2377 2372 ends1348 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1349 : Request := ⟨⟨⟨471,655,144,6096⟩,3199755878400,5168862572⟩,8,4,1,514383,49⟩

theorem rank1349 : P3_7_1.BankOK src1349.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_144 6096


def ends1349 : List ℕ := [2372, 2377]




theorem cover1349 : Cover (Triangular src1349) 2377 2372 ends1349 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src135 : Request := ⟨⟨⟨691,962,217,6858⟩,10277672714240,24434817260⟩,13,2,1,292819,51⟩

theorem rank135 : P3_7_1.BankOK src135.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_217 6858


def ends135 : List ℕ := [2372, 2373, 2377]





theorem cover135 : Cover (Triangular src135) 2377 2372 ends135 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1350 : Request := ⟨⟨⟨692,962,217,7715⟩,10311018217472,24434817260⟩,16,4,1,514383,49⟩

theorem rank1350 : P3_7_1.BankOK src1350.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_692_962_217 7715


def ends1350 : List ℕ := [2372, 2373, 2377]





theorem cover1350 : Cover (Triangular src1350) 2377 2372 ends1350 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1351 : Request := ⟨⟨⟨1451,2014,445,13847⟩,93142595928064,459863749271⟩,40,4,1,514383,49⟩

theorem rank1351 : P3_7_1.BankOK src1351.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2014_445 13847


def ends1351 : List ℕ := [2372, 2373, 2377]





theorem cover1351 : Cover (Triangular src1351) 2377 2372 ends1351 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1352 : Request := ⟨⟨⟨2577,3593,775,31399⟩,513340428255232,4563371321017⟩,85,4,1,514383,49⟩

theorem rank1352 : P3_7_1.BankOK src1352.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2577_3593_775 31399

theorem width1352 : Lower6960.HelperSource.WidthGuard src1352.bank 179701 2372 src1352.reserve := requestWidth (by decide)

def ends1352 : List ℕ := [2372, 2373, 2377]

theorem inside1352 : Research6966.TerminalBanks.inside src1352.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1352 : Cover (Triangular src1352) 2377 2372 ends1352 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1353 : Request := ⟨⟨⟨2588,3593,793,27454⟩,527385327042560,4645717944219⟩,85,4,1,514383,49⟩

theorem rank1353 : P3_7_1.BankOK src1353.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2588_3593_793 27454

theorem width1353 : Lower6960.HelperSource.WidthGuard src1353.bank 179701 2372 src1353.reserve := requestWidth (by decide)

def ends1353 : List ℕ := [2372, 2373, 2377]

theorem inside1353 : Research6966.TerminalBanks.inside src1353.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1353 : Cover (Triangular src1353) 2377 2372 ends1353 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1354 : Request := ⟨⟨⟨3208,4454,982,35581⟩,1003361371160576,10956603240596⟩,110,4,1,514383,49⟩

theorem rank1354 : P3_7_1.BankOK src1354.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3208_4454_982 35581


def ends1354 : List ℕ := [2372, 2373, 2377]




theorem cover1354 : Cover (Triangular src1354) 2377 2372 ends1354 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1355 : Request := ⟨⟨⟨3961,5499,1213,50744⟩,1888787979829248,25457931418119⟩,145,4,1,514383,49⟩

theorem rank1355 : P3_7_1.BankOK src1355.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3961_5499_1213 50744


def ends1355 : List ℕ := [2372, 2373, 2377]




theorem cover1355 : Cover (Triangular src1355) 2377 2372 ends1355 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1356 : Request := ⟨⟨⟨5700,7948,1750,57109⟩,5637370734182400,110890906752819⟩,190,4,1,514383,49⟩

theorem rank1356 : P3_7_1.BankOK src1356.bank := by
  simpa only [src1356, _root_.Research6969.TransitionBanks.bank336] using _root_.Research6969.TransitionBanks.rank336 57109


def ends1356 : List ℕ := [2372, 2377]



theorem cover1356 : Cover (Triangular src1356) 2377 2372 ends1356 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1357 : Request := ⟨⟨⟨6906,9621,2174,72277⟩,10216661254144000,242895948111878⟩,245,4,1,514383,49⟩

theorem rank1357 : P3_7_1.BankOK src1357.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6906_9621_2174 72277


def ends1357 : List ℕ := [2372, 2373, 2377]




theorem cover1357 : Cover (Triangular src1357) 2377 2372 ends1357 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1358 : Request := ⟨⟨⟨276,383,87,2674⟩,663397335040,625236061⟩,0,4,1,514383,53⟩

theorem rank1358 : P3_7_1.BankOK src1358.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_276_383_87 2674


def ends1358 : List ℕ := [2377]



theorem cover1358 : Cover (Triangular src1358) 2377 2372 ends1358 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1359 : Request := ⟨⟨⟨326,453,98,3008⟩,1052225568768,1174588250⟩,1,4,1,514383,53⟩

theorem rank1359 : P3_7_1.BankOK src1359.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_98 3008


def ends1359 : List ℕ := [2372, 2377]




theorem cover1359 : Cover (Triangular src1359) 2377 2372 ends1359 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src136 : Request := ⟨⟨⟨1003,1394,315,10983⟩,31367332102144,107596110457⟩,25,2,1,292819,51⟩

theorem rank136 : P3_7_1.BankOK src136.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1394_315 10983


def ends136 : List ℕ := [2372, 2373, 2377]





theorem cover136 : Cover (Triangular src136) 2377 2372 ends136 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1360 : Request := ⟨⟨⟨325,451,98,3357⟩,1045036793856,1158025616⟩,2,4,1,514383,53⟩

theorem rank1360 : P3_7_1.BankOK src1360.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_325_451_98 3357


def ends1360 : List ℕ := [2372, 2373, 2377]





theorem cover1360 : Cover (Triangular src1360) 2377 2372 ends1360 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1361 : Request := ⟨⟨⟨326,453,102,3807⟩,1084353413120,1211360939⟩,3,4,1,514383,53⟩

theorem rank1361 : P3_7_1.BankOK src1361.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_102 3807


def ends1361 : List ℕ := [2377]



theorem cover1361 : Cover (Triangular src1361) 2377 2372 ends1361 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1362 : Request := ⟨⟨⟨400,558,123,3807⟩,1971918995456,2734096379⟩,4,4,1,514383,53⟩

theorem rank1362 : P3_7_1.BankOK src1362.bank := by
  simpa only [src1362, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 3807


def ends1362 : List ℕ := [2377]



theorem cover1362 : Cover (Triangular src1362) 2377 2372 ends1362 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1363 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,6,4,1,514383,53⟩

theorem rank1363 : P3_7_1.BankOK src1363.bank := by
  simpa only [src1363, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4817


def ends1363 : List ℕ := [2372, 2373, 2377]





theorem cover1363 : Cover (Triangular src1363) 2377 2372 ends1363 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1364 : Request := ⟨⟨⟨471,655,148,4817⟩,3266464186368,5279398867⟩,8,4,1,514383,53⟩

theorem rank1364 : P3_7_1.BankOK src1364.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_148 4817


def ends1364 : List ℕ := [2372, 2377]




theorem cover1364 : Cover (Triangular src1364) 2377 2372 ends1364 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1365 : Request := ⟨⟨⟨691,960,212,6855⟩,10098434375680,23837765139⟩,16,4,1,514383,53⟩

theorem rank1365 : P3_7_1.BankOK src1365.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_960_212 6855


def ends1365 : List ℕ := [2372, 2373, 2377]





theorem cover1365 : Cover (Triangular src1365) 2377 2372 ends1365 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1366 : Request := ⟨⟨⟨1002,1394,307,13899⟩,30694534807552,105471636407⟩,32,4,1,514383,53⟩

theorem rank1366 : P3_7_1.BankOK src1366.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1394_307 13899


def ends1366 : List ℕ := [2373, 2377]




theorem cover1366 : Cover (Triangular src1366) 2377 2372 ends1366 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1367 : Request := ⟨⟨⟨1451,2022,457,17590⟩,95036839034880,475487789910⟩,50,4,1,514383,53⟩

theorem rank1367 : P3_7_1.BankOK src1367.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2022_457 17590


def ends1367 : List ℕ := [2373, 2377]




theorem cover1367 : Cover (Triangular src1367) 2377 2372 ends1367 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1368 : Request := ⟨⟨⟨4808,6692,1512,57109⟩,3445982427611136,56871238465897⟩,190,4,1,514383,53⟩

theorem rank1368 : P3_7_1.BankOK src1368.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4808_6692_1512 57109


def ends1368 : List ℕ := [2372, 2373, 2377]




theorem cover1368 : Cover (Triangular src1368) 2377 2372 ends1368 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1369 : Request := ⟨⟨⟨2600,3624,793,35655⟩,532875289296896,4776001446129⟩,115,4,1,514383,65⟩

theorem rank1369 : P3_7_1.BankOK src1369.bank := by
  simpa only [src1369, _root_.Research6969.TerminalAuxBanks.bank43] using _root_.Research6969.PackedRanks.TerminalRanks40To43.rank43 35655

theorem width1369 : Lower6960.HelperSource.WidthGuard src1369.bank 179701 2372 src1369.reserve := requestWidth (by decide)

def ends1369 : List ℕ := [2377]

theorem inside1369 : Research6966.TerminalBanks.inside src1369.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover1369 : Cover (Triangular src1369) 2377 2372 ends1369 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src137 : Request := ⟨⟨⟨2104,2928,662,25043⟩,289245218209792,2088662039796⟩,65,2,1,292819,51⟩

theorem rank137 : P3_7_1.BankOK src137.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2104_2928_662 25043


def ends137 : List ℕ := [2372, 2373, 2377]





theorem cover137 : Cover (Triangular src137) 2377 2372 ends137 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1370 : Request := ⟨⟨⟨2613,3624,819,29473⟩,552203877089280,4897259437389⟩,115,4,1,514383,65⟩

theorem rank1370 : P3_7_1.BankOK src1370.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2613_3624_819 29473

theorem width1370 : Lower6960.HelperSource.WidthGuard src1370.bank 179701 2372 src1370.reserve := requestWidth (by decide)

def ends1370 : List ℕ := [2372, 2373, 2377]

theorem inside1370 : Research6966.TerminalBanks.inside src1370.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1370 : Cover (Triangular src1370) 2377 2372 ends1370 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1371 : Request := ⟨⟨⟨2003,2787,610,31694⟩,243494574096384,1672034111214⟩,115,4,1,514383,97⟩

theorem rank1371 : P3_7_1.BankOK src1371.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2003_2787_610 31694

theorem width1371 : Lower6960.HelperSource.WidthGuard src1371.bank 179701 2372 src1371.reserve := requestWidth (by decide)

def ends1371 : List ℕ := [2372, 2373, 2377]

theorem inside1371 : Research6966.TerminalBanks.inside src1371.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1371 : Cover (Triangular src1371) 2377 2372 ends1371 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1372 : Request := ⟨⟨⟨2608,3623,801,34532⟩,540658700124160,4809178421847⟩,151,4,1,514383,97⟩

theorem rank1372 : P3_7_1.BankOK src1372.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2608_3623_801 34532

theorem width1372 : Lower6960.HelperSource.WidthGuard src1372.bank 179701 2372 src1372.reserve := requestWidth (by decide)

def ends1372 : List ℕ := [2372, 2373, 2377]

theorem inside1372 : Research6966.TerminalBanks.inside src1372.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1372 : Cover (Triangular src1372) 2377 2372 ends1372 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1373 : Request := ⟨⟨⟨1755,2438,536,28333⟩,164196333912064,982939289346⟩,115,4,1,514383,129⟩

theorem rank1373 : P3_7_1.BankOK src1373.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2438_536 28333

theorem width1373 : Lower6960.HelperSource.WidthGuard src1373.bank 179701 2372 src1373.reserve := requestWidth (by decide)

def ends1373 : List ℕ := [2372, 2373, 2377]

theorem inside1373 : Research6966.TerminalBanks.inside src1373.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1373 : Cover (Triangular src1373) 2377 2372 ends1373 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1374 : Request := ⟨⟨⟨2953,4114,894,42838⟩,776154682490880,7886833980213⟩,195,4,1,514383,129⟩

theorem rank1374 : P3_7_1.BankOK src1374.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2953_4114_894 42838

theorem width1374 : Lower6960.HelperSource.WidthGuard src1374.bank 179701 2372 src1374.reserve := requestWidth (by decide)

def ends1374 : List ℕ := [2372, 2373, 2377]

theorem inside1374 : Research6966.TerminalBanks.inside src1374.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1374 : Cover (Triangular src1374) 2377 2372 ends1374 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1375 : Request := ⟨⟨⟨2307,3203,702,45920⟩,371690023944192,2918855628076⟩,195,4,1,514383,257⟩

theorem rank1375 : P3_7_1.BankOK src1375.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3203_702 45920

theorem width1375 : Lower6960.HelperSource.WidthGuard src1375.bank 179701 2372 src1375.reserve := requestWidth (by decide)

def ends1375 : List ℕ := [2372, 2373, 2377]

theorem inside1375 : Research6966.TerminalBanks.inside src1375.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1375 : Cover (Triangular src1375) 2377 2372 ends1375 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1376 : Request := ⟨⟨⟨2957,4108,894,55917⟩,778508848332800,7849872303328⟩,250,4,1,514383,257⟩

theorem rank1376 : P3_7_1.BankOK src1376.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2957_4108_894 55917

theorem width1376 : Lower6960.HelperSource.WidthGuard src1376.bank 179701 2372 src1376.reserve := requestWidth (by decide)

def ends1376 : List ℕ := [2372, 2373, 2377]

theorem inside1376 : Research6966.TerminalBanks.inside src1376.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1376 : Cover (Triangular src1376) 2377 2372 ends1376 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources15

section Pack_R6970Height2313CommonSources16

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1377 : Request := ⟨⟨⟨2002,2784,610,50419⟩,243222605463552,1666247886835⟩,195,4,1,514383,513⟩

theorem rank1377 : P3_7_1.BankOK src1377.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2002_2784_610 50419

theorem width1377 : Lower6960.HelperSource.WidthGuard src1377.bank 179701 2372 src1377.reserve := requestWidth (by decide)

def ends1377 : List ℕ := [2372, 2373, 2377]

theorem inside1377 : Research6966.TerminalBanks.inside src1377.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1377 : Cover (Triangular src1377) 2377 2372 ends1377 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1378 : Request := ⟨⟨⟨2593,3604,775,59786⟩,520494434484224,4608474947497⟩,249,4,1,514383,513⟩

theorem rank1378 : P3_7_1.BankOK src1378.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2593_3604_775 59786

theorem width1378 : Lower6960.HelperSource.WidthGuard src1378.bank 179701 2372 src1378.reserve := requestWidth (by decide)

def ends1378 : List ℕ := [2372, 2373, 2377]

theorem inside1378 : Research6966.TerminalBanks.inside src1378.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1378 : Cover (Triangular src1378) 2377 2372 ends1378 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1379 : Request := ⟨⟨⟨1450,2018,432,49853⟩,90926432911360,452250342305⟩,150,4,1,514383,1025⟩

theorem rank1379 : P3_7_1.BankOK src1379.bank := by
  simpa only [src1379, _root_.Research6969.TerminalAuxBanks.bank5] using _root_.Research6969.PackedRanks.TerminalRanks4To7.rank5 49853

theorem width1379 : Lower6960.HelperSource.WidthGuard src1379.bank 179701 2372 src1379.reserve := requestWidth (by decide)

def ends1379 : List ℕ := [2377]

theorem inside1379 : Research6966.TerminalBanks.inside src1379.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover1379 : Cover (Triangular src1379) 2377 2372 ends1379 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src138 : Request := ⟨⟨⟨5680,7884,1750,64493⟩,5593163081973760,108040693109459⟩,190,2,1,292819,51⟩

theorem rank138 : P3_7_1.BankOK src138.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5680_7884_1750 64493


def ends138 : List ℕ := [2372, 2373, 2377]




theorem cover138 : Cover (Triangular src138) 2377 2372 ends138 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1380 : Request := ⟨⟨⟨3001,4171,898,112159⟩,807397411258368,8272669034533⟩,325,4,1,514775,1025⟩

theorem rank1380 : P3_7_1.BankOK src1380.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3001_4171_898 112159

theorem width1380 : Lower6960.HelperSource.WidthGuard src1380.bank 179701 2372 src1380.reserve := requestWidth (by decide)

def ends1380 : List ℕ := [2372, 2373, 2377]

theorem inside1380 : Research6966.TerminalBanks.inside src1380.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1380 : Cover (Triangular src1380) 2377 2372 ends1380 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1382 : Request := ⟨⟨⟨2804,3896,850,120180⟩,665212455485440,6363799590291⟩,325,4,1,514383,2049⟩

theorem rank1382 : P3_7_1.BankOK src1382.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2804_3896_850 120180

theorem width1382 : Lower6960.HelperSource.WidthGuard src1382.bank 179701 2372 src1382.reserve := requestWidth (by decide)

def ends1382 : List ℕ := [2372, 2373, 2377]

theorem inside1382 : Research6966.TerminalBanks.inside src1382.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1382 : Cover (Triangular src1382) 2377 2372 ends1382 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1383 : Request := ⟨⟨⟨1000,1391,304,57945⟩,30330999275520,103947228761⟩,115,4,1,514383,4097⟩

theorem rank1383 : P3_7_1.BankOK src1383.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_304 57945

theorem width1383 : Lower6960.HelperSource.WidthGuard src1383.bank 179701 2372 src1383.reserve := requestWidth (by decide)

def ends1383 : List ℕ := [2372, 2373, 2377]





theorem cover1383 : Cover (Triangular src1383) 2377 2372 ends1383 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1385 : Request := ⟨⟨⟨2002,2782,602,214047⟩,240792766513152,1645394621605⟩,248,4,1,514383,8193⟩

theorem rank1385 : P3_7_1.BankOK src1385.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2002_2782_602 214047

theorem width1385 : Lower6960.HelperSource.WidthGuard src1385.bank 179701 2372 src1385.reserve := requestWidth (by decide)

def ends1385 : List ℕ := [2372, 2373, 2377]





theorem cover1385 : Cover (Triangular src1385) 2377 2372 ends1385 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1386 : Request := ⟨⟨⟨1202,1670,365,139405⟩,52587979866112,215752938462⟩,150,4,1,514383,32769⟩

theorem rank1386 : P3_7_1.BankOK src1386.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1670_365 139405

theorem width1386 : Lower6960.HelperSource.WidthGuard src1386.bank 179701 2372 src1386.reserve := requestWidth (by decide)

def ends1386 : List ℕ := [2372, 2373, 2377]





theorem cover1386 : Cover (Triangular src1386) 2377 2372 ends1386 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)































































































































def src14 : Request := ⟨⟨⟨2305,3203,724,45124⟩,379747886694400,2989680899568⟩,195,1,1,128595,257⟩

theorem rank14 : P3_7_1.BankOK src14.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3203_724 45124

theorem width14 : Lower6960.HelperSource.WidthGuard src14.bank 179701 2372 src14.reserve := requestWidth (by decide)

def ends14 : List ℕ := [2372, 2373, 2377]

theorem inside14 : Research6966.TerminalBanks.inside src14.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover14 : Cover (Triangular src14) 2377 2372 ends14 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src140 : Request := ⟨⟨⟨2913,4044,900,31327⟩,756649935765504,7501830777122⟩,65,2,1,293964,41⟩

theorem rank140 : P3_7_1.BankOK src140.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2913_4044_900 31327

theorem width140 : Lower6960.HelperSource.WidthGuard src140.bank 179701 2372 src140.reserve := requestWidth (by decide)

def ends140 : List ℕ := [2372, 2373, 2377]

theorem inside140 : Research6966.TerminalBanks.inside src140.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover140 : Cover (Triangular src140) 2377 2372 ends140 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)














































end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources16

section Pack_R6970Height2313CommonSources17

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow














































def src141 : Request := ⟨⟨⟨2576,3578,793,31872⟩,521925337284608,4583554892204⟩,63,2,1,293964,43⟩

theorem rank141 : P3_7_1.BankOK src141.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2576_3578_793 31872

theorem width141 : Lower6960.HelperSource.WidthGuard src141.bank 179701 2372 src141.reserve := requestWidth (by decide)

def ends141 : List ℕ := [2372, 2373, 2377]

theorem inside141 : Research6966.TerminalBanks.inside src141.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover141 : Cover (Triangular src141) 2377 2372 ends141 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



























































































def src142 : Request := ⟨⟨⟨2614,3630,815,28031⟩,550633901916160,4904759411010⟩,63,2,1,293964,43⟩

theorem rank142 : P3_7_1.BankOK src142.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2614_3630_815 28031

theorem width142 : Lower6960.HelperSource.WidthGuard src142.bank 179701 2372 src142.reserve := requestWidth (by decide)

def ends142 : List ℕ := [2372, 2373, 2377]

theorem inside142 : Research6966.TerminalBanks.inside src142.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover142 : Cover (Triangular src142) 2377 2372 ends142 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
































































def src1427 : Request := ⟨⟨⟨400,558,123,12355⟩,1971918995456,2734096379⟩,0,5,1,642979,1⟩

theorem rank1427 : P3_7_1.BankOK src1427.bank := by
  simpa only [src1427, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 12355


def ends1427 : List ℕ := [2372, 2373, 2377]





theorem cover1427 : Cover (Triangular src1427) 2377 2372 ends1427 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1428 : Request := ⟨⟨⟨470,655,141,13899⟩,3134317133824,5085275599⟩,1,5,1,642979,1⟩

theorem rank1428 : P3_7_1.BankOK src1428.bank := by
  simpa only [src1428, _root_.Research6969.TransitionBanks.bank141] using _root_.Research6969.TransitionBanks.rank141 13899


def ends1428 : List ℕ := [2372, 2377]




theorem cover1428 : Cover (Triangular src1428) 2377 2372 ends1428 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1429 : Request := ⟨⟨⟨470,655,141,15636⟩,3134317133824,5085275599⟩,2,5,1,642979,1⟩

theorem rank1429 : P3_7_1.BankOK src1429.bank := by
  simpa only [src1429, _root_.Research6969.TransitionBanks.bank141] using _root_.Research6969.TransitionBanks.rank141 15636


def ends1429 : List ℕ := [2372, 2377]




theorem cover1429 : Cover (Triangular src1429) 2377 2372 ends1429 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1430 : Request := ⟨⟨⟨560,781,169,17590⟩,5316921262080,10299257375⟩,4,5,1,642979,1⟩

theorem rank1430 : P3_7_1.BankOK src1430.bank := by
  simpa only [src1430, _root_.Research6969.TransitionBanks.bank155] using _root_.Research6969.TransitionBanks.rank155 17590


def ends1430 : List ℕ := [2373, 2377]




theorem cover1430 : Cover (Triangular src1430) 2377 2372 ends1430 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1431 : Request := ⟨⟨⟨690,962,212,22261⟩,10065769922560,23997864317⟩,8,5,1,642979,1⟩

theorem rank1431 : P3_7_1.BankOK src1431.bank := by
  simpa only [src1431, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 22261


def ends1431 : List ℕ := [2372, 2377]




theorem cover1431 : Cover (Triangular src1431) 2377 2372 ends1431 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1432 : Request := ⟨⟨⟨1000,1395,301,28173⟩,30103476895744,104105680031⟩,13,5,1,642979,1⟩

theorem rank1432 : P3_7_1.BankOK src1432.bank := by
  simpa only [src1432, _root_.Research6969.TransitionBanks.bank221] using _root_.Research6969.TransitionBanks.rank221 28173


def ends1432 : List ℕ := [2372, 2377]




theorem cover1432 : Cover (Triangular src1432) 2377 2372 ends1432 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1433 : Request := ⟨⟨⟨1445,2006,445,40225⟩,92282560184320,454009341867⟩,25,5,1,642979,1⟩

theorem rank1433 : P3_7_1.BankOK src1433.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1445_2006_445 40225


def ends1433 : List ℕ := [2372, 2373, 2377]





theorem cover1433 : Cover (Triangular src1433) 2377 2372 ends1433 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources17

section Pack_R6970Height2313CommonSources19

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1463 : Request := ⟨⟨⟨3204,4462,982,264035⟩,1000562368970752,11020095796464⟩,110,5,1,642979,4⟩

theorem rank1463 : P3_7_1.BankOK src1463.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3204_4462_982 264035







def src1464 : Request := ⟨⟨⟨8294,11513,2548,209325⟩,17371550689525760,490019965668423⟩,190,5,1,642979,4⟩

theorem rank1464 : P3_7_1.BankOK src1464.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8294_11513_2548 209325







def src1465 : Request := ⟨⟨⟨401,558,123,9763⟩,1982954733568,2734096379⟩,0,5,1,642979,9⟩

theorem rank1465 : P3_7_1.BankOK src1465.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_401_558_123 9763


def ends1465 : List ℕ := [2372, 2373, 2377]





theorem cover1465 : Cover (Triangular src1465) 2377 2372 ends1465 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1466 : Request := ⟨⟨⟨470,654,141,10961⟩,3134317133824,5060381153⟩,1,5,1,642979,9⟩

theorem rank1466 : P3_7_1.BankOK src1466.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_470_654_141 10961


def ends1466 : List ℕ := [2372, 2373, 2377]





theorem cover1466 : Cover (Triangular src1466) 2377 2372 ends1466 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1467 : Request := ⟨⟨⟨464,647,141,13882⟩,3045648498688,4888436051⟩,3,5,1,642979,9⟩

theorem rank1467 : P3_7_1.BankOK src1467.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_464_647_141 13882


def ends1467 : List ℕ := [2372, 2373, 2377]





theorem cover1467 : Cover (Triangular src1467) 2377 2372 ends1467 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1468 : Request := ⟨⟨⟨690,962,212,17590⟩,10065769922560,23997864317⟩,8,5,1,642979,9⟩

theorem rank1468 : P3_7_1.BankOK src1468.bank := by
  simpa only [src1468, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 17590


def ends1468 : List ℕ := [2372, 2373, 2377]





theorem cover1468 : Cover (Triangular src1468) 2377 2372 ends1468 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1469 : Request := ⟨⟨⟨1205,1673,370,35950⟩,53430671114240,219308840266⟩,25,5,1,642979,9⟩

theorem rank1469 : P3_7_1.BankOK src1469.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1673_370 35950


def ends1469 : List ℕ := [2372, 2373, 2377]





theorem cover1469 : Cover (Triangular src1469) 2377 2372 ends1469 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src147 : Request := ⟨⟨⟨471,655,148,5419⟩,3266464186368,5279398867⟩,2,2,1,295957,41⟩

theorem rank147 : P3_7_1.BankOK src147.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_148 5419


def ends147 : List ℕ := [2372, 2373, 2377]





theorem cover147 : Cover (Triangular src147) 2377 2372 ends147 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1470 : Request := ⟨⟨⟨2087,2897,645,45247⟩,278496867254272,1977925731872⟩,40,5,1,642979,9⟩

theorem rank1470 : P3_7_1.BankOK src1470.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2087_2897_645 45247


def ends1470 : List ℕ := [2372, 2373, 2377]





theorem cover1470 : Cover (Triangular src1470) 2377 2372 ends1470 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1471 : Request := ⟨⟨⟨2609,3620,809,72579⟩,545216719749120,4833555006109⟩,64,5,1,642979,9⟩

theorem rank1471 : P3_7_1.BankOK src1471.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2609_3620_809 72579

theorem width1471 : Lower6960.HelperSource.WidthGuard src1471.bank 179701 2372 src1471.reserve := requestWidth (by decide)

def ends1471 : List ℕ := [2372, 2373, 2377]

theorem inside1471 : Research6966.TerminalBanks.inside src1471.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1471 : Cover (Triangular src1471) 2377 2372 ends1471 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1473 : Request := ⟨⟨⟨2600,3625,798,164837⟩,535425056505856,4803689494279⟩,85,5,1,642979,9⟩

theorem rank1473 : P3_7_1.BankOK src1473.bank := by
  simpa only [src1473, _root_.Research6969.TransitionBanks.bank262] using _root_.Research6969.TransitionBanks.rank262 164837


def ends1473 : List ℕ := [2372, 2377]




theorem cover1473 : Cover (Triangular src1473) 2377 2372 ends1473 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1474 : Request := ⟨⟨⟨4851,6730,1506,856577⟩,3504887012261888,57739795581494⟩,190,5,1,642979,9⟩

theorem rank1474 : P3_7_1.BankOK src1474.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4851_6730_1506 856577


def ends1474 : List ℕ := [2372, 2373, 2377]




theorem cover1474 : Cover (Triangular src1474) 2377 2372 ends1474 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1475 : Request := ⟨⟨⟨10000,13884,3070,234691⟩,30428373265940480,1035530902486423⟩,245,5,1,642979,9⟩

theorem rank1475 : P3_7_1.BankOK src1475.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13884_3070 234691


def ends1475 : List ℕ := [2372, 2373, 2377]




theorem cover1475 : Cover (Triangular src1475) 2377 2372 ends1475 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



















def src1478 : Request := ⟨⟨⟨401,558,123,7715⟩,1982954733568,2734096379⟩,0,5,1,642979,16⟩

theorem rank1478 : P3_7_1.BankOK src1478.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_401_558_123 7715


def ends1478 : List ℕ := [2372, 2373, 2377]





theorem cover1478 : Cover (Triangular src1478) 2377 2372 ends1478 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1479 : Request := ⟨⟨⟨470,653,141,8668⟩,3134317133824,5035569706⟩,1,5,1,642979,16⟩

theorem rank1479 : P3_7_1.BankOK src1479.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_470_653_141 8668


def ends1479 : List ℕ := [2372, 2373, 2377]





theorem cover1479 : Cover (Triangular src1479) 2377 2372 ends1479 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src148 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,3,2,1,295957,41⟩

theorem rank148 : P3_7_1.BankOK src148.bank := by
  simpa only [src148, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 5419


def ends148 : List ℕ := [2372, 2377]




theorem cover148 : Cover (Triangular src148) 2377 2372 ends148 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1480 : Request := ⟨⟨⟨470,653,141,9761⟩,3134317133824,5035569706⟩,2,5,1,642979,16⟩

theorem rank1480 : P3_7_1.BankOK src1480.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_470_653_141 9761


def ends1480 : List ℕ := [2372, 2373, 2377]





theorem cover1480 : Cover (Triangular src1480) 2377 2372 ends1480 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1481 : Request := ⟨⟨⟨560,777,169,10944⟩,5316921262080,10130698125⟩,4,5,1,642979,16⟩

theorem rank1481 : P3_7_1.BankOK src1481.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_560_777_169 10944


def ends1481 : List ℕ := [2372, 2373, 2377]





theorem cover1481 : Cover (Triangular src1481) 2377 2372 ends1481 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1482 : Request := ⟨⟨⟨690,962,212,13899⟩,10065769922560,23997864317⟩,8,5,1,642979,16⟩

theorem rank1482 : P3_7_1.BankOK src1482.bank := by
  simpa only [src1482, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 13899


def ends1482 : List ℕ := [2372, 2373, 2377]





theorem cover1482 : Cover (Triangular src1482) 2377 2372 ends1482 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1483 : Request := ⟨⟨⟨1002,1395,307,19788⟩,30694534807552,105715278267⟩,16,5,1,642979,16⟩

theorem rank1483 : P3_7_1.BankOK src1483.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_307 19788


def ends1483 : List ℕ := [2373, 2377]




theorem cover1483 : Cover (Triangular src1483) 2377 2372 ends1483 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1484 : Request := ⟨⟨⟨1751,2441,537,40111⟩,163591070679040,988269431527⟩,40,5,1,642979,16⟩

theorem rank1484 : P3_7_1.BankOK src1484.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2441_537 40111


def ends1484 : List ℕ := [2372, 2373, 2377]





theorem cover1484 : Cover (Triangular src1484) 2377 2372 ends1484 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1485 : Request := ⟨⟨⟨2600,3625,798,130242⟩,535425056505856,4803689494279⟩,85,5,1,642979,16⟩

theorem rank1485 : P3_7_1.BankOK src1485.bank := by
  simpa only [src1485, _root_.Research6969.TransitionBanks.bank262] using _root_.Research6969.TransitionBanks.rank262 130242


def ends1485 : List ℕ := [2372, 2377]




theorem cover1485 : Cover (Triangular src1485) 2377 2372 ends1485 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1486 : Request := ⟨⟨⟨5682,7886,1750,116106⟩,5597575584940032,108128998877830⟩,145,5,1,642979,16⟩

theorem rank1486 : P3_7_1.BankOK src1486.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5682_7886_1750 116106


def ends1486 : List ℕ := [2372, 2373, 2377]




theorem cover1486 : Cover (Triangular src1486) 2377 2372 ends1486 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1487 : Request := ⟨⟨⟨4846,6724,1506,668746⟩,3496796367618048,57574114957143⟩,190,5,1,642979,16⟩

theorem rank1487 : P3_7_1.BankOK src1487.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4846_6724_1506 668746


def ends1487 : List ℕ := [2372, 2373, 2377]




theorem cover1487 : Cover (Triangular src1487) 2377 2372 ends1487 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1488 : Request := ⟨⟨⟨10000,13884,3070,185459⟩,30428373265940480,1035530902486423⟩,245,5,1,642979,16⟩

theorem rank1488 : P3_7_1.BankOK src1488.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13884_3070 185459


def ends1488 : List ℕ := [2372, 2373, 2377]




theorem cover1488 : Cover (Triangular src1488) 2377 2372 ends1488 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src149 : Request := ⟨⟨⟨562,781,172,6096⟩,5431270572032,10440670587⟩,4,2,1,295957,41⟩

theorem rank149 : P3_7_1.BankOK src149.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_172 6096


def ends149 : List ℕ := [2372, 2373, 2377]





theorem cover149 : Cover (Triangular src149) 2377 2372 ends149 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



















end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources19

section Pack_R6970Height2313CommonSources20

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow




























def src1495 : Request := ⟨⟨⟨326,453,100,6096⟩,1068355026944,1193036697⟩,0,5,1,642979,26⟩

theorem rank1495 : P3_7_1.BankOK src1495.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 6096


def ends1495 : List ℕ := [2372, 2377]




theorem cover1495 : Cover (Triangular src1495) 2377 2372 ends1495 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1496 : Request := ⟨⟨⟨400,558,123,6096⟩,1971918995456,2734096379⟩,1,5,1,642979,26⟩

theorem rank1496 : P3_7_1.BankOK src1496.bank := by
  simpa only [src1496, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 6096


def ends1496 : List ℕ := [2372, 2377]




theorem cover1496 : Cover (Triangular src1496) 2377 2372 ends1496 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1497 : Request := ⟨⟨⟨470,655,141,7715⟩,3134317133824,5085275599⟩,3,5,1,642979,26⟩

theorem rank1497 : P3_7_1.BankOK src1497.bank := by
  simpa only [src1497, _root_.Research6969.TransitionBanks.bank141] using _root_.Research6969.TransitionBanks.rank141 7715


def ends1497 : List ℕ := [2377]



theorem cover1497 : Cover (Triangular src1497) 2377 2372 ends1497 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1498 : Request := ⟨⟨⟨562,780,172,8662⟩,5431270572032,10397750152⟩,6,5,1,642979,26⟩

theorem rank1498 : P3_7_1.BankOK src1498.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_780_172 8662


def ends1498 : List ℕ := [2372, 2373, 2377]





theorem cover1498 : Cover (Triangular src1498) 2377 2372 ends1498 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1499 : Request := ⟨⟨⟨826,1151,253,12355⟩,17208151113728,49010625289⟩,13,5,1,642979,26⟩

theorem rank1499 : P3_7_1.BankOK src1499.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_253 12355


def ends1499 : List ℕ := [2373, 2377]




theorem cover1499 : Cover (Triangular src1499) 2377 2372 ends1499 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src15 : Request := ⟨⟨⟨2005,2784,610,53957⟩,244038991872000,1666247886835⟩,195,1,1,128595,513⟩

theorem rank15 : P3_7_1.BankOK src15.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2005_2784_610 53957

theorem width15 : Lower6960.HelperSource.WidthGuard src15.bank 179701 2372 src15.reserve := requestWidth (by decide)

def ends15 : List ℕ := [2372, 2373, 2377]

theorem inside15 : Research6966.TerminalBanks.inside src15.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover15 : Cover (Triangular src15) 2377 2372 ends15 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src150 : Request := ⟨⟨⟨692,962,214,8679⟩,10203306393600,24173060093⟩,8,2,1,295957,41⟩

theorem rank150 : P3_7_1.BankOK src150.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_692_962_214 8679


def ends150 : List ℕ := [2372, 2373, 2377]





theorem cover150 : Cover (Triangular src150) 2377 2372 ends150 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1500 : Request := ⟨⟨⟨1445,2006,445,22185⟩,92282560184320,454009341867⟩,32,5,1,642979,26⟩

theorem rank1500 : P3_7_1.BankOK src1500.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1445_2006_445 22185


def ends1500 : List ℕ := [2372, 2373, 2377]





theorem cover1500 : Cover (Triangular src1500) 2377 2372 ends1500 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1501 : Request := ⟨⟨⟨3192,4431,982,50725⟩,992190100406272,10775449532456⟩,85,5,1,642979,26⟩

theorem rank1501 : P3_7_1.BankOK src1501.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3192_4431_982 50725


def ends1501 : List ℕ := [2372, 2373, 2377]




theorem cover1501 : Cover (Triangular src1501) 2377 2372 ends1501 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1502 : Request := ⟨⟨⟨3215,4462,990,104207⟩,1014500834672640,11089873652459⟩,110,5,1,642979,26⟩

theorem rank1502 : P3_7_1.BankOK src1502.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3215_4462_990 104207


def ends1502 : List ℕ := [2372, 2373, 2377]




theorem cover1502 : Cover (Triangular src1502) 2377 2372 ends1502 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1503 : Request := ⟨⟨⟨3993,5539,1244,163165⟩,1960313472942080,26575548181548⟩,145,5,1,642979,26⟩

theorem rank1503 : P3_7_1.BankOK src1503.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3993_5539_1244 163165


def ends1503 : List ℕ := [2372, 2373, 2377]




theorem cover1503 : Cover (Triangular src1503) 2377 2372 ends1503 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1504 : Request := ⟨⟨⟨4822,6692,1490,428634⟩,3430214978240512,56227346640330⟩,190,5,1,642979,26⟩

theorem rank1504 : P3_7_1.BankOK src1504.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4822_6692_1490 428634


def ends1504 : List ℕ := [2372, 2373, 2377]




theorem cover1504 : Cover (Triangular src1504) 2377 2372 ends1504 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1505 : Request := ⟨⟨⟨6931,9623,2174,102908⟩,10299791048704000,243058712908678⟩,190,5,1,642979,26⟩

theorem rank1505 : P3_7_1.BankOK src1505.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6931_9623_2174 102908


def ends1505 : List ℕ := [2373, 2377]



theorem cover1505 : Cover (Triangular src1505) 2377 2372 ends1505 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)





































def src151 : Request := ⟨⟨⟨1000,1391,307,12323⟩,30557599170560,104743003887⟩,16,2,1,295957,41⟩

theorem rank151 : P3_7_1.BankOK src151.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_307 12323


def ends151 : List ℕ := [2372, 2373, 2377]





theorem cover151 : Cover (Triangular src151) 2377 2372 ends151 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1510 : Request := ⟨⟨⟨275,383,84,3807⟩,640970915840,608607683⟩,0,5,1,642979,41⟩

theorem rank1510 : P3_7_1.BankOK src1510.bank := by
  simpa only [src1510, _root_.Research6969.TransitionBanks.bank79] using _root_.Research6969.TransitionBanks.rank79 3807







def src1511 : Request := ⟨⟨⟨325,453,100,3807⟩,1061047500800,1193036697⟩,1,5,1,642979,41⟩

theorem rank1511 : P3_7_1.BankOK src1511.bank := by
  simpa only [src1511, _root_.Research6969.TransitionBanks.bank101] using _root_.Research6969.TransitionBanks.rank101 3807






def src1512 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,5,1,642979,41⟩

theorem rank1512 : P3_7_1.BankOK src1512.bank := by
  simpa only [src1512, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4282








def src1513 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,6,5,1,642979,41⟩

theorem rank1513 : P3_7_1.BankOK src1513.bank := by
  simpa only [src1513, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 5419







def src1514 : Request := ⟨⟨⟨562,781,172,6858⟩,5431270572032,10440670587⟩,10,5,1,642979,41⟩

theorem rank1514 : P3_7_1.BankOK src1514.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_172 6858








def src1515 : Request := ⟨⟨⟨1204,1673,368,13899⟩,53112809717760,218387554859⟩,32,5,1,642979,41⟩

theorem rank1515 : P3_7_1.BankOK src1515.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1204_1673_368 13899








def src1516 : Request := ⟨⟨⟨2105,2928,645,25043⟩,283904392560640,2046887686018⟩,65,5,1,642979,41⟩

theorem rank1516 : P3_7_1.BankOK src1516.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2928_645 25043


























def src1519 : Request := ⟨⟨⟨3971,5507,1244,57109⟩,1936184665702400,26084011577468⟩,145,5,1,642979,41⟩

theorem rank1519 : P3_7_1.BankOK src1519.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3971_5507_1244 57109






def src152 : Request := ⟨⟨⟨1434,1990,445,13768⟩,90716759654400,442453109011⟩,25,2,1,295957,41⟩

theorem rank152 : P3_7_1.BankOK src152.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1434_1990_445 13768


def ends152 : List ℕ := [2372, 2373, 2377]





theorem cover152 : Cover (Triangular src152) 2377 2372 ends152 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources20

section Pack_R6970Height2313CommonSources22

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src155 : Request := ⟨⟨⟨10050,13948,3150,102908⟩,31376662344499200,1072221490229155⟩,245,2,1,295957,41⟩

theorem rank155 : P3_7_1.BankOK src155.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10050_13948_3150 102908


def ends155 : List ℕ := [2372, 2377]



theorem cover155 : Cover (Triangular src155) 2377 2372 ends155 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
































































def src1557 : Request := ⟨⟨⟨325,453,100,7715⟩,1061047500800,1193036697⟩,0,6,1,771575,1⟩

theorem rank1557 : P3_7_1.BankOK src1557.bank := by
  simpa only [src1557, _root_.Research6969.TransitionBanks.bank101] using _root_.Research6969.TransitionBanks.rank101 7715







def src1558 : Request := ⟨⟨⟨326,453,100,8738⟩,1068355026944,1193036697⟩,1,6,1,772163,1⟩

theorem rank1558 : P3_7_1.BankOK src1558.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 8738


def ends1558 : List ℕ := [2372, 2373, 2377]





theorem cover1558 : Cover (Triangular src1558) 2377 2372 ends1558 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1559 : Request := ⟨⟨⟨400,558,120,9763⟩,1935519252480,2682384904⟩,2,6,1,771575,1⟩

theorem rank1559 : P3_7_1.BankOK src1559.bank := by
  simpa only [src1559, _root_.Research6969.TransitionBanks.bank133] using _root_.Research6969.TransitionBanks.rank133 9763






def src156 : Request := ⟨⟨⟨2592,3603,775,35655⟩,520045783416832,4604362149437⟩,32,2,1,296451,33⟩

theorem rank156 : P3_7_1.BankOK src156.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2592_3603_775 35655








def src1560 : Request := ⟨⟨⟨470,655,141,10983⟩,3134317133824,5085275599⟩,4,6,1,772163,1⟩

theorem rank1560 : P3_7_1.BankOK src1560.bank := by
  simpa only [src1560, _root_.Research6969.TransitionBanks.bank141] using _root_.Research6969.TransitionBanks.rank141 10983


def ends1560 : List ℕ := [2372, 2373, 2377]





theorem cover1560 : Cover (Triangular src1560) 2377 2372 ends1560 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1561 : Request := ⟨⟨⟨560,781,172,13899⟩,5388141854720,10440670587⟩,8,6,1,771575,1⟩

theorem rank1561 : P3_7_1.BankOK src1561.bank := by
  simpa only [src1561, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 13899






def src1562 : Request := ⟨⟨⟨693,962,212,17590⟩,10163930791936,23997864317⟩,13,6,1,772163,1⟩

theorem rank1562 : P3_7_1.BankOK src1562.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_212 17590


def ends1562 : List ℕ := [2372, 2373, 2377]





theorem cover1562 : Cover (Triangular src1562) 2377 2372 ends1562 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1563 : Request := ⟨⟨⟨1000,1395,307,22261⟩,30557599170560,105715278267⟩,20,6,1,771575,1⟩

theorem rank1563 : P3_7_1.BankOK src1563.bank := by
  simpa only [src1563, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 22261







def src1564 : Request := ⟨⟨⟨1183,1641,368,24971⟩,51061142323200,205224620315⟩,25,6,1,771575,1⟩

theorem rank1564 : P3_7_1.BankOK src1564.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1183_1641_368 24971








def src1565 : Request := ⟨⟨⟨1736,2409,537,35481⟩,160469647360000,947161992087⟩,40,6,1,771575,1⟩

theorem rank1565 : P3_7_1.BankOK src1565.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1736_2409_537 35481








def src1566 : Request := ⟨⟨⟨2763,3835,854,71504⟩,645932077547520,6070657981182⟩,85,6,1,771575,1⟩

theorem rank1566 : P3_7_1.BankOK src1566.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2763_3835_854 71504

theorem width1566 : Lower6960.HelperSource.WidthGuard src1566.bank 179701 2372 src1566.reserve := requestWidth (by decide)

def ends1566 : List ℕ := [2372, 2373, 2377]

theorem inside1566 : Research6966.TerminalBanks.inside src1566.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1566 : Cover (Triangular src1566) 2377 2372 ends1566 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1568 : Request := ⟨⟨⟨4800,6694,1474,115771⟩,3367547627110400,55810706074581⟩,145,6,1,771575,1⟩

theorem rank1568 : P3_7_1.BankOK src1568.bank := by
  simpa only [src1568, _root_.Research6969.TransitionBanks.bank322] using _root_.Research6969.TransitionBanks.rank322 115771






def src1569 : Request := ⟨⟨⟨8305,11575,2548,185441⟩,17423193585483776,498569901356632⟩,245,6,1,771575,1⟩

theorem rank1569 : P3_7_1.BankOK src1569.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8305_11575_2548 185441







def src157 : Request := ⟨⟨⟨2567,3563,793,27013⟩,517850014416896,4521960393814⟩,32,2,1,296451,33⟩

theorem rank157 : P3_7_1.BankOK src157.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2567_3563_793 27013

theorem width157 : Lower6960.HelperSource.WidthGuard src157.bank 179701 2372 src157.reserve := requestWidth (by decide)

def ends157 : List ℕ := [2372, 2373, 2377]

theorem inside157 : Research6966.TerminalBanks.inside src157.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover157 : Cover (Triangular src157) 2377 2372 ends157 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1570 : Request := ⟨⟨⟨325,451,98,7679⟩,1045036793856,1158025616⟩,0,6,1,771575,2⟩

theorem rank1570 : P3_7_1.BankOK src1570.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_325_451_98 7679


def ends1570 : List ℕ := [2372, 2373, 2377]





theorem cover1570 : Cover (Triangular src1570) 2377 2372 ends1570 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1571 : Request := ⟨⟨⟨325,453,100,8679⟩,1061047500800,1193036697⟩,1,6,1,771575,2⟩

theorem rank1571 : P3_7_1.BankOK src1571.bank := by
  simpa only [src1571, _root_.Research6969.TransitionBanks.bank101] using _root_.Research6969.TransitionBanks.rank101 8679


def ends1571 : List ℕ := [2373, 2377]




theorem cover1571 : Cover (Triangular src1571) 2377 2372 ends1571 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1572 : Request := ⟨⟨⟨399,554,123,9752⟩,1960915763200,2671618359⟩,3,6,1,771575,2⟩

theorem rank1572 : P3_7_1.BankOK src1572.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_399_554_123 9752


def ends1572 : List ℕ := [2372, 2373, 2377]





theorem cover1572 : Cover (Triangular src1572) 2377 2372 ends1572 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1573 : Request := ⟨⟨⟨471,654,144,12351⟩,3199755878400,5143543252⟩,6,6,1,771575,2⟩

theorem rank1573 : P3_7_1.BankOK src1573.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_654_144 12351


def ends1573 : List ℕ := [2372, 2373, 2377]





theorem cover1573 : Cover (Triangular src1573) 2377 2372 ends1573 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1574 : Request := ⟨⟨⟨563,781,176,15636⟩,5548296110080,10627925923⟩,10,6,1,771575,2⟩

theorem rank1574 : P3_7_1.BankOK src1574.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_563_781_176 15636


def ends1574 : List ℕ := [2373, 2377]




theorem cover1574 : Cover (Triangular src1574) 2377 2372 ends1574 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1575 : Request := ⟨⟨⟨819,1142,248,19696⟩,16630255452160,47053737158⟩,16,6,1,771575,2⟩

theorem rank1575 : P3_7_1.BankOK src1575.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_819_1142_248 19696


def ends1575 : List ℕ := [2372, 2373, 2377]





theorem cover1575 : Cover (Triangular src1575) 2377 2372 ends1575 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1576 : Request := ⟨⟨⟨1201,1673,368,25043⟩,52817102635008,218387554859⟩,25,6,1,771575,2⟩

theorem rank1576 : P3_7_1.BankOK src1576.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1673_368 25043


def ends1576 : List ℕ := [2372, 2373, 2377]





theorem cover1576 : Cover (Triangular src1576) 2377 2372 ends1576 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1577 : Request := ⟨⟨⟨1205,1674,369,131445⟩,53321182740480,219269681483⟩,50,6,1,771575,2⟩

theorem rank1577 : P3_7_1.BankOK src1577.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_369 131445


def ends1577 : List ℕ := [2372, 2373, 2377]





theorem cover1577 : Cover (Triangular src1577) 2377 2372 ends1577 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources22

section Pack_R6970Height2313CommonSources23

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1579 : Request := ⟨⟨⟨2109,2928,647,57562⟩,285784336760832,2051821599055⟩,65,6,1,771575,2⟩

theorem rank1579 : P3_7_1.BankOK src1579.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2109_2928_647 57562


def ends1579 : List ℕ := [2372, 2373, 2377]





theorem cover1579 : Cover (Triangular src1579) 2377 2372 ends1579 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src158 : Request := ⟨⟨⟨2567,3563,793,27651⟩,517850014416896,4521960393814⟩,45,2,1,296451,37⟩

theorem rank158 : P3_7_1.BankOK src158.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2567_3563_793 27651

theorem width158 : Lower6960.HelperSource.WidthGuard src158.bank 179701 2372 src158.reserve := requestWidth (by decide)

def ends158 : List ℕ := [2372, 2373, 2377]

theorem inside158 : Research6966.TerminalBanks.inside src158.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover158 : Cover (Triangular src158) 2377 2372 ends158 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1581 : Request := ⟨⟨⟨4746,6618,1445,115236⟩,3234102093021184,52969844804533⟩,145,6,1,771575,2⟩

theorem rank1581 : P3_7_1.BankOK src1581.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4746_6618_1445 115236


def ends1581 : List ℕ := [2372, 2373, 2377]




theorem cover1581 : Cover (Triangular src1581) 2377 2372 ends1581 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1582 : Request := ⟨⟨⟨8300,11575,2548,185441⟩,17399709518790656,498569901356632⟩,245,6,1,771575,2⟩

theorem rank1582 : P3_7_1.BankOK src1582.bank := by
  simpa only [src1582, _root_.Research6969.TransitionBanks.bank362] using _root_.Research6969.TransitionBanks.rank362 185441


def ends1582 : List ℕ := [2377]


theorem cover1582 : Cover (Triangular src1582) 2377 2372 ends1582 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1583 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,0,6,1,771575,4⟩

theorem rank1583 : P3_7_1.BankOK src1583.bank := by
  simpa only [src1583, _root_.Research6969.TransitionBanks.bank100] using _root_.Research6969.TransitionBanks.rank100 7715


def ends1583 : List ℕ := [2377]



theorem cover1583 : Cover (Triangular src1583) 2377 2372 ends1583 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1584 : Request := ⟨⟨⟨325,453,98,8679⟩,1045036793856,1174588250⟩,1,6,1,771575,4⟩

theorem rank1584 : P3_7_1.BankOK src1584.bank := by
  simpa only [src1584, _root_.Research6969.TransitionBanks.bank100] using _root_.Research6969.TransitionBanks.rank100 8679


def ends1584 : List ℕ := [2373, 2377]




theorem cover1584 : Cover (Triangular src1584) 2377 2372 ends1584 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1585 : Request := ⟨⟨⟨326,453,100,9763⟩,1068355026944,1193036697⟩,2,6,1,771575,4⟩

theorem rank1585 : P3_7_1.BankOK src1585.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 9763


def ends1585 : List ℕ := [2372, 2377]




theorem cover1585 : Cover (Triangular src1585) 2377 2372 ends1585 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1586 : Request := ⟨⟨⟨400,558,123,10983⟩,1971918995456,2734096379⟩,4,6,1,771575,4⟩

theorem rank1586 : P3_7_1.BankOK src1586.bank := by
  simpa only [src1586, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 10983


def ends1586 : List ℕ := [2377]



theorem cover1586 : Cover (Triangular src1586) 2377 2372 ends1586 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1587 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,6,6,1,771575,4⟩

theorem rank1587 : P3_7_1.BankOK src1587.bank := by
  simpa only [src1587, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 12355


def ends1587 : List ℕ := [2377]



theorem cover1587 : Cover (Triangular src1587) 2377 2372 ends1587 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1588 : Request := ⟨⟨⟨690,962,212,13899⟩,10065769922560,23997864317⟩,10,6,1,771575,4⟩

theorem rank1588 : P3_7_1.BankOK src1588.bank := by
  simpa only [src1588, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 13899


def ends1588 : List ℕ := [2373, 2377]




theorem cover1588 : Cover (Triangular src1588) 2377 2372 ends1588 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1589 : Request := ⟨⟨⟨993,1379,307,17509⟩,30080867762176,101862721867⟩,16,6,1,771575,4⟩

theorem rank1589 : P3_7_1.BankOK src1589.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_993_1379_307 17509


def ends1589 : List ℕ := [2372, 2373, 2377]





theorem cover1589 : Cover (Triangular src1589) 2377 2372 ends1589 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1590 : Request := ⟨⟨⟨1456,2022,447,35995⟩,94182299402240,467395198256⟩,40,6,1,771575,4⟩

theorem rank1590 : P3_7_1.BankOK src1590.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2022_447 35995


def ends1590 : List ℕ := [2372, 2373, 2377]





theorem cover1590 : Cover (Triangular src1590) 2377 2372 ends1590 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1592 : Request := ⟨⟨⟨1461,2029,449,213052⟩,95229640704000,474265839457⟩,65,6,1,771575,4⟩

theorem rank1592 : P3_7_1.BankOK src1592.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1461_2029_449 213052


def ends1592 : List ℕ := [2372, 2373, 2377]





theorem cover1592 : Cover (Triangular src1592) 2377 2372 ends1592 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1593 : Request := ⟨⟨⟨3200,4447,982,64147⟩,997767489781760,10901251843544⟩,85,6,1,771575,4⟩

theorem rank1593 : P3_7_1.BankOK src1593.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4447_982 64147


def ends1593 : List ℕ := [2372, 2373, 2377]




theorem cover1593 : Cover (Triangular src1593) 2377 2372 ends1593 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1595 : Request := ⟨⟨⟨5682,7886,1750,103007⟩,5597575584940032,108128998877830⟩,145,6,1,771575,4⟩

theorem rank1595 : P3_7_1.BankOK src1595.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5682_7886_1750 103007


def ends1595 : List ℕ := [2372, 2373, 2377]




theorem cover1595 : Cover (Triangular src1595) 2377 2372 ends1595 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1596 : Request := ⟨⟨⟨325,453,98,6858⟩,1045036793856,1174588250⟩,0,6,1,771575,9⟩

theorem rank1596 : P3_7_1.BankOK src1596.bank := by
  simpa only [src1596, _root_.Research6969.TransitionBanks.bank100] using _root_.Research6969.TransitionBanks.rank100 6858


def ends1596 : List ℕ := [2377]



theorem cover1596 : Cover (Triangular src1596) 2377 2372 ends1596 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1597 : Request := ⟨⟨⟨325,452,98,7713⟩,1045036793856,1166286935⟩,1,6,1,771575,9⟩

theorem rank1597 : P3_7_1.BankOK src1597.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_325_452_98 7713


def ends1597 : List ℕ := [2372, 2373, 2377]





theorem cover1597 : Cover (Triangular src1597) 2377 2372 ends1597 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1598 : Request := ⟨⟨⟨400,558,123,8679⟩,1971918995456,2734096379⟩,3,6,1,771575,9⟩

theorem rank1598 : P3_7_1.BankOK src1598.bank := by
  simpa only [src1598, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 8679


def ends1598 : List ℕ := [2377]



theorem cover1598 : Cover (Triangular src1598) 2377 2372 ends1598 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1599 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,6,6,1,771575,9⟩

theorem rank1599 : P3_7_1.BankOK src1599.bank := by
  simpa only [src1599, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 10983


def ends1599 : List ℕ := [2377]



theorem cover1599 : Cover (Triangular src1599) 2377 2372 ends1599 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src16 : Request := ⟨⟨⟨2590,3600,775,62142⟩,519149091553280,4592038728177⟩,249,1,1,128595,513⟩

theorem rank16 : P3_7_1.BankOK src16.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2590_3600_775 62142

theorem width16 : Lower6960.HelperSource.WidthGuard src16.bank 179701 2372 src16.reserve := requestWidth (by decide)

def ends16 : List ℕ := [2372, 2373, 2377]

theorem inside16 : Research6966.TerminalBanks.inside src16.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover16 : Cover (Triangular src16) 2377 2372 ends16 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1600 : Request := ⟨⟨⟨560,781,172,13899⟩,5388141854720,10440670587⟩,10,6,1,771575,9⟩

theorem rank1600 : P3_7_1.BankOK src1600.bank := by
  simpa only [src1600, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 13899


def ends1600 : List ℕ := [2373, 2377]




theorem cover1600 : Cover (Triangular src1600) 2377 2372 ends1600 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1601 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,20,6,1,771575,9⟩

theorem rank1601 : P3_7_1.BankOK src1601.bank := by
  simpa only [src1601, _root_.Research6969.TransitionBanks.bank221] using _root_.Research6969.TransitionBanks.rank221 19788


def ends1601 : List ℕ := [2372, 2377]




theorem cover1601 : Cover (Triangular src1601) 2377 2372 ends1601 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1602 : Request := ⟨⟨⟨1459,2023,457,31723⟩,96215367155712,476245648464⟩,40,6,1,771575,9⟩

theorem rank1602 : P3_7_1.BankOK src1602.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1459_2023_457 31723


def ends1602 : List ℕ := [2372, 2373, 2377]





theorem cover1602 : Cover (Triangular src1602) 2377 2372 ends1602 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1603 : Request := ⟨⟨⟨1209,1677,378,102753⟩,54707005685760,224698623950⟩,50,6,1,771575,9⟩

theorem rank1603 : P3_7_1.BankOK src1603.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1209_1677_378 102753


def ends1603 : List ℕ := [2372, 2373, 2377]





theorem cover1603 : Cover (Triangular src1603) 2377 2372 ends1603 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1605 : Request := ⟨⟨⟨3170,4399,982,56903⟩,976937316515840,10526816118216⟩,85,6,1,771575,9⟩

theorem rank1605 : P3_7_1.BankOK src1605.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3170_4399_982 56903


def ends1605 : List ℕ := [2372, 2373, 2377]




theorem cover1605 : Cover (Triangular src1605) 2377 2372 ends1605 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources23

section Pack_R6970Height2313CommonSources24

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1607 : Request := ⟨⟨⟨5733,7950,1796,91586⟩,5824240852664320,113242283843565⟩,145,6,1,771575,9⟩

theorem rank1607 : P3_7_1.BankOK src1607.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5733_7950_1796 91586


def ends1607 : List ℕ := [2372, 2373, 2377]




theorem cover1607 : Cover (Triangular src1607) 2377 2372 ends1607 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1608 : Request := ⟨⟨⟨4846,6722,1512,839849⟩,3507346883215360,57696887074637⟩,245,6,1,771575,9⟩

theorem rank1608 : P3_7_1.BankOK src1608.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4846_6722_1512 839849


def ends1608 : List ℕ := [2372, 2373, 2377]




theorem cover1608 : Cover (Triangular src1608) 2377 2372 ends1608 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src161 : Request := ⟨⟨⟨2567,3563,793,26829⟩,517850014416896,4521960393814⟩,32,2,1,298701,33⟩

theorem rank161 : P3_7_1.BankOK src161.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2567_3563_793 26829

theorem width161 : Lower6960.HelperSource.WidthGuard src161.bank 179701 2372 src161.reserve := requestWidth (by decide)

def ends161 : List ℕ := [2372, 2373, 2377]

theorem inside161 : Research6966.TerminalBanks.inside src161.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover161 : Cover (Triangular src161) 2377 2372 ends161 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1611 : Request := ⟨⟨⟨326,452,100,5415⟩,1068355026944,1184600066⟩,0,6,1,771575,16⟩

theorem rank1611 : P3_7_1.BankOK src1611.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_452_100 5415


def ends1611 : List ℕ := [2372, 2373, 2377]





theorem cover1611 : Cover (Triangular src1611) 2377 2372 ends1611 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1612 : Request := ⟨⟨⟨401,558,120,6858⟩,1946335576064,2682384904⟩,2,6,1,771575,16⟩

theorem rank1612 : P3_7_1.BankOK src1612.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_401_558_120 6858


def ends1612 : List ℕ := [2372, 2373, 2377]





theorem cover1612 : Cover (Triangular src1612) 2377 2372 ends1612 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1613 : Request := ⟨⟨⟨470,655,144,7715⟩,3184589537280,5168862572⟩,4,6,1,771575,16⟩

theorem rank1613 : P3_7_1.BankOK src1613.bank := by
  simpa only [src1613, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 7715


def ends1613 : List ℕ := [2377]



theorem cover1613 : Cover (Triangular src1613) 2377 2372 ends1613 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1614 : Request := ⟨⟨⟨562,781,172,9763⟩,5431270572032,10440670587⟩,8,6,1,771575,16⟩

theorem rank1614 : P3_7_1.BankOK src1614.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_562_781_172 9763


def ends1614 : List ℕ := [2372, 2373, 2377]





theorem cover1614 : Cover (Triangular src1614) 2377 2372 ends1614 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1615 : Request := ⟨⟨⟨826,1150,253,17590⟩,17208151113728,48873782027⟩,20,6,1,771575,16⟩

theorem rank1615 : P3_7_1.BankOK src1615.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1150_253 17590


def ends1615 : List ℕ := [2372, 2373, 2377]





theorem cover1615 : Cover (Triangular src1615) 2377 2372 ends1615 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1616 : Request := ⟨⟨⟨1450,2022,445,28173⟩,92998964346880,465769321795⟩,40,6,1,771575,16⟩

theorem rank1616 : P3_7_1.BankOK src1616.bank := by
  simpa only [src1616, _root_.Research6969.TransitionBanks.bank233] using _root_.Research6969.TransitionBanks.rank233 28173


def ends1616 : List ℕ := [2372, 2377]




theorem cover1616 : Cover (Triangular src1616) 2377 2372 ends1616 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1617 : Request := ⟨⟨⟨1456,2021,449,162963⟩,94501502976000,468272232157⟩,65,6,1,771575,16⟩

theorem rank1617 : P3_7_1.BankOK src1617.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2021_449 162963


def ends1617 : List ℕ := [2372, 2373, 2377]





theorem cover1617 : Cover (Triangular src1617) 2377 2372 ends1617 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1618 : Request := ⟨⟨⟨2585,3591,783,56796⟩,520968959164416,4591813372944⟩,85,6,1,771575,16⟩

theorem rank1618 : P3_7_1.BankOK src1618.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2585_3591_783 56796


def ends1618 : List ℕ := [2372, 2373, 2377]





theorem cover1618 : Cover (Triangular src1618) 2377 2372 ends1618 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1619 : Request := ⟨⟨⟨4832,6706,1493,774635⟩,3451435488116736,56695740716730⟩,245,6,1,771575,16⟩

theorem rank1619 : P3_7_1.BankOK src1619.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4832_6706_1493 774635


def ends1619 : List ℕ := [2372, 2373, 2377]




theorem cover1619 : Cover (Triangular src1619) 2377 2372 ends1619 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1620 : Request := ⟨⟨⟨6885,9557,2118,145986⟩,9948425779675136,232955158421260⟩,245,6,1,771575,16⟩

theorem rank1620 : P3_7_1.BankOK src1620.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6885_9557_2118 145986


def ends1620 : List ℕ := [2372, 2373, 2377]




theorem cover1620 : Cover (Triangular src1620) 2377 2372 ends1620 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1621 : Request := ⟨⟨⟨8339,11575,2615,130242⟩,17933010479349760,508734991702659⟩,245,6,1,771575,16⟩

theorem rank1621 : P3_7_1.BankOK src1621.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8339_11575_2615 130242


def ends1621 : List ℕ := [2372, 2377]



theorem cover1621 : Cover (Triangular src1621) 2377 2372 ends1621 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)























































def src1628 : Request := ⟨⟨⟨274,381,83,4816⟩,630086696960,592977449⟩,0,6,1,771575,26⟩

theorem rank1628 : P3_7_1.BankOK src1628.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_274_381_83 4816


def ends1628 : List ℕ := [2372, 2373, 2377]





theorem cover1628 : Cover (Triangular src1628) 2377 2372 ends1628 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1629 : Request := ⟨⟨⟨326,453,100,4817⟩,1068355026944,1193036697⟩,1,6,1,771575,26⟩

theorem rank1629 : P3_7_1.BankOK src1629.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 4817


def ends1629 : List ℕ := [2372, 2377]




theorem cover1629 : Cover (Triangular src1629) 2377 2372 ends1629 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src163 : Request := ⟨⟨⟨2312,3209,722,24369⟩,381538835628032,3001313456975⟩,63,2,1,300118,47⟩

theorem rank163 : P3_7_1.BankOK src163.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3209_722 24369

theorem width163 : Lower6960.HelperSource.WidthGuard src163.bank 179701 2372 src163.reserve := requestWidth (by decide)

def ends163 : List ℕ := [2372, 2373, 2377]

theorem inside163 : Research6966.TerminalBanks.inside src163.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover163 : Cover (Triangular src163) 2377 2372 ends163 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1630 : Request := ⟨⟨⟨400,558,120,6858⟩,1935519252480,2682384904⟩,4,6,1,771575,26⟩

theorem rank1630 : P3_7_1.BankOK src1630.bank := by
  simpa only [src1630, _root_.Research6969.TransitionBanks.bank133] using _root_.Research6969.TransitionBanks.rank133 6858


def ends1630 : List ℕ := [2377]



theorem cover1630 : Cover (Triangular src1630) 2377 2372 ends1630 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1631 : Request := ⟨⟨⟨471,655,144,8679⟩,3199755878400,5168862572⟩,8,6,1,771575,26⟩

theorem rank1631 : P3_7_1.BankOK src1631.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_144 8679


def ends1631 : List ℕ := [2373, 2377]




theorem cover1631 : Cover (Triangular src1631) 2377 2372 ends1631 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1632 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,16,6,1,771575,26⟩

theorem rank1632 : P3_7_1.BankOK src1632.bank := by
  simpa only [src1632, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 12355


def ends1632 : List ℕ := [2377]



theorem cover1632 : Cover (Triangular src1632) 2377 2372 ends1632 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1633 : Request := ⟨⟨⟨1004,1394,308,22420⟩,30907852390400,105738215253⟩,32,6,1,771575,26⟩

theorem rank1633 : P3_7_1.BankOK src1633.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1394_308 22420


def ends1633 : List ℕ := [2372, 2373, 2377]





theorem cover1633 : Cover (Triangular src1633) 2377 2372 ends1633 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1634 : Request := ⟨⟨⟨1746,2424,537,25023⟩,162547070402560,966283133477⟩,50,6,1,771575,26⟩

theorem rank1634 : P3_7_1.BankOK src1634.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1746_2424_537 25023


def ends1634 : List ℕ := [2372, 2373, 2377]





theorem cover1634 : Cover (Triangular src1634) 2377 2372 ends1634 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1635 : Request := ⟨⟨⟨1459,2025,449,116656⟩,94938031718400,471262550407⟩,65,6,1,771575,26⟩

theorem rank1635 : P3_7_1.BankOK src1635.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1459_2025_449 116656


def ends1635 : List ℕ := [2372, 2373, 2377]





theorem cover1635 : Cover (Triangular src1635) 2377 2372 ends1635 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources24

section Pack_R6970Height2313CommonSources25

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1636 : Request := ⟨⟨⟨2614,3625,819,40179⟩,552677752176640,4901614794409⟩,85,6,1,771575,26⟩

theorem rank1636 : P3_7_1.BankOK src1636.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2614_3625_819 40179


def ends1636 : List ℕ := [2372, 2373, 2377]





theorem cover1636 : Cover (Triangular src1636) 2377 2372 ends1636 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1637 : Request := ⟨⟨⟨4835,6706,1512,528158⟩,3489524589527040,57255532604349⟩,245,6,1,771575,26⟩

theorem rank1637 : P3_7_1.BankOK src1637.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4835_6706_1512 528158


def ends1637 : List ℕ := [2372, 2373, 2377]




theorem cover1637 : Cover (Triangular src1637) 2377 2372 ends1637 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1638 : Request := ⟨⟨⟨6900,9621,2118,115771⟩,9997036108906496,238016971510476⟩,245,6,1,771575,26⟩

theorem rank1638 : P3_7_1.BankOK src1638.bank := by
  simpa only [src1638, _root_.Research6969.TransitionBanks.bank349] using _root_.Research6969.TransitionBanks.rank349 115771


def ends1638 : List ℕ := [2377]


theorem cover1638 : Cover (Triangular src1638) 2377 2372 ends1638 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src164 : Request := ⟨⟨⟨2415,3369,737,45124⟩,427275292508160,3566970195593⟩,22,2,1,300714,29⟩

theorem rank164 : P3_7_1.BankOK src164.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2415_3369_737 45124

theorem width164 : Lower6960.HelperSource.WidthGuard src164.bank 179701 2372 src164.reserve := requestWidth (by decide)

def ends164 : List ℕ := [2372, 2377]

theorem inside164 : Research6966.TerminalBanks.inside src164.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover164 : Cover (Triangular src164) 2377 2372 ends164 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)




























def src1643 : Request := ⟨⟨⟨275,383,83,3384⟩,635228389376,603020643⟩,0,6,1,771575,41⟩

theorem rank1643 : P3_7_1.BankOK src1643.bank := by
  simpa only [src1643, _root_.Research6969.TransitionBanks.bank78] using _root_.Research6969.TransitionBanks.rank78 3384






def src1644 : Request := ⟨⟨⟨326,453,98,3384⟩,1052225568768,1174588250⟩,1,6,1,772163,41⟩

theorem rank1644 : P3_7_1.BankOK src1644.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_98 3384


def ends1644 : List ℕ := [2372, 2373, 2377]





theorem cover1644 : Cover (Triangular src1644) 2377 2372 ends1644 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1645 : Request := ⟨⟨⟨325,451,98,3781⟩,1045036793856,1158025616⟩,2,6,1,771575,41⟩

theorem rank1645 : P3_7_1.BankOK src1645.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_325_451_98 3781








def src1646 : Request := ⟨⟨⟨325,453,100,4282⟩,1061047500800,1193036697⟩,3,6,1,771575,41⟩

theorem rank1646 : P3_7_1.BankOK src1646.bank := by
  simpa only [src1646, _root_.Research6969.TransitionBanks.bank101] using _root_.Research6969.TransitionBanks.rank101 4282







def src1647 : Request := ⟨⟨⟨400,558,123,5419⟩,1971918995456,2734096379⟩,6,6,1,771575,41⟩

theorem rank1647 : P3_7_1.BankOK src1647.bank := by
  simpa only [src1647, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 5419






def src1648 : Request := ⟨⟨⟨560,781,172,7715⟩,5388141854720,10440670587⟩,13,6,1,771575,41⟩

theorem rank1648 : P3_7_1.BankOK src1648.bank := by
  simpa only [src1648, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 7715







def src1649 : Request := ⟨⟨⟨1205,1673,378,15636⟩,54302243291136,222977190790⟩,40,6,1,771575,41⟩

theorem rank1649 : P3_7_1.BankOK src1649.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1673_378 15636








def src165 : Request := ⟨⟨⟨2567,3564,793,31467⟩,517850014416896,4526049059099⟩,22,2,1,300714,29⟩

theorem rank165 : P3_7_1.BankOK src165.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2567_3564_793 31467

theorem width165 : Lower6960.HelperSource.WidthGuard src165.bank 179701 2372 src165.reserve := requestWidth (by decide)

def ends165 : List ℕ := [2372, 2373, 2377]

theorem inside165 : Research6966.TerminalBanks.inside src165.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover165 : Cover (Triangular src165) 2377 2372 ends165 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1650 : Request := ⟨⟨⟨1456,2021,449,56543⟩,94501502976000,468272232157⟩,65,6,1,771575,41⟩

theorem rank1650 : P3_7_1.BankOK src1650.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2021_449 56543








def src1651 : Request := ⟨⟨⟨1746,2424,537,25030⟩,162547070402560,966283133477⟩,65,6,1,771575,41⟩

theorem rank1651 : P3_7_1.BankOK src1651.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1746_2424_537 25030


























def src1654 : Request := ⟨⟨⟨4812,6692,1474,64247⟩,3386429898752000,55757027345056⟩,190,6,1,771575,41⟩

theorem rank1654 : P3_7_1.BankOK src1654.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4812_6692_1474 64247







def src1655 : Request := ⟨⟨⟨4846,6722,1512,231347⟩,3507346883215360,57696887074637⟩,245,6,1,771575,41⟩

theorem rank1655 : P3_7_1.BankOK src1655.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4846_6722_1512 231347











































def src166 : Request := ⟨⟨⟨2601,3622,793,49468⟩,533334139076608,4767521972754⟩,15,2,1,302491,25⟩

theorem rank166 : P3_7_1.BankOK src166.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3622_793 49468

theorem width166 : Lower6960.HelperSource.WidthGuard src166.bank 179701 2372 src166.reserve := requestWidth (by decide)

def ends166 : List ℕ := [2372, 2373, 2377]

theorem inside166 : Research6966.TerminalBanks.inside src166.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover166 : Cover (Triangular src166) 2377 2372 ends166 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)


















def src1662 : Request := ⟨⟨⟨2809,3901,853,43705⟩,669661892444160,6407686561801⟩,193,6,1,771575,129⟩

theorem rank1662 : P3_7_1.BankOK src1662.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2809_3901_853 43705

theorem width1662 : Lower6960.HelperSource.WidthGuard src1662.bank 179701 2372 src1662.reserve := requestWidth (by decide)

def ends1662 : List ℕ := [2372, 2373, 2377]

theorem inside1662 : Research6966.TerminalBanks.inside src1662.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1662 : Cover (Triangular src1662) 2377 2372 ends1662 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)


















end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources25

section Pack_R6970Height2313CommonSources26

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1665 : Request := ⟨⟨⟨2957,4108,894,52933⟩,778508848332800,7849872303328⟩,250,6,1,771575,257⟩

theorem rank1665 : P3_7_1.BankOK src1665.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2957_4108_894 52933

theorem width1665 : Lower6960.HelperSource.WidthGuard src1665.bank 179701 2372 src1665.reserve := requestWidth (by decide)

def ends1665 : List ℕ := [2372, 2373, 2377]

theorem inside1665 : Research6966.TerminalBanks.inside src1665.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1665 : Cover (Triangular src1665) 2377 2372 ends1665 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)









def src1667 : Request := ⟨⟨⟨2592,3604,775,58511⟩,520045783416832,4608474947497⟩,249,6,1,771575,513⟩

theorem rank1667 : P3_7_1.BankOK src1667.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2592_3604_775 58511

theorem width1667 : Lower6960.HelperSource.WidthGuard src1667.bank 179701 2372 src1667.reserve := requestWidth (by decide)

def ends1667 : List ℕ := [2372, 2373, 2377]

theorem inside1667 : Research6966.TerminalBanks.inside src1667.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1667 : Cover (Triangular src1667) 2377 2372 ends1667 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)









def src1669 : Request := ⟨⟨⟨3006,4178,900,110245⟩,811784174567424,8331876423452⟩,326,6,1,771575,1025⟩

theorem rank1669 : P3_7_1.BankOK src1669.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3006_4178_900 110245

theorem width1669 : Lower6960.HelperSource.WidthGuard src1669.bank 179701 2372 src1669.reserve := requestWidth (by decide)

def ends1669 : List ℕ := [2372, 2373, 2377]

theorem inside1669 : Research6966.TerminalBanks.inside src1669.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1669 : Cover (Triangular src1669) 2377 2372 ends1669 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src167 : Request := ⟨⟨⟨2958,4120,900,87640⟩,783072706166784,7965324963082⟩,21,2,1,302491,25⟩

theorem rank167 : P3_7_1.BankOK src167.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2958_4120_900 87640

theorem width167 : Lower6960.HelperSource.WidthGuard src167.bank 179701 2372 src167.reserve := requestWidth (by decide)

def ends167 : List ℕ := [2372, 2373, 2377]

theorem inside167 : Research6966.TerminalBanks.inside src167.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover167 : Cover (Triangular src167) 2377 2372 ends167 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1671 : Request := ⟨⟨⟨2948,4103,870,109728⟩,757337177718784,7654838454885⟩,325,6,1,771575,1537⟩

theorem rank1671 : P3_7_1.BankOK src1671.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2948_4103_870 109728

theorem width1671 : Lower6960.HelperSource.WidthGuard src1671.bank 179701 2372 src1671.reserve := requestWidth (by decide)

def ends1671 : List ℕ := [2372, 2373, 2377]

theorem inside1671 : Research6966.TerminalBanks.inside src1671.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1671 : Cover (Triangular src1671) 2377 2372 ends1671 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)








































































def src168 : Request := ⟨⟨⟨2730,3809,832,64247⟩,616450357985280,5819759915577⟩,22,2,1,302491,27⟩

theorem rank168 : P3_7_1.BankOK src168.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2730_3809_832 64247

theorem width168 : Lower6960.HelperSource.WidthGuard src168.bank 179701 2372 src168.reserve := requestWidth (by decide)

def ends168 : List ℕ := [2373, 2377]

theorem inside168 : Research6966.TerminalBanks.inside src168.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover168 : Cover (Triangular src168) 2377 2372 ends168 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)














































def src1685 : Request := ⟨⟨⟨326,453,100,5419⟩,1068355026944,1193036697⟩,0,7,1,900171,1⟩

theorem rank1685 : P3_7_1.BankOK src1685.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_326_453_100 5419


def ends1685 : List ℕ := [2372, 2377]




theorem cover1685 : Cover (Triangular src1685) 2377 2372 ends1685 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1686 : Request := ⟨⟨⟨325,453,100,6096⟩,1061047500800,1193036697⟩,1,7,1,900171,1⟩

theorem rank1686 : P3_7_1.BankOK src1686.bank := by
  simpa only [src1686, _root_.Research6969.TransitionBanks.bank101] using _root_.Research6969.TransitionBanks.rank101 6096


def ends1686 : List ℕ := [2377]



theorem cover1686 : Cover (Triangular src1686) 2377 2372 ends1686 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1687 : Request := ⟨⟨⟨322,449,98,6844⟩,1023626182656,1141622570⟩,2,7,1,900171,1⟩

theorem rank1687 : P3_7_1.BankOK src1687.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_322_449_98 6844


def ends1687 : List ℕ := [2372, 2373, 2377]





theorem cover1687 : Cover (Triangular src1687) 2377 2372 ends1687 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1688 : Request := ⟨⟨⟨400,558,123,7715⟩,1971918995456,2734096379⟩,4,7,1,900171,1⟩

theorem rank1688 : P3_7_1.BankOK src1688.bank := by
  simpa only [src1688, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 7715


def ends1688 : List ℕ := [2372, 2377]




theorem cover1688 : Cover (Triangular src1688) 2377 2372 ends1688 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1689 : Request := ⟨⟨⟨560,781,172,9763⟩,5388141854720,10440670587⟩,8,7,1,900171,1⟩

theorem rank1689 : P3_7_1.BankOK src1689.bank := by
  simpa only [src1689, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 9763


def ends1689 : List ℕ := [2377]



theorem cover1689 : Cover (Triangular src1689) 2377 2372 ends1689 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src169 : Request := ⟨⟨⟨2805,3904,854,43794⟩,668124618424320,6429426693477⟩,21,2,1,302491,27⟩

theorem rank169 : P3_7_1.BankOK src169.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2805_3904_854 43794

theorem width169 : Lower6960.HelperSource.WidthGuard src169.bank 179701 2372 src169.reserve := requestWidth (by decide)

def ends169 : List ℕ := [2372, 2373, 2377]

theorem inside169 : Research6966.TerminalBanks.inside src169.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover169 : Cover (Triangular src169) 2377 2372 ends169 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1690 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,13,7,1,900171,1⟩

theorem rank1690 : P3_7_1.BankOK src1690.bank := by
  simpa only [src1690, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 12355


def ends1690 : List ℕ := [2372, 2377]




theorem cover1690 : Cover (Triangular src1690) 2377 2372 ends1690 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1691 : Request := ⟨⟨⟨1004,1395,315,15636⟩,31437454049280,107844841957⟩,20,7,1,900171,1⟩

theorem rank1691 : P3_7_1.BankOK src1691.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_315 15636


def ends1691 : List ℕ := [2372, 2373, 2377]





theorem cover1691 : Cover (Triangular src1691) 2377 2372 ends1691 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1692 : Request := ⟨⟨⟨1202,1669,368,22229⟩,52915574931456,216711646649⟩,32,7,1,900171,1⟩

theorem rank1692 : P3_7_1.BankOK src1692.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1669_368 22229


def ends1692 : List ℕ := [2372, 2373, 2377]





theorem cover1692 : Cover (Triangular src1692) 2377 2372 ends1692 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1693 : Request := ⟨⟨⟨1754,2440,537,31694⟩,164219163246592,986966790957⟩,50,7,1,900171,1⟩

theorem rank1693 : P3_7_1.BankOK src1693.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2440_537 31694


def ends1693 : List ℕ := [2372, 2373, 2377]





theorem cover1693 : Cover (Triangular src1693) 2377 2372 ends1693 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources26

section Pack_R6970Height2313CommonSources29

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1751 : Request := ⟨⟨⟨275,383,83,3807⟩,635228389376,603020643⟩,2,7,1,900171,41⟩

theorem rank1751 : P3_7_1.BankOK src1751.bank := by
  simpa only [src1751, _root_.Research6969.TransitionBanks.bank78] using _root_.Research6969.TransitionBanks.rank78 3807


def ends1751 : List ℕ := [2377]



theorem cover1751 : Cover (Triangular src1751) 2377 2372 ends1751 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1752 : Request := ⟨⟨⟨325,452,98,4270⟩,1045036793856,1166286935⟩,4,7,1,900171,41⟩

theorem rank1752 : P3_7_1.BankOK src1752.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_325_452_98 4270


def ends1752 : List ℕ := [2372, 2373, 2377]





theorem cover1752 : Cover (Triangular src1752) 2377 2372 ends1752 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1753 : Request := ⟨⟨⟨402,558,123,5419⟩,1994022977536,2734096379⟩,8,7,1,900171,41⟩

theorem rank1753 : P3_7_1.BankOK src1753.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_402_558_123 5419


def ends1753 : List ℕ := [2372, 2377]




theorem cover1753 : Cover (Triangular src1753) 2377 2372 ends1753 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1754 : Request := ⟨⟨⟨691,962,212,8679⟩,10098434375680,23997864317⟩,20,7,1,900171,41⟩

theorem rank1754 : P3_7_1.BankOK src1754.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_212 8679


def ends1754 : List ℕ := [2373, 2377]




theorem cover1754 : Cover (Triangular src1754) 2377 2372 ends1754 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1755 : Request := ⟨⟨⟨1203,1673,378,19788⟩,54100458209280,222977190790⟩,50,7,1,900171,41⟩

theorem rank1755 : P3_7_1.BankOK src1755.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1673_378 19788


def ends1755 : List ℕ := [2372, 2373, 2377]





theorem cover1755 : Cover (Triangular src1755) 2377 2372 ends1755 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1756 : Request := ⟨⟨⟨3200,4461,982,50764⟩,997767489781760,11012145571636⟩,145,7,1,900171,41⟩

theorem rank1756 : P3_7_1.BankOK src1756.bank := by
  simpa only [src1756, _root_.Research6969.TransitionBanks.bank295] using _root_.Research6969.TransitionBanks.rank295 50764


def ends1756 : List ℕ := [2372, 2377]



theorem cover1756 : Cover (Triangular src1756) 2377 2372 ends1756 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1757 : Request := ⟨⟨⟨3213,4459,1008,264035⟩,1027012075192320,11221829825062⟩,190,7,1,900171,41⟩

theorem rank1757 : P3_7_1.BankOK src1757.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3213_4459_1008 264035


def ends1757 : List ℕ := [2372, 2373, 2377]




theorem cover1757 : Cover (Triangular src1757) 2377 2372 ends1757 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1758 : Request := ⟨⟨⟨3991,5536,1244,921434⟩,1958113417625600,26529200910168⟩,245,7,1,900171,41⟩

theorem rank1758 : P3_7_1.BankOK src1758.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3991_5536_1244 921434


def ends1758 : List ℕ := [2372, 2373, 2377]




theorem cover1758 : Cover (Triangular src1758) 2377 2372 ends1758 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1759 : Request := ⟨⟨⟨5701,7946,1796,72277⟩,5751590126092288,113058766636997⟩,245,7,1,900171,41⟩

theorem rank1759 : P3_7_1.BankOK src1759.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5701_7946_1796 72277


def ends1759 : List ℕ := [2372, 2373, 2377]




theorem cover1759 : Cover (Triangular src1759) 2377 2372 ends1759 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src176 : Request := ⟨⟨⟨471,655,144,4282⟩,3199755878400,5168862572⟩,0,2,1,303556,40⟩

theorem rank176 : P3_7_1.BankOK src176.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_144 4282


def ends176 : List ℕ := [2372, 2377]




theorem cover176 : Cover (Triangular src176) 2377 2372 ends176 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)



























































































def src177 : Request := ⟨⟨⟨470,653,144,4816⟩,3184589537280,5118308467⟩,1,2,1,303556,40⟩

theorem rank177 : P3_7_1.BankOK src177.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_470_653_144 4816


def ends177 : List ℕ := [2372, 2373, 2377]





theorem cover177 : Cover (Triangular src177) 2377 2372 ends177 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)





































def src1774 : Request := ⟨⟨⟨2603,3628,819,530820⟩,547476948910080,4914696693929⟩,4,2,1,257191,11⟩

theorem rank1774 : P3_7_1.BankOK src1774.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3628_819 530820

theorem width1774 : Lower6960.HelperSource.WidthGuard src1774.bank 179701 2372 src1774.reserve := requestWidth (by decide)

def ends1774 : List ℕ := [2372, 2373, 2377]

theorem inside1774 : Research6966.TerminalBanks.inside src1774.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1774 : Cover (Rectangle src1774 6653) 2377 2372 ends1774 := rectangleCover (by decide +kernel)

def src1775 : Request := ⟨⟨⟨2603,3628,819,530820⟩,547476948910080,4914696693929⟩,15,2,1,257191,12⟩

theorem rank1775 : P3_7_1.BankOK src1775.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2603_3628_819 530820

theorem width1775 : Lower6960.HelperSource.WidthGuard src1775.bank 179701 2372 src1775.reserve := requestWidth (by decide)

def ends1775 : List ℕ := [2373, 2377]

theorem inside1775 : Research6966.TerminalBanks.inside src1775.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1775 : Cover (Rectangle src1775 6653) 2377 2372 ends1775 := rectangleCover (by decide +kernel)

def src1776 : Request := ⟨⟨⟨2304,3209,724,530820⟩,379378610995200,3007761756493⟩,22,2,1,257191,13⟩

theorem rank1776 : P3_7_1.BankOK src1776.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2304_3209_724 530820

theorem width1776 : Lower6960.HelperSource.WidthGuard src1776.bank 179701 2372 src1776.reserve := requestWidth (by decide)

def ends1776 : List ℕ := [2372, 2373, 2377]

theorem inside1776 : Research6966.TerminalBanks.inside src1776.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1776 : Cover (Rectangle src1776 6142) 2377 2372 ends1776 := rectangleCover (by decide +kernel)

def src1777 : Request := ⟨⟨⟨2600,3627,819,530820⟩,546063062138880,4910333421859⟩,32,2,1,257191,14⟩

theorem rank1777 : P3_7_1.BankOK src1777.bank := by
  simpa only [src1777, _root_.Research6969.TransitionBanks.bank268] using _root_.Research6969.TransitionBanks.rank268 530820

theorem width1777 : Lower6960.HelperSource.WidthGuard src1777.bank 179701 2372 src1777.reserve := requestWidth (by decide)

def ends1777 : List ℕ := [2372, 2377]

theorem inside1777 : Research6966.TerminalBanks.inside src1777.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover1777 : Cover (Rectangle src1777 6142) 2377 2372 ends1777 := rectangleCover (by decide +kernel)

def src1778 : Request := ⟨⟨⟨2608,3627,819,530820⟩,549837726023680,4910333421859⟩,45,2,1,257191,15⟩

theorem rank1778 : P3_7_1.BankOK src1778.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2608_3627_819 530820

theorem width1778 : Lower6960.HelperSource.WidthGuard src1778.bank 179701 2372 src1778.reserve := requestWidth (by decide)

def ends1778 : List ℕ := [2372, 2373, 2377]

theorem inside1778 : Research6966.TerminalBanks.inside src1778.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1778 : Cover (Rectangle src1778 7207) 2377 2372 ends1778 := rectangleCover (by decide +kernel)

def src1779 : Request := ⟨⟨⟨2302,3208,724,530820⟩,378640629760000,3004743122568⟩,45,2,1,257191,16⟩

theorem rank1779 : P3_7_1.BankOK src1779.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2302_3208_724 530820

theorem width1779 : Lower6960.HelperSource.WidthGuard src1779.bank 179701 2372 src1779.reserve := requestWidth (by decide)

def ends1779 : List ℕ := [2372, 2373, 2377]

theorem inside1779 : Research6966.TerminalBanks.inside src1779.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1779 : Cover (Rectangle src1779 6142) 2377 2372 ends1779 := rectangleCover (by decide +kernel)

def src178 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,2,2,1,303556,40⟩

theorem rank178 : P3_7_1.BankOK src178.bank := by
  simpa only [src178, _root_.Research6969.TransitionBanks.bank155] using _root_.Research6969.TransitionBanks.rank155 5419


def ends178 : List ℕ := [2372, 2373, 2377]





theorem cover178 : Cover (Triangular src178) 2377 2372 ends178 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources29

section Pack_R6970Height2313CommonSources34

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow










def src220 : Request := ⟨⟨⟨559,777,172,5413⟩,5366645522432,10269709565⟩,1,2,1,304240,37⟩

theorem rank220 : P3_7_1.BankOK src220.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_559_777_172 5413


def ends220 : List ℕ := [2372, 2373, 2377]





theorem cover220 : Cover (Triangular src220) 2377 2372 ends220 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src221 : Request := ⟨⟨⟨561,781,172,6858⟩,5409683537920,10440670587⟩,2,2,1,304240,37⟩

theorem rank221 : P3_7_1.BankOK src221.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_781_172 6858


def ends221 : List ℕ := [2372, 2377]




theorem cover221 : Cover (Triangular src221) 2377 2372 ends221 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src222 : Request := ⟨⟨⟨690,961,208,6837⟩,9921631092736,23566853761⟩,3,2,1,304240,37⟩

theorem rank222 : P3_7_1.BankOK src222.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_690_961_208 6837


def ends222 : List ℕ := [2372, 2373, 2377]





theorem cover222 : Cover (Triangular src222) 2377 2372 ends222 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src223 : Request := ⟨⟨⟨682,946,212,6847⟩,9806464417792,22737372349⟩,4,2,1,304240,37⟩

theorem rank223 : P3_7_1.BankOK src223.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_682_946_212 6847


def ends223 : List ℕ := [2372, 2373, 2377]





theorem cover223 : Cover (Triangular src223) 2377 2372 ends223 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src224 : Request := ⟨⟨⟨829,1151,255,9697⟩,17451995627520,49310859688⟩,8,2,1,304240,37⟩

theorem rank224 : P3_7_1.BankOK src224.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_829_1151_255 9697


def ends224 : List ℕ := [2372, 2373, 2377]





theorem cover224 : Cover (Triangular src224) 2377 2372 ends224 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src225 : Request := ⟨⟨⟨1200,1670,368,13865⟩,52718727069696,217129800278⟩,16,2,1,304240,37⟩

theorem rank225 : P3_7_1.BankOK src225.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1200_1670_368 13865


def ends225 : List ℕ := [2372, 2373, 2377]





theorem cover225 : Cover (Triangular src225) 2377 2372 ends225 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src226 : Request := ⟨⟨⟨2103,2929,662,19788⟩,288937068199936,2090961110089⟩,32,2,1,304240,37⟩

theorem rank226 : P3_7_1.BankOK src226.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2103_2929_662 19788


def ends226 : List ℕ := [2372, 2373, 2377]





theorem cover226 : Cover (Triangular src226) 2377 2372 ends226 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src227 : Request := ⟨⟨⟨5708,7951,1796,57109⟩,5767441253662720,113288194826317⟩,110,2,1,304240,37⟩

theorem rank227 : P3_7_1.BankOK src227.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5708_7951_1796 57109


def ends227 : List ℕ := [2372, 2373, 2377]




theorem cover227 : Cover (Triangular src227) 2377 2372 ends227 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src228 : Request := ⟨⟨⟨6932,9625,2174,81311⟩,10303123652608000,243221551977378⟩,145,2,1,304240,37⟩

theorem rank228 : P3_7_1.BankOK src228.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6932_9625_2174 81311


def ends228 : List ℕ := [2373, 2377]



theorem cover228 : Cover (Triangular src228) 2377 2372 ends228 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src229 : Request := ⟨⟨⟨10051,13950,3150,91847⟩,31383663653945344,1072717072025530⟩,190,2,1,304240,37⟩

theorem rank229 : P3_7_1.BankOK src229.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10051_13950_3150 91847


def ends229 : List ℕ := [2372, 2373, 2377]




theorem cover229 : Cover (Triangular src229) 2377 2372 ends229 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src23 : Request := ⟨⟨⟨1000,1391,297,57799⟩,29798654279680,102079893052⟩,115,1,1,128595,8193⟩

theorem rank23 : P3_7_1.BankOK src23.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_297 57799

theorem width23 : Lower6960.HelperSource.WidthGuard src23.bank 179701 2372 src23.reserve := requestWidth (by decide)

def ends23 : List ℕ := [2372, 2373, 2377]





theorem cover23 : Cover (Triangular src23) 2377 2372 ends23 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src230 : Request := ⟨⟨⟨2601,3622,793,47836⟩,533334139076608,4767521972754⟩,15,2,1,304425,25⟩

theorem rank230 : P3_7_1.BankOK src230.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3622_793 47836

theorem width230 : Lower6960.HelperSource.WidthGuard src230.bank 179701 2372 src230.reserve := requestWidth (by decide)

def ends230 : List ℕ := [2372, 2373, 2377]

theorem inside230 : Research6966.TerminalBanks.inside src230.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover230 : Cover (Triangular src230) 2377 2372 ends230 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src232 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,0,2,1,304457,36⟩

theorem rank232 : P3_7_1.BankOK src232.bank := by
  simpa only [src232, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 5419


def ends232 : List ℕ := [2372, 2377]




theorem cover232 : Cover (Triangular src232) 2377 2372 ends232 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src233 : Request := ⟨⟨⟨561,781,172,6096⟩,5409683537920,10440670587⟩,1,2,1,304457,36⟩

theorem rank233 : P3_7_1.BankOK src233.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_561_781_172 6096


def ends233 : List ℕ := [2372, 2373, 2377]





theorem cover233 : Cover (Triangular src233) 2377 2372 ends233 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src234 : Request := ⟨⟨⟨693,962,217,6096⟩,10344420868096,24434817260⟩,2,2,1,304457,36⟩

theorem rank234 : P3_7_1.BankOK src234.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_217 6096


def ends234 : List ℕ := [2372, 2373, 2377]





theorem cover234 : Cover (Triangular src234) 2377 2372 ends234 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src235 : Request := ⟨⟨⟨692,962,212,6858⟩,10131154665472,23997864317⟩,3,2,1,304457,36⟩

theorem rank235 : P3_7_1.BankOK src235.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_692_962_212 6858


def ends235 : List ℕ := [2372, 2373, 2377]





theorem cover235 : Cover (Triangular src235) 2377 2372 ends235 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src236 : Request := ⟨⟨⟨693,962,213,7781⟩,10200167219200,24085532067⟩,4,2,1,304457,36⟩

theorem rank236 : P3_7_1.BankOK src236.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_213 7781


def ends236 : List ℕ := [2372, 2373, 2377]





theorem cover236 : Cover (Triangular src236) 2377 2372 ends236 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src237 : Request := ⟨⟨⟨826,1151,253,8679⟩,17208151113728,49010625289⟩,6,2,1,304457,36⟩

theorem rank237 : P3_7_1.BankOK src237.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_253 8679


def ends237 : List ℕ := [2372, 2373, 2377]





theorem cover237 : Cover (Triangular src237) 2377 2372 ends237 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src238 : Request := ⟨⟨⟨1002,1395,307,10983⟩,30694534807552,105715278267⟩,10,2,1,304457,36⟩

theorem rank238 : P3_7_1.BankOK src238.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_307 10983


def ends238 : List ℕ := [2373, 2377]




theorem cover238 : Cover (Triangular src238) 2377 2372 ends238 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src239 : Request := ⟨⟨⟨1758,2441,551,17693⟩,168308123893760,1008217465165⟩,25,2,1,304457,36⟩

theorem rank239 : P3_7_1.BankOK src239.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1758_2441_551 17693


def ends239 : List ℕ := [2372, 2373, 2377]





theorem cover239 : Cover (Triangular src239) 2377 2372 ends239 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src24 : Request := ⟨⟨⟨720,1001,214,124745⟩,11149381468160,27467889943⟩,85,1,1,128595,32769⟩

theorem rank24 : P3_7_1.BankOK src24.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_720_1001_214 124745

theorem width24 : Lower6960.HelperSource.WidthGuard src24.bank 179701 2372 src24.reserve := requestWidth (by decide)

def ends24 : List ℕ := [2372, 2373, 2377]





theorem cover24 : Cover (Triangular src24) 2377 2372 ends24 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src240 : Request := ⟨⟨⟨2604,3627,819,25043⟩,547948674416640,4910333421859⟩,40,2,1,304457,36⟩

theorem rank240 : P3_7_1.BankOK src240.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3627_819 25043


def ends240 : List ℕ := [2372, 2373, 2377]





theorem cover240 : Cover (Triangular src240) 2377 2372 ends240 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src241 : Request := ⟨⟨⟨5725,7951,1796,64247⟩,5806032948035584,113288194826317⟩,110,2,1,304457,36⟩

theorem rank241 : P3_7_1.BankOK src241.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5725_7951_1796 64247


def ends241 : List ℕ := [2373, 2377]



theorem cover241 : Cover (Triangular src241) 2377 2372 ends241 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src242 : Request := ⟨⟨⟨10047,13950,3078,103900⟩,30810471804174336,1053602214882697⟩,190,2,1,304457,36⟩

theorem rank242 : P3_7_1.BankOK src242.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10047_13950_3078 103900


def ends242 : List ℕ := [2372, 2373, 2377]




theorem cover242 : Cover (Triangular src242) 2377 2372 ends242 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src243 : Request := ⟨⟨⟨559,777,169,6096⟩,5295730851840,10130698125⟩,0,2,1,304667,35⟩

theorem rank243 : P3_7_1.BankOK src243.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_559_777_169 6096


def ends243 : List ℕ := [2372, 2373, 2377]





theorem cover243 : Cover (Triangular src243) 2377 2372 ends243 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src244 : Request := ⟨⟨⟨692,963,217,6096⟩,10311018217472,24516657294⟩,1,2,1,304667,35⟩

theorem rank244 : P3_7_1.BankOK src244.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_692_963_217 6096


def ends244 : List ℕ := [2372, 2377]




theorem cover244 : Cover (Triangular src244) 2377 2372 ends244 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src245 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,2,2,1,304667,35⟩

theorem rank245 : P3_7_1.BankOK src245.bank := by
  simpa only [src245, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 6858


def ends245 : List ℕ := [2372, 2377]




theorem cover245 : Cover (Triangular src245) 2377 2372 ends245 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src246 : Request := ⟨⟨⟨691,962,212,7715⟩,10098434375680,23997864317⟩,3,2,1,304667,35⟩

theorem rank246 : P3_7_1.BankOK src246.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_691_962_212 7715


def ends246 : List ℕ := [2372, 2373, 2377]





theorem cover246 : Cover (Triangular src246) 2377 2372 ends246 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src247 : Request := ⟨⟨⟨823,1143,253,7685⟩,17068623134720,47923151213⟩,4,2,1,304667,35⟩

theorem rank247 : P3_7_1.BankOK src247.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_823_1143_253 7685


def ends247 : List ℕ := [2372, 2373, 2377]





theorem cover247 : Cover (Triangular src247) 2377 2372 ends247 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src248 : Request := ⟨⟨⟨823,1143,253,9705⟩,17068623134720,47923151213⟩,6,2,1,304667,35⟩

theorem rank248 : P3_7_1.BankOK src248.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_823_1143_253 9705


def ends248 : List ℕ := [2372, 2373, 2377]





theorem cover248 : Cover (Triangular src248) 2377 2372 ends248 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources34

section Pack_R6970Height2313CommonSources36

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src278 : Request := ⟨⟨⟨685,955,208,7642⟩,9761649852416,23097088014⟩,0,2,1,305262,32⟩

theorem rank278 : P3_7_1.BankOK src278.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_685_955_208 7642


def ends278 : List ℕ := [2372, 2373, 2377]





theorem cover278 : Cover (Triangular src278) 2377 2372 ends278 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src279 : Request := ⟨⟨⟨827,1151,260,7715⟩,17614256996352,50057971890⟩,1,2,1,305262,32⟩

theorem rank279 : P3_7_1.BankOK src279.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_827_1151_260 7715


def ends279 : List ℕ := [2373, 2377]




theorem cover279 : Cover (Triangular src279) 2377 2372 ends279 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src280 : Request := ⟨⟨⟨826,1151,253,8679⟩,17208151113728,49010625289⟩,2,2,1,305262,32⟩

theorem rank280 : P3_7_1.BankOK src280.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_253 8679


def ends280 : List ℕ := [2372, 2373, 2377]





theorem cover280 : Cover (Triangular src280) 2377 2372 ends280 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src281 : Request := ⟨⟨⟨825,1147,253,9740⟩,17161575202816,48464812563⟩,3,2,1,305262,32⟩

theorem rank281 : P3_7_1.BankOK src281.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_825_1147_253 9740


def ends281 : List ℕ := [2372, 2373, 2377]





theorem cover281 : Cover (Triangular src281) 2377 2372 ends281 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src282 : Request := ⟨⟨⟨999,1387,307,9755⟩,30489252462592,103776832835⟩,4,2,1,305262,32⟩

theorem rank282 : P3_7_1.BankOK src282.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_999_1387_307 9755


def ends282 : List ℕ := [2372, 2373, 2377]





theorem cover282 : Cover (Triangular src282) 2377 2372 ends282 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src283 : Request := ⟨⟨⟨1001,1395,307,12355⟩,30626026618880,105715278267⟩,6,2,1,305262,32⟩

theorem rank283 : P3_7_1.BankOK src283.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1001_1395_307 12355


def ends283 : List ℕ := [2372, 2373, 2377]





theorem cover283 : Cover (Triangular src283) 2377 2372 ends283 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src284 : Request := ⟨⟨⟨1205,1674,372,15951⟩,53649283481600,220652458042⟩,10,2,1,305262,32⟩

theorem rank284 : P3_7_1.BankOK src284.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_372 15951


def ends284 : List ℕ := [2372, 2373, 2377]





theorem cover284 : Cover (Triangular src284) 2377 2372 ends284 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src285 : Request := ⟨⟨⟨2105,2930,645,28173⟩,283904392560640,2051392203643⟩,25,2,1,305262,32⟩

theorem rank285 : P3_7_1.BankOK src285.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2930_645 28173


def ends285 : List ℕ := [2372, 2373, 2377]





theorem cover285 : Cover (Triangular src285) 2377 2372 ends285 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src286 : Request := ⟨⟨⟨4821,6697,1512,50764⟩,3466911079464960,57008284046562⟩,65,2,1,305262,32⟩

theorem rank286 : P3_7_1.BankOK src286.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4821_6697_1512 50764


def ends286 : List ℕ := [2372, 2373, 2377]




theorem cover286 : Cover (Triangular src286) 2377 2372 ends286 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src287 : Request := ⟨⟨⟨7244,10107,2223,102908⟩,11565308219228160,289664566465168⟩,110,2,1,305262,32⟩

theorem rank287 : P3_7_1.BankOK src287.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7244_10107_2223 102908


def ends287 : List ℕ := [2372, 2377]



theorem cover287 : Cover (Triangular src287) 2377 2372 ends287 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src288 : Request := ⟨⟨⟨10053,13952,3150,103706⟩,31397668750884864,1073212809809009⟩,145,2,1,305262,32⟩

theorem rank288 : P3_7_1.BankOK src288.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10053_13952_3150 103706


def ends288 : List ℕ := [2372, 2373, 2377]




theorem cover288 : Cover (Triangular src288) 2377 2372 ends288 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src289 : Request := ⟨⟨⟨690,963,212,8679⟩,10065769922560,24078187611⟩,0,2,1,305448,31⟩

theorem rank289 : P3_7_1.BankOK src289.bank := by
  simpa only [src289, _root_.Research6969.TransitionBanks.bank196] using _root_.Research6969.TransitionBanks.rank196 8679


def ends289 : List ℕ := [2372, 2373, 2377]





theorem cover289 : Cover (Triangular src289) 2377 2372 ends289 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src29 : Request := ⟨⟨⟨2926,4066,890,91497⟩,757775095824384,7567966147450⟩,7,2,1,257387,23⟩

theorem rank29 : P3_7_1.BankOK src29.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2926_4066_890 91497

theorem width29 : Lower6960.HelperSource.WidthGuard src29.bank 179701 2372 src29.reserve := requestWidth (by decide)

def ends29 : List ℕ := [2372, 2373, 2377]

theorem inside29 : Research6966.TerminalBanks.inside src29.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover29 : Cover (Triangular src29) 2377 2372 ends29 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src290 : Request := ⟨⟨⟨828,1151,253,8679⟩,17301502689280,49010625289⟩,1,2,1,305448,31⟩

theorem rank290 : P3_7_1.BankOK src290.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_828_1151_253 8679


def ends290 : List ℕ := [2372, 2373, 2377]





theorem cover290 : Cover (Triangular src290) 2377 2372 ends290 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src291 : Request := ⟨⟨⟨823,1143,253,9758⟩,17068623134720,47923151213⟩,2,2,1,305448,31⟩

theorem rank291 : P3_7_1.BankOK src291.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_823_1143_253 9758


def ends291 : List ℕ := [2372, 2373, 2377]





theorem cover291 : Cover (Triangular src291) 2377 2372 ends291 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src292 : Request := ⟨⟨⟨1000,1391,307,10962⟩,30557599170560,104743003887⟩,4,2,1,305448,31⟩

theorem rank292 : P3_7_1.BankOK src292.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_307 10962


def ends292 : List ℕ := [2372, 2373, 2377]





theorem cover292 : Cover (Triangular src292) 2377 2372 ends292 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src293 : Request := ⟨⟨⟨1201,1670,368,12350⟩,52817102635008,217129800278⟩,6,2,1,305448,31⟩

theorem rank293 : P3_7_1.BankOK src293.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1670_368 12350


def ends293 : List ℕ := [2372, 2373, 2377]





theorem cover293 : Cover (Triangular src293) 2377 2372 ends293 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src294 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,8,2,1,305448,31⟩

theorem rank294 : P3_7_1.BankOK src294.bank := by
  simpa only [src294, _root_.Research6969.TransitionBanks.bank228] using _root_.Research6969.TransitionBanks.rank228 15636


def ends294 : List ℕ := [2372, 2373, 2377]





theorem cover294 : Cover (Triangular src294) 2377 2372 ends294 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src295 : Request := ⟨⟨⟨1452,2023,445,15636⟩,93286344425472,466511127281⟩,10,2,1,305448,31⟩

theorem rank295 : P3_7_1.BankOK src295.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1452_2023_445 15636


def ends295 : List ℕ := [2372, 2373, 2377]





theorem cover295 : Cover (Triangular src295) 2377 2372 ends295 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src296 : Request := ⟨⟨⟨1757,2441,551,20205⟩,168093600972800,1008217465165⟩,16,2,1,305448,31⟩

theorem rank296 : P3_7_1.BankOK src296.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1757_2441_551 20205


def ends296 : List ℕ := [2372, 2373, 2377]





theorem cover296 : Cover (Triangular src296) 2377 2372 ends296 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src297 : Request := ⟨⟨⟨3219,4472,1000,40885⟩,1025113218088960,11257719822725⟩,40,2,1,305448,31⟩

theorem rank297 : P3_7_1.BankOK src297.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3219_4472_1000 40885


def ends297 : List ℕ := [2372, 2373, 2377]




theorem cover297 : Cover (Triangular src297) 2377 2372 ends297 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src298 : Request := ⟨⟨⟨10000,13920,3070,128598⟩,30428373265940480,1044203862130693⟩,145,2,1,305448,31⟩

theorem rank298 : P3_7_1.BankOK src298.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13920_3070 128598


def ends298 : List ℕ := [2372, 2373, 2377]




theorem cover298 : Cover (Triangular src298) 2377 2372 ends298 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src299 : Request := ⟨⟨⟨2887,4021,882,68142⟩,730324645445632,7250467565269⟩,15,2,1,305451,23⟩

theorem rank299 : P3_7_1.BankOK src299.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2887_4021_882 68142

theorem width299 : Lower6960.HelperSource.WidthGuard src299.bank 179701 2372 src299.reserve := requestWidth (by decide)

def ends299 : List ℕ := [2372, 2373, 2377]

theorem inside299 : Research6966.TerminalBanks.inside src299.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover299 : Cover (Triangular src299) 2377 2372 ends299 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src3 : Request := ⟨⟨⟨2606,3627,793,28173⟩,535631510110208,4788739883894⟩,45,1,1,128595,41⟩

theorem rank3 : P3_7_1.BankOK src3.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3627_793 28173

theorem width3 : Lower6960.HelperSource.WidthGuard src3.bank 179701 2372 src3.reserve := requestWidth (by decide)

def ends3 : List ℕ := [2372, 2373, 2377]

theorem inside3 : Research6966.TerminalBanks.inside src3.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover3 : Cover (Triangular src3) 2377 2372 ends3 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src30 : Request := ⟨⟨⟨2992,4160,900,122255⟩,803353782648832,8216917752362⟩,8,2,1,257387,23⟩

theorem rank30 : P3_7_1.BankOK src30.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2992_4160_900 122255

theorem width30 : Lower6960.HelperSource.WidthGuard src30.bank 179701 2372 src30.reserve := requestWidth (by decide)

def ends30 : List ℕ := [2372, 2373, 2377]

theorem inside30 : Research6966.TerminalBanks.inside src30.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover30 : Cover (Triangular src30) 2377 2372 ends30 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src300 : Request := ⟨⟨⟨2997,4180,900,243134⟩,806359322591232,8344716709602⟩,21,2,1,305451,23⟩

theorem rank300 : P3_7_1.BankOK src300.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2997_4180_900 243134

theorem width300 : Lower6960.HelperSource.WidthGuard src300.bank 179701 2372 src300.reserve := requestWidth (by decide)

def ends300 : List ℕ := [2372, 2373, 2377]

theorem inside300 : Research6966.TerminalBanks.inside src300.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover300 : Cover (Triangular src300) 2377 2372 ends300 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src301 : Request := ⟨⟨⟨705,982,216,10983⟩,10712231706624,26013996872⟩,0,2,1,305629,30⟩

theorem rank301 : P3_7_1.BankOK src301.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_705_982_216 10983


def ends301 : List ℕ := [2373, 2377]




theorem cover301 : Cover (Triangular src301) 2377 2372 ends301 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src302 : Request := ⟨⟨⟨817,1135,253,9769⟩,16791364960256,46852217617⟩,1,2,1,305629,30⟩

theorem rank302 : P3_7_1.BankOK src302.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_817_1135_253 9769


def ends302 : List ℕ := [2372, 2373, 2377]





theorem cover302 : Cover (Triangular src302) 2377 2372 ends302 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src303 : Request := ⟨⟨⟨989,1379,301,12151⟩,29368050515968,100313940775⟩,3,2,1,305629,30⟩

theorem rank303 : P3_7_1.BankOK src303.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_989_1379_301 12151


def ends303 : List ℕ := [2372, 2373, 2377]





theorem cover303 : Cover (Triangular src303) 2377 2372 ends303 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src304 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,4,2,1,305629,30⟩

theorem rank304 : P3_7_1.BankOK src304.bank := by
  simpa only [src304, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 13899


def ends304 : List ℕ := [2372, 2373, 2377]





theorem cover304 : Cover (Triangular src304) 2377 2372 ends304 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src305 : Request := ⟨⟨⟨1193,1658,368,13881⟩,52032806584320,212148065594⟩,6,2,1,305629,30⟩

theorem rank305 : P3_7_1.BankOK src305.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_368 13881


def ends305 : List ℕ := [2372, 2373, 2377]





theorem cover305 : Cover (Triangular src305) 2377 2372 ends305 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources36

section Pack_R6970Height2313CommonSources37

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src306 : Request := ⟨⟨⟨1453,2021,447,17744⟩,93748415430656,466651512208⟩,10,2,1,305629,30⟩

theorem rank306 : P3_7_1.BankOK src306.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2021_447 17744


def ends306 : List ℕ := [2372, 2373, 2377]





theorem cover306 : Cover (Triangular src306) 2377 2372 ends306 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src307 : Request := ⟨⟨⟨1754,2441,541,29320⟩,165146013728768,993986736440⟩,16,2,1,305629,30⟩

theorem rank307 : P3_7_1.BankOK src307.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2441_541 29320


def ends307 : List ℕ := [2372, 2373, 2377]





theorem cover307 : Cover (Triangular src307) 2377 2372 ends307 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src308 : Request := ⟨⟨⟨3200,4449,982,35565⟩,997767489781760,10917047065016⟩,32,2,1,305629,30⟩

theorem rank308 : P3_7_1.BankOK src308.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4449_982 35565


def ends308 : List ℕ := [2372, 2373, 2377]




theorem cover308 : Cover (Triangular src308) 2377 2372 ends308 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src309 : Request := ⟨⟨⟨6928,9619,2126,82082⟩,10117055495536640,238556846527736⟩,85,2,1,305629,30⟩

theorem rank309 : P3_7_1.BankOK src309.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6928_9619_2126 82082


def ends309 : List ℕ := [2372, 2373, 2377]




theorem cover309 : Cover (Triangular src309) 2377 2372 ends309 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src31 : Request := ⟨⟨⟨2992,4160,900,122255⟩,803353782648832,8216917752362⟩,8,2,1,257387,23⟩

theorem rank31 : P3_7_1.BankOK src31.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2992_4160_900 122255








def src310 : Request := ⟨⟨⟨8301,11580,2548,115771⟩,17404404995719168,499263802703202⟩,110,2,1,305629,30⟩

theorem rank310 : P3_7_1.BankOK src310.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8301_11580_2548 115771


def ends310 : List ℕ := [2372, 2373, 2377]




theorem cover310 : Cover (Triangular src310) 2377 2372 ends310 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src311 : Request := ⟨⟨⟨10499,14649,3223,185441⟩,35212191177113600,1278297696123811⟩,145,2,1,305629,30⟩

theorem rank311 : P3_7_1.BankOK src311.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10499_14649_3223 185441


def ends311 : List ℕ := [2372, 2377]



theorem cover311 : Cover (Triangular src311) 2377 2372 ends311 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src312 : Request := ⟨⟨⟨2887,4021,882,67802⟩,730324645445632,7250467565269⟩,15,2,1,305683,23⟩

theorem rank312 : P3_7_1.BankOK src312.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2887_4021_882 67802

theorem width312 : Lower6960.HelperSource.WidthGuard src312.bank 179701 2372 src312.reserve := requestWidth (by decide)

def ends312 : List ℕ := [2372, 2373, 2377]

theorem inside312 : Research6966.TerminalBanks.inside src312.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover312 : Cover (Triangular src312) 2377 2372 ends312 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src314 : Request := ⟨⟨⟨826,1149,255,9848⟩,17310966349824,49035695912⟩,0,2,1,305804,29⟩

theorem rank314 : P3_7_1.BankOK src314.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1149_255 9848


def ends314 : List ℕ := [2372, 2373, 2377]





theorem cover314 : Cover (Triangular src314) 2377 2372 ends314 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src315 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,1,2,1,305804,29⟩

theorem rank315 : P3_7_1.BankOK src315.bank := by
  simpa only [src315, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 10983


def ends315 : List ℕ := [2373, 2377]




theorem cover315 : Cover (Triangular src315) 2377 2372 ends315 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src316 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,2,2,1,305804,29⟩

theorem rank316 : P3_7_1.BankOK src316.bank := by
  simpa only [src316, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 12355


def ends316 : List ℕ := [2372, 2377]




theorem cover316 : Cover (Triangular src316) 2377 2372 ends316 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src317 : Request := ⟨⟨⟨1000,1391,307,13853⟩,30557599170560,104743003887⟩,3,2,1,305804,29⟩

theorem rank317 : P3_7_1.BankOK src317.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_307 13853


def ends317 : List ℕ := [2372, 2373, 2377]





theorem cover317 : Cover (Triangular src317) 2377 2372 ends317 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src318 : Request := ⟨⟨⟨1201,1674,368,13899⟩,52817102635008,218807905514⟩,4,2,1,305804,29⟩

theorem rank318 : P3_7_1.BankOK src318.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1674_368 13899


def ends318 : List ℕ := [2373, 2377]




theorem cover318 : Cover (Triangular src318) 2377 2372 ends318 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src319 : Request := ⟨⟨⟨1203,1673,369,17761⟩,53123316449280,218848410398⟩,6,2,1,305804,29⟩

theorem rank319 : P3_7_1.BankOK src319.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1673_369 17761


def ends319 : List ℕ := [2372, 2373, 2377]





theorem cover319 : Cover (Triangular src319) 2377 2372 ends319 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src32 : Request := ⟨⟨⟨2992,4160,900,122255⟩,803353782648832,8216917752362⟩,8,2,1,257387,23⟩

theorem rank32 : P3_7_1.BankOK src32.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2992_4160_900 122255

theorem width32 : Lower6960.HelperSource.WidthGuard src32.bank 179701 2372 src32.reserve := requestWidth (by decide)

def ends32 : List ℕ := [2372, 2373, 2377]

theorem inside32 : Research6966.TerminalBanks.inside src32.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover32 : Cover (Triangular src32) 2377 2372 ends32 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src320 : Request := ⟨⟨⟨1482,2063,453,23468⟩,98984436432896,503785592781⟩,10,2,1,305804,29⟩

theorem rank320 : P3_7_1.BankOK src320.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1482_2063_453 23468


def ends320 : List ℕ := [2372, 2373, 2377]





theorem cover320 : Cover (Triangular src320) 2377 2372 ends320 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src321 : Request := ⟨⟨⟨2606,3630,800,37792⟩,539219229671424,4834461033641⟩,25,2,1,305804,29⟩

theorem rank321 : P3_7_1.BankOK src321.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3630_800 37792

theorem width321 : Lower6960.HelperSource.WidthGuard src321.bank 179701 2372 src321.reserve := requestWidth (by decide)

def ends321 : List ℕ := [2372, 2373, 2377]

theorem inside321 : Research6966.TerminalBanks.inside src321.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover321 : Cover (Triangular src321) 2377 2372 ends321 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src322 : Request := ⟨⟨⟨5727,7969,1766,73729⟩,5736867509043200,112632359565114⟩,65,2,1,305804,29⟩

theorem rank322 : P3_7_1.BankOK src322.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5727_7969_1766 73729


def ends322 : List ℕ := [2372, 2373, 2377]




theorem cover322 : Cover (Triangular src322) 2377 2372 ends322 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src323 : Request := ⟨⟨⟨8714,12159,2675,146522⟩,20134330585579520,606766727288477⟩,110,2,1,305804,29⟩

theorem rank323 : P3_7_1.BankOK src323.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8714_12159_2675 146522


def ends323 : List ℕ := [2372, 2373, 2377]




theorem cover323 : Cover (Triangular src323) 2377 2372 ends323 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src324 : Request := ⟨⟨⟨10001,13953,3070,115771⟩,30435188770340864,1052197377228338⟩,110,2,1,305804,29⟩

theorem rank324 : P3_7_1.BankOK src324.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10001_13953_3070 115771


def ends324 : List ℕ := [2372, 2373, 2377]




theorem cover324 : Cover (Triangular src324) 2377 2372 ends324 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src325 : Request := ⟨⟨⟨828,1152,254,12662⟩,17353252536320,49298382825⟩,0,2,1,305972,28⟩

theorem rank325 : P3_7_1.BankOK src325.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_828_1152_254 12662


def ends325 : List ℕ := [2372, 2373, 2377]





theorem cover325 : Cover (Triangular src325) 2377 2372 ends325 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src326 : Request := ⟨⟨⟨1003,1395,307,12355⟩,30763123736576,105715278267⟩,1,2,1,305972,28⟩

theorem rank326 : P3_7_1.BankOK src326.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1395_307 12355


def ends326 : List ℕ := [2372, 2373, 2377]





theorem cover326 : Cover (Triangular src326) 2377 2372 ends326 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src327 : Request := ⟨⟨⟨1003,1395,307,14637⟩,30763123736576,105715278267⟩,2,2,1,305972,28⟩

theorem rank327 : P3_7_1.BankOK src327.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1395_307 14637


def ends327 : List ℕ := [2372, 2373, 2377]





theorem cover327 : Cover (Triangular src327) 2377 2372 ends327 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src328 : Request := ⟨⟨⟨1204,1674,370,14206⟩,53331470581760,219731030846⟩,3,2,1,305972,28⟩

theorem rank328 : P3_7_1.BankOK src328.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1204_1674_370 14206


def ends328 : List ℕ := [2372, 2373, 2377]





theorem cover328 : Cover (Triangular src328) 2377 2372 ends328 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src329 : Request := ⟨⟨⟨1202,1674,370,16018⟩,53133361283072,219731030846⟩,4,2,1,305972,28⟩

theorem rank329 : P3_7_1.BankOK src329.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_370 16018


def ends329 : List ℕ := [2372, 2373, 2377]





theorem cover329 : Cover (Triangular src329) 2377 2372 ends329 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src33 : Request := ⟨⟨⟨2965,4120,900,76886⟩,787225901793280,7965324963082⟩,9,2,1,257387,24⟩

theorem rank33 : P3_7_1.BankOK src33.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2965_4120_900 76886

theorem width33 : Lower6960.HelperSource.WidthGuard src33.bank 179701 2372 src33.reserve := requestWidth (by decide)

def ends33 : List ℕ := [2372, 2373, 2377]

theorem inside33 : Research6966.TerminalBanks.inside src33.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover33 : Cover (Triangular src33) 2377 2372 ends33 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src330 : Request := ⟨⟨⟨1450,2015,445,17536⟩,92998964346880,460599143061⟩,6,2,1,305972,28⟩

theorem rank330 : P3_7_1.BankOK src330.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1450_2015_445 17536


def ends330 : List ℕ := [2372, 2373, 2377]





theorem cover330 : Cover (Triangular src330) 2377 2372 ends330 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src331 : Request := ⟨⟨⟨1750,2434,537,22144⟩,163381988556800,979175473612⟩,10,2,1,305972,28⟩

theorem rank331 : P3_7_1.BankOK src331.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1750_2434_537 22144


def ends331 : List ℕ := [2372, 2373, 2377]





theorem cover331 : Cover (Triangular src331) 2377 2372 ends331 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src332 : Request := ⟨⟨⟨2100,2922,645,31544⟩,282396798484480,2033414523647⟩,16,2,1,305972,28⟩

theorem rank332 : P3_7_1.BankOK src332.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2100_2922_645 31544


def ends332 : List ℕ := [2372, 2373, 2377]





theorem cover332 : Cover (Triangular src332) 2377 2372 ends332 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src333 : Request := ⟨⟨⟨3960,5511,1213,62783⟩,1887720434302976,25637257621145⟩,40,2,1,305972,28⟩

theorem rank333 : P3_7_1.BankOK src333.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3960_5511_1213 62783


def ends333 : List ℕ := [2372, 2373, 2377]




theorem cover333 : Cover (Triangular src333) 2377 2372 ends333 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src334 : Request := ⟨⟨⟨5819,8112,1785,103036⟩,5993853912350720,120269873432242⟩,65,2,1,305972,28⟩

theorem rank334 : P3_7_1.BankOK src334.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5819_8112_1785 103036


def ends334 : List ℕ := [2372, 2373, 2377]




theorem cover334 : Cover (Triangular src334) 2377 2372 ends334 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources37

section Pack_R6970Height2313CommonSources38

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src335 : Request := ⟨⟨⟨10000,13937,3086,133480⟩,30548737977483264,1052567864777801⟩,110,2,1,305972,28⟩

theorem rank335 : P3_7_1.BankOK src335.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13937_3086 133480


def ends335 : List ℕ := [2372, 2373, 2377]




theorem cover335 : Cover (Triangular src335) 2377 2372 ends335 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src336 : Request := ⟨⟨⟨1002,1393,309,12654⟩,30845822566400,105759965279⟩,0,2,1,306135,27⟩

theorem rank336 : P3_7_1.BankOK src336.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1393_309 12654


def ends336 : List ℕ := [2372, 2373, 2377]





theorem cover336 : Cover (Triangular src336) 2377 2372 ends336 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src337 : Request := ⟨⟨⟨1200,1670,368,13875⟩,52718727069696,217129800278⟩,1,2,1,306135,27⟩

theorem rank337 : P3_7_1.BankOK src337.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1200_1670_368 13875


def ends337 : List ℕ := [2372, 2373, 2377]





theorem cover337 : Cover (Triangular src337) 2377 2372 ends337 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src338 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,2,2,1,306135,27⟩

theorem rank338 : P3_7_1.BankOK src338.bank := by
  simpa only [src338, _root_.Research6969.TransitionBanks.bank228] using _root_.Research6969.TransitionBanks.rank228 15636


def ends338 : List ℕ := [2372, 2373, 2377]





theorem cover338 : Cover (Triangular src338) 2377 2372 ends338 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src339 : Request := ⟨⟨⟨1202,1674,368,17590⟩,52915574931456,218807905514⟩,3,2,1,306135,27⟩

theorem rank339 : P3_7_1.BankOK src339.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_368 17590


def ends339 : List ℕ := [2372, 2373, 2377]





theorem cover339 : Cover (Triangular src339) 2377 2372 ends339 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src34 : Request := ⟨⟨⟨2953,4102,896,79099⟩,777475411148800,7826642207395⟩,9,2,1,257387,24⟩

theorem rank34 : P3_7_1.BankOK src34.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2953_4102_896 79099

theorem width34 : Lower6960.HelperSource.WidthGuard src34.bank 179701 2372 src34.reserve := requestWidth (by decide)

def ends34 : List ℕ := [2372, 2373, 2377]

theorem inside34 : Research6966.TerminalBanks.inside src34.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover34 : Cover (Triangular src34) 2377 2372 ends34 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src340 : Request := ⟨⟨⟨1203,1675,369,22094⟩,53123316449280,219691504053⟩,4,2,1,306135,27⟩

theorem rank340 : P3_7_1.BankOK src340.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1675_369 22094


def ends340 : List ℕ := [2372, 2373, 2377]





theorem cover340 : Cover (Triangular src340) 2377 2372 ends340 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src341 : Request := ⟨⟨⟨1451,2023,445,22261⟩,93142595928064,466511127281⟩,6,2,1,306135,27⟩

theorem rank341 : P3_7_1.BankOK src341.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2023_445 22261


def ends341 : List ℕ := [2372, 2373, 2377]





theorem cover341 : Cover (Triangular src341) 2377 2372 ends341 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src342 : Request := ⟨⟨⟨1754,2442,538,28192⟩,164451141550080,991005884367⟩,10,2,1,306135,27⟩

theorem rank342 : P3_7_1.BankOK src342.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_538 28192


def ends342 : List ℕ := [2372, 2373, 2377]





theorem cover342 : Cover (Triangular src342) 2377 2372 ends342 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src343 : Request := ⟨⟨⟨2607,3628,798,42334⟩,538657964425216,4816500515660⟩,20,2,1,306135,27⟩

theorem rank343 : P3_7_1.BankOK src343.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3628_798 42334


def ends343 : List ℕ := [2372, 2373, 2377]





theorem cover343 : Cover (Triangular src343) 2377 2372 ends343 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src344 : Request := ⟨⟨⟨3969,5520,1221,52029⟩,1906836793458688,25904511971665⟩,32,2,1,306135,27⟩

theorem rank344 : P3_7_1.BankOK src344.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3969_5520_1221 52029


def ends344 : List ℕ := [2372, 2373, 2377]




theorem cover344 : Cover (Triangular src344) 2377 2372 ends344 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src345 : Request := ⟨⟨⟨6900,9596,2150,93589⟩,10111427995238400,238800000867221⟩,65,2,1,306135,27⟩

theorem rank345 : P3_7_1.BankOK src345.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6900_9596_2150 93589


def ends345 : List ℕ := [2372, 2373, 2377]




theorem cover345 : Cover (Triangular src345) 2377 2372 ends345 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src346 : Request := ⟨⟨⟨10000,13921,3070,182411⟩,30428373265940480,1044445480705554⟩,110,2,1,306135,27⟩

theorem rank346 : P3_7_1.BankOK src346.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13921_3070 182411


def ends346 : List ℕ := [2372, 2373, 2377]




theorem cover346 : Cover (Triangular src346) 2377 2372 ends346 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src347 : Request := ⟨⟨⟨2887,4021,882,67119⟩,730324645445632,7250467565269⟩,15,2,1,306162,23⟩

theorem rank347 : P3_7_1.BankOK src347.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2887_4021_882 67119

theorem width347 : Lower6960.HelperSource.WidthGuard src347.bank 179701 2372 src347.reserve := requestWidth (by decide)

def ends347 : List ℕ := [2372, 2373, 2377]

theorem inside347 : Research6966.TerminalBanks.inside src347.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover347 : Cover (Triangular src347) 2377 2372 ends347 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src348 : Request := ⟨⟨⟨2997,4180,900,217515⟩,806359322591232,8344716709602⟩,21,2,1,306162,23⟩

theorem rank348 : P3_7_1.BankOK src348.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2997_4180_900 217515

theorem width348 : Lower6960.HelperSource.WidthGuard src348.bank 179701 2372 src348.reserve := requestWidth (by decide)

def ends348 : List ℕ := [2372, 2373, 2377]

theorem inside348 : Research6966.TerminalBanks.inside src348.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover348 : Cover (Triangular src348) 2377 2372 ends348 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src349 : Request := ⟨⟨⟨1002,1395,308,15790⟩,30770229149696,105982496027⟩,0,2,1,306292,26⟩

theorem rank349 : P3_7_1.BankOK src349.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_308 15790


def ends349 : List ℕ := [2372, 2373, 2377]





theorem cover349 : Cover (Triangular src349) 2377 2372 ends349 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src35 : Request := ⟨⟨⟨3004,4178,897,106646⟩,808515669327872,8310192816141⟩,11,2,1,257191,25⟩

theorem rank35 : P3_7_1.BankOK src35.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3004_4178_897 106646

theorem width35 : Lower6960.HelperSource.WidthGuard src35.bank 179701 2372 src35.reserve := requestWidth (by decide)

def ends35 : List ℕ := [2372, 2373, 2377]

theorem inside35 : Research6966.TerminalBanks.inside src35.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover35 : Cover (Triangular src35) 2377 2372 ends35 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src350 : Request := ⟨⟨⟨1002,1395,307,23814⟩,30694534807552,105715278267⟩,1,2,1,306292,26⟩

theorem rank350 : P3_7_1.BankOK src350.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_307 23814


def ends350 : List ℕ := [2372, 2373, 2377]





theorem cover350 : Cover (Triangular src350) 2377 2372 ends350 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src351 : Request := ⟨⟨⟨1203,1674,368,16314⟩,53014143959040,218807905514⟩,1,2,1,306292,26⟩

theorem rank351 : P3_7_1.BankOK src351.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_368 16314


def ends351 : List ℕ := [2372, 2373, 2377]





theorem cover351 : Cover (Triangular src351) 2377 2372 ends351 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src352 : Request := ⟨⟨⟨1202,1674,370,18636⟩,53133361283072,219731030846⟩,2,2,1,306292,26⟩

theorem rank352 : P3_7_1.BankOK src352.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_370 18636


def ends352 : List ℕ := [2372, 2373, 2377]





theorem cover352 : Cover (Triangular src352) 2377 2372 ends352 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src353 : Request := ⟨⟨⟨1454,2023,445,20970⟩,93574192168960,466511127281⟩,4,2,1,306292,26⟩

theorem rank353 : P3_7_1.BankOK src353.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2023_445 20970


def ends353 : List ℕ := [2372, 2373, 2377]





theorem cover353 : Cover (Triangular src353) 2377 2372 ends353 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src354 : Request := ⟨⟨⟨1754,2442,538,28170⟩,164451141550080,991005884367⟩,8,2,1,306292,26⟩

theorem rank354 : P3_7_1.BankOK src354.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_538 28170


def ends354 : List ℕ := [2372, 2373, 2377]





theorem cover354 : Cover (Triangular src354) 2377 2372 ends354 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src355 : Request := ⟨⟨⟨2105,2930,645,40920⟩,283904392560640,2051392203643⟩,13,2,1,306292,26⟩

theorem rank355 : P3_7_1.BankOK src355.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2930_645 40920


def ends355 : List ℕ := [2372, 2373, 2377]





theorem cover355 : Cover (Triangular src355) 2377 2372 ends355 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src356 : Request := ⟨⟨⟨4801,6682,1474,76352⟩,3369119023104000,55489160567431⟩,40,2,1,306292,26⟩

theorem rank356 : P3_7_1.BankOK src356.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4801_6682_1474 76352


def ends356 : List ℕ := [2372, 2373, 2377]




theorem cover356 : Cover (Triangular src356) 2377 2372 ends356 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src357 : Request := ⟨⟨⟨8308,11581,2548,199647⟩,17437292043960320,499402661779949⟩,85,2,1,306292,26⟩

theorem rank357 : P3_7_1.BankOK src357.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8308_11581_2548 199647


def ends357 : List ℕ := [2372, 2373, 2377]




theorem cover357 : Cover (Triangular src357) 2377 2372 ends357 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src358 : Request := ⟨⟨⟨10049,13986,3102,132964⟩,31006604324503552,1068827738108783⟩,85,2,1,306292,26⟩

theorem rank358 : P3_7_1.BankOK src358.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10049_13986_3102 132964


def ends358 : List ℕ := [2372, 2373, 2377]




theorem cover358 : Cover (Triangular src358) 2377 2372 ends358 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src359 : Request := ⟨⟨⟨10499,14650,3223,264035⟩,35212191177113600,1278578742564135⟩,110,2,1,306292,26⟩

theorem rank359 : P3_7_1.BankOK src359.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10499_14650_3223 264035


def ends359 : List ℕ := [2372, 2373, 2377]




theorem cover359 : Cover (Triangular src359) 2377 2372 ends359 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src36 : Request := ⟨⟨⟨2914,4045,897,52406⟩,755316422868992,7488345307134⟩,10,2,1,257191,25⟩

theorem rank36 : P3_7_1.BankOK src36.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2914_4045_897 52406

theorem width36 : Lower6960.HelperSource.WidthGuard src36.bank 179701 2372 src36.reserve := requestWidth (by decide)

def ends36 : List ℕ := [2372, 2373, 2377]

theorem inside36 : Research6966.TerminalBanks.inside src36.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover36 : Cover (Triangular src36) 2377 2372 ends36 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src360 : Request := ⟨⟨⟨1002,1395,307,22013⟩,30694534807552,105715278267⟩,0,2,1,306443,25⟩

theorem rank360 : P3_7_1.BankOK src360.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_307 22013


def ends360 : List ℕ := [2372, 2373, 2377]





theorem cover360 : Cover (Triangular src360) 2377 2372 ends360 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src361 : Request := ⟨⟨⟨1203,1675,369,19971⟩,53123316449280,219691504053⟩,1,2,1,306443,25⟩

theorem rank361 : P3_7_1.BankOK src361.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1675_369 19971


def ends361 : List ℕ := [2372, 2373, 2377]





theorem cover361 : Cover (Triangular src361) 2377 2372 ends361 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src362 : Request := ⟨⟨⟨1454,2023,445,20561⟩,93574192168960,466511127281⟩,2,2,1,306443,25⟩

theorem rank362 : P3_7_1.BankOK src362.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2023_445 20561


def ends362 : List ℕ := [2372, 2373, 2377]





theorem cover362 : Cover (Triangular src362) 2377 2372 ends362 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src363 : Request := ⟨⟨⟨1454,2023,447,22788⟩,93892925980672,468139690480⟩,3,2,1,306443,25⟩

theorem rank363 : P3_7_1.BankOK src363.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2023_447 22788


def ends363 : List ℕ := [2372, 2373, 2377]





theorem cover363 : Cover (Triangular src363) 2377 2372 ends363 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources38

section Pack_R6970Height2313CommonSources39

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src364 : Request := ⟨⟨⟨1453,2023,445,26731⟩,93430209839104,466511127281⟩,4,2,1,306443,25⟩

theorem rank364 : P3_7_1.BankOK src364.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_445 26731


def ends364 : List ℕ := [2372, 2373, 2377]





theorem cover364 : Cover (Triangular src364) 2377 2372 ends364 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src365 : Request := ⟨⟨⟨1754,2442,538,28224⟩,164451141550080,991005884367⟩,6,2,1,306443,25⟩

theorem rank365 : P3_7_1.BankOK src365.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_538 28224


def ends365 : List ℕ := [2372, 2373, 2377]





theorem cover365 : Cover (Triangular src365) 2377 2372 ends365 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src366 : Request := ⟨⟨⟨2105,2930,645,36398⟩,283904392560640,2051392203643⟩,10,2,1,306443,25⟩

theorem rank366 : P3_7_1.BankOK src366.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2930_645 36398


def ends366 : List ℕ := [2372, 2373, 2377]





theorem cover366 : Cover (Triangular src366) 2377 2372 ends366 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src367 : Request := ⟨⟨⟨3208,4465,982,52843⟩,1003361371160576,11043969901736⟩,20,2,1,306443,25⟩

theorem rank367 : P3_7_1.BankOK src367.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3208_4465_982 52843


def ends367 : List ℕ := [2372, 2373, 2377]




theorem cover367 : Cover (Triangular src367) 2377 2372 ends367 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src368 : Request := ⟨⟨⟨4811,6698,1474,105763⟩,3384854249472000,55918169002031⟩,40,2,1,306443,25⟩

theorem rank368 : P3_7_1.BankOK src368.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4811_6698_1474 105763


def ends368 : List ℕ := [2372, 2373, 2377]




theorem cover368 : Cover (Triangular src368) 2377 2372 ends368 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src369 : Request := ⟨⟨⟨8710,12147,2622,310020⟩,19809629157457920,595475399274745⟩,85,2,1,306443,25⟩

theorem rank369 : P3_7_1.BankOK src369.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8710_12147_2622 310020


def ends369 : List ℕ := [2372, 2373, 2377]




theorem cover369 : Cover (Triangular src369) 2377 2372 ends369 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src37 : Request := ⟨⟨⟨2914,4045,897,44215⟩,755316422868992,7488345307134⟩,16,2,1,257191,27⟩

theorem rank37 : P3_7_1.BankOK src37.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2914_4045_897 44215

theorem width37 : Lower6960.HelperSource.WidthGuard src37.bank 179701 2372 src37.reserve := requestWidth (by decide)

def ends37 : List ℕ := [2372, 2373, 2377]

theorem inside37 : Research6966.TerminalBanks.inside src37.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover37 : Cover (Triangular src37) 2377 2372 ends37 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src370 : Request := ⟨⟨⟨10000,13922,3070,165231⟩,30428373265940480,1044687137320892⟩,85,2,1,306443,25⟩

theorem rank370 : P3_7_1.BankOK src370.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13922_3070 165231


def ends370 : List ℕ := [2372, 2373, 2377]




theorem cover370 : Cover (Triangular src370) 2377 2372 ends370 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src371 : Request := ⟨⟨⟨1203,1674,368,21235⟩,53014143959040,218807905514⟩,0,2,1,306588,24⟩

theorem rank371 : P3_7_1.BankOK src371.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_368 21235


def ends371 : List ℕ := [2372, 2373, 2377]





theorem cover371 : Cover (Triangular src371) 2377 2372 ends371 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src372 : Request := ⟨⟨⟨1453,2023,445,22261⟩,93430209839104,466511127281⟩,1,2,1,306588,24⟩

theorem rank372 : P3_7_1.BankOK src372.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_445 22261


def ends372 : List ℕ := [2372, 2373, 2377]





theorem cover372 : Cover (Triangular src372) 2377 2372 ends372 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src373 : Request := ⟨⟨⟨1453,2023,445,25043⟩,93430209839104,466511127281⟩,2,2,1,306588,24⟩

theorem rank373 : P3_7_1.BankOK src373.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_445 25043


def ends373 : List ℕ := [2372, 2373, 2377]





theorem cover373 : Cover (Triangular src373) 2377 2372 ends373 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src374 : Request := ⟨⟨⟨1754,2442,537,28406⟩,164219163246592,989573241440⟩,4,2,1,306588,24⟩

theorem rank374 : P3_7_1.BankOK src374.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_537 28406


def ends374 : List ℕ := [2372, 2373, 2377]





theorem cover374 : Cover (Triangular src374) 2377 2372 ends374 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src375 : Request := ⟨⟨⟨2105,2930,645,37524⟩,283904392560640,2051392203643⟩,8,2,1,306588,24⟩

theorem rank375 : P3_7_1.BankOK src375.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2930_645 37524


def ends375 : List ℕ := [2372, 2373, 2377]





theorem cover375 : Cover (Triangular src375) 2377 2372 ends375 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src376 : Request := ⟨⟨⟨2606,3628,798,48890⟩,538195492077568,4816500515660⟩,13,2,1,306588,24⟩

theorem rank376 : P3_7_1.BankOK src376.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3628_798 48890


def ends376 : List ℕ := [2372, 2373, 2377]





theorem cover376 : Cover (Triangular src376) 2377 2372 ends376 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src377 : Request := ⟨⟨⟨4809,6698,1474,86620⟩,3381704110899200,55918169002031⟩,32,2,1,306588,24⟩

theorem rank377 : P3_7_1.BankOK src377.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4809_6698_1474 86620


def ends377 : List ℕ := [2372, 2373, 2377]




theorem cover377 : Cover (Triangular src377) 2377 2372 ends377 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src378 : Request := ⟨⟨⟨6905,9628,2083,638280⟩,9887111783120896,235495887116840⟩,65,2,1,306588,24⟩

theorem rank378 : P3_7_1.BankOK src378.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6905_9628_2083 638280


def ends378 : List ℕ := [2372, 2373, 2377]




theorem cover378 : Cover (Triangular src378) 2377 2372 ends378 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src379 : Request := ⟨⟨⟨8312,11582,2548,158583⟩,17456099343466496,499541547131788⟩,65,2,1,306588,24⟩

theorem rank379 : P3_7_1.BankOK src379.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8312_11582_2548 158583


def ends379 : List ℕ := [2372, 2373, 2377]




theorem cover379 : Cover (Triangular src379) 2377 2372 ends379 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src38 : Request := ⟨⟨⟨2791,3875,854,44373⟩,660683174707200,6276931302582⟩,15,2,1,257191,27⟩

theorem rank38 : P3_7_1.BankOK src38.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2791_3875_854 44373

theorem width38 : Lower6960.HelperSource.WidthGuard src38.bank 179701 2372 src38.reserve := requestWidth (by decide)

def ends38 : List ℕ := [2372, 2373, 2377]





theorem cover38 : Cover (Triangular src38) 2377 2372 ends38 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src380 : Request := ⟨⟨⟨8714,12160,2622,1141999⟩,19829986352955392,597528981303932⟩,85,2,1,306588,24⟩

theorem rank380 : P3_7_1.BankOK src380.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8714_12160_2622 1141999


def ends380 : List ℕ := [2372, 2373, 2377]




theorem cover380 : Cover (Triangular src380) 2377 2372 ends380 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src381 : Request := ⟨⟨⟨1202,1674,368,27002⟩,52915574931456,218807905514⟩,0,2,1,306727,23⟩

theorem rank381 : P3_7_1.BankOK src381.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_368 27002


def ends381 : List ℕ := [2372, 2373, 2377]





theorem cover381 : Cover (Triangular src381) 2377 2372 ends381 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src382 : Request := ⟨⟨⟨1453,2023,445,26968⟩,93430209839104,466511127281⟩,1,2,1,306727,23⟩

theorem rank382 : P3_7_1.BankOK src382.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_445 26968


def ends382 : List ℕ := [2372, 2373, 2377]





theorem cover382 : Cover (Triangular src382) 2377 2372 ends382 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src383 : Request := ⟨⟨⟨1731,2410,527,31724⟩,157179550105600,934671348902⟩,3,2,1,306727,23⟩

theorem rank383 : P3_7_1.BankOK src383.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1731_2410_527 31724


def ends383 : List ℕ := [2372, 2373, 2377]





theorem cover383 : Cover (Triangular src383) 2377 2372 ends383 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src384 : Request := ⟨⟨⟨1731,2410,527,35635⟩,157179550105600,934671348902⟩,4,2,1,306727,23⟩

theorem rank384 : P3_7_1.BankOK src384.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1731_2410_527 35635


def ends384 : List ℕ := [2372, 2373, 2377]





theorem cover384 : Cover (Triangular src384) 2377 2372 ends384 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src385 : Request := ⟨⟨⟨2077,2898,632,39882⟩,271293581361152,1949015201860⟩,6,2,1,306727,23⟩

theorem rank385 : P3_7_1.BankOK src385.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2077_2898_632 39882


def ends385 : List ℕ := [2372, 2373, 2377]





theorem cover385 : Cover (Triangular src385) 2377 2372 ends385 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src386 : Request := ⟨⟨⟨2105,2932,643,47817⟩,283235782230016,2050941744956⟩,8,2,1,306727,23⟩

theorem rank386 : P3_7_1.BankOK src386.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2105_2932_643 47817


def ends386 : List ℕ := [2372, 2373, 2377]





theorem cover386 : Cover (Triangular src386) 2377 2372 ends386 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src387 : Request := ⟨⟨⟨2605,3628,798,63654⟩,537733229182976,4816500515660⟩,13,2,1,306727,23⟩

theorem rank387 : P3_7_1.BankOK src387.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3628_798 63654


def ends387 : List ℕ := [2372, 2373, 2377]





theorem cover387 : Cover (Triangular src387) 2377 2372 ends387 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src388 : Request := ⟨⟨⟨4808,6698,1474,110901⟩,3380129621606400,55918169002031⟩,32,2,1,306727,23⟩

theorem rank388 : P3_7_1.BankOK src388.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4808_6698_1474 110901


def ends388 : List ℕ := [2372, 2373, 2377]




theorem cover388 : Cover (Triangular src388) 2377 2372 ends388 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src389 : Request := ⟨⟨⟨7246,10109,2180,422931⟩,11401696470892544,285467749372798⟩,65,2,1,306727,23⟩

theorem rank389 : P3_7_1.BankOK src389.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7246_10109_2180 422931


def ends389 : List ℕ := [2372, 2373, 2377]




theorem cover389 : Cover (Triangular src389) 2377 2372 ends389 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src39 : Request := ⟨⟨⟨2914,4045,897,41536⟩,755316422868992,7488345307134⟩,23,2,1,257191,29⟩

theorem rank39 : P3_7_1.BankOK src39.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2914_4045_897 41536

theorem width39 : Lower6960.HelperSource.WidthGuard src39.bank 179701 2372 src39.reserve := requestWidth (by decide)

def ends39 : List ℕ := [2372, 2373, 2377]

theorem inside39 : Research6966.TerminalBanks.inside src39.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover39 : Cover (Triangular src39) 2377 2372 ends39 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src390 : Request := ⟨⟨⟨10011,13955,3070,174408⟩,30503388091777024,1052683166434338⟩,65,2,1,306727,23⟩

theorem rank390 : P3_7_1.BankOK src390.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10011_13955_3070 174408


def ends390 : List ℕ := [2372, 2373, 2377]




theorem cover390 : Cover (Triangular src390) 2377 2372 ends390 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src391 : Request := ⟨⟨⟨8714,12160,2622,5253362⟩,19829986352955392,597528981303932⟩,85,2,1,306727,23⟩

theorem rank391 : P3_7_1.BankOK src391.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8714_12160_2622 5253362


def ends391 : List ℕ := [2372, 2373, 2377]




theorem cover391 : Cover (Triangular src391) 2377 2372 ends391 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src392 : Request := ⟨⟨⟨1200,1673,362,35385⟩,52065055539200,215613376984⟩,0,2,1,306861,22⟩

theorem rank392 : P3_7_1.BankOK src392.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1200_1673_362 35385


def ends392 : List ℕ := [2372, 2373, 2377]





theorem cover392 : Cover (Triangular src392) 2377 2372 ends392 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources39

section Pack_R6970Height2313CommonSources40

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src393 : Request := ⟨⟨⟨1453,2023,445,33327⟩,93430209839104,466511127281⟩,1,2,1,306861,22⟩

theorem rank393 : P3_7_1.BankOK src393.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_445 33327


def ends393 : List ℕ := [2372, 2373, 2377]





theorem cover393 : Cover (Triangular src393) 2377 2372 ends393 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src394 : Request := ⟨⟨⟨1458,2031,445,39795⟩,94151290650624,472474533517⟩,2,2,1,306861,22⟩

theorem rank394 : P3_7_1.BankOK src394.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1458_2031_445 39795


def ends394 : List ℕ := [2372, 2373, 2377]





theorem cover394 : Cover (Triangular src394) 2377 2372 ends394 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src395 : Request := ⟨⟨⟨1754,2442,537,44030⟩,164219163246592,989573241440⟩,4,2,1,306861,22⟩

theorem rank395 : P3_7_1.BankOK src395.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_537 44030


def ends395 : List ℕ := [2372, 2373, 2377]





theorem cover395 : Cover (Triangular src395) 2377 2372 ends395 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src396 : Request := ⟨⟨⟨2095,2918,636,47775⟩,277912343281664,2002451397973⟩,6,2,1,306861,22⟩

theorem rank396 : P3_7_1.BankOK src396.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2095_2918_636 47775


def ends396 : List ℕ := [2372, 2373, 2377]





theorem cover396 : Cover (Triangular src396) 2377 2372 ends396 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src397 : Request := ⟨⟨⟨2602,3628,787,60451⟩,530719010455552,4764712808711⟩,10,2,1,306861,22⟩

theorem rank397 : P3_7_1.BankOK src397.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_787 60451


def ends397 : List ℕ := [2372, 2373, 2377]





theorem cover397 : Cover (Triangular src397) 2377 2372 ends397 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src398 : Request := ⟨⟨⟨3958,5512,1213,86235⟩,1885586297978880,25652240151764⟩,20,2,1,306861,22⟩

theorem rank398 : P3_7_1.BankOK src398.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3958_5512_1213 86235


def ends398 : List ℕ := [2372, 2373, 2377]




theorem cover398 : Cover (Triangular src398) 2377 2372 ends398 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src399 : Request := ⟨⟨⟨6902,9628,2081,207149⟩,9870275941498880,235319397536554⟩,50,2,1,306861,22⟩

theorem rank399 : P3_7_1.BankOK src399.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6902_9628_2081 207149


def ends399 : List ℕ := [2372, 2373, 2377]




theorem cover399 : Cover (Triangular src399) 2377 2372 ends399 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src4 : Request := ⟨⟨⟨2615,3627,819,24409⟩,553151842222080,4910333421859⟩,45,1,1,128595,41⟩

theorem rank4 : P3_7_1.BankOK src4.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2615_3627_819 24409

theorem width4 : Lower6960.HelperSource.WidthGuard src4.bank 179701 2372 src4.reserve := requestWidth (by decide)

def ends4 : List ℕ := [2372, 2377]

theorem inside4 : Research6966.TerminalBanks.inside src4.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover4 : Cover (Triangular src4) 2377 2372 ends4 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src40 : Request := ⟨⟨⟨2914,4045,897,41536⟩,755316422868992,7488345307134⟩,23,2,1,257191,29⟩

theorem rank40 : P3_7_1.BankOK src40.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2914_4045_897 41536

theorem width40 : Lower6960.HelperSource.WidthGuard src40.bank 179701 2372 src40.reserve := requestWidth (by decide)

def ends40 : List ℕ := [2372, 2373, 2377]

theorem inside40 : Research6966.TerminalBanks.inside src40.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover40 : Cover (Triangular src40) 2377 2372 ends40 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src400 : Request := ⟨⟨⟨7041,9820,2118,1142156⟩,10460082407211008,254233369236069⟩,65,2,1,306861,22⟩

theorem rank400 : P3_7_1.BankOK src400.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7041_9820_2118 1142156


def ends400 : List ℕ := [2372, 2373, 2377]




theorem cover400 : Cover (Triangular src400) 2377 2372 ends400 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src401 : Request := ⟨⟨⟨8315,11582,2547,275619⟩,17465000554659840,499388835538415⟩,65,2,1,306861,22⟩

theorem rank401 : P3_7_1.BankOK src401.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8315_11582_2547 275619


def ends401 : List ℕ := [2372, 2373, 2377]




theorem cover401 : Cover (Triangular src401) 2377 2372 ends401 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src402 : Request := ⟨⟨⟨10000,13923,3042,211895⟩,30217110574858240,1037495757100745⟩,65,2,1,306861,22⟩

theorem rank402 : P3_7_1.BankOK src402.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10000_13923_3042 211895


def ends402 : List ℕ := [2372, 2373, 2377]




theorem cover402 : Cover (Triangular src402) 2377 2372 ends402 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src403 : Request := ⟨⟨⟨1754,2442,537,33555⟩,164219163246592,989573241440⟩,0,2,1,306988,21⟩

theorem rank403 : P3_7_1.BankOK src403.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_537 33555


def ends403 : List ℕ := [2372, 2373, 2377]





theorem cover403 : Cover (Triangular src403) 2377 2372 ends403 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src404 : Request := ⟨⟨⟨1749,2438,528,37793⟩,161091549921280,971500521147⟩,1,2,1,306988,21⟩

theorem rank404 : P3_7_1.BankOK src404.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1749_2438_528 37793


def ends404 : List ℕ := [2372, 2373, 2377]





theorem cover404 : Cover (Triangular src404) 2377 2372 ends404 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src405 : Request := ⟨⟨⟨1752,2442,535,41063⟩,163337078833152,986705217985⟩,2,2,1,306988,21⟩

theorem rank405 : P3_7_1.BankOK src405.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2442_535 41063


def ends405 : List ℕ := [2372, 2373, 2377]





theorem cover405 : Cover (Triangular src405) 2377 2372 ends405 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src406 : Request := ⟨⟨⟨1752,2442,527,55865⟩,161477036081152,975196209190⟩,4,2,1,306988,21⟩

theorem rank406 : P3_7_1.BankOK src406.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1752_2442_527 55865


def ends406 : List ℕ := [2372, 2373, 2377]





theorem cover406 : Cover (Triangular src406) 2377 2372 ends406 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src407 : Request := ⟨⟨⟨2096,2922,634,47810⟩,277543655833600,2006369826343⟩,4,2,1,306988,21⟩

theorem rank407 : P3_7_1.BankOK src407.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2096_2922_634 47810


def ends407 : List ℕ := [2372, 2373, 2377]





theorem cover407 : Cover (Triangular src407) 2377 2372 ends407 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src408 : Request := ⟨⟨⟨2604,3628,796,60516⟩,536248275959808,4807102837758⟩,8,2,1,306988,21⟩

theorem rank408 : P3_7_1.BankOK src408.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2604_3628_796 60516


def ends408 : List ℕ := [2372, 2373, 2377]





theorem cover408 : Cover (Triangular src408) 2377 2372 ends408 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src409 : Request := ⟨⟨⟨3202,4464,963,102443⟩,984425340338176,10869251283552⟩,16,2,1,306988,21⟩

theorem rank409 : P3_7_1.BankOK src409.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4464_963 102443


def ends409 : List ℕ := [2372, 2373, 2377]




theorem cover409 : Cover (Triangular src409) 2377 2372 ends409 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src41 : Request := ⟨⟨⟨2592,3604,775,35655⟩,520045783416832,4608474947497⟩,22,2,1,257387,31⟩

theorem rank41 : P3_7_1.BankOK src41.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2592_3604_775 35655

theorem width41 : Lower6960.HelperSource.WidthGuard src41.bank 179701 2372 src41.reserve := requestWidth (by decide)

def ends41 : List ℕ := [2373, 2377]

theorem inside41 : Research6966.TerminalBanks.inside src41.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover41 : Cover (Triangular src41) 2377 2372 ends41 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src410 : Request := ⟨⟨⟨5711,7954,1747,142559⟩,5654385624350720,111012270743197⟩,32,2,1,306988,21⟩

theorem rank410 : P3_7_1.BankOK src410.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5711_7954_1747 142559


def ends410 : List ℕ := [2372, 2373, 2377]




theorem cover410 : Cover (Triangular src410) 2377 2372 ends410 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src411 : Request := ⟨⟨⟨4803,6698,1448,669591⟩,3326916058152960,55147852767819⟩,40,2,1,306988,21⟩

theorem rank411 : P3_7_1.BankOK src411.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4803_6698_1448 669591


def ends411 : List ℕ := [2372, 2373, 2377]




theorem cover411 : Cover (Triangular src411) 2377 2372 ends411 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src412 : Request := ⟨⟨⟨7041,9820,2118,1600806⟩,10460082407211008,254233369236069⟩,65,2,1,306988,21⟩

theorem rank412 : P3_7_1.BankOK src412.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_7041_9820_2118 1600806


def ends412 : List ℕ := [2372, 2373, 2377]




theorem cover412 : Cover (Triangular src412) 2377 2372 ends412 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src413 : Request := ⟨⟨⟨10016,13954,3070,256451⟩,30537517941653504,1052440252760428⟩,65,2,1,306988,21⟩

theorem rank413 : P3_7_1.BankOK src413.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10016_13954_3070 256451


def ends413 : List ℕ := [2372, 2373, 2377]




theorem cover413 : Cover (Triangular src413) 2377 2372 ends413 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src414 : Request := ⟨⟨⟨1450,2022,436,42462⟩,91566841790464,458421718666⟩,0,2,1,307109,20⟩

theorem rank414 : P3_7_1.BankOK src414.bank := by
  simpa only [src414, _root_.Research6969.TransitionBanks.bank232] using _root_.Research6969.TransitionBanks.rank232 42462


def ends414 : List ℕ := [2372, 2373, 2377]





theorem cover414 : Cover (Triangular src414) 2377 2372 ends414 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src415 : Request := ⟨⟨⟨1451,2023,436,50370⟩,91708090482688,459151377566⟩,1,2,1,307109,20⟩

theorem rank415 : P3_7_1.BankOK src415.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2023_436 50370


def ends415 : List ℕ := [2372, 2373, 2377]





theorem cover415 : Cover (Triangular src415) 2377 2372 ends415 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src416 : Request := ⟨⟨⟨1753,2442,537,49365⟩,164009658023936,989573241440⟩,2,2,1,307109,20⟩

theorem rank416 : P3_7_1.BankOK src416.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1753_2442_537 49365


def ends416 : List ℕ := [2372, 2373, 2377]





theorem cover416 : Cover (Triangular src416) 2377 2372 ends416 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src417 : Request := ⟨⟨⟨1741,2426,527,56350⟩,159218359336960,954787561062⟩,3,2,1,307109,20⟩

theorem rank417 : P3_7_1.BankOK src417.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1741_2426_527 56350


def ends417 : List ℕ := [2372, 2373, 2377]





theorem cover417 : Cover (Triangular src417) 2377 2372 ends417 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src418 : Request := ⟨⟨⟨2102,2930,632,71307⟩,278652894052352,2019119590628⟩,6,2,1,307109,20⟩

theorem rank418 : P3_7_1.BankOK src418.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2102_2930_632 71307


def ends418 : List ℕ := [2372, 2373, 2377]





theorem cover418 : Cover (Triangular src418) 2377 2372 ends418 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src419 : Request := ⟨⟨⟨2602,3628,783,88716⟩,528664175312896,4745819470168⟩,10,2,1,307109,20⟩

theorem rank419 : P3_7_1.BankOK src419.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2602_3628_783 88716


def ends419 : List ℕ := [2372, 2373, 2377]





theorem cover419 : Cover (Triangular src419) 2377 2372 ends419 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src42 : Request := ⟨⟨⟨2601,3612,793,27685⟩,533334139076608,4725278189299⟩,22,2,1,257191,31⟩

theorem rank42 : P3_7_1.BankOK src42.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3612_793 27685

theorem width42 : Lower6960.HelperSource.WidthGuard src42.bank 179701 2372 src42.reserve := requestWidth (by decide)

def ends42 : List ℕ := [2372, 2373, 2377]

theorem inside42 : Research6966.TerminalBanks.inside src42.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover42 : Cover (Triangular src42) 2377 2372 ends42 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src420 : Request := ⟨⟨⟨3943,5496,1189,128245⟩,1841424233922560,25020597788251⟩,20,2,1,307109,20⟩

theorem rank420 : P3_7_1.BankOK src420.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3943_5496_1189 128245


def ends420 : List ℕ := [2372, 2373, 2377]




theorem cover420 : Cover (Triangular src420) 2377 2372 ends420 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources40

section Pack_R6970Height2313CommonSources49

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src652 : Request := ⟨⟨⟨981,1363,296,64008⟩,28475152662528,95368174997⟩,0,3,1,385787,2⟩

theorem rank652 : P3_7_1.BankOK src652.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_981_1363_296 64008








def src653 : Request := ⟨⟨⟨1002,1395,301,72736⟩,30238219960320,104105680031⟩,1,3,1,386081,2⟩

theorem rank653 : P3_7_1.BankOK src653.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 72736


def ends653 : List ℕ := [2372, 2373, 2377]





theorem cover653 : Cover (Triangular src653) 2377 2372 ends653 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src654 : Request := ⟨⟨⟨1002,1395,301,84765⟩,30238219960320,104105680031⟩,2,3,1,386081,2⟩

theorem rank654 : P3_7_1.BankOK src654.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 84765


def ends654 : List ℕ := [2372, 2373, 2377]





theorem cover654 : Cover (Triangular src654) 2377 2372 ends654 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src655 : Request := ⟨⟨⟨1202,1674,361,95325⟩,52149455421440,215563369662⟩,4,3,1,386081,2⟩

theorem rank655 : P3_7_1.BankOK src655.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_361 95325


def ends655 : List ℕ := [2372, 2373, 2377]





theorem cover655 : Cover (Triangular src655) 2377 2372 ends655 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src656 : Request := ⟨⟨⟨1455,2023,437,103907⟩,92435285278720,459971681523⟩,6,3,1,385787,2⟩

theorem rank656 : P3_7_1.BankOK src656.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1455_2023_437 103907








def src657 : Request := ⟨⟨⟨1754,2442,527,131324⟩,161889503936512,975196209190⟩,10,3,1,386081,2⟩

theorem rank657 : P3_7_1.BankOK src657.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_527 131324


def ends657 : List ℕ := [2372, 2373, 2377]





theorem cover657 : Cover (Triangular src657) 2377 2372 ends657 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src658 : Request := ⟨⟨⟨2060,2862,622,147719⟩,263139991224320,1849053003955⟩,13,3,1,385787,2⟩

theorem rank658 : P3_7_1.BankOK src658.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2060_2862_622 147719








def src659 : Request := ⟨⟨⟨2606,3628,783,195605⟩,530483446284288,4745819470168⟩,20,3,1,386081,2⟩

theorem rank659 : P3_7_1.BankOK src659.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2606_3628_783 195605


def ends659 : List ℕ := [2372, 2373, 2377]





theorem cover659 : Cover (Triangular src659) 2377 2372 ends659 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src66 : Request := ⟨⟨⟨2789,3873,854,30468⟩,659623697448960,6266506033362⟩,85,2,1,257191,51⟩

theorem rank66 : P3_7_1.BankOK src66.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2789_3873_854 30468

theorem width66 : Lower6960.HelperSource.WidthGuard src66.bank 179701 2372 src66.reserve := requestWidth (by decide)

def ends66 : List ℕ := [2372, 2373, 2377]

theorem inside66 : Research6966.TerminalBanks.inside src66.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover66 : Cover (Triangular src66) 2377 2372 ends66 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src660 : Request := ⟨⟨⟨2998,4178,897,246381⟩,804909730758656,8310192816141⟩,26,3,1,385787,2⟩

theorem rank660 : P3_7_1.BankOK src660.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2998_4178_897 246381

theorem width660 : Lower6960.HelperSource.WidthGuard src660.bank 179701 2372 src660.reserve := requestWidth (by decide)

def ends660 : List ℕ := [2372, 2373, 2377]

theorem inside660 : Research6966.TerminalBanks.inside src660.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover660 : Cover (Triangular src660) 2377 2372 ends660 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src661 : Request := ⟨⟨⟨3202,4457,963,219892⟩,984425340338176,10814499327412⟩,25,3,1,386081,2⟩

theorem rank661 : P3_7_1.BankOK src661.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3202_4457_963 219892


def ends661 : List ℕ := [2372, 2373, 2377]




theorem cover661 : Cover (Triangular src661) 2377 2372 ends661 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src662 : Request := ⟨⟨⟨2995,4178,897,530710⟩,803109939445760,8310192816141⟩,36,3,1,385787,2⟩

theorem rank662 : P3_7_1.BankOK src662.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2995_4178_897 530710

theorem width662 : Lower6960.HelperSource.WidthGuard src662.bank 179701 2372 src662.reserve := requestWidth (by decide)

def ends662 : List ℕ := [2372, 2373, 2377]

theorem inside662 : Research6966.TerminalBanks.inside src662.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover662 : Cover (Triangular src662) 2377 2372 ends662 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src663 : Request := ⟨⟨⟨4811,6698,1445,306897⟩,3334049849933824,55058665830093⟩,40,3,1,386081,2⟩

theorem rank663 : P3_7_1.BankOK src663.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4811_6698_1445 306897


def ends663 : List ℕ := [2372, 2373, 2377]




theorem cover663 : Cover (Triangular src663) 2377 2372 ends663 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src664 : Request := ⟨⟨⟨10008,13953,3010,791401⟩,30028351888687104,1036125345444439⟩,110,3,1,386081,2⟩

theorem rank664 : P3_7_1.BankOK src664.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10008_13953_3010 791401


def ends664 : List ℕ := [2372, 2373, 2377]




theorem cover664 : Cover (Triangular src664) 2377 2372 ends664 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src665 : Request := ⟨⟨⟨1002,1395,301,58472⟩,30238219960320,104105680031⟩,0,3,1,386081,4⟩

theorem rank665 : P3_7_1.BankOK src665.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 58472


def ends665 : List ℕ := [2372, 2373, 2377]





theorem cover665 : Cover (Triangular src665) 2377 2372 ends665 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src666 : Request := ⟨⟨⟨1002,1395,301,66764⟩,30238219960320,104105680031⟩,1,3,1,386081,4⟩

theorem rank666 : P3_7_1.BankOK src666.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 66764


def ends666 : List ℕ := [2372, 2373, 2377]





theorem cover666 : Cover (Triangular src666) 2377 2372 ends666 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src667 : Request := ⟨⟨⟨1453,2023,436,95488⟩,91990931537920,459151377566⟩,6,3,1,386081,4⟩

theorem rank667 : P3_7_1.BankOK src667.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1453_2023_436 95488


def ends667 : List ℕ := [2372, 2373, 2377]





theorem cover667 : Cover (Triangular src667) 2377 2372 ends667 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src668 : Request := ⟨⟨⟨1754,2442,527,120555⟩,161889503936512,975196209190⟩,10,3,1,386081,4⟩

theorem rank668 : P3_7_1.BankOK src668.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1754_2442_527 120555


def ends668 : List ℕ := [2372, 2373, 2377]





theorem cover668 : Cover (Triangular src668) 2377 2372 ends668 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src669 : Request := ⟨⟨⟨2555,3552,770,146637⟩,501114315735040,4375777081296⟩,16,3,1,385787,4⟩

theorem rank669 : P3_7_1.BankOK src669.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2555_3552_770 146637








def src67 : Request := ⟨⟨⟨2810,3905,854,31694⟩,670792923217920,6434729640882⟩,85,2,1,257191,51⟩

theorem rank67 : P3_7_1.BankOK src67.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2810_3905_854 31694

theorem width67 : Lower6960.HelperSource.WidthGuard src67.bank 179701 2372 src67.reserve := requestWidth (by decide)

def ends67 : List ℕ := [2372, 2373, 2377]





theorem cover67 : Cover (Triangular src67) 2377 2372 ends67 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src670 : Request := ⟨⟨⟨2104,2930,632,246336⟩,279246119370752,2019119590628⟩,20,3,1,386081,4⟩

theorem rank670 : P3_7_1.BankOK src670.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2104_2930_632 246336


def ends670 : List ℕ := [2372, 2373, 2377]





theorem cover670 : Cover (Triangular src670) 2377 2372 ends670 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src671 : Request := ⟨⟨⟨2998,4178,897,203762⟩,804909730758656,8310192816141⟩,24,3,1,386081,4⟩

theorem rank671 : P3_7_1.BankOK src671.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2998_4178_897 203762

theorem width671 : Lower6960.HelperSource.WidthGuard src671.bank 179701 2372 src671.reserve := requestWidth (by decide)

def ends671 : List ℕ := [2372, 2373, 2377]

theorem inside671 : Research6966.TerminalBanks.inside src671.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover671 : Cover (Triangular src671) 2377 2372 ends671 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src672 : Request := ⟨⟨⟨3939,5480,1189,193058⟩,1837247829114880,24786918035651⟩,25,3,1,386081,4⟩

theorem rank672 : P3_7_1.BankOK src672.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3939_5480_1189 193058


def ends672 : List ℕ := [2372, 2373, 2377]




theorem cover672 : Cover (Triangular src672) 2377 2372 ends672 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src674 : Request := ⟨⟨⟨5683,7906,1716,274763⟩,5516850487623680,107361107788084⟩,40,3,1,386081,4⟩

theorem rank674 : P3_7_1.BankOK src674.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5683_7906_1716 274763


def ends674 : List ℕ := [2372, 2373, 2377]




theorem cover674 : Cover (Triangular src674) 2377 2372 ends674 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src675 : Request := ⟨⟨⟨9981,13889,3010,721710⟩,29847417077366784,1020905604721879⟩,110,3,1,386081,4⟩

theorem rank675 : P3_7_1.BankOK src675.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_9981_13889_3010 721710


def ends675 : List ℕ := [2372, 2373, 2377]




theorem cover675 : Cover (Triangular src675) 2377 2372 ends675 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src676 : Request := ⟨⟨⟨992,1379,296,57102⟩,29193692774400,99015216989⟩,0,3,1,385787,5⟩

theorem rank676 : P3_7_1.BankOK src676.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_296 57102








def src677 : Request := ⟨⟨⟨981,1363,296,64488⟩,28475152662528,95368174997⟩,1,3,1,385787,5⟩

theorem rank677 : P3_7_1.BankOK src677.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_981_1363_296 64488








def src678 : Request := ⟨⟨⟨1203,1674,361,66459⟩,52246486712320,215563369662⟩,2,3,1,386081,5⟩

theorem rank678 : P3_7_1.BankOK src678.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_361 66459


def ends678 : List ℕ := [2372, 2373, 2377]





theorem cover678 : Cover (Triangular src678) 2377 2372 ends678 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src679 : Request := ⟨⟨⟨1203,1674,361,74056⟩,52246486712320,215563369662⟩,3,3,1,386081,5⟩

theorem rank679 : P3_7_1.BankOK src679.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_361 74056


def ends679 : List ℕ := [2372, 2373, 2377]





theorem cover679 : Cover (Triangular src679) 2377 2372 ends679 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)








def src680 : Request := ⟨⟨⟨1203,1673,362,83332⟩,52356525326336,215613376984⟩,4,3,1,385787,5⟩

theorem rank680 : P3_7_1.BankOK src680.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1673_362 83332








end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources49

section Pack_R6970Height2313CommonSources51

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src71 : Request := ⟨⟨⟨2800,3889,854,27430⟩,665461916958720,6350238846402⟩,85,2,1,257191,53⟩

theorem rank71 : P3_7_1.BankOK src71.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2800_3889_854 27430

theorem width71 : Lower6960.HelperSource.WidthGuard src71.bank 179701 2372 src71.reserve := requestWidth (by decide)

def ends71 : List ℕ := [2372, 2373, 2377]

theorem inside71 : Research6966.TerminalBanks.inside src71.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover71 : Cover (Triangular src71) 2377 2372 ends71 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src710 : Request := ⟨⟨⟨1202,1674,361,72277⟩,52149455421440,215563369662⟩,4,3,1,385787,8⟩

theorem rank710 : P3_7_1.BankOK src710.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_361 72277








def src711 : Request := ⟨⟨⟨2086,2898,632,91798⟩,273930986455040,1949015201860⟩,10,3,1,385787,8⟩

theorem rank711 : P3_7_1.BankOK src711.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2086_2898_632 91798








def src712 : Request := ⟨⟨⟨2607,3628,783,120668⟩,530938777829376,4745819470168⟩,16,3,1,386081,8⟩

theorem rank712 : P3_7_1.BankOK src712.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3628_783 120668


def ends712 : List ℕ := [2372, 2373, 2377]





theorem cover712 : Cover (Triangular src712) 2377 2372 ends712 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src713 : Request := ⟨⟨⟨2607,3627,789,446118⟩,534033714380800,4769913188218⟩,32,3,1,386081,8⟩

theorem rank713 : P3_7_1.BankOK src713.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2607_3627_789 446118


def ends713 : List ℕ := [2372, 2373, 2377]





theorem cover713 : Cover (Triangular src713) 2377 2372 ends713 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src714 : Request := ⟨⟨⟨3939,5480,1189,195041⟩,1837247829114880,24786918035651⟩,32,3,1,386081,8⟩

theorem rank714 : P3_7_1.BankOK src714.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3939_5480_1189 195041


def ends714 : List ℕ := [2372, 2373, 2377]




theorem cover714 : Cover (Triangular src714) 2377 2372 ends714 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src715 : Request := ⟨⟨⟨6908,9616,2077,351308⟩,9874987794825216,234024998385022⟩,65,3,1,386081,8⟩

theorem rank715 : P3_7_1.BankOK src715.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6908_9616_2077 351308


def ends715 : List ℕ := [2372, 2373, 2377]




theorem cover715 : Cover (Triangular src715) 2377 2372 ends715 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src716 : Request := ⟨⟨⟨10032,13954,3010,432081⟩,30189665893220352,1036364370066239⟩,85,3,1,386081,8⟩

theorem rank716 : P3_7_1.BankOK src716.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10032_13954_3010 432081


def ends716 : List ℕ := [2372, 2373, 2377]




theorem cover716 : Cover (Triangular src716) 2377 2372 ends716 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src717 : Request := ⟨⟨⟨998,1387,301,45302⟩,29969050501120,102197851203⟩,0,3,1,385787,9⟩

theorem rank717 : P3_7_1.BankOK src717.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_998_1387_301 45302








def src718 : Request := ⟨⟨⟨1002,1395,301,52012⟩,30238219960320,104105680031⟩,1,3,1,386081,9⟩

theorem rank718 : P3_7_1.BankOK src718.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1395_301 52012


def ends718 : List ℕ := [2372, 2373, 2377]





theorem cover718 : Cover (Triangular src718) 2377 2372 ends718 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src719 : Request := ⟨⟨⟨1004,1395,302,60378⟩,30449958387712,104374703492⟩,2,3,1,385787,9⟩

theorem rank719 : P3_7_1.BankOK src719.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_302 60378

















def src720 : Request := ⟨⟨⟨1204,1674,362,67891⟩,52453872238592,216028185312⟩,4,3,1,385787,9⟩

theorem rank720 : P3_7_1.BankOK src720.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1204_1674_362 67891








def src721 : Request := ⟨⟨⟨1456,2023,438,73954⟩,92738543157248,460791341260⟩,6,3,1,385787,9⟩

theorem rank721 : P3_7_1.BankOK src721.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_438 73954








def src722 : Request := ⟨⟨⟨1756,2442,528,93739⟩,162536950857728,976638095087⟩,10,3,1,385787,9⟩

theorem rank722 : P3_7_1.BankOK src722.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1756_2442_528 93739








def src723 : Request := ⟨⟨⟨2550,3558,770,115261⟩,498923410554880,4399607751447⟩,16,3,1,385787,9⟩

theorem rank723 : P3_7_1.BankOK src723.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2550_3558_770 115261








def src724 : Request := ⟨⟨⟨3005,4178,900,174746⟩,811180468469760,8331876423452⟩,26,3,1,385787,9⟩

theorem rank724 : P3_7_1.BankOK src724.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3005_4178_900 174746

theorem width724 : Lower6960.HelperSource.WidthGuard src724.bank 179701 2372 src724.reserve := requestWidth (by decide)

def ends724 : List ℕ := [2372, 2373, 2377]

theorem inside724 : Research6966.TerminalBanks.inside src724.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover724 : Cover (Triangular src724) 2377 2372 ends724 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src725 : Request := ⟨⟨⟨3968,5512,1205,149820⟩,1886752633257984,25520385136463⟩,25,3,1,385787,9⟩

theorem rank725 : P3_7_1.BankOK src725.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3968_5512_1205 149820







def src726 : Request := ⟨⟨⟨2611,3627,791,427142⟩,536901863866368,4779330614481⟩,32,3,1,385787,9⟩

theorem rank726 : P3_7_1.BankOK src726.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2611_3627_791 427142

theorem width726 : Lower6960.HelperSource.WidthGuard src726.bank 179701 2372 src726.reserve := requestWidth (by decide)

def ends726 : List ℕ := [2372, 2373, 2377]

theorem inside726 : Research6966.TerminalBanks.inside src726.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover726 : Cover (Triangular src726) 2377 2372 ends726 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src727 : Request := ⟨⟨⟨4802,6682,1445,218754⟩,3320115406569472,54636500602517⟩,40,3,1,386081,9⟩

theorem rank727 : P3_7_1.BankOK src727.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4802_6682_1445 218754


def ends727 : List ℕ := [2372, 2373, 2377]




theorem cover727 : Cover (Triangular src727) 2377 2372 ends727 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src728 : Request := ⟨⟨⟨4807,6689,1453,613327⟩,3341881529860096,55057550828510⟩,65,3,1,386081,9⟩

theorem rank728 : P3_7_1.BankOK src728.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4807_6689_1453 613327


def ends728 : List ℕ := [2372, 2373, 2377]




theorem cover728 : Cover (Triangular src728) 2377 2372 ends728 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src729 : Request := ⟨⟨⟨10031,13953,3010,566374⟩,30182935399235584,1036125345444439⟩,110,3,1,386081,9⟩

theorem rank729 : P3_7_1.BankOK src729.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10031_13953_3010 566374


def ends729 : List ℕ := [2372, 2373, 2377]




theorem cover729 : Cover (Triangular src729) 2377 2372 ends729 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src73 : Request := ⟨⟨⟨2614,3625,819,26892⟩,552677752176640,4901614794409⟩,85,2,1,257191,54⟩

theorem rank73 : P3_7_1.BankOK src73.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2614_3625_819 26892

theorem width73 : Lower6960.HelperSource.WidthGuard src73.bank 179701 2372 src73.reserve := requestWidth (by decide)

def ends73 : List ℕ := [2373, 2377]

theorem inside73 : Research6966.TerminalBanks.inside src73.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover73 : Cover (Triangular src73) 2377 2372 ends73 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src730 : Request := ⟨⟨⟨994,1387,296,45069⟩,29325348569088,100873788737⟩,0,3,1,385787,10⟩

theorem rank730 : P3_7_1.BankOK src730.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_994_1387_296 45069








def src731 : Request := ⟨⟨⟨1203,1673,362,46242⟩,52356525326336,215613376984⟩,1,3,1,385787,10⟩

theorem rank731 : P3_7_1.BankOK src731.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1673_362 46242








def src732 : Request := ⟨⟨⟨1193,1658,361,50654⟩,51280444129280,209005943830⟩,2,3,1,385787,10⟩

theorem rank732 : P3_7_1.BankOK src732.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 50654








def src733 : Request := ⟨⟨⟨1455,2023,438,58523⟩,92596187693056,460791341260⟩,4,3,1,385787,10⟩

theorem rank733 : P3_7_1.BankOK src733.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1455_2023_438 58523








def src734 : Request := ⟨⟨⟨1753,2440,527,75933⟩,161683200802816,972629061662⟩,8,3,1,386081,10⟩

theorem rank734 : P3_7_1.BankOK src734.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1753_2440_527 75933


def ends734 : List ℕ := [2372, 2373, 2377]





theorem cover734 : Cover (Triangular src734) 2377 2372 ends734 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src735 : Request := ⟨⟨⟨2605,3625,783,107755⟩,530028320260096,4733203574232⟩,16,3,1,386081,10⟩

theorem rank735 : P3_7_1.BankOK src735.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3625_783 107755


def ends735 : List ℕ := [2372, 2373, 2377]





theorem cover735 : Cover (Triangular src735) 2377 2372 ends735 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src736 : Request := ⟨⟨⟨4805,6686,1445,171501⟩,3324756809482240,54741834824859⟩,32,3,1,386081,10⟩

theorem rank736 : P3_7_1.BankOK src736.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4805_6686_1445 171501


def ends736 : List ℕ := [2372, 2373, 2377]




theorem cover736 : Cover (Triangular src736) 2377 2372 ends736 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src737 : Request := ⟨⟨⟨6896,9596,2077,312808⟩,9836655866019840,232461959482352⟩,65,3,1,386081,10⟩

theorem rank737 : P3_7_1.BankOK src737.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6896_9596_2077 312808


def ends737 : List ℕ := [2372, 2373, 2377]




theorem cover737 : Cover (Triangular src737) 2377 2372 ends737 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src738 : Request := ⟨⟨⟨5715,7952,1728,1063301⟩,5616331038130176,109981062065525⟩,85,3,1,386081,10⟩

theorem rank738 : P3_7_1.BankOK src738.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5715_7952_1728 1063301


def ends738 : List ℕ := [2372, 2373, 2377]




theorem cover738 : Cover (Triangular src738) 2377 2372 ends738 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources51

section Pack_R6970Height2313CommonSources54

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src797 : Request := ⟨⟨⟨2610,3628,793,102469⟩,537473153499136,4792991160379⟩,22,3,1,386081,15⟩

theorem rank797 : P3_7_1.BankOK src797.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_793 102469

theorem width797 : Lower6960.HelperSource.WidthGuard src797.bank 179701 2372 src797.reserve := requestWidth (by decide)

def ends797 : List ℕ := [2372, 2373, 2377]

theorem inside797 : Research6966.TerminalBanks.inside src797.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover797 : Cover (Triangular src797) 2377 2372 ends797 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src798 : Request := ⟨⟨⟨3208,4457,971,103863⟩,994804165509120,10884480876152⟩,25,3,1,385787,15⟩

theorem rank798 : P3_7_1.BankOK src798.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3208_4457_971 103863
















def src8 : Request := ⟨⟨⟨2300,3207,702,25043⟩,369170633195520,2930605494152⟩,85,1,1,128595,65⟩

theorem rank8 : P3_7_1.BankOK src8.bank := by
  simpa only [src8, _root_.Research6969.TerminalAuxBanks.bank31] using _root_.Research6969.PackedRanks.TerminalRanks28To31.rank31 25043

theorem width8 : Lower6960.HelperSource.WidthGuard src8.bank 179701 2372 src8.reserve := requestWidth (by decide)

def ends8 : List ℕ := [2372, 2373, 2377]

theorem inside8 : Research6966.TerminalBanks.inside src8.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover8 : Cover (Triangular src8) 2377 2372 ends8 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src800 : Request := ⟨⟨⟨4800,6681,1449,196321⟩,3324016676044800,54728084477665⟩,50,3,1,385787,15⟩

theorem rank800 : P3_7_1.BankOK src800.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4800_6681_1449 196321







def src801 : Request := ⟨⟨⟨5715,7952,1728,736665⟩,5616331038130176,109981062065525⟩,85,3,1,386081,15⟩

theorem rank801 : P3_7_1.BankOK src801.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5715_7952_1728 736665


def ends801 : List ℕ := [2372, 2373, 2377]




theorem cover801 : Cover (Triangular src801) 2377 2372 ends801 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src802 : Request := ⟨⟨⟨10044,13954,3070,268328⟩,30729017031393280,1052440252760428⟩,85,3,1,386081,15⟩

theorem rank802 : P3_7_1.BankOK src802.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10044_13954_3070 268328


def ends802 : List ℕ := [2372, 2373, 2377]




theorem cover802 : Cover (Triangular src802) 2377 2372 ends802 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src803 : Request := ⟨⟨⟨998,1387,301,28026⟩,29969050501120,102197851203⟩,0,3,1,385787,16⟩

theorem rank803 : P3_7_1.BankOK src803.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_998_1387_301 28026








def src804 : Request := ⟨⟨⟨992,1379,301,31606⟩,29567671336960,100313940775⟩,1,3,1,385787,16⟩

theorem rank804 : P3_7_1.BankOK src804.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 31606








def src805 : Request := ⟨⟨⟨1205,1674,365,40971⟩,52882002411520,217419999532⟩,4,3,1,385787,16⟩

theorem rank805 : P3_7_1.BankOK src805.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_365 40971








def src806 : Request := ⟨⟨⟨1735,2410,527,56963⟩,157993412853760,934671348902⟩,10,3,1,385787,16⟩

theorem rank806 : P3_7_1.BankOK src806.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1735_2410_527 56963








def src807 : Request := ⟨⟨⟨2610,3628,793,94096⟩,537473153499136,4792991160379⟩,22,3,1,386081,16⟩

theorem rank807 : P3_7_1.BankOK src807.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_793 94096

theorem width807 : Lower6960.HelperSource.WidthGuard src807.bank 179701 2372 src807.reserve := requestWidth (by decide)

def ends807 : List ℕ := [2372, 2373, 2377]

theorem inside807 : Research6966.TerminalBanks.inside src807.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover807 : Cover (Triangular src807) 2377 2372 ends807 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src808 : Request := ⟨⟨⟨3214,4465,982,94689⟩,1007567605071872,11043969901736⟩,25,3,1,386081,16⟩

theorem rank808 : P3_7_1.BankOK src808.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3214_4465_982 94689


def ends808 : List ℕ := [2372, 2373, 2377]




theorem cover808 : Cover (Triangular src808) 2377 2372 ends808 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src81 : Request := ⟨⟨⟨2599,3609,793,24476⟩,532416647659520,4712654891459⟩,85,2,1,257191,58⟩

theorem rank81 : P3_7_1.BankOK src81.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2599_3609_793 24476

theorem width81 : Lower6960.HelperSource.WidthGuard src81.bank 179701 2372 src81.reserve := requestWidth (by decide)

def ends81 : List ℕ := [2372, 2373, 2377]

theorem inside81 : Research6966.TerminalBanks.inside src81.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover81 : Cover (Triangular src81) 2377 2372 ends81 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src810 : Request := ⟨⟨⟨3217,4472,971,248547⟩,1001058965913600,11002827304772⟩,40,3,1,385787,16⟩

theorem rank810 : P3_7_1.BankOK src810.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3217_4472_971 248547







def src811 : Request := ⟨⟨⟨8328,11573,2506,266642⟩,17310999549050880,491877509700364⟩,85,3,1,385787,16⟩

theorem rank811 : P3_7_1.BankOK src811.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8328_11573_2506 266642







def src812 : Request := ⟨⟨⟨6920,9626,2093,1319556⟩,9971549386571776,236219430732676⟩,110,3,1,386081,16⟩

theorem rank812 : P3_7_1.BankOK src812.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6920_9626_2093 1319556


def ends812 : List ℕ := [2372, 2373, 2377]




theorem cover812 : Cover (Triangular src812) 2377 2372 ends812 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src813 : Request := ⟨⟨⟨10044,13953,3042,340008⟩,30515504591142912,1044710637160035⟩,110,3,1,385787,16⟩

theorem rank813 : P3_7_1.BankOK src813.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10044_13953_3042 340008







def src814 : Request := ⟨⟨⟨1004,1395,303,25661⟩,30526532485120,104643421994⟩,0,3,1,385787,17⟩

theorem rank814 : P3_7_1.BankOK src814.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_303 25661








def src815 : Request := ⟨⟨⟨1003,1394,305,28666⟩,30611065012224,104937588728⟩,1,3,1,385787,17⟩

theorem rank815 : P3_7_1.BankOK src815.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1003_1394_305 28666








def src816 : Request := ⟨⟨⟨1200,1674,361,31694⟩,51955677528064,215563369662⟩,2,3,1,385787,17⟩

theorem rank816 : P3_7_1.BankOK src816.bank := by
  simpa only [src816, _root_.Research6969.TransitionBanks.bank227] using _root_.Research6969.TransitionBanks.rank227 31694








def src817 : Request := ⟨⟨⟨1205,1674,368,37201⟩,53211572207616,218807905514⟩,4,3,1,386081,17⟩

theorem rank817 : P3_7_1.BankOK src817.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_368 37201


def ends817 : List ℕ := [2372, 2373, 2377]





theorem cover817 : Cover (Triangular src817) 2377 2372 ends817 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src818 : Request := ⟨⟨⟨1456,2023,445,40759⟩,93862507577344,466511127281⟩,6,3,1,386081,17⟩

theorem rank818 : P3_7_1.BankOK src818.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 40759


def ends818 : List ℕ := [2372, 2373, 2377]





theorem cover818 : Cover (Triangular src818) 2377 2372 ends818 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src819 : Request := ⟨⟨⟨1757,2442,535,51550⟩,164382115889152,986705217985⟩,10,3,1,385787,17⟩

theorem rank819 : P3_7_1.BankOK src819.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1757_2442_535 51550








def src82 : Request := ⟨⟨⟨2312,3207,724,26989⟩,382338138112000,3001726552718⟩,85,2,1,257191,59⟩

theorem rank82 : P3_7_1.BankOK src82.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3207_724 26989

theorem width82 : Lower6960.HelperSource.WidthGuard src82.bank 179701 2372 src82.reserve := requestWidth (by decide)

def ends82 : List ℕ := [2373, 2377]

theorem inside82 : Research6966.TerminalBanks.inside src82.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover82 : Cover (Triangular src82) 2377 2372 ends82 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src820 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,20,3,1,385787,17⟩

theorem rank820 : P3_7_1.BankOK src820.bank := by
  simpa only [src820, _root_.Research6969.TransitionBanks.bank270] using _root_.Research6969.TransitionBanks.rank270 81311








def src821 : Request := ⟨⟨⟨2610,3628,793,85920⟩,537473153499136,4792991160379⟩,22,3,1,386081,17⟩

theorem rank821 : P3_7_1.BankOK src821.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2610_3628_793 85920

theorem width821 : Lower6960.HelperSource.WidthGuard src821.bank 179701 2372 src821.reserve := requestWidth (by decide)

def ends821 : List ℕ := [2372, 2373, 2377]

theorem inside821 : Research6966.TerminalBanks.inside src821.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover821 : Cover (Triangular src821) 2377 2372 ends821 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src823 : Request := ⟨⟨⟨3967,5511,1213,136350⟩,1895199936086016,25637257621145⟩,40,3,1,386081,17⟩

theorem rank823 : P3_7_1.BankOK src823.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3967_5511_1213 136350


def ends823 : List ℕ := [2372, 2373, 2377]




theorem cover823 : Cover (Triangular src823) 2377 2372 ends823 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src824 : Request := ⟨⟨⟨5748,7984,1748,593701⟩,5739223187456000,112416216904324⟩,85,3,1,385787,17⟩

theorem rank824 : P3_7_1.BankOK src824.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5748_7984_1748 593701







end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources54

section Pack_R6970Height2313CommonSources55

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src825 : Request := ⟨⟨⟨10043,13953,3070,307613⟩,30722166910091264,1052197377228338⟩,110,3,1,386081,17⟩

theorem rank825 : P3_7_1.BankOK src825.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10043_13953_3070 307613


def ends825 : List ℕ := [2372, 2373, 2377]




theorem cover825 : Cover (Triangular src825) 2377 2372 ends825 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src826 : Request := ⟨⟨⟨829,1151,253,25591⟩,17348278353920,49010625289⟩,0,3,1,386081,18⟩

theorem rank826 : P3_7_1.BankOK src826.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_829_1151_253 25591


def ends826 : List ℕ := [2372, 2373, 2377]





theorem cover826 : Cover (Triangular src826) 2377 2372 ends826 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src827 : Request := ⟨⟨⟨1205,1674,368,25043⟩,53211572207616,218807905514⟩,1,3,1,385787,18⟩

theorem rank827 : P3_7_1.BankOK src827.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_368 25043








def src828 : Request := ⟨⟨⟨1199,1666,361,28167⟩,51858930925568,212267437130⟩,2,3,1,385787,18⟩

theorem rank828 : P3_7_1.BankOK src828.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1199_1666_361 28167








def src829 : Request := ⟨⟨⟨1201,1674,361,35655⟩,52052519026688,215563369662⟩,4,3,1,385787,18⟩

theorem rank829 : P3_7_1.BankOK src829.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1674_361 35655








def src83 : Request := ⟨⟨⟨2305,3207,724,28173⟩,379747886694400,3001726552718⟩,85,2,1,257191,59⟩

theorem rank83 : P3_7_1.BankOK src83.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2305_3207_724 28173

theorem width83 : Lower6960.HelperSource.WidthGuard src83.bank 179701 2372 src83.reserve := requestWidth (by decide)

def ends83 : List ℕ := [2372, 2373, 2377]

theorem inside83 : Research6966.TerminalBanks.inside src83.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover83 : Cover (Triangular src83) 2377 2372 ends83 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src830 : Request := ⟨⟨⟨1758,2442,537,46684⟩,165058594471936,989573241440⟩,10,3,1,386081,18⟩

theorem rank830 : P3_7_1.BankOK src830.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1758_2442_537 46684


def ends830 : List ℕ := [2372, 2373, 2377]





theorem cover830 : Cover (Triangular src830) 2377 2372 ends830 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src831 : Request := ⟨⟨⟨2811,3907,854,74060⟩,671327256576000,6445344460182⟩,22,3,1,386081,18⟩

theorem rank831 : P3_7_1.BankOK src831.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2811_3907_854 74060

theorem width831 : Lower6960.HelperSource.WidthGuard src831.bank 179701 2372 src831.reserve := requestWidth (by decide)

def ends831 : List ℕ := [2372, 2373, 2377]

theorem inside831 : Research6966.TerminalBanks.inside src831.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover831 : Cover (Triangular src831) 2377 2372 ends831 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src833 : Request := ⟨⟨⟨3968,5512,1213,93393⟩,1896269709312000,25652240151764⟩,32,3,1,386081,18⟩

theorem rank833 : P3_7_1.BankOK src833.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3968_5512_1213 93393


def ends833 : List ℕ := [2372, 2373, 2377]




theorem cover833 : Cover (Triangular src833) 2377 2372 ends833 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src834 : Request := ⟨⟨⟨4823,6701,1470,295598⟩,3396762661289984,55880476263803⟩,65,3,1,385787,18⟩

theorem rank834 : P3_7_1.BankOK src834.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4823_6701_1470 295598







def src835 : Request := ⟨⟨⟨8337,11581,2548,215081⟩,17573887189712896,499402661779949⟩,85,3,1,386081,18⟩

theorem rank835 : P3_7_1.BankOK src835.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8337_11581_2548 215081


def ends835 : List ℕ := [2372, 2373, 2377]




theorem cover835 : Cover (Triangular src835) 2377 2372 ends835 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src836 : Request := ⟨⟨⟨6908,9626,2077,1151383⟩,9874987794825216,234809190715807⟩,110,3,1,386081,18⟩

theorem rank836 : P3_7_1.BankOK src836.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6908_9626_2077 1151383


def ends836 : List ℕ := [2372, 2373, 2377]




theorem cover836 : Cover (Triangular src836) 2377 2372 ends836 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src837 : Request := ⟨⟨⟨829,1151,253,22984⟩,17348278353920,49010625289⟩,0,3,1,386081,19⟩

theorem rank837 : P3_7_1.BankOK src837.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_829_1151_253 22984


def ends837 : List ℕ := [2372, 2373, 2377]





theorem cover837 : Cover (Triangular src837) 2377 2372 ends837 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src838 : Request := ⟨⟨⟨1205,1674,368,22791⟩,53211572207616,218807905514⟩,1,3,1,386081,19⟩

theorem rank838 : P3_7_1.BankOK src838.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1674_368 22791


def ends838 : List ℕ := [2372, 2373, 2377]





theorem cover838 : Cover (Triangular src838) 2377 2372 ends838 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src839 : Request := ⟨⟨⟨1182,1642,361,24895⟩,50228757790720,202585533550⟩,2,3,1,385787,19⟩

theorem rank839 : P3_7_1.BankOK src839.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1182_1642_361 24895








def src84 : Request := ⟨⟨⟨2300,3207,702,28173⟩,369170633195520,2930605494152⟩,85,2,1,257191,61⟩

theorem rank84 : P3_7_1.BankOK src84.bank := by
  simpa only [src84, _root_.Research6969.TerminalAuxBanks.bank31] using _root_.Research6969.PackedRanks.TerminalRanks28To31.rank31 28173

theorem width84 : Lower6960.HelperSource.WidthGuard src84.bank 179701 2372 src84.reserve := requestWidth (by decide)

def ends84 : List ℕ := [2372, 2377]

theorem inside84 : Research6966.TerminalBanks.inside src84.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover84 : Cover (Triangular src84) 2377 2372 ends84 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src840 : Request := ⟨⟨⟨1200,1666,361,31655⟩,51955677528064,212267437130⟩,4,3,1,385787,19⟩

theorem rank840 : P3_7_1.BankOK src840.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1200_1666_361 31655








def src841 : Request := ⟨⟨⟨1456,2023,445,40561⟩,93862507577344,466511127281⟩,8,3,1,386081,19⟩

theorem rank841 : P3_7_1.BankOK src841.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 40561


def ends841 : List ℕ := [2372, 2373, 2377]





theorem cover841 : Cover (Triangular src841) 2377 2372 ends841 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src842 : Request := ⟨⟨⟨2106,2926,640,57923⟩,282531366436864,2030060368902⟩,16,3,1,385787,19⟩

theorem rank842 : P3_7_1.BankOK src842.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2106_2926_640 57923








def src843 : Request := ⟨⟨⟨2611,3628,793,70369⟩,537934084702208,4792991160379⟩,22,3,1,386081,19⟩

theorem rank843 : P3_7_1.BankOK src843.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2611_3628_793 70369

theorem width843 : Lower6960.HelperSource.WidthGuard src843.bank 179701 2372 src843.reserve := requestWidth (by decide)

def ends843 : List ℕ := [2372, 2373, 2377]

theorem inside843 : Research6966.TerminalBanks.inside src843.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover843 : Cover (Triangular src843) 2377 2372 ends843 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src844 : Request := ⟨⟨⟨3168,4401,963,72260⟩,961192486502400,10383217925868⟩,25,3,1,385787,19⟩

theorem rank844 : P3_7_1.BankOK src844.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3168_4401_963 72260
















def src846 : Request := ⟨⟨⟨3207,4456,967,184478⟩,990991186132992,10841682323769⟩,40,3,1,385787,19⟩

theorem rank846 : P3_7_1.BankOK src846.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3207_4456_967 184478







def src847 : Request := ⟨⟨⟨6931,9628,2118,151038⟩,10097893515460608,238575106344005⟩,65,3,1,386081,19⟩

theorem rank847 : P3_7_1.BankOK src847.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6931_9628_2118 151038


def ends847 : List ℕ := [2372, 2373, 2377]




theorem cover847 : Cover (Triangular src847) 2377 2372 ends847 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src848 : Request := ⟨⟨⟨5748,7984,1748,466587⟩,5739223187456000,112416216904324⟩,85,3,1,385787,19⟩

theorem rank848 : P3_7_1.BankOK src848.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5748_7984_1748 466587







def src849 : Request := ⟨⟨⟨6908,9626,2077,1019855⟩,9874987794825216,234809190715807⟩,110,3,1,386081,19⟩

theorem rank849 : P3_7_1.BankOK src849.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6908_9626_2077 1019855


def ends849 : List ℕ := [2372, 2373, 2377]




theorem cover849 : Cover (Triangular src849) 2377 2372 ends849 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src85 : Request := ⟨⟨⟨2312,3207,724,23957⟩,382338138112000,3001726552718⟩,85,2,1,257191,61⟩

theorem rank85 : P3_7_1.BankOK src85.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3207_724 23957

theorem width85 : Lower6960.HelperSource.WidthGuard src85.bank 179701 2372 src85.reserve := requestWidth (by decide)

def ends85 : List ℕ := [2373, 2377]

theorem inside85 : Research6966.TerminalBanks.inside src85.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover85 : Cover (Triangular src85) 2377 2372 ends85 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src850 : Request := ⟨⟨⟨1000,1391,301,19700⟩,30103476895744,103148766153⟩,0,3,1,385787,20⟩

theorem rank850 : P3_7_1.BankOK src850.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1000_1391_301 19700








def src851 : Request := ⟨⟨⟨1002,1393,301,22186⟩,30238219960320,103626472018⟩,1,3,1,385787,20⟩

theorem rank851 : P3_7_1.BankOK src851.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1002_1393_301 22186








def src852 : Request := ⟨⟨⟨998,1387,301,24930⟩,29969050501120,102197851203⟩,2,3,1,385787,20⟩

theorem rank852 : P3_7_1.BankOK src852.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_998_1387_301 24930








def src853 : Request := ⟨⟨⟨1193,1658,361,27986⟩,51280444129280,209005943830⟩,4,3,1,385787,20⟩

theorem rank853 : P3_7_1.BankOK src853.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1193_1658_361 27986








end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources55

section Pack_R6970Height2313CommonSources56

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src854 : Request := ⟨⟨⟨1456,2023,445,36208⟩,93862507577344,466511127281⟩,8,3,1,386081,20⟩

theorem rank854 : P3_7_1.BankOK src854.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1456_2023_445 36208


def ends854 : List ℕ := [2372, 2373, 2377]





theorem cover854 : Cover (Triangular src854) 2377 2372 ends854 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src855 : Request := ⟨⟨⟨2109,2930,645,51317⟩,285113516032000,2051392203643⟩,16,3,1,386081,20⟩

theorem rank855 : P3_7_1.BankOK src855.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2109_2930_645 51317


def ends855 : List ℕ := [2372, 2373, 2377]





theorem cover855 : Cover (Triangular src855) 2377 2372 ends855 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src856 : Request := ⟨⟨⟨2611,3628,793,63128⟩,537934084702208,4792991160379⟩,22,3,1,386081,20⟩

theorem rank856 : P3_7_1.BankOK src856.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2611_3628_793 63128

theorem width856 : Lower6960.HelperSource.WidthGuard src856.bank 179701 2372 src856.reserve := requestWidth (by decide)

def ends856 : List ℕ := [2372, 2373, 2377]

theorem inside856 : Research6966.TerminalBanks.inside src856.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover856 : Cover (Triangular src856) 2377 2372 ends856 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src857 : Request := ⟨⟨⟨2612,3628,798,75172⟩,540973467959296,4816500515660⟩,25,3,1,386081,20⟩

theorem rank857 : P3_7_1.BankOK src857.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_798 75172


def ends857 : List ℕ := [2372, 2373, 2377]





theorem cover857 : Cover (Triangular src857) 2377 2372 ends857 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src859 : Request := ⟨⟨⟨3220,4472,979,155005⟩,1009432193925120,11073399396491⟩,40,3,1,385787,20⟩

theorem rank859 : P3_7_1.BankOK src859.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3220_4472_979 155005







def src86 : Request := ⟨⟨⟨2777,3855,854,35655⟩,653285661081600,6173208282882⟩,115,2,1,257387,65⟩

theorem rank86 : P3_7_1.BankOK src86.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2777_3855_854 35655

theorem width86 : Lower6960.HelperSource.WidthGuard src86.bank 179701 2372 src86.reserve := requestWidth (by decide)

def ends86 : List ℕ := [2372, 2373, 2377]

theorem inside86 : Research6966.TerminalBanks.inside src86.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover86 : Cover (Triangular src86) 2377 2372 ends86 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src860 : Request := ⟨⟨⟨5725,7953,1750,153441⟩,5692888494899200,111115710437454⟩,65,3,1,386081,20⟩

theorem rank860 : P3_7_1.BankOK src860.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5725_7953_1750 153441


def ends860 : List ℕ := [2372, 2373, 2377]




theorem cover860 : Cover (Triangular src860) 2377 2372 ends860 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src861 : Request := ⟨⟨⟨6908,9626,2077,889811⟩,9874987794825216,234809190715807⟩,110,3,1,386081,20⟩

theorem rank861 : P3_7_1.BankOK src861.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6908_9626_2077 889811


def ends861 : List ℕ := [2372, 2373, 2377]




theorem cover861 : Cover (Triangular src861) 2377 2372 ends861 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src862 : Request := ⟨⟨⟨10042,13953,3026,235514⟩,30379594832936960,1040421890790919⟩,110,3,1,385787,20⟩

theorem rank862 : P3_7_1.BankOK src862.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10042_13953_3026 235514







def src863 : Request := ⟨⟨⟨992,1379,301,17311⟩,29567671336960,100313940775⟩,0,3,1,385787,21⟩

theorem rank863 : P3_7_1.BankOK src863.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 17311








def src864 : Request := ⟨⟨⟨998,1387,301,19638⟩,29969050501120,102197851203⟩,1,3,1,385787,21⟩

theorem rank864 : P3_7_1.BankOK src864.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_998_1387_301 19638








def src865 : Request := ⟨⟨⟨992,1379,301,21928⟩,29567671336960,100313940775⟩,2,3,1,385787,21⟩

theorem rank865 : P3_7_1.BankOK src865.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 21928








def src866 : Request := ⟨⟨⟨1203,1674,368,22261⟩,53014143959040,218807905514⟩,3,3,1,385787,21⟩

theorem rank866 : P3_7_1.BankOK src866.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1203_1674_368 22261








def src867 : Request := ⟨⟨⟨1182,1642,361,24611⟩,50228757790720,202585533550⟩,4,3,1,385787,21⟩

theorem rank867 : P3_7_1.BankOK src867.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1182_1642_361 24611








def src868 : Request := ⟨⟨⟨1457,2023,445,32147⟩,94006840655872,466511127281⟩,8,3,1,386081,21⟩

theorem rank868 : P3_7_1.BankOK src868.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1457_2023_445 32147


def ends868 : List ℕ := [2372, 2373, 2377]





theorem cover868 : Cover (Triangular src868) 2377 2372 ends868 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src869 : Request := ⟨⟨⟨2612,3628,801,55467⟩,542517217198080,4830581955242⟩,22,3,1,385787,21⟩

theorem rank869 : P3_7_1.BankOK src869.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_801 55467

theorem width869 : Lower6960.HelperSource.WidthGuard src869.bank 179701 2372 src869.reserve := requestWidth (by decide)

def ends869 : List ℕ := [2372, 2373, 2377]

theorem inside869 : Research6966.TerminalBanks.inside src869.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover869 : Cover (Triangular src869) 2377 2372 ends869 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src87 : Request := ⟨⟨⟨2814,3903,882,31059⟩,689601573814272,6587245977411⟩,115,2,1,257191,65⟩

theorem rank87 : P3_7_1.BankOK src87.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2814_3903_882 31059

theorem width87 : Lower6960.HelperSource.WidthGuard src87.bank 179701 2372 src87.reserve := requestWidth (by decide)

def ends87 : List ℕ := [2372, 2373, 2377]

theorem inside87 : Research6966.TerminalBanks.inside src87.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover87 : Cover (Triangular src87) 2377 2372 ends87 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src870 : Request := ⟨⟨⟨2612,3628,798,66247⟩,540973467959296,4816500515660⟩,25,3,1,386081,21⟩

theorem rank870 : P3_7_1.BankOK src870.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_798 66247

theorem width870 : Lower6960.HelperSource.WidthGuard src870.bank 179701 2372 src870.reserve := requestWidth (by decide)

def ends870 : List ℕ := [2372, 2373, 2377]

theorem inside870 : Research6966.TerminalBanks.inside src870.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover870 : Cover (Triangular src870) 2377 2372 ends870 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src871 : Request := ⟨⟨⟨2425,3369,737,489842⟩,431245138329600,3566970195593⟩,33,3,1,385787,21⟩

theorem rank871 : P3_7_1.BankOK src871.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2425_3369_737 489842

theorem width871 : Lower6960.HelperSource.WidthGuard src871.bank 179701 2372 src871.reserve := requestWidth (by decide)

def ends871 : List ℕ := [2372, 2373, 2377]

theorem inside871 : Research6966.TerminalBanks.inside src871.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover871 : Cover (Triangular src871) 2377 2372 ends871 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src872 : Request := ⟨⟨⟨5725,7953,1750,135744⟩,5692888494899200,111115710437454⟩,65,3,1,386081,21⟩

theorem rank872 : P3_7_1.BankOK src872.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5725_7953_1750 135744


def ends872 : List ℕ := [2372, 2373, 2377]




theorem cover872 : Cover (Triangular src872) 2377 2372 ends872 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src873 : Request := ⟨⟨⟨6919,9626,2085,716382⟩,9939282828984320,235514775615310⟩,110,3,1,386081,21⟩

theorem rank873 : P3_7_1.BankOK src873.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6919_9626_2085 716382


def ends873 : List ℕ := [2372, 2373, 2377]




theorem cover873 : Cover (Triangular src873) 2377 2372 ends873 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src874 : Request := ⟨⟨⟨10029,13935,3026,210316⟩,30291674730856448,1036107350026597⟩,110,3,1,385787,21⟩

theorem rank874 : P3_7_1.BankOK src874.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10029_13935_3026 210316







def src875 : Request := ⟨⟨⟨8473,11810,2547,6207588⟩,18216515147923456,531735451845147⟩,145,3,1,386081,21⟩

theorem rank875 : P3_7_1.BankOK src875.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8473_11810_2547 6207588


def ends875 : List ℕ := [2372, 2373, 2377]




theorem cover875 : Cover (Triangular src875) 2377 2372 ends875 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src876 : Request := ⟨⟨⟨826,1151,248,17590⟩,16949640429568,48256472894⟩,0,3,1,385787,22⟩

theorem rank876 : P3_7_1.BankOK src876.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_248 17590








def src877 : Request := ⟨⟨⟨992,1379,301,17294⟩,29567671336960,100313940775⟩,1,3,1,385787,22⟩

theorem rank877 : P3_7_1.BankOK src877.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 17294








def src878 : Request := ⟨⟨⟨992,1379,301,19485⟩,29567671336960,100313940775⟩,2,3,1,385787,22⟩

theorem rank878 : P3_7_1.BankOK src878.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 19485








def src879 : Request := ⟨⟨⟨1205,1673,368,19784⟩,53211572207616,218387554859⟩,3,3,1,385787,22⟩

theorem rank879 : P3_7_1.BankOK src879.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1205_1673_368 19784








def src88 : Request := ⟨⟨⟨2800,3902,834,40111⟩,653560508579840,6301295063987⟩,150,2,1,257191,97⟩

theorem rank88 : P3_7_1.BankOK src88.bank := by
  simpa only [src88, _root_.Research6969.TerminalAuxBanks.bank61] using _root_.Research6969.PackedRanks.TerminalRanks60To63.rank61 40111

theorem width88 : Lower6960.HelperSource.WidthGuard src88.bank 179701 2372 src88.reserve := requestWidth (by decide)

def ends88 : List ℕ := [2372, 2377]

theorem inside88 : Research6966.TerminalBanks.inside src88.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover88 : Cover (Triangular src88) 2377 2372 ends88 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src880 : Request := ⟨⟨⟨1201,1674,368,22261⟩,52817102635008,218807905514⟩,4,3,1,385787,22⟩

theorem rank880 : P3_7_1.BankOK src880.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1674_368 22261








def src881 : Request := ⟨⟨⟨1457,2023,445,28439⟩,94006840655872,466511127281⟩,8,3,1,386081,22⟩

theorem rank881 : P3_7_1.BankOK src881.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1457_2023_445 28439


def ends881 : List ℕ := [2372, 2373, 2377]





theorem cover881 : Cover (Triangular src881) 2377 2372 ends881 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src882 : Request := ⟨⟨⟨2613,3628,801,51641⟩,542982372065280,4830581955242⟩,23,3,1,385787,22⟩

theorem rank882 : P3_7_1.BankOK src882.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2613_3628_801 51641

theorem width882 : Lower6960.HelperSource.WidthGuard src882.bank 179701 2372 src882.reserve := requestWidth (by decide)

def ends882 : List ℕ := [2372, 2373, 2377]

theorem inside882 : Research6966.TerminalBanks.inside src882.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover882 : Cover (Triangular src882) 2377 2372 ends882 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources56

section Pack_R6970Height2313CommonSources57

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src883 : Request := ⟨⟨⟨2612,3628,798,58059⟩,540973467959296,4816500515660⟩,25,3,1,386081,22⟩

theorem rank883 : P3_7_1.BankOK src883.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2612_3628_798 58059


def ends883 : List ℕ := [2372, 2373, 2377]





theorem cover883 : Cover (Triangular src883) 2377 2372 ends883 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src884 : Request := ⟨⟨⟨2425,3369,737,393077⟩,431245138329600,3566970195593⟩,33,3,1,385787,22⟩

theorem rank884 : P3_7_1.BankOK src884.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2425_3369_737 393077

theorem width884 : Lower6960.HelperSource.WidthGuard src884.bank 179701 2372 src884.reserve := requestWidth (by decide)

def ends884 : List ℕ := [2372, 2373, 2377]

theorem inside884 : Research6966.TerminalBanks.inside src884.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover884 : Cover (Triangular src884) 2377 2372 ends884 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src885 : Request := ⟨⟨⟨5726,7953,1750,119540⟩,5695115172511744,111115710437454⟩,65,3,1,386081,22⟩

theorem rank885 : P3_7_1.BankOK src885.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5726_7953_1750 119540


def ends885 : List ℕ := [2372, 2373, 2377]




theorem cover885 : Cover (Triangular src885) 2377 2372 ends885 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src886 : Request := ⟨⟨⟨6914,9626,2077,634919⟩,9894183174930432,234809190715807⟩,110,3,1,386081,22⟩

theorem rank886 : P3_7_1.BankOK src886.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6914_9626_2077 634919


def ends886 : List ℕ := [2372, 2373, 2377]




theorem cover886 : Cover (Triangular src886) 2377 2372 ends886 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src887 : Request := ⟨⟨⟨10004,13937,3026,189808⟩,30122974528667648,1036586141451239⟩,110,3,1,385787,22⟩

theorem rank887 : P3_7_1.BankOK src887.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10004_13937_3026 189808







def src888 : Request := ⟨⟨⟨8473,11810,2547,5073467⟩,18216515147923456,531735451845147⟩,145,3,1,386081,22⟩

theorem rank888 : P3_7_1.BankOK src888.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8473_11810_2547 5073467


def ends888 : List ℕ := [2372, 2373, 2377]




theorem cover888 : Cover (Triangular src888) 2377 2372 ends888 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src889 : Request := ⟨⟨⟨1004,1395,307,13899⟩,30831793405952,105715278267⟩,0,3,1,385787,23⟩

theorem rank889 : P3_7_1.BankOK src889.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_307 13899








def src89 : Request := ⟨⟨⟨2765,3838,854,31356⟩,646979899883520,6085966034562⟩,150,2,1,257191,97⟩

theorem rank89 : P3_7_1.BankOK src89.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2765_3838_854 31356

theorem width89 : Lower6960.HelperSource.WidthGuard src89.bank 179701 2372 src89.reserve := requestWidth (by decide)

def ends89 : List ℕ := [2372, 2373, 2377]

theorem inside89 : Research6966.TerminalBanks.inside src89.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover89 : Cover (Triangular src89) 2377 2372 ends89 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src890 : Request := ⟨⟨⟨1000,1395,307,15636⟩,30557599170560,105715278267⟩,1,3,1,385787,23⟩

theorem rank890 : P3_7_1.BankOK src890.bank := by
  simpa only [src890, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 15636








def src891 : Request := ⟨⟨⟨992,1379,301,17295⟩,29567671336960,100313940775⟩,2,3,1,385787,23⟩

theorem rank891 : P3_7_1.BankOK src891.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 17295








def src892 : Request := ⟨⟨⟨1201,1674,368,19788⟩,52817102635008,218807905514⟩,4,3,1,385787,23⟩

theorem rank892 : P3_7_1.BankOK src892.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1201_1674_368 19788








def src893 : Request := ⟨⟨⟨1451,2015,445,25039⟩,93142595928064,460599143061⟩,8,3,1,385787,23⟩

theorem rank893 : P3_7_1.BankOK src893.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1451_2015_445 25039








def src894 : Request := ⟨⟨⟨2110,2930,645,47118⟩,285416220262400,2051392203643⟩,20,3,1,386081,23⟩

theorem rank894 : P3_7_1.BankOK src894.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2110_2930_645 47118


def ends894 : List ℕ := [2372, 2373, 2377]





theorem cover894 : Cover (Triangular src894) 2377 2372 ends894 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src896 : Request := ⟨⟨⟨2924,4062,893,59131⟩,758553969950720,7563813743010⟩,30,3,1,386081,23⟩

theorem rank896 : P3_7_1.BankOK src896.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2924_4062_893 59131

theorem width896 : Lower6960.HelperSource.WidthGuard src896.bank 179701 2372 src896.reserve := requestWidth (by decide)

def ends896 : List ℕ := [2372, 2373, 2377]

theorem inside896 : Research6966.TerminalBanks.inside src896.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover896 : Cover (Triangular src896) 2377 2372 ends896 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src898 : Request := ⟨⟨⟨2754,3842,830,369020⟩,627492187013120,5972384579105⟩,39,3,1,386081,23⟩

theorem rank898 : P3_7_1.BankOK src898.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2754_3842_830 369020

theorem width898 : Lower6960.HelperSource.WidthGuard src898.bank 179701 2372 src898.reserve := requestWidth (by decide)

def ends898 : List ℕ := [2372, 2373, 2377]

theorem inside898 : Research6966.TerminalBanks.inside src898.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover898 : Cover (Triangular src898) 2377 2372 ends898 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src899 : Request := ⟨⟨⟨4800,6665,1474,81237⟩,3367547627110400,55035799050931⟩,50,3,1,385787,23⟩

theorem rank899 : P3_7_1.BankOK src899.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4800_6665_1474 81237







def src9 : Request := ⟨⟨⟨2800,3902,854,35655⟩,665461916958720,6418829718882⟩,150,1,1,128595,97⟩

theorem rank9 : P3_7_1.BankOK src9.bank := by
  simpa only [src9, _root_.Research6969.TerminalAuxBanks.bank62] using _root_.Research6969.PackedRanks.TerminalRanks60To63.rank62 35655

theorem width9 : Lower6960.HelperSource.WidthGuard src9.bank 179701 2372 src9.reserve := requestWidth (by decide)

def ends9 : List ℕ := [2377]

theorem inside9 : Research6966.TerminalBanks.inside src9.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)


theorem cover9 : Cover (Triangular src9) 2377 2372 ends9 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src90 : Request := ⟨⟨⟨2307,3204,702,34830⟩,371690023944192,2921790084349⟩,149,2,1,257191,129⟩

theorem rank90 : P3_7_1.BankOK src90.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3204_702 34830

theorem width90 : Lower6960.HelperSource.WidthGuard src90.bank 179701 2372 src90.reserve := requestWidth (by decide)

def ends90 : List ℕ := [2372, 2373, 2377]

theorem inside90 : Research6966.TerminalBanks.inside src90.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover90 : Cover (Triangular src90) 2377 2372 ends90 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src900 : Request := ⟨⟨⟨4821,6697,1474,140698⟩,3400628142080000,55891290082931⟩,65,3,1,386081,23⟩

theorem rank900 : P3_7_1.BankOK src900.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4821_6697_1474 140698


def ends900 : List ℕ := [2372, 2373, 2377]




theorem cover900 : Cover (Triangular src900) 2377 2372 ends900 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src901 : Request := ⟨⟨⟨6874,9562,2077,507253⟩,9766584394186752,229821110674495⟩,110,3,1,386081,23⟩

theorem rank901 : P3_7_1.BankOK src901.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6874_9562_2077 507253


def ends901 : List ℕ := [2372, 2373, 2377]




theorem cover901 : Cover (Triangular src901) 2377 2372 ends901 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src902 : Request := ⟨⟨⟨10005,13953,3070,164837⟩,30462458838384640,1052197377228338⟩,110,3,1,385787,23⟩

theorem rank902 : P3_7_1.BankOK src902.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10005_13953_3070 164837







def src903 : Request := ⟨⟨⟨8473,11810,2547,3948839⟩,18216515147923456,531735451845147⟩,145,3,1,386081,23⟩

theorem rank903 : P3_7_1.BankOK src903.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8473_11810_2547 3948839


def ends903 : List ℕ := [2372, 2373, 2377]




theorem cover903 : Cover (Triangular src903) 2377 2372 ends903 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src904 : Request := ⟨⟨⟨827,1151,248,13899⟩,16995527950336,48256472894⟩,0,3,1,385787,24⟩

theorem rank904 : P3_7_1.BankOK src904.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_827_1151_248 13899








def src905 : Request := ⟨⟨⟨1001,1395,307,13899⟩,30626026618880,105715278267⟩,1,3,1,385787,24⟩

theorem rank905 : P3_7_1.BankOK src905.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1001_1395_307 13899








def src906 : Request := ⟨⟨⟨992,1379,301,15382⟩,29567671336960,100313940775⟩,2,3,1,385787,24⟩

theorem rank906 : P3_7_1.BankOK src906.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_992_1379_301 15382








def src907 : Request := ⟨⟨⟨1202,1674,368,17590⟩,52915574931456,218807905514⟩,4,3,1,385787,24⟩

theorem rank907 : P3_7_1.BankOK src907.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1202_1674_368 17590








def src908 : Request := ⟨⟨⟨1455,2021,445,22252⟩,93718291415040,465028319332⟩,8,3,1,385787,24⟩

theorem rank908 : P3_7_1.BankOK src908.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1455_2021_445 22252








def src909 : Request := ⟨⟨⟨2110,2930,646,40422⟩,285752121360384,2053865446192⟩,20,3,1,385787,24⟩

theorem rank909 : P3_7_1.BankOK src909.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2110_2930_646 40422








def src91 : Request := ⟨⟨⟨2307,3204,702,34830⟩,371690023944192,2921790084349⟩,149,2,1,257191,129⟩

theorem rank91 : P3_7_1.BankOK src91.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2307_3204_702 34830

theorem width91 : Lower6960.HelperSource.WidthGuard src91.bank 179701 2372 src91.reserve := requestWidth (by decide)

def ends91 : List ℕ := [2372, 2373, 2377]

theorem inside91 : Research6966.TerminalBanks.inside src91.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover91 : Cover (Triangular src91) 2377 2372 ends91 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources57
