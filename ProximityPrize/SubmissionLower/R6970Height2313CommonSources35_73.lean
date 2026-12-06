import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.R6970PhysicalRequestCompact_73
import ProximityPrize.SubmissionLower.Bundle6970_260481f54d2fe368_73
import ProximityPrize.SubmissionLower.Bundle6970_fa0707633ba569a9_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks27_73
import ProximityPrize.SubmissionLower.Bundle6970_c51a423b59d0dd6b_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks54_73
import ProximityPrize.SubmissionLower.Bundle6970_fa78e5af1890b063_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks61_73
import ProximityPrize.SubmissionLower.Bundle6970_ceea66e6500ee0de_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks79_73
import ProximityPrize.SubmissionLower.Z6969Pack0559_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Z6969FastCeil_73

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src249 : Request := ⟨⟨⟨1005,1396,314,12336⟩,31432118108160,107828145918⟩,10,2,1,304667,35⟩

theorem rank249 : P3_7_1.BankOK src249.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1005_1396_314 12336


def ends249 : List ℕ := [2372, 2373, 2377]





theorem cover249 : Cover (Triangular src249) 2377 2372 ends249 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src25 : Request := ⟨⟨⟨3005,4178,900,111545⟩,811180468469760,8331876423452⟩,4,2,1,257191,21⟩

theorem rank25 : P3_7_1.BankOK src25.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3005_4178_900 111545

theorem width25 : Lower6960.HelperSource.WidthGuard src25.bank 179701 2372 src25.reserve := requestWidth (by decide)

def ends25 : List ℕ := [2372, 2373, 2377]

theorem inside25 : Research6966.TerminalBanks.inside src25.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover25 : Cover (Triangular src25) 2377 2372 ends25 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src250 : Request := ⟨⟨⟨1454,2023,457,13899⟩,95477886615552,476245648464⟩,16,2,1,304667,35⟩

theorem rank250 : P3_7_1.BankOK src250.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2023_457 13899


def ends250 : List ℕ := [2372, 2373, 2377]





theorem cover250 : Cover (Triangular src250) 2377 2372 ends250 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src251 : Request := ⟨⟨⟨2109,2929,649,25526⟩,286454303948800,2059012982891⟩,32,2,1,304667,35⟩

theorem rank251 : P3_7_1.BankOK src251.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2109_2929_649 25526


def ends251 : List ℕ := [2372, 2373, 2377]





theorem cover251 : Cover (Triangular src251) 2377 2372 ends251 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src252 : Request := ⟨⟨⟨3965,5510,1244,40111⟩,1929631496929280,26129827888718⟩,65,2,1,304667,35⟩

theorem rank252 : P3_7_1.BankOK src252.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3965_5510_1244 40111


def ends252 : List ℕ := [2372, 2373, 2377]




theorem cover252 : Cover (Triangular src252) 2377 2372 ends252 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src253 : Request := ⟨⟨⟨10047,13966,3086,118489⟩,30871306119413760,1059638678388221⟩,190,2,1,304667,35⟩

theorem rank253 : P3_7_1.BankOK src253.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_10047_13966_3086 118489


def ends253 : List ℕ := [2372, 2373, 2377]




theorem cover253 : Cover (Triangular src253) 2377 2372 ends253 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src254 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,0,2,1,304871,34⟩

theorem rank254 : P3_7_1.BankOK src254.bank := by
  simpa only [src254, _root_.Research6969.TransitionBanks.bank156] using _root_.Research6969.TransitionBanks.rank156 6858


def ends254 : List ℕ := [2372, 2377]




theorem cover254 : Cover (Triangular src254) 2377 2372 ends254 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src255 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,1,2,1,304871,34⟩

theorem rank255 : P3_7_1.BankOK src255.bank := by
  simpa only [src255, _root_.Research6969.TransitionBanks.bank196] using _root_.Research6969.TransitionBanks.rank196 6858


def ends255 : List ℕ := [2372, 2377]




theorem cover255 : Cover (Triangular src255) 2377 2372 ends255 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src256 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,2,2,1,304871,34⟩

theorem rank256 : P3_7_1.BankOK src256.bank := by
  simpa only [src256, _root_.Research6969.TransitionBanks.bank193] using _root_.Research6969.TransitionBanks.rank193 7715


def ends256 : List ℕ := [2372, 2377]




theorem cover256 : Cover (Triangular src256) 2377 2372 ends256 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src257 : Request := ⟨⟨⟨823,1143,253,7685⟩,17068623134720,47923151213⟩,3,2,1,304871,34⟩

theorem rank257 : P3_7_1.BankOK src257.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_823_1143_253 7685


def ends257 : List ℕ := [2372, 2373, 2377]





theorem cover257 : Cover (Triangular src257) 2377 2372 ends257 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src258 : Request := ⟨⟨⟨826,1151,253,8679⟩,17208151113728,49010625289⟩,4,2,1,304871,34⟩

theorem rank258 : P3_7_1.BankOK src258.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_253 8679


def ends258 : List ℕ := [2373, 2377]




theorem cover258 : Cover (Triangular src258) 2377 2372 ends258 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src259 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,6,2,1,304871,34⟩

theorem rank259 : P3_7_1.BankOK src259.bank := by
  simpa only [src259, _root_.Research6969.TransitionBanks.bank222] using _root_.Research6969.TransitionBanks.rank222 9763


def ends259 : List ℕ := [2372, 2377]




theorem cover259 : Cover (Triangular src259) 2377 2372 ends259 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src26 : Request := ⟨⟨⟨3003,4184,900,257884⟩,809973764849664,8370437628682⟩,7,2,1,257387,21⟩

theorem rank26 : P3_7_1.BankOK src26.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3003_4184_900 257884

theorem width26 : Lower6960.HelperSource.WidthGuard src26.bank 179701 2372 src26.reserve := requestWidth (by decide)

def ends26 : List ℕ := [2372, 2373, 2377]

theorem inside26 : Research6966.TerminalBanks.inside src26.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover26 : Cover (Triangular src26) 2377 2372 ends26 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src260 : Request := ⟨⟨⟨1004,1395,309,11062⟩,30983809925120,106249418544⟩,8,2,1,304871,34⟩

theorem rank260 : P3_7_1.BankOK src260.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1004_1395_309 11062


def ends260 : List ℕ := [2372, 2373, 2377]





theorem cover260 : Cover (Triangular src260) 2377 2372 ends260 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src261 : Request := ⟨⟨⟨1434,1991,445,15603⟩,90716759654400,443169438977⟩,16,2,1,304871,34⟩

theorem rank261 : P3_7_1.BankOK src261.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1434_1991_445 15603


def ends261 : List ℕ := [2372, 2373, 2377]





theorem cover261 : Cover (Triangular src261) 2377 2372 ends261 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src262 : Request := ⟨⟨⟨2110,2930,662,19812⟩,291097768099840,2093261903519⟩,25,2,1,304871,34⟩

theorem rank262 : P3_7_1.BankOK src262.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2110_2930_662 19812


def ends262 : List ℕ := [2372, 2373, 2377]





theorem cover262 : Cover (Triangular src262) 2377 2372 ends262 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src263 : Request := ⟨⟨⟨3204,4464,982,40111⟩,1000562368970752,11036007960531⟩,50,2,1,304871,34⟩

theorem rank263 : P3_7_1.BankOK src263.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3204_4464_982 40111


def ends263 : List ℕ := [2372, 2373, 2377]




theorem cover263 : Cover (Triangular src263) 2377 2372 ends263 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src264 : Request := ⟨⟨⟨8341,11579,2615,92288⟩,17942656501940224,509301798386539⟩,145,2,1,304871,34⟩

theorem rank264 : P3_7_1.BankOK src264.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8341_11579_2615 92288


def ends264 : List ℕ := [2372, 2373, 2377]




theorem cover264 : Cover (Triangular src264) 2377 2372 ends264 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src265 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,0,2,1,305069,33⟩

theorem rank265 : P3_7_1.BankOK src265.bank := by
  simpa only [src265, _root_.Research6969.TransitionBanks.bank196] using _root_.Research6969.TransitionBanks.rank196 6858


def ends265 : List ℕ := [2377]



theorem cover265 : Cover (Triangular src265) 2377 2372 ends265 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src266 : Request := ⟨⟨⟨690,963,212,7715⟩,10065769922560,24078187611⟩,1,2,1,305069,33⟩

theorem rank266 : P3_7_1.BankOK src266.bank := by
  simpa only [src266, _root_.Research6969.TransitionBanks.bank196] using _root_.Research6969.TransitionBanks.rank196 7715


def ends266 : List ℕ := [2372, 2377]




theorem cover266 : Cover (Triangular src266) 2377 2372 ends266 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src267 : Request := ⟨⟨⟨693,962,214,8715⟩,10236333916160,24173060093⟩,2,2,1,305069,33⟩

theorem rank267 : P3_7_1.BankOK src267.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_214 8715


def ends267 : List ℕ := [2372, 2373, 2377]





theorem cover267 : Cover (Triangular src267) 2377 2372 ends267 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src268 : Request := ⟨⟨⟨826,1151,253,8679⟩,17208151113728,49010625289⟩,3,2,1,305069,33⟩

theorem rank268 : P3_7_1.BankOK src268.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_826_1151_253 8679


def ends268 : List ℕ := [2373, 2377]




theorem cover268 : Cover (Triangular src268) 2377 2372 ends268 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src269 : Request := ⟨⟨⟨825,1147,253,9709⟩,17161575202816,48464812563⟩,4,2,1,305069,33⟩

theorem rank269 : P3_7_1.BankOK src269.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_825_1147_253 9709


def ends269 : List ℕ := [2372, 2373, 2377]





theorem cover269 : Cover (Triangular src269) 2377 2372 ends269 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src27 : Request := ⟨⟨⟨3003,4184,900,306691⟩,809973764849664,8370437628682⟩,8,2,1,257387,22⟩

theorem rank27 : P3_7_1.BankOK src27.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3003_4184_900 306691

theorem width27 : Lower6960.HelperSource.WidthGuard src27.bank 179701 2372 src27.reserve := requestWidth (by decide)

def ends27 : List ℕ := [2372, 2373, 2377]

theorem inside27 : Research6966.TerminalBanks.inside src27.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover27 : Cover (Triangular src27) 2377 2372 ends27 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src270 : Request := ⟨⟨⟨1022,1422,313,13899⟩,32556399722496,114143855256⟩,8,2,1,305069,33⟩

theorem rank270 : P3_7_1.BankOK src270.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1022_1422_313 13899


def ends270 : List ℕ := [2372, 2373, 2377]





theorem cover270 : Cover (Triangular src270) 2377 2372 ends270 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src271 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,10,2,1,305069,33⟩

theorem rank271 : P3_7_1.BankOK src271.bank := by
  simpa only [src271, _root_.Research6969.TransitionBanks.bank228] using _root_.Research6969.TransitionBanks.rank228 13899


def ends271 : List ℕ := [2373, 2377]




theorem cover271 : Cover (Triangular src271) 2377 2372 ends271 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src272 : Request := ⟨⟨⟨1454,2023,448,19788⟩,94052072816640,468953040013⟩,16,2,1,305069,33⟩

theorem rank272 : P3_7_1.BankOK src272.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1454_2023_448 19788


def ends272 : List ℕ := [2372, 2373, 2377]





theorem cover272 : Cover (Triangular src272) 2377 2372 ends272 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src273 : Request := ⟨⟨⟨2087,2898,645,22336⟩,278496867254272,1980125251083⟩,25,2,1,305069,33⟩

theorem rank273 : P3_7_1.BankOK src273.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2087_2898_645 22336


def ends273 : List ℕ := [2372, 2373, 2377]





theorem cover273 : Cover (Triangular src273) 2377 2372 ends273 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src274 : Request := ⟨⟨⟨4800,6697,1474,50764⟩,3367547627110400,55891290082931⟩,65,2,1,305069,33⟩

theorem rank274 : P3_7_1.BankOK src274.bank := by
  simpa only [src274, _root_.Research6969.TransitionBanks.bank329] using _root_.Research6969.TransitionBanks.rank329 50764


def ends274 : List ℕ := [2377]


theorem cover274 : Cover (Triangular src274) 2377 2372 ends274 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src275 : Request := ⟨⟨⟨6900,9610,2118,81286⟩,9997036108906496,237141698561354⟩,110,2,1,305069,33⟩

theorem rank275 : P3_7_1.BankOK src275.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6900_9610_2118 81286


def ends275 : List ℕ := [2372, 2373, 2377]




theorem cover275 : Cover (Triangular src275) 2377 2372 ends275 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src276 : Request := ⟨⟨⟨2348,3273,737,35655⟩,401176361435136,3249894771545⟩,32,2,1,305224,33⟩

theorem rank276 : P3_7_1.BankOK src276.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2348_3273_737 35655

theorem width276 : Lower6960.HelperSource.WidthGuard src276.bank 179701 2372 src276.reserve := requestWidth (by decide)

def ends276 : List ℕ := [2372, 2373, 2377]

theorem inside276 : Research6966.TerminalBanks.inside src276.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover276 : Cover (Triangular src276) 2377 2372 ends276 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src277 : Request := ⟨⟨⟨2567,3563,793,26345⟩,517850014416896,4521960393814⟩,32,2,1,305224,33⟩

theorem rank277 : P3_7_1.BankOK src277.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2567_3563_793 26345

theorem width277 : Lower6960.HelperSource.WidthGuard src277.bank 179701 2372 src277.reserve := requestWidth (by decide)

def ends277 : List ℕ := [2372, 2373, 2377]

theorem inside277 : Research6966.TerminalBanks.inside src277.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover277 : Cover (Triangular src277) 2377 2372 ends277 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
