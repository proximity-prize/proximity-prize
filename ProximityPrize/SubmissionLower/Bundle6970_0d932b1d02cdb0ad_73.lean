import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.R6970PhysicalRequestCompact_73
import ProximityPrize.SubmissionLower.Bundle6970_260481f54d2fe368_73
import ProximityPrize.SubmissionLower.Bundle6970_fa0707633ba569a9_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks31_73
import ProximityPrize.SubmissionLower.Bundle6970_c51a423b59d0dd6b_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks47_73
import ProximityPrize.SubmissionLower.Bundle6970_6ed322075960e0ab_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks67_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks73_73
import ProximityPrize.SubmissionLower.Z6969Pack0558_73
import ProximityPrize.SubmissionLower.Z6969Pack0559_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Z6969FastCeil_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks41_73
import ProximityPrize.SubmissionLower.Bundle6970_fa78e5af1890b063_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonRanks63_73

section Pack_R6970Height2313CommonSources18

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src1434 : Request := ⟨⟨⟨1438,2006,436,56688⟩,89880792924160,446854153866⟩,32,5,1,642979,1⟩

theorem rank1434 : P3_7_1.BankOK src1434.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1438_2006_436 56688


def ends1434 : List ℕ := [2372, 2373, 2377]





theorem cover1434 : Cover (Triangular src1434) 2377 2372 ends1434 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1435 : Request := ⟨⟨⟨2100,2913,645,57075⟩,282396798484480,2013318131288⟩,40,5,1,642979,1⟩

theorem rank1435 : P3_7_1.BankOK src1435.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2100_2913_645 57075


def ends1435 : List ℕ := [2372, 2373, 2377]





theorem cover1435 : Cover (Triangular src1435) 2377 2372 ends1435 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1436 : Request := ⟨⟨⟨2301,3194,710,63926⟩,372721737007104,2918134856643⟩,46,5,1,642979,1⟩

theorem rank1436 : P3_7_1.BankOK src1436.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2301_3194_710 63926

theorem width1436 : Lower6960.HelperSource.WidthGuard src1436.bank 179701 2372 src1436.reserve := requestWidth (by decide)

def ends1436 : List ℕ := [2372, 2373, 2377]

theorem inside1436 : Research6966.TerminalBanks.inside src1436.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1436 : Cover (Triangular src1436) 2377 2372 ends1436 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1438 : Request := ⟨⟨⟨8300,11569,2514,235440⟩,17222821613404160,492553799321867⟩,190,5,1,642979,1⟩

theorem rank1438 : P3_7_1.BankOK src1438.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_8300_11569_2514 235440


def ends1438 : List ℕ := [2372, 2373, 2377]




theorem cover1438 : Cover (Triangular src1438) 2377 2372 ends1438 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1439 : Request := ⟨⟨⟨395,550,120,12206⟩,1881913425920,2560837984⟩,0,5,1,642979,2⟩

theorem rank1439 : P3_7_1.BankOK src1439.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_395_550_120 12206


def ends1439 : List ℕ := [2372, 2373, 2377]





theorem cover1439 : Cover (Triangular src1439) 2377 2372 ends1439 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src144 : Request := ⟨⟨⟨2913,4044,900,31222⟩,756649935765504,7501830777122⟩,65,2,1,295237,41⟩

theorem rank144 : P3_7_1.BankOK src144.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2913_4044_900 31222

theorem width144 : Lower6960.HelperSource.WidthGuard src144.bank 179701 2372 src144.reserve := requestWidth (by decide)

def ends144 : List ℕ := [2372, 2373, 2377]

theorem inside144 : Research6966.TerminalBanks.inside src144.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover144 : Cover (Triangular src144) 2377 2372 ends144 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1440 : Request := ⟨⟨⟨401,558,123,13899⟩,1982954733568,2734096379⟩,1,5,1,642979,2⟩

theorem rank1440 : P3_7_1.BankOK src1440.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_401_558_123 13899


def ends1440 : List ℕ := [2372, 2373, 2377]





theorem cover1440 : Cover (Triangular src1440) 2377 2372 ends1440 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1441 : Request := ⟨⟨⟨556,773,169,13817⟩,5232427008000,9964025195⟩,2,5,1,642979,2⟩

theorem rank1441 : P3_7_1.BankOK src1441.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_556_773_169 13817


def ends1441 : List ℕ := [2372, 2373, 2377]





theorem cover1441 : Cover (Triangular src1441) 2377 2372 ends1441 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1442 : Request := ⟨⟨⟨560,781,169,15636⟩,5316921262080,10299257375⟩,3,5,1,642979,2⟩

theorem rank1442 : P3_7_1.BankOK src1442.bank := by
  simpa only [src1442, _root_.Research6969.TransitionBanks.bank155] using _root_.Research6969.TransitionBanks.rank155 15636


def ends1442 : List ℕ := [2372, 2377]




theorem cover1442 : Cover (Triangular src1442) 2377 2372 ends1442 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1443 : Request := ⟨⟨⟨560,781,169,17590⟩,5316921262080,10299257375⟩,4,5,1,642979,2⟩

theorem rank1443 : P3_7_1.BankOK src1443.bank := by
  simpa only [src1443, _root_.Research6969.TransitionBanks.bank155] using _root_.Research6969.TransitionBanks.rank155 17590


def ends1443 : List ℕ := [2377]



theorem cover1443 : Cover (Triangular src1443) 2377 2372 ends1443 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1444 : Request := ⟨⟨⟨690,961,208,22257⟩,9921631092736,23566853761⟩,8,5,1,642979,2⟩

theorem rank1444 : P3_7_1.BankOK src1444.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_690_961_208 22257


def ends1444 : List ℕ := [2372, 2373, 2377]





theorem cover1444 : Cover (Triangular src1444) 2377 2372 ends1444 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1445 : Request := ⟨⟨⟨993,1379,307,22308⟩,30080867762176,101862721867⟩,10,5,1,642979,2⟩

theorem rank1445 : P3_7_1.BankOK src1445.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_993_1379_307 22308


def ends1445 : List ℕ := [2372, 2373, 2377]





theorem cover1445 : Cover (Triangular src1445) 2377 2372 ends1445 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1446 : Request := ⟨⟨⟨1450,2022,445,40111⟩,92998964346880,465769321795⟩,25,5,1,642979,2⟩

theorem rank1446 : P3_7_1.BankOK src1446.bank := by
  simpa only [src1446, _root_.Research6969.TransitionBanks.bank233] using _root_.Research6969.TransitionBanks.rank233 40111


def ends1446 : List ℕ := [2372, 2377]




theorem cover1446 : Cover (Triangular src1446) 2377 2372 ends1446 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1447 : Request := ⟨⟨⟨2100,2929,645,57109⟩,282396798484480,2049139102608⟩,40,5,1,642979,2⟩

theorem rank1447 : P3_7_1.BankOK src1447.bank := by
  simpa only [src1447, _root_.Research6969.TransitionBanks.bank249] using _root_.Research6969.TransitionBanks.rank249 57109


def ends1447 : List ℕ := [2372, 2377]




theorem cover1447 : Cover (Triangular src1447) 2377 2372 ends1447 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1448 : Request := ⟨⟨⟨2301,3194,710,62261⟩,372721737007104,2918134856643⟩,46,5,1,642979,2⟩

theorem rank1448 : P3_7_1.BankOK src1448.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2301_3194_710 62261

theorem width1448 : Lower6960.HelperSource.WidthGuard src1448.bank 179701 2372 src1448.reserve := requestWidth (by decide)

def ends1448 : List ℕ := [2372, 2373, 2377]

theorem inside1448 : Research6966.TerminalBanks.inside src1448.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1448 : Cover (Triangular src1448) 2377 2372 ends1448 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1449 : Request := ⟨⟨⟨2100,2928,645,146522⟩,282396798484480,2046887686018⟩,65,5,1,642979,2⟩

theorem rank1449 : P3_7_1.BankOK src1449.bank := by
  simpa only [src1449, _root_.Research6969.TransitionBanks.bank247] using _root_.Research6969.TransitionBanks.rank247 146522


def ends1449 : List ℕ := [2372, 2377]




theorem cover1449 : Cover (Triangular src1449) 2377 2372 ends1449 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src145 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,2,1,295957,41⟩

theorem rank145 : P3_7_1.BankOK src145.bank := by
  simpa only [src145, _root_.Research6969.TransitionBanks.bank134] using _root_.Research6969.TransitionBanks.rank134 4817


def ends145 : List ℕ := [2372, 2377]




theorem cover145 : Cover (Triangular src145) 2377 2372 ends145 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)









def src1451 : Request := ⟨⟨⟨5726,7943,1758,131503⟩,5714887980351488,111059997495708⟩,110,5,1,642979,2⟩

theorem rank1451 : P3_7_1.BankOK src1451.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_5726_7943_1758 131503


def ends1451 : List ℕ := [2372, 2373, 2377]




theorem cover1451 : Cover (Triangular src1451) 2377 2372 ends1451 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1452 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,0,5,1,642979,4⟩

theorem rank1452 : P3_7_1.BankOK src1452.bank := by
  simpa only [src1452, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 10983







def src1453 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,1,5,1,642979,4⟩

theorem rank1453 : P3_7_1.BankOK src1453.bank := by
  simpa only [src1453, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 12355






def src1454 : Request := ⟨⟨⟨470,655,144,13899⟩,3184589537280,5168862572⟩,2,5,1,642979,4⟩

theorem rank1454 : P3_7_1.BankOK src1454.bank := by
  simpa only [src1454, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 13899






def src1455 : Request := ⟨⟨⟨470,655,144,15636⟩,3184589537280,5168862572⟩,3,5,1,642979,4⟩

theorem rank1455 : P3_7_1.BankOK src1455.bank := by
  simpa only [src1455, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 15636








def src1456 : Request := ⟨⟨⟨471,655,144,17990⟩,3199755878400,5168862572⟩,4,5,1,643469,4⟩

theorem rank1456 : P3_7_1.BankOK src1456.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_471_655_144 17990


def ends1456 : List ℕ := [2372, 2373, 2377]





theorem cover1456 : Cover (Triangular src1456) 2377 2372 ends1456 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1457 : Request := ⟨⟨⟨693,962,214,19959⟩,10236333916160,24173060093⟩,8,5,1,642979,4⟩

theorem rank1457 : P3_7_1.BankOK src1457.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_693_962_214 19959








def src1458 : Request := ⟨⟨⟨1200,1674,368,28173⟩,52718727069696,218807905514⟩,16,5,1,642979,4⟩

theorem rank1458 : P3_7_1.BankOK src1458.bank := by
  simpa only [src1458, _root_.Research6969.TransitionBanks.bank228] using _root_.Research6969.TransitionBanks.rank228 28173






def src1459 : Request := ⟨⟨⟨1750,2441,537,45124⟩,163381988556800,988269431527⟩,32,5,1,642979,4⟩

theorem rank1459 : P3_7_1.BankOK src1459.bank := by
  simpa only [src1459, _root_.Research6969.TransitionBanks.bank242] using _root_.Research6969.TransitionBanks.rank242 45124








def src146 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,2,1,295957,41⟩

theorem rank146 : P3_7_1.BankOK src146.bank := by
  simpa only [src146, _root_.Research6969.TransitionBanks.bank142] using _root_.Research6969.TransitionBanks.rank142 4817


def ends146 : List ℕ := [2377]



theorem cover146 : Cover (Triangular src146) 2377 2372 ends146 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src1461 : Request := ⟨⟨⟨2311,3207,714,475797⟩,377966061158400,2969491350551⟩,85,5,1,643469,4⟩

theorem rank1461 : P3_7_1.BankOK src1461.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2311_3207_714 475797

theorem width1461 : Lower6960.HelperSource.WidthGuard src1461.bank 179701 2372 src1461.reserve := requestWidth (by decide)

def ends1461 : List ℕ := [2372, 2373, 2377]

theorem inside1461 : Research6966.TerminalBanks.inside src1461.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover1461 : Cover (Triangular src1461) 2377 2372 ends1461 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src1462 : Request := ⟨⟨⟨3896,5434,1189,102424⟩,1792666704281600,24123363874836⟩,85,5,1,642979,4⟩

theorem rank1462 : P3_7_1.BankOK src1462.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3896_5434_1189 102424







end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources18

section Pack_R6970Height2313CommonSources46

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Physical
open Research6969.PhysicalWindow.Compact
open Research6969.PhysicalWindow

def src566 : Request := ⟨⟨⟨2091,2918,622,180316⟩,272075810406400,1967992842119⟩,3,2,1,308123,7⟩

theorem rank566 : P3_7_1.BankOK src566.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2091_2918_622 180316


def ends566 : List ℕ := [2372, 2373, 2377]





theorem cover566 : Cover (Triangular src566) 2377 2372 ends566 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src567 : Request := ⟨⟨⟨1759,2454,527,240159⟩,162923095785472,990695907382⟩,4,2,1,308123,7⟩

theorem rank567 : P3_7_1.BankOK src567.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1759_2454_527 240159


def ends567 : List ℕ := [2372, 2373, 2377]





theorem cover567 : Cover (Triangular src567) 2377 2372 ends567 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src568 : Request := ⟨⟨⟨2099,2929,630,195814⟩,277094667386880,2011923818496⟩,4,2,1,308123,7⟩

theorem rank568 : P3_7_1.BankOK src568.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2099_2929_630 195814


def ends568 : List ℕ := [2372, 2373, 2377]





theorem cover568 : Cover (Triangular src568) 2377 2372 ends568 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src569 : Request := ⟨⟨⟨2601,3628,783,254697⟩,528209871372288,4745819470168⟩,8,2,1,308123,7⟩

theorem rank569 : P3_7_1.BankOK src569.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2601_3628_783 254697


def ends569 : List ℕ := [2372, 2373, 2377]





theorem cover569 : Cover (Triangular src569) 2377 2372 ends569 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src57 : Request := ⟨⟨⟨2777,3852,866,28697⟩,660231795507200,6224865038545⟩,73,2,1,257191,46⟩

theorem rank57 : P3_7_1.BankOK src57.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2777_3852_866 28697

theorem width57 : Lower6960.HelperSource.WidthGuard src57.bank 179701 2372 src57.reserve := requestWidth (by decide)

def ends57 : List ℕ := [2372, 2373, 2377]

theorem inside57 : Research6966.TerminalBanks.inside src57.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)




theorem cover57 : Cover (Triangular src57) 2377 2372 ends57 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src570 : Request := ⟨⟨⟨3200,4465,955,269644⟩,976818203525120,10806484661095⟩,10,2,1,308123,7⟩

theorem rank570 : P3_7_1.BankOK src570.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3200_4465_955 269644


def ends570 : List ℕ := [2372, 2373, 2377]




theorem cover570 : Cover (Triangular src570) 2377 2372 ends570 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src571 : Request := ⟨⟨⟨3203,4468,963,331768⟩,985113081937920,10900622576492⟩,13,2,1,308123,7⟩

theorem rank571 : P3_7_1.BankOK src571.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3203_4468_963 331768


def ends571 : List ℕ := [2372, 2373, 2377]




theorem cover571 : Cover (Triangular src571) 2377 2372 ends571 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src572 : Request := ⟨⟨⟨4788,6682,1437,396031⟩,3284573675585536,54400253472283⟩,20,2,1,308123,7⟩

theorem rank572 : P3_7_1.BankOK src572.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_4788_6682_1437 396031


def ends572 : List ℕ := [2372, 2373, 2377]




theorem cover572 : Cover (Triangular src572) 2377 2372 ends572 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src573 : Request := ⟨⟨⟨6419,8954,1931,558931⟩,7926481832378368,175732707213154⟩,32,2,1,308123,7⟩

theorem rank573 : P3_7_1.BankOK src573.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6419_8954_1931 558931


def ends573 : List ℕ := [2372, 2373, 2377]




theorem cover573 : Cover (Triangular src573) 2377 2372 ends573 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src574 : Request := ⟨⟨⟨1761,2456,529,141927⟩,163809394688000,996233808436⟩,0,2,1,308160,6⟩

theorem rank574 : P3_7_1.BankOK src574.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1761_2456_529 141927


def ends574 : List ℕ := [2372, 2373, 2377]





theorem cover574 : Cover (Triangular src574) 2377 2372 ends574 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src575 : Request := ⟨⟨⟨1751,2442,526,159819⟩,161038008844288,973753382962⟩,1,2,1,308160,6⟩

theorem rank575 : P3_7_1.BankOK src575.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_526 159819


def ends575 : List ℕ := [2372, 2373, 2377]





theorem cover575 : Cover (Triangular src575) 2377 2372 ends575 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src576 : Request := ⟨⟨⟨1755,2448,527,182298⟩,162095945482240,982925287294⟩,2,2,1,308160,6⟩

theorem rank576 : P3_7_1.BankOK src576.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 182298


def ends576 : List ℕ := [2372, 2373, 2377]





theorem cover576 : Cover (Triangular src576) 2377 2372 ends576 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src577 : Request := ⟨⟨⟨1788,2494,537,207871⟩,171426255732736,1058996056122⟩,3,2,1,308160,6⟩

theorem rank577 : P3_7_1.BankOK src577.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1788_2494_537 207871


def ends577 : List ℕ := [2372, 2373, 2377]





theorem cover577 : Cover (Triangular src577) 2377 2372 ends577 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src578 : Request := ⟨⟨⟨1785,2490,537,247258⟩,170783777751040,1053541809432⟩,4,2,1,308160,6⟩

theorem rank578 : P3_7_1.BankOK src578.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1785_2490_537 247258


def ends578 : List ℕ := [2372, 2373, 2377]





theorem cover578 : Cover (Triangular src578) 2377 2372 ends578 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src579 : Request := ⟨⟨⟨2142,2988,644,260002⟩,294843626291200,2182334193151⟩,6,2,1,308160,6⟩

theorem rank579 : P3_7_1.BankOK src579.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 260002


def ends579 : List ℕ := [2372, 2373, 2377]





theorem cover579 : Cover (Triangular src579) 2377 2372 ends579 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src58 : Request := ⟨⟨⟨2312,3207,724,27091⟩,382338138112000,3001726552718⟩,63,2,1,257191,47⟩

theorem rank58 : P3_7_1.BankOK src58.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2312_3207_724 27091

theorem width58 : Lower6960.HelperSource.WidthGuard src58.bank 179701 2372 src58.reserve := requestWidth (by decide)

def ends58 : List ℕ := [2373, 2377]

theorem inside58 : Research6966.TerminalBanks.inside src58.shape Research6969.SpreadCatalogue.shape := requestInside (by decide)



theorem cover58 : Cover (Triangular src58) 2377 2372 ends58 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src580 : Request := ⟨⟨⟨2605,3634,783,268891⟩,530028320260096,4771119814608⟩,8,2,1,308160,6⟩

theorem rank580 : P3_7_1.BankOK src580.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3634_783 268891


def ends580 : List ℕ := [2372, 2373, 2377]





theorem cover580 : Cover (Triangular src580) 2377 2372 ends580 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src581 : Request := ⟨⟨⟨3182,4440,947,288393⟩,958405939822592,10543530211269⟩,10,2,1,308160,6⟩

theorem rank581 : P3_7_1.BankOK src581.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3182_4440_947 288393


def ends581 : List ℕ := [2372, 2373, 2377]




theorem cover581 : Cover (Triangular src581) 2377 2372 ends581 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src582 : Request := ⟨⟨⟨3203,4468,963,350881⟩,985113081937920,10900622576492⟩,13,2,1,308160,6⟩

theorem rank582 : P3_7_1.BankOK src582.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3203_4468_963 350881


def ends582 : List ℕ := [2372, 2373, 2377]




theorem cover582 : Cover (Triangular src582) 2377 2372 ends582 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src583 : Request := ⟨⟨⟨3963,5528,1189,479521⟩,1862381126287360,25492442660491⟩,20,2,1,308160,6⟩

theorem rank583 : P3_7_1.BankOK src583.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3963_5528_1189 479521


def ends583 : List ℕ := [2372, 2373, 2377]




theorem cover583 : Cover (Triangular src583) 2377 2372 ends583 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src584 : Request := ⟨⟨⟨6473,9030,1946,588947⟩,8124203203297280,181672708620125⟩,32,2,1,308160,6⟩

theorem rank584 : P3_7_1.BankOK src584.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_6473_9030_1946 588947


def ends584 : List ℕ := [2372, 2373, 2377]




theorem cover584 : Cover (Triangular src584) 2377 2372 ends584 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src585 : Request := ⟨⟨⟨1778,2480,534,149481⟩,168569368739840,1035458553608⟩,0,2,1,308191,5⟩

theorem rank585 : P3_7_1.BankOK src585.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1778_2480_534 149481


def ends585 : List ℕ := [2372, 2373, 2377]





theorem cover585 : Cover (Triangular src585) 2377 2372 ends585 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src586 : Request := ⟨⟨⟨1751,2442,526,168561⟩,161038008844288,973753382962⟩,1,2,1,308191,5⟩

theorem rank586 : P3_7_1.BankOK src586.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1751_2442_526 168561


def ends586 : List ℕ := [2372, 2373, 2377]





theorem cover586 : Cover (Triangular src586) 2377 2372 ends586 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src587 : Request := ⟨⟨⟨1755,2448,527,192250⟩,162095945482240,982925287294⟩,2,2,1,308191,5⟩

theorem rank587 : P3_7_1.BankOK src587.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1755_2448_527 192250


def ends587 : List ℕ := [2372, 2373, 2377]





theorem cover587 : Cover (Triangular src587) 2377 2372 ends587 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src588 : Request := ⟨⟨⟨1788,2494,537,219216⟩,171426255732736,1058996056122⟩,3,2,1,308191,5⟩

theorem rank588 : P3_7_1.BankOK src588.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1788_2494_537 219216


def ends588 : List ℕ := [2372, 2373, 2377]





theorem cover588 : Cover (Triangular src588) 2377 2372 ends588 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src589 : Request := ⟨⟨⟨1785,2490,537,260782⟩,170783777751040,1053541809432⟩,4,2,1,308191,5⟩

theorem rank589 : P3_7_1.BankOK src589.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_1785_2490_537 260782


def ends589 : List ℕ := [2372, 2373, 2377]





theorem cover589 : Cover (Triangular src589) 2377 2372 ends589 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)










def src590 : Request := ⟨⟨⟨2142,2988,644,274211⟩,294843626291200,2182334193151⟩,6,2,1,308191,5⟩

theorem rank590 : P3_7_1.BankOK src590.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2142_2988_644 274211


def ends590 : List ℕ := [2372, 2373, 2377]





theorem cover590 : Cover (Triangular src590) 2377 2372 ends590 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src591 : Request := ⟨⟨⟨2605,3634,783,283585⟩,530028320260096,4771119814608⟩,8,2,1,308191,5⟩

theorem rank591 : P3_7_1.BankOK src591.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_2605_3634_783 283585


def ends591 : List ℕ := [2372, 2373, 2377]





theorem cover591 : Cover (Triangular src591) 2377 2372 ends591 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src592 : Request := ⟨⟨⟨3182,4440,947,303778⟩,958405939822592,10543530211269⟩,10,2,1,308191,5⟩

theorem rank592 : P3_7_1.BankOK src592.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3182_4440_947 303778


def ends592 : List ℕ := [2372, 2373, 2377]




theorem cover592 : Cover (Triangular src592) 2377 2372 ends592 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src593 : Request := ⟨⟨⟨3203,4468,963,370058⟩,985113081937920,10900622576492⟩,13,2,1,308191,5⟩

theorem rank593 : P3_7_1.BankOK src593.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3203_4468_963 370058


def ends593 : List ℕ := [2372, 2373, 2377]




theorem cover593 : Cover (Triangular src593) 2377 2372 ends593 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

def src594 : Request := ⟨⟨⟨3963,5528,1189,505577⟩,1862381126287360,25492442660491⟩,20,2,1,308191,5⟩

theorem rank594 : P3_7_1.BankOK src594.bank := 
  _root_.Research6970.Height2313.CommonBankRanks.bank_3963_5528_1189 505577


def ends594 : List ℕ := [2372, 2373, 2377]




theorem cover594 : Cover (Triangular src594) 2377 2372 ends594 := _root_.Opt6972FastCover.triangleCover (by decide +kernel)

end Research6970.Height2313.Physical
end Pack_R6970Height2313CommonSources46
