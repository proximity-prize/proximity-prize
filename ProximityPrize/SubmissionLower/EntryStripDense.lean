import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStripWide
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStripAccess
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{b u i n r t z c:ℕ}
section
def stripCoupledCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>decide (D.lo≤ i∧coupledWindowI D u r t z n 6102441394) &&
   stripCoupledCover r t z u n (D.hi+1) Ds

theorem stripCoupledCover.sound{R:List Window}
  (ht:stripCoupledCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):
  CoupledLicensed 144500 63000 b u r t z n 6102441394 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripCoupledCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[stripCoupledCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def stripCoupledGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (128< i)
 | i,R::Rs=>decide (coupledLight ((i+2)/3) i r t z) && stripCoupledCover r t z i (c*i*1000000000000) ((i+2)/3) R && stripCoupledGrid r t z c (i+1) Rs

theorem stripCoupledGrid.sound{R:List (List Window)}(ht:stripCoupledGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤292)(hu:95≤u)(hu':u≤128)(hl:u≤3*b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  CoupledLicensed 144500 63000 b u r t z (c*u*1000000000000) 6102441394 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripCoupledGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[stripCoupledGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),stripCoupledCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt


def stripCoupledRows3:List (List Window):=[
[⟨32,292,5820,5820,247334430232,1,1⟩],
[⟨32,292,5820,5820,249600346550,1,1⟩],
[⟨33,292,5820,5820,251867819112,1,1⟩],
[⟨33,292,5820,5820,254136867691,1,1⟩],
[⟨33,292,5820,5820,256407511331,1,1⟩],
[⟨34,292,5820,5820,258679768376,1,1⟩],
[⟨34,292,5820,5820,260953656503,1,1⟩],
[⟨34,292,5820,5820,263229192747,1,1⟩],
[⟨35,292,5820,5820,265506393531,1,1⟩],
[⟨35,292,5820,5820,267785274687,1,1⟩],
[⟨35,292,5820,5820,270065851479,1,1⟩],
[⟨36,292,5820,5820,272348138632,1,1⟩],
[⟨36,292,5820,5820,274632150349,1,1⟩],
[⟨36,292,5820,5820,276917900330,1,1⟩],
[⟨37,292,5820,5820,279205401797,1,1⟩],
[⟨37,292,5820,5820,281494667507,1,1⟩],
[⟨37,292,5820,5820,283785709776,1,1⟩],
[⟨38,292,5820,5820,286078540490,1,1⟩],
[⟨38,292,5820,5820,288373171123,1,1⟩],
[⟨38,292,5820,5820,290669612756,1,1⟩],
[⟨39,292,5820,5820,292967876088,1,1⟩],
[⟨39,292,5820,5820,295267971451,1,1⟩],
[⟨39,292,5820,5820,297569908825,1,1⟩],
[⟨40,292,5820,5820,299873697847,1,1⟩],
[⟨40,292,5820,5820,302179347828,1,1⟩],
[⟨40,292,5820,5820,304486867765,1,1⟩],
[⟨41,292,5820,5820,306796266347,1,1⟩],
[⟨41,292,5820,5820,309107551970,1,1⟩],
[⟨41,292,5820,5820,311420732748,1,1⟩],
[⟨42,292,5820,5820,313735816520,1,1⟩],
[⟨42,292,5820,5820,316052810860,1,1⟩],
[⟨42,292,5820,5820,318371723091,1,1⟩],
[⟨43,292,5820,5820,320692560286,1,1⟩],
[⟨43,292,5820,5820,323015329283,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripCoupledReady3:stripCoupledGrid 6 3 16 1900 95 stripCoupledRows3=true:=
  by decide+kernel

def stripCoupledRows4:List (List Window):=[
[⟨32,162,5820,5820,205117082626,1,1⟩,⟨163,292,5820,5820,239988892216,1,1⟩],
[⟨32,162,5820,5820,207158951904,1,1⟩,⟨163,292,5820,5820,242196776217,1,1⟩],
[⟨33,162,5820,5820,209203168912,1,1⟩,⟨163,292,5820,5820,244406315201,1,1⟩],
[⟨33,162,5820,5820,211249739393,1,1⟩,⟨163,292,5820,5820,246617527988,1,1⟩],
[⟨33,292,5820,5820,248830432690,1,1⟩],
[⟨34,292,5820,5820,251045046752,1,1⟩],
[⟨34,292,5820,5820,253261386971,1,1⟩],
[⟨34,292,5820,5820,255479469528,1,1⟩],
[⟨35,292,5820,5820,257699310010,1,1⟩],
[⟨35,292,5820,5820,259920923438,1,1⟩],
[⟨35,292,5820,5820,262144324288,1,1⟩],
[⟨36,292,5820,5820,264369526510,1,1⟩],
[⟨36,292,5820,5820,266596543557,1,1⟩],
[⟨36,292,5820,5820,268825388395,1,1⟩],
[⟨37,292,5820,5820,271056073528,1,1⟩],
[⟨37,292,5820,5820,273288611017,1,1⟩],
[⟨37,292,5820,5820,275523012492,1,1⟩],
[⟨38,292,5820,5820,277759289172,1,1⟩],
[⟨38,292,5820,5820,279997451883,1,1⟩],
[⟨38,292,5820,5820,282237511065,1,1⟩],
[⟨39,292,5820,5820,284479476795,1,1⟩],
[⟨39,292,5820,5820,286723358795,1,1⟩],
[⟨39,292,5820,5820,288969166449,1,1⟩],
[⟨40,292,5820,5820,291216908812,1,1⟩],
[⟨40,292,5820,5820,293466594624,1,1⟩],
[⟨40,292,5820,5820,295718232319,1,1⟩],
[⟨41,292,5820,5820,297971830042,1,1⟩],
[⟨41,292,5820,5820,300227395650,1,1⟩],
[⟨41,292,5820,5820,302484936732,1,1⟩],
[⟨42,292,5820,5820,304744460611,1,1⟩],
[⟨42,292,5820,5820,307005974356,1,1⟩],
[⟨42,292,5820,5820,309269484793,1,1⟩],
[⟨43,292,5820,5820,311534998510,1,1⟩],
[⟨43,292,5820,5820,313802521865,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripCoupledReady4:stripCoupledGrid 4 4 25 1722 95 stripCoupledRows4=true:=
  by decide+kernel

def stripCoupledRows7:List (List Window):=[
[⟨32,97,5820,5820,172047248635,1,1⟩,⟨98,162,5820,5820,189334602358,1,1⟩,⟨163,292,5820,5820,223860666338,1,1⟩],
[⟨32,97,5820,5820,173872066923,1,1⟩,⟨98,162,5820,5820,191244080175,1,1⟩,⟨163,292,5820,5820,225942212586,1,1⟩],
[⟨33,97,5820,5820,175699756996,1,1⟩,⟨98,162,5820,5820,193156135475,1,1⟩,⟨163,292,5820,5820,228025644520,1,1⟩],
[⟨33,97,5820,5820,177530318092,1,1⟩,⟨98,162,5820,5820,195070772494,1,1⟩,⟨163,292,5820,5820,230110978764,1,1⟩],
[⟨33,97,5820,5820,179363749342,1,1⟩,⟨98,162,5820,5820,196987995199,1,1⟩,⟨163,292,5820,5820,232198231293,1,1⟩],
[⟨34,163,5820,5820,199180124382,1,1⟩,⟨164,292,5820,5820,234287417472,1,1⟩],
[⟨34,163,5820,5820,201103816913,1,1⟩,⟨164,292,5820,5820,236378552072,1,1⟩],
[⟨34,163,5820,5820,203030101105,1,1⟩,⟨164,292,5820,5820,238471649299,1,1⟩],
[⟨35,163,5820,5820,204958980049,1,1⟩,⟨164,292,5820,5820,240566722816,1,1⟩],
[⟨35,163,5820,5820,206890456628,1,1⟩,⟨164,292,5820,5820,242663785769,1,1⟩],
[⟨35,163,5820,5820,208824533520,1,1⟩,⟨164,292,5820,5820,244762850803,1,1⟩],
[⟨36,164,5820,5820,211041188118,1,1⟩,⟨165,292,5820,5820,246863930083,1,1⟩],
[⟨36,164,5820,5820,212981734893,1,1⟩,⟨165,292,5820,5820,248967035318,1,1⟩],
[⟨36,164,5820,5820,214924884822,1,1⟩,⟨165,292,5820,5820,251072177773,1,1⟩],
[⟨37,164,5820,5820,216870639915,1,1⟩,⟨165,292,5820,5820,253179368292,1,1⟩],
[⟨37,164,5820,5820,218819002019,1,1⟩,⟨165,292,5820,5820,255288617308,1,1⟩],
[⟨37,164,5820,5820,220769972822,1,1⟩,⟨165,292,5820,5820,257399934868,1,1⟩],
[⟨38,165,5820,5820,223011039835,1,1⟩,⟨166,292,5820,5820,259513330638,1,1⟩],
[⟨38,165,5820,5820,224968471137,1,1⟩,⟨166,292,5820,5820,261628813924,1,1⟩],
[⟨38,165,5820,5820,226928511603,1,1⟩,⟨166,292,5820,5820,263746393686,1,1⟩],
[⟨39,165,5820,5820,228891162407,1,1⟩,⟨166,292,5820,5820,265866078545,1,1⟩],
[⟨39,165,5820,5820,230856424594,1,1⟩,⟨166,292,5820,5820,267987876804,1,1⟩],
[⟨39,165,5820,5820,232824299088,1,1⟩,⟨166,292,5820,5820,270111796453,1,1⟩],
[⟨40,166,5820,5820,235089648986,1,1⟩,⟨167,292,5820,5820,272237845184,1,1⟩],
[⟨40,166,5820,5820,237063967516,1,1⟩,⟨167,292,5820,5820,274366030400,1,1⟩],
[⟨40,166,5820,5820,239040896995,1,1⟩,⟨167,292,5820,5820,276496359229,1,1⟩],
[⟨41,292,5820,5820,278628838530,1,1⟩],
[⟨41,292,5820,5820,280763474905,1,1⟩],
[⟨41,292,5820,5820,282900274706,1,1⟩],
[⟨42,292,5820,5820,285039244047,1,1⟩],
[⟨42,292,5820,5820,287180388811,1,1⟩],
[⟨42,292,5820,5820,289323714656,1,1⟩],
[⟨43,292,5820,5820,291469227027,1,1⟩],
[⟨43,292,5820,5820,293616931159,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripCoupledReady7:stripCoupledGrid 8 7 25 1350 95 stripCoupledRows7=true:=
  by decide+kernel
end
section
def stripSwiftCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>decide (D.lo≤ i∧swiftWindowI D u r t z n 6300000000) &&
   stripSwiftCover r t z u n (D.hi+1) Ds

theorem stripSwiftCover.sound{R:List Window}
  (ht:stripSwiftCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):
  SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripSwiftCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[stripSwiftCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def stripSwiftGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (95< i)
 | i,R::Rs=>decide (coupledLight ((i+2)/3) i r t z) && stripSwiftCover r t z i (c*i*1000000000000) ((i+2)/3) R && stripSwiftGrid r t z c (i+1) Rs

theorem stripSwiftGrid.sound{R:List (List Window)}(ht:stripSwiftGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤292)(hu:65≤u)(hu':u≤95)(hl:u≤3*b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  SwiftLicensed 144500 63000 b u r t z (c*u*1000000000000) 6300000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripSwiftGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[stripSwiftGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),stripSwiftCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt


def stripSwiftRows3:List (List Window):=[
[⟨22,292,5820,5820,151482998235,1,1⟩],
[⟨22,292,5820,5820,153446129310,1,1⟩],
[⟨23,292,5820,5820,155410240843,1,1⟩],
[⟨23,292,5820,5820,157375377296,1,1⟩],
[⟨23,292,5820,5820,159341580917,1,1⟩],
[⟨24,292,5820,5820,161308891876,1,1⟩],
[⟨24,292,5820,5820,163277348381,1,1⟩],
[⟨24,292,5820,5820,165246986801,1,1⟩],
[⟨25,292,5820,5820,167217841763,1,1⟩],
[⟨25,292,5820,5820,169189946257,1,1⟩],
[⟨25,292,5820,5820,171163331724,1,1⟩],
[⟨26,292,5820,5820,173138028146,1,1⟩],
[⟨26,292,5820,5820,175114064121,1,1⟩],
[⟨26,292,5820,5820,177091466942,1,1⟩],
[⟨27,292,5820,5820,179070262665,1,1⟩],
[⟨27,292,5820,5820,181050476176,1,1⟩],
[⟨27,292,5820,5820,183032131251,1,1⟩],
[⟨28,292,5820,5820,185015250613,1,1⟩],
[⟨28,292,5820,5820,186999855990,1,1⟩],
[⟨28,292,5820,5820,188985968159,1,1⟩],
[⟨29,292,5820,5820,190973606999,1,1⟩],
[⟨29,292,5820,5820,192962791535,1,1⟩],
[⟨29,292,5820,5820,194953539977,1,1⟩],
[⟨30,292,5820,5820,196945869763,1,1⟩],
[⟨30,292,5820,5820,198939797595,1,1⟩],
[⟨30,292,5820,5820,200935339475,1,1⟩],
[⟨31,292,5820,5820,202932510734,1,1⟩],
[⟨31,292,5820,5820,204931326071,1,1⟩],
[⟨31,292,5820,5820,206931799576,1,1⟩],
[⟨32,292,5820,5820,208933944759,1,1⟩],
[⟨32,292,5820,5820,210937774580,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripSwiftReady3:stripSwiftGrid 6 3 16 1900 65 stripSwiftRows3=true:=
  by decide+kernel

def stripSwiftRows4:List (List Window):=[
[⟨22,292,5820,5820,146120917287,1,1⟩],
[⟨22,292,5820,5820,148021785434,1,1⟩],
[⟨23,292,5820,5820,149923764877,1,1⟩],
[⟨23,292,5820,5820,151826897988,1,1⟩],
[⟨23,292,5820,5820,153731225016,1,1⟩],
[⟨24,292,5820,5820,155636784215,1,1⟩],
[⟨24,292,5820,5820,157543611957,1,1⟩],
[⟨24,292,5820,5820,159451742847,1,1⟩],
[⟨25,292,5820,5820,161361209821,1,1⟩],
[⟨25,292,5820,5820,163272044241,1,1⟩],
[⟨25,292,5820,5820,165184275987,1,1⟩],
[⟨26,292,5820,5820,167097933533,1,1⟩],
[⟨26,292,5820,5820,169013044032,1,1⟩],
[⟨26,292,5820,5820,170929633380,1,1⟩],
[⟨27,292,5820,5820,172847726289,1,1⟩],
[⟨27,292,5820,5820,174767346346,1,1⟩],
[⟨27,292,5820,5820,176688516077,1,1⟩],
[⟨28,292,5820,5820,178611256994,1,1⟩],
[⟨28,292,5820,5820,180535589657,1,1⟩],
[⟨28,292,5820,5820,182461533713,1,1⟩],
[⟨29,292,5820,5820,184389107950,1,1⟩],
[⟨29,292,5820,5820,186318330333,1,1⟩],
[⟨29,292,5820,5820,188249218049,1,1⟩],
[⟨30,292,5820,5820,190181787544,1,1⟩],
[⟨30,292,5820,5820,192116054558,1,1⟩],
[⟨30,292,5820,5820,194052034158,1,1⟩],
[⟨31,292,5820,5820,195989740772,1,1⟩],
[⟨31,292,5820,5820,197929188219,1,1⟩],
[⟨31,292,5820,5820,199870389735,1,1⟩],
[⟨32,292,5820,5820,201813358001,1,1⟩],
[⟨32,292,5820,5820,203758105170,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripSwiftReady4:stripSwiftGrid 4 4 25 1722 65 stripSwiftRows4=true:=
  by decide+kernel

def stripSwiftRows7:List (List Window):=[
[⟨22,292,5820,5820,134224920687,1,1⟩],
[⟨22,292,5820,5820,135988703647,1,1⟩],
[⟨23,292,5820,5820,137753908986,1,1⟩],
[⟨23,292,5820,5820,139520574274,1,1⟩],
[⟨23,292,5820,5820,141288735158,1,1⟩],
[⟨24,292,5820,5820,143058425479,1,1⟩],
[⟨24,292,5820,5820,144829677373,1,1⟩],
[⟨24,292,5820,5820,146602521376,1,1⟩],
[⟨25,292,5820,5820,148376986512,1,1⟩],
[⟨25,292,5820,5820,150153100383,1,1⟩],
[⟨25,292,5820,5820,151930889245,1,1⟩],
[⟨26,292,5820,5820,153710378088,1,1⟩],
[⟨26,292,5820,5820,155491590701,1,1⟩],
[⟨26,292,5820,5820,157274549739,1,1⟩],
[⟨27,292,5820,5820,159059276785,1,1⟩],
[⟨27,292,5820,5820,160845792406,1,1⟩],
[⟨27,292,5820,5820,162634116206,1,1⟩],
[⟨28,292,5820,5820,164424266878,1,1⟩],
[⟨28,292,5820,5820,166216262250,1,1⟩],
[⟨28,292,5820,5820,168010119327,1,1⟩],
[⟨29,292,5820,5820,169805854337,1,1⟩],
[⟨29,292,5820,5820,171603482765,1,1⟩],
[⟨29,292,5820,5820,173403019396,1,1⟩],
[⟨30,292,5820,5820,175204478341,1,1⟩],
[⟨30,292,5820,5820,177007873078,1,1⟩],
[⟨30,292,5820,5820,178813216475,1,1⟩],
[⟨31,292,5820,5820,180620520827,1,1⟩],
[⟨31,292,5820,5820,182429797875,1,1⟩],
[⟨31,292,5820,5820,184241058838,1,1⟩],
[⟨32,292,5820,5820,186054314435,1,1⟩],
[⟨32,292,5820,5820,187869574905,1,1⟩]]
set_option maxHeartbeats 30000000 in
theorem stripSwiftReady7:stripSwiftGrid 8 7 25 1350 65 stripSwiftRows7=true:=
  by decide+kernel
end
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
private theorem StripPool.swift_gate(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (ha:Accessible (Ideal.span {toE H}))
  (ht:SwiftCleared g (toE H) (sites f jets D H) H.totalDegree (Raw.index H))
  (hu:65≤Raw.index H)(hv:Raw.index H≤95)
  (hr:r≤D.totalDegree)(ht':t≤Raw.index D)(hz:z≤l)
  (hm:0< m)(lo:m≤c)
  {R:List (List Window)}(hw:stripSwiftGrid r t l m 65 R=true):False:=by
 have h:=e.incidence
 obtain⟨cheap,bound⟩:=stripSwiftGrid.sound hw hu a.degree hu hv h.index_le
 have hp:=p.prior.narrow le_rfl le_rfl hr ht' hz
 have hn:0< m*Raw.index H*1000000000000:=
  Nat.mul_pos (Nat.mul_pos hm (by omega)) (by decide)
 have he:=h.swift_clear g hp (fun _ hx=>(site_mem.mp hx).1.2) ha a.box le_rfl hn
  a.active a.degree hv ht cheap bound
 exact e.large.not_ge (he.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo)))

theorem StripPool.swift_block(p:StripPool ρ f E F D j z)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(a:Leading ρ f E F H c)(e:Excess f jets F D H (fee c))
  (hc:c=stripWideFloor D.totalDegree (Raw.index D))
  (hu:65≤Raw.index H)(hv:Raw.index H≤95):
  ∃(B:Box Coord) (l:ℕ) (s:ℚ) (P:Ideal (MvPolynomial Coord E)),
   SwiftGauge B H.totalDegree (Raw.index H) l s ∧
    SwiftBottleneck (toE H) g.d (sites f jets D H) jets B l g.rate.c P:=by
 by_contra hn
 have ht:SwiftCleared g (toE H) (sites f jets D H) H.totalDegree (Raw.index H):=
  fun {B l s} hg P hp=>hn ⟨B,l,s,P,hg,hp⟩
 have hc':1350≤c:=by
  rw[hc]
  exact p.ledger.price.1.trans (p.ledger.eight_price.1.trans p.ledger.wide_price.1)
 have ha:=a.strip_access g fit (by omega)
 obtain⟨x,y,he,_,hr,_,hx,hz,_,_,hz',_,_⟩:=p.ledger
 have h₃:Raw.index D=3→6≤D.totalDegree∧z≤16:=by
  interval_cases x<;>omega
 have hh:Raw.index D=0∨Raw.index D=3∨4≤Raw.index D:=by omega
 have h₇:7≤Raw.index D→8≤D.totalDegree:=by omega
 have htop:Raw.index D≤D.totalDegree:=by omega
 clear he hr hx hz'
 rcases hh with h0|h3|h4
 · have h:=e.incidence.swift_clear_table g ha a.box le_rfl hu a.active a.degree hv ht
   have hce:c=2069:=by rw[hc,h0];simp[stripWideFloor,stripEightFloor,stripFloor]
   apply e.large.not_ge
   refine h.le.trans ?_
   rw[hce]
   change swiftAllowance (Raw.index H)≤2069*Raw.index H*1000000000000
   unfold swiftAllowance
   omega
 · have he':=h₃ h3
   exact p.swift_gate g a e ha ht hu hv (r:=6) (t:=3) (l:=16) (m:=1900)
    he'.1 h3.ge he'.2 (by decide) (by rw[hc,h3];simp[stripWideFloor]) stripSwiftReady3
 by_cases hlow:Raw.index D≤6
 · exact p.swift_gate g a e ha ht hu hv (r:=4) (t:=4) (l:=25) (m:=1722)
    (by omega) h4 hz (by decide)
    (by rw[hc];unfold stripWideFloor stripEightFloor stripFloor;split_ifs<;>omega) stripSwiftReady4
 exact p.swift_gate g a e ha ht hu hv (r:=8) (t:=7) (l:=25) (m:=1350)
  (h₇ (by omega)) (by omega) hz (by decide) hc' stripSwiftReady7



end Aster71.Contact.Entry
end
