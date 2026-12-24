import ProximityPrize.SubmissionLower.RankAdaptive7066
import ProximityPrize.SubmissionLower.RankWidthDoors7066
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Koala7054.Columns.ShellProof
open Koala7054.Layer.Persistent.Shell (Frame nextFrames Tabs)
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
namespace Koala7054.Scan600to635
def s8 : List Frame := [⟨0,335488,0,716,370,0,[]⟩,
⟨335488,60856,2850,469,130,1137903153915076647480799428781,[813115653393300236750684060160,715310226496328105171722152960,685298577554739705159404802000,499719223736852471024245372800,440825319608192891625076162560,381833371669222900822393140350,299346301587438067419629640000]⟩,
⟨396344,95458,2850,469,130,1137903153915076647480799428781,[738011215789486745188721533440,582664039511935139208144414720,604850534203247525965653882000,436119456877330065018083704800,323479032383723773569788805120,316356400369954880625590484480,239095705939402899942875520000]⟩,
⟨491802,47729,3070,505,112,1211295088988552131371361949250,[515820860554338479206199390208,390809485446857871788415909888,395467388942920888678040880000,277334411690886031129275936000,193212270667271258628201381888,168971771012159149113673875456]⟩,
⟨539531,95458,3300,543,92,1226720162290767390973497223197,[378285957557321374810588228608,279654430044140188404061863076,278580815781468445332489679200,191991500116930202345703002880,128415128267668482444905938944]⟩,
⟨634989,95458,3112,576,108,845445747111710767984421820152,[346497673930952921066729954304,241249252259919032926024580352,230921711456137711985874175200,152073200467814329305828737280]⟩,
⟨730447,95458,2472,576,162,418875943025571864136296094523,[391521969448187877340115655168,251479403379905856045331529088,227260371959709371173217250000,139724500750821109300860144000]⟩,
⟨825905,190916,2072,609,196,171869359824077578926442648710,[340505966866344328941086856192,195094467433041897684157818428,161128810374985622504146442400]⟩,
⟨1016821,376013,1672,682,229,20676340320911365351692159684,[163544744405774221758774733056]⟩,
⟨1392834,2130801683,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,330809,330809⟩
def g1 : Grid := ⟨2650,858,1945,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2756399068452⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 192000 4999103350679796624 := approveClipFast 2650 858 429 192000 75 544 2158 4999103350679796624 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4668 97394646602399472 := approveClipFast 2650 858 429 4668 75 544 2158 97394646602399472 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,192000,4668,27,621,257,442,729,429,858,11⟩,603,621,450,6,5,0,1084,82389,1252141,46635,1067089,39743,1480,⟨2017,6,442,66,31,47,12,85,33,3003600570047,433,145⟩,⟨54149,6,442,135,700,452,26,838,111,55,1645,379⟩,3507,1176,2635,285⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 340995 185743054449848636 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 340995 185743054449848636 ⟨9,621,30,21741153085270995⟩ ⟨7,558,38,41319995946168573⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 4999103350679796624 97394646602399472 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3434 65105937034191648 := approveClipFast 2650 858 429 3434 75 544 2158 65105937034191648 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,192000,3434,27,598,249,450,699,429,858,11⟩,580,598,457,5,4,0,1055,91092,932623,34735,815524,30373,1131,⟨2708,6,442,77,36,54,13,96,36,3004200670054,507,169⟩,⟨72701,6,442,157,796,452,26,838,111,55,1777,423⟩,4348,1450,2619,282⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 281940 193676656630634465 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 281940 193676656630634465 ⟨9,598,31,23003054002310430⟩ ⟨8,512,35,31640416421228805⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 4999103350679796624 65105937034191648 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2650 858 429 3311 61887532433794920 := approveClipFast 2650 858 429 3311 75 544 2158 61887532433794920 (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,192000,3311,27,595,248,478,695,429,858,11⟩,577,595,484,4,3,0,1109,110637,704022,26221,638995,23799,886,⟨3587,6,442,92,40,63,14,111,41,3004600810063,600,201⟩,⟨96306,6,442,183,859,472,27,883,118,58,1978,482⟩,5568,1866,2960,314⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 222885 250856344648813255 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 222885 250856344648813255 ⟨9,595,31,23003054002310430⟩ ⟨10,506,28,17596869649323636⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 4999103350679796624 61887532433794920 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨340995,83006273667124310,185743054449848636⟩,⟨281940,75072671486338481,193676656630634465⟩,⟨222885,17892983468159691,250856344648813255⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131419597706234446465,150729169605130513,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[51065],[82593,75394],[85418,78748,38850]],[]⟩,0⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,360931,360931⟩
def g1 : Grid := ⟨2850,922,2092,⟨510131160,1681451249478,611765521136,12928609132058928⟩,3682084948080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12779872776207096
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 922 461 192000 6675464905945673472 := approveClipFast 2850 922 461 192000 81 585 2322 6675464905945673472 (by decide +kernel)
theorem e1 : Band.Earn 2850 922 461 4258 113279326333849728 := approveClipFast 2850 922 461 4258 81 585 2322 113279326333849728 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,192000,4258,27,658,273,479,771,461,922,11⟩,640,658,487,6,5,0,1301,99350,1409397,52492,1195887,44540,1658,⟨2230,6,475,70,32,51,12,90,34,3003800600051,459,153⟩,⟨59864,6,475,142,736,452,26,838,111,55,1687,393⟩,3741,1248,2551,278⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 340995 184180922641505820 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 340995 184180922641505820 ⟨10,658,30,21656034308335834⟩ ⟨8,578,38,39885650951861829⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 6675464905945673472 113279326333849728 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 922 461 3561 88916938860671424 := approveClipFast 2850 922 461 3561 81 585 2322 88916938860671424 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,192000,3561,27,642,267,500,751,461,922,11⟩,624,642,507,5,4,0,1350,117222,1032211,38444,902668,33619,1252,⟨3045,6,475,82,38,54,14,100,39,3004400710054,538,179⟩,⟨81739,6,475,167,829,452,26,838,111,55,1837,443⟩,4676,1556,2727,294⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 270510 208532641063657156 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 270510 208532641063657156 ⟨10,642,31,22889796782971302⟩ ⟨10,547,32,24164010486283343⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 6675464905945673472 88916938860671424 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,192000,3561,27,642,267,516,751,461,922,11⟩,624,642,522,4,3,0,1292,129237,899448,33499,802091,29873,1112,⟨3494,6,475,98,36,61,14,112,39,3004100870061,631,211⟩,⟨93805,6,475,184,788,460,27,872,117,57,1973,483⟩,5832,1952,2921,312⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 240030 259384870779309321 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 240030 259384870779309321 ⟨10,642,31,22889796782971302⟩ ⟨11,547,28,17744802649689626⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 6675464905945673472 88916938860671424 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨340995,84233922326023126,184180922641505820⟩,⟨270510,59882203903871790,208532641063657156⟩,⟨240030,9029974188219625,259384870779309321⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163536470029407108397,174367451663530543,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[37727],[71188,67394],[79806,76832,52650]],[]⟩,929067⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 792239564581152473149169609353953178 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s1 792239564581152473149169609353953178 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,393849,393849⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 192000 8990736206774506776 := approveClipFast 3070 994 497 192000 87 630 2500 8990736206774506776 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 5094 188298735215931144 := approveClipFast 3070 994 497 5094 87 630 2500 188298735215931144 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,192000,5094,27,720,298,513,845,497,994,11⟩,702,720,521,7,6,0,1451,111012,1997542,74397,1658545,61772,2300,⟨1965,6,512,66,30,46,12,84,33,3003500570046,432,145⟩,⟨52756,6,512,133,701,452,26,838,111,55,1633,375⟩,3408,1144,2525,277⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 394335 179600999174903007 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 394335 179600999174903007 ⟨11,720,30,21886836894493926⟩ ⟨9,643,39,41020979220480227⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 8990736206774506776 188298735215931144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 3837 129099651710055840 := approveClipFast 3070 994 497 3837 87 630 2500 129099651710055840 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,192000,3837,27,694,289,523,811,497,994,11⟩,676,694,530,6,5,0,1418,123127,1493299,55617,1267559,47209,1758,⟨2629,6,512,76,35,53,13,95,36,3004100660053,500,167⟩,⟨70569,6,512,154,808,452,26,838,111,55,1759,417⟩,4150,1388,2534,277⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 325755 191616741107715529 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 325755 191616741107715529 ⟨11,694,31,23105087150881054⟩ ⟨9,592,36,35628723987291302⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 8990736206774506776 129099651710055840 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,192000,3837,27,694,289,549,811,497,994,11⟩,676,694,555,5,4,0,1434,143535,1241412,46236,1076055,40077,1492,⟨3162,6,512,88,36,56,14,105,38,3004200770056,573,191⟩,⟨84887,6,512,171,824,452,26,838,111,55,1861,451⟩,5014,1672,2780,301⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 276225 226529461597208705 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 276225 226529461597208705 ⟨11,694,31,23105087150881054⟩ ⟨11,592,30,21886836894493926⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 8990736206774506776 129099651710055840 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨394335,88389746020657939,179600999174903007⟩,⟨325755,76374004087845417,191616741107715529⟩,⟨276225,41461283598352241,226529461597208705⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204258276946210603501,202260914591275351,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[58441],[71713,55168],[75309,60918,38564]],[]⟩,928183⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 319870810463307675871012587544320000 182855398342951976506423109496000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s2 1294965773387412125526605306394273178 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,428433,428433⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 192000 11986943381890385760 := approveClipFast 3300 1068 534 192000 94 677 2688 11986943381890385760 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 5373 263529279679921848 := approveClipFast 3300 1068 534 5373 94 677 2688 263529279679921848 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,192000,5373,27,775,321,552,909,534,1068,11⟩,757,775,560,8,7,0,1671,128283,2521328,93906,2068974,77058,2870,⟨1935,6,550,64,31,45,12,82,32,3003600550045,421,141⟩,⟨51940,6,550,132,694,434,24,734,106,53,1523,368⟩,3300,1094,2481,274⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 424815 179723776280403359 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 424815 179723776280403359 ⟨12,775,30,22323497263219836⟩ ⟨9,691,39,44704529933901731⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 11986943381890385760 263529279679921848 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1068 534 4124 185070406024658304 := approveClipFast 3300 1068 534 4124 94 677 2688 185070406024658304 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,192000,4124,27,749,311,565,877,534,1068,11⟩,731,749,572,6,5,0,1657,144315,1899409,70742,1591873,59288,2208,⟨2568,6,550,81,32,52,13,94,36,3003800700052,526,175⟩,⟨68947,6,550,154,744,452,26,838,111,55,1759,417⟩,4358,1450,2504,276⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 350520 197162036165994422 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 350520 197162036165994422 ⟨12,749,31,23532284788976043⟩ ⟨10,639,36,35439799781409002⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 11986943381890385760 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,192000,4124,27,749,311,603,877,534,1068,11⟩,731,749,609,5,4,0,1762,176954,1468300,54686,1264591,47099,1754,⟨3322,6,550,95,35,58,14,106,40,3004100830058,613,205⟩,⟨89190,6,550,177,808,438,27,852,114,56,1911,466⟩,5428,1816,2849,310⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 278130 249736397295542441 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 278130 249736397295542441 ⟨12,749,31,23532284788976043⟩ ⟨13,639,28,18701762764778252⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 11986943381890385760 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨424815,87750682800021587,179723776280403359⟩,⟨350520,70312422914430524,197162036165994422⟩,⟨278130,17738061784882505,249736397295542441⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253831761498758587309,233759778414149179,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[40884],[64881,58861],[69877,64788,40651]],[]⟩,929525⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 511594176410794208983549684591419760 367302342640685267348911020340368000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s3 2173862292438891601859066011326060938 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,458442,458442⟩
def g1 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35644548968002872
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1132 566 192000 15145501408278102216 := approveClipFast 3500 1132 566 192000 99 718 2851 15145501408278102216 (by decide +kernel)
theorem e1 : Band.Earn 3500 1132 566 5580 343867133760326856 := approveClipFast 3500 1132 566 5580 99 718 2851 343867133760326856 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,192000,5580,27,823,340,587,967,566,1132,11⟩,805,823,595,8,7,0,1894,145809,3040760,113252,2473645,92130,3431,⟨1915,6,584,67,29,68,11,107,31,3003400570015,446,145⟩,⟨51396,6,584,132,666,434,24,734,106,53,1523,368⟩,3500,1152,2442,271⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 449580 182555191693400789 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 449580 182555191693400789 ⟨13,823,30,22594348727779912⟩ ⟨10,732,39,43734662885341523⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 15145501408278102216 343867133760326856 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3500 1132 566 4374 248111469480376008 := approveClipFast 3500 1132 566 4374 99 718 2851 248111469480376008 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,192000,4374,27,797,331,612,933,566,1132,11⟩,779,797,619,6,5,0,1978,172848,2172050,80897,1811947,67485,2513,⟨2680,6,584,86,31,54,13,96,36,3003600750054,555,185⟩,⟨71952,6,584,159,724,452,26,838,111,55,1789,427⟩,4637,1546,2558,282⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 352425 207561106493526895 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 352425 207561106493526895 ⟨12,797,31,25470533192630398⟩ ⟨12,680,33,28160730964805167⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 15145501408278102216 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,192000,4374,27,797,331,642,933,566,1132,11⟩,779,797,648,5,4,0,1995,200595,1784044,66446,1519745,56602,2108,⟨3263,6,584,100,33,57,14,106,39,3003800880057,640,213⟩,⟨87601,6,584,179,745,430,27,846,112,56,1917,468⟩,5670,1888,2823,309⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 295275 259701606018925197 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 295275 259701606018925197 ⟨12,797,31,25470533192630398⟩ ⟨14,680,28,19111252559126234⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 15145501408278102216 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨449580,84408006382612157,182555191693400789⟩,⟨352425,59402091582486051,207561106493526895⟩,⟨295275,7261592057087749,259701606018925197⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302922737919579193345,262986241604470273,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[28547],[57809,55338],[65027,63098,43254]],[]⟩,942244⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 694927196094042685500675190916382720 383815194553339173384393673727865782 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s4 3252604683086273460744134875970309440 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,488423,488423⟩
def g1 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 192000 18931558750973402472 := approveClipFast 3700 1198 599 192000 105 759 3014 18931558750973402472 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5180 383167388421384552 := approveClipFast 3700 1198 599 5180 105 759 3014 383167388421384552 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,192000,5180,27,858,356,625,1005,599,1198,11⟩,840,858,633,8,7,0,2189,169003,3257167,121312,2646216,98557,3670,⟨2112,6,617,71,30,68,11,107,31,3003600610015,470,155⟩,⟨56700,6,617,138,723,434,24,734,106,53,1559,380⟩,3700,1218,2403,268⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 443865 187591887381670404 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 443865 187591887381670404 ⟨13,858,31,25694170632162064⟩ ⟨11,748,39,43093362553461387⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 18931558750973402472 383167388421384552 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 4624 327965024661728616 := approveClipFast 3700 1198 599 4624 105 759 3014 327965024661728616 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,192000,4624,27,844,351,648,987,599,1198,11⟩,826,844,655,7,6,0,2210,193382,2602629,96934,2150596,80098,2983,⟨2643,6,617,80,33,53,13,95,36,3003900690053,521,173⟩,⟨70960,6,617,155,789,452,26,838,111,55,1765,419⟩,4246,1410,2540,282⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 373380 200718634939074860 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 373380 200718634939074860 ⟨13,844,31,25694170632162064⟩ ⟨12,721,33,30338206843750386⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 18931558750973402472 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,192000,4624,27,844,351,670,987,599,1198,11⟩,826,844,676,6,5,0,2133,214698,2283330,85042,1909321,71112,2648,⟨3013,6,617,91,33,54,14,101,38,3003900790054,587,195⟩,⟨80882,6,617,168,780,452,26,838,111,55,1843,445⟩,4984,1656,2712,299⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 331470 231793418903669228 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 331470 231793418903669228 ⟨13,844,31,25694170632162064⟩ ⟨14,721,29,21836143915558385⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 18931558750973402472 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨443865,78798047656298542,187591887381670404⟩,⟨373380,65671300098894086,200718634939074860⟩,⟨331470,34596516134299718,231793418903669228⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357967112594530361077,293933754235273483,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[45619],[56548,44006],[60107,49524,32951]],[]⟩,945373⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1088308920939594993831937065607440000 206501655757621556451355609976064000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s5 4547415259783490011027427551553813440 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,524587,524587⟩
def g1 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64377092606417448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1274 637 192000 24282302548502508480 := approveClipFast 3940 1274 637 192000 112 809 3210 24282302548502508480 (by decide +kernel)
theorem e1 : Band.Earn 3940 1274 637 4956 452256134732011008 := approveClipFast 3940 1274 637 4956 112 809 3210 452256134732011008 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,192000,4956,27,902,374,671,1057,637,1274,11⟩,884,902,679,8,7,0,2586,200235,3578308,133273,2900842,108041,4023,⟨2325,6,657,75,31,68,11,107,31,3003700650015,494,163⟩,⟨62407,6,657,145,751,434,24,734,106,53,1601,394⟩,3940,1298,2389,267⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 440055 191164261382125013 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 440055 191164261382125013 ⟨14,902,31,26440708240560040⟩ ⟨12,772,37,39701855673463687⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 24282302548502508480 452256134732011008 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3940 1274 637 4924 448179225099835392 := approveClipFast 3940 1274 637 4924 112 809 3210 448179225099835392 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,192000,4924,27,902,374,705,1057,637,1274,11⟩,884,902,711,7,6,0,2327,234368,3007382,112009,2474057,92145,3431,⟨2766,6,657,85,33,55,13,98,36,3003800740055,551,183⟩,⟨74254,6,657,160,768,452,26,838,111,55,1795,429⟩,4530,1506,2598,289⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 375285 214813492094984031 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 375285 214813492094984031 ⟨14,902,31,26440708240560040⟩ ⟨14,771,31,26440708240560040⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 24282302548502508480 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,192000,4924,27,902,374,728,1057,637,1274,11⟩,884,902,734,6,5,0,2566,258769,2623695,97718,2185349,81392,3031,⟨3170,6,657,96,33,56,14,105,38,3003800840056,615,205⟩,⟨85113,6,657,174,770,452,26,838,111,55,1879,457⟩,5269,1758,2781,308⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 331470 253152392662922593 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 331470 253152392662922593 ⟨14,902,31,26440708240560040⟩ ⟨16,771,28,20521258935588501⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 24282302548502508480 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨440055,74445911307203933,191164261382125013⟩,⟨375285,50796680594344915,214813492094984031⟩,⟨331470,12457780026406353,253152392662922593⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432839427792821022997,333507552417089803,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[30391],[48703,44320],[55356,52063,37690]],[]⟩,937954⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1717488785808885648875454926865000000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s6 6264904045592375659902882478418813440 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,554491,554491⟩
def g1 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82577795969366832
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1340 670 192000 29623400202187394928 := approveClipFast 4140 1340 670 192000 118 850 3372 29623400202187394928 (by decide +kernel)
theorem e1 : Band.Earn 4140 1340 670 5174 574707400070996160 := approveClipFast 4140 1340 670 5174 118 850 3372 574707400070996160 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,192000,5174,27,949,394,707,1111,670,1340,11⟩,931,949,715,8,8,0,2866,222289,4172823,155415,3360744,125169,4661,⟨2313,6,690,79,29,68,11,107,31,3003400690015,518,169⟩,⟨62095,6,690,144,777,434,24,734,106,53,1595,392⟩,4140,1364,2375,267⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 461010 199907742048265345 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 461010 199907742048265345 ⟨15,949,31,26910585947643023⟩ ⟨12,812,37,42419799274559718⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 29623400202187394928 574707400070996160 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,192000,5174,27,949,394,742,1111,670,1340,11⟩,931,949,748,7,6,0,2571,259281,3521100,131142,2874880,107074,3987,⟨2741,6,690,89,31,55,13,97,36,3003600780055,571,191⟩,⟨73588,6,690,161,729,452,26,838,111,55,1801,431⟩,4704,1574,2586,289⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 394335 222558578560728349 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 394335 222558578560728349 ⟨15,949,31,26910585947643023⟩ ⟨15,812,31,26910585947643023⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 29623400202187394928 574707400070996160 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,192000,5174,27,949,394,766,1111,670,1340,11⟩,931,949,772,6,5,0,2833,286062,3074205,114497,2541716,94665,3525,⟨3140,6,690,101,31,56,14,103,39,3003600890056,643,215⟩,⟨84286,6,690,176,725,452,26,838,111,55,1891,461⟩,5540,1854,2768,307⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 348615 264496240284794640 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 348615 264496240284794640 ⟨15,949,31,26910585947643023⟩ ⟨17,812,28,21197444930762754⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 29623400202187394928 574707400070996160 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨461010,64979750710211601,199907742048265345⟩,⟨394335,42328914197748597,222558578560728349⟩,⟨348615,391252473682306,264496240284794640⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨502230723313311344353,368249741096386969,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[8963],[43601,43465],[50334,50232,35352]],[]⟩,951220⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 1776645225333578118822604132075794704 216247989733404925586847099518976000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s7 8257797260659358704312333710013584144 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 600 48329 1800 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,192000,585491,585491⟩
def g1 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105739412564249544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1408 704 192000 36087756160564631520 := approveClipFast 4350 1408 704 192000 123 893 3543 36087756160564631520 (by decide +kernel)
theorem e1 : Band.Earn 4350 1408 704 5437 736021478717123544 := approveClipFast 4350 1408 704 5437 123 893 3543 736021478717123544 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,192000,5437,27,999,414,744,1171,704,1408,11⟩,981,999,752,9,8,0,3174,246570,4911855,182940,3929264,146344,5450,⟨2276,6,725,75,31,68,11,107,31,2003200730015,542,175⟩,⟨61102,6,725,144,725,434,24,734,106,53,1595,392⟩,4350,1432,2357,266⟩
theorem ts0 : SoundFracSemi r0 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 600 635 48329 1800 485775 205811233495636099 :=
  widthWindow (d:=d0) r0 g0 g0loss 600 635 48329 1800 485775 205811233495636099 ⟨16,999,31,27583667989976314⟩ ⟨13,854,37,42417582454738697⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 600 635 g0 g1 g0loss 36087756160564631520 736021478717123544 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,192000,5437,27,999,414,769,1171,704,1408,11⟩,981,999,776,8,7,0,3117,274092,4393938,163650,3544188,132002,4916,⟨2544,6,725,83,31,68,11,107,31,3003600720015,536,179⟩,⟨68305,6,725,153,747,434,24,734,106,53,1649,410⟩,4350,1436,2492,280⟩
theorem ts1 : SoundFracSemi r1 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 600 635 48329 1800 438150 209906826977768744 :=
  widthWindow (d:=d0) r1 g0 g0loss 600 635 48329 1800 438150 209906826977768744 ⟨16,999,31,27583667989976314⟩ ⟨15,854,33,31728584644013807⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 600 635 g0 g1 g0loss 36087756160564631520 736021478717123544 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,192000,5437,27,999,414,794,1171,704,1408,11⟩,981,999,800,7,6,0,2998,302864,3876021,144361,3159112,117660,4382,⟨2884,6,725,93,31,58,13,101,37,3003600820058,596,199⟩,⟨77431,6,725,166,733,452,26,838,111,55,1831,441⟩,4955,1656,2654,297⟩
theorem ts2 : SoundFracSemi r2 635 48329 1800 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 600 635 48329 1800 390525 238664285296586070 :=
  widthWindow (d:=d0) r2 g0 g0loss 600 635 48329 1800 390525 238664285296586070 ⟨16,999,31,27583667989976314⟩ ⟨17,854,29,24058415610121464⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 600 635 g0 g1 g0loss 36087756160564631520 736021478717123544 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨485775,58248322462616847,205811233495636099⟩,⟨438150,54152728980484202,209906826977768744⟩,⟨390525,25395270661666876,238664285296586070⟩]
theorem gate : doorsRank d0 600 635 48329 1800 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨581728720592550090625,406285298436276433,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 600 635 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 635 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48329,1800,stops,ticket,⟨[[],[34979],[45089,36469],[46204,38135,18936]],[]⟩,952140⟩
theorem okPage : ValidRank page 600 635 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2672049414522655902982288423355904000 15046357221797624970496006164873216000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 600 635 270118005630602946 page s8 25976203896979639577790628298242704144 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 600 635 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan600to635
