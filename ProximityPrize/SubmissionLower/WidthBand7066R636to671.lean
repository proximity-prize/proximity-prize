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
namespace Koala7054.Scan636to671
def s8 : List Frame := [⟨0,350262,0,716,371,0,[]⟩,
⟨350262,38247,2850,469,130,1138055452892502027242946923733,[813115653393300236750684060160,715310226496328105171722152960,683549262564900548451084450000,497407845183020169486817528800,377226852590491775899659141120,372799550072492776392127787390,305294084734607303152103742820]⟩,
⟨388509,37081,2850,469,130,1138055452892502027242946923733,[736856977983182351427377656320,642186951361667362878019752960,601566126027127114820985018000,431806689181309555769088232800,319802871289369547601330831360,328430612754155751291898318080,235543554706959474272967651410]⟩,
⟨425590,58377,3300,543,92,1226884348694207066333484117949,[521468015188098279471682649088,405512163587581995876039972864,371411509619988667991482120800,262443601418052436134876002880,226322031989399987533249511424]⟩,
⟨483967,95458,3070,505,112,1211457210872807941075437292933,[513136357766810789658243330048,437461943046144218584406728704,390546342300943720381406716800,270971452402485723146278944000,188830163464616961173511733248,165008449741257096154887075712]⟩,
⟨579425,95458,3300,543,92,1226884348694207066333484117949,[332171323542729654815540296704,275377421620990368630579492864,230714627110576559084354220000,152712163956062412082463987520,97319589666269444827175190528]⟩,
⟨674883,95458,2792,576,135,613484514413801811222855148381,[371935843861693818456774362880,297252117855557519275182481920,228105727616692220068192419000,140828016145871155525083752400]⟩,
⟨770341,143187,2232,609,182,225016245421609122688585934279,[366755844698442817596192474624,278790201446535501453360774144,187957592496769892508488977200]⟩,
⟨913528,477290,1912,649,209,76638813377510395295584307788,[234470946449024825017015540992,157626657491120784106002390528]⟩,
⟨1390818,2130804487,0,716,371,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,330819,330819⟩
def g1 : Grid := ⟨2650,858,1945,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2756399068452⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 203520 5300534415692563344 := approveClipFast 2650 858 429 203520 75 544 2158 5300534415692563344 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4508 93208104032777712 := approveClipFast 2650 858 429 4508 75 544 2158 93208104032777712 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,203520,4508,26,609,253,442,713,429,858,11⟩,592,609,450,6,5,0,1241,84161,1188006,46866,1014595,40025,1579,⟨2126,6,442,66,33,49,12,88,34,3003900560049,436,145⟩,⟨53883,6,442,134,728,471,26,867,112,56,1668,378⟩,3542,1178,2583,280⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 336171 175170804651833078 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 336171 175170804651833078 ⟨10,609,29,18678079411529239⟩ ⟨8,544,35,31656714612471513⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 5300534415692563344 93208104032777712 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3311 61887532433794920 := approveClipFast 2650 858 429 3311 75 544 2158 61887532433794920 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,203520,3311,26,585,244,453,683,429,858,11⟩,568,585,460,4,4,0,1237,95330,835339,32954,737951,29112,1148,⟨3024,6,442,91,34,54,14,100,39,3003900790054,586,195⟩,⟨76630,6,442,160,865,471,26,867,112,56,1824,430⟩,5256,1750,2640,283⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 265716 216888892606291891 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 265716 216888892606291891 ⟨10,585,30,19788256137483235⟩ ⟨9,496,32,24318642430367883⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 5300534415692563344 61887532433794920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,203520,3311,26,585,244,475,683,429,858,11⟩,568,585,481,4,3,0,1242,110420,675598,26652,615001,24261,957,⟨3738,6,442,92,41,65,14,116,40,3004800810065,602,201⟩,⟨94749,6,442,182,842,464,27,889,115,57,1978,477⟩,5606,1872,2936,311⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 221430 254139773841340671 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 221430 254139773841340671 ⟨10,585,30,19788256137483235⟩ ⟨11,496,27,15219177992255457⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 5300534415692563344 61887532433794920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨336171,93578523465139868,175170804651833078⟩,⟨265716,51860435510681055,216888892606291891⟩,⟨221430,14609554275632275,254139773841340671⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131491446942381524353,150811565518143217,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[47695],[72954,65296],[88900,83989,67823]],[]⟩,0⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,360942,360942⟩
def g1 : Grid := ⟨2850,922,2092,⟨510131160,1681451249478,611765521136,12928609132058928⟩,3682084948080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12779872776207096
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 922 461 203520 7078125886851002112 := approveClipFast 2850 922 461 203520 81 585 2322 7078125886851002112 (by decide +kernel)
theorem e1 : Band.Earn 2850 922 461 5451 154978506040451904 := approveClipFast 2850 922 461 5451 81 585 2322 154978506040451904 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,203520,5451,26,666,276,474,781,461,922,11⟩,649,666,482,7,6,0,1391,94515,1671754,65950,1397423,55128,2174,⟨1880,6,475,62,31,44,12,81,32,3003700530044,411,137⟩,⟨47648,6,475,126,683,471,26,867,112,56,1620,362⟩,3234,1078,2575,281⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 386496 171955601027015574 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 386496 171955601027015574 ⟨11,666,29,18810703924497086⟩ ⟨9,604,36,32619093049756988⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 7078125886851002112 154978506040451904 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 922 461 3561 88916938860671424 := approveClipFast 2850 922 461 3561 81 585 2322 88916938860671424 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,203520,3561,26,632,263,498,739,461,922,11⟩,615,632,504,5,4,0,1323,117752,999641,39435,875758,34548,1362,⟨3144,6,475,82,39,56,14,104,38,3004500720056,539,181⟩,⟨79685,6,475,165,815,471,26,867,112,56,1854,440⟩,4700,1580,2692,290⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 269742 211142642969805810 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 269742 211142642969805810 ⟨10,632,30,21666686436315783⟩ ⟨10,536,30,21666686436315783⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 7078125886851002112 88916938860671424 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,203520,3561,26,632,263,514,739,461,922,11⟩,615,632,520,4,3,0,1456,129767,862991,34045,771225,30424,1200,⟨3642,6,475,98,38,63,14,114,40,3004300860063,633,211⟩,⟨92301,6,475,183,775,453,27,879,114,57,1974,478⟩,5867,1956,2897,309⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 237534 265178118695680348 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 237534 265178118695680348 ⟨10,632,30,21666686436315783⟩ ⟨12,536,27,15500467783092708⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 7078125886851002112 88916938860671424 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨386496,96459243940513372,171955601027015574⟩,⟨269742,57272201997723136,211142642969805810⟩,⟨237534,3236726271848598,265178118695680348⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163625878083144020629,174462769418047507,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[26694],[70120,68767],[83494,82546,61747]],[]⟩,929067⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 402535404968320720690311587839672703 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s1 402535404968320720690311587839672703 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,393862,393862⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 203520 9533276733415464216 := approveClipFast 3070 994 497 203520 87 630 2500 9533276733415464216 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 4942 181140214378307400 := approveClipFast 3070 994 497 4942 87 630 2500 181140214378307400 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,203520,4942,26,707,293,514,829,497,994,11⟩,690,707,522,7,6,0,1674,114318,1902517,75054,1582927,62446,2463,⟨2063,6,512,67,31,48,12,86,33,3003700580048,440,147⟩,⟨52294,6,512,133,676,471,26,867,112,56,1662,376⟩,3489,1166,2476,272⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 388509 177782058424004003 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 388509 177782058424004003 ⟨11,707,30,21897346178070276⟩ ⟨9,627,36,35646687468115502⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 9533276733415464216 181140214378307400 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 3837 129099651710055840 := approveClipFast 3070 994 497 3837 87 630 2500 129099651710055840 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,203520,3837,26,683,284,529,799,497,994,11⟩,666,683,536,5,5,0,1681,130366,1375526,54264,1176051,46395,1830,⟨2854,6,512,88,33,57,13,100,37,3003800770057,568,189⟩,⟨72329,6,512,156,814,471,26,867,112,56,1800,422⟩,4891,1628,2566,280⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 310002 208856380241276299 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 310002 208856380241276299 ⟨11,683,30,21897346178070276⟩ ⟨11,580,32,24375143234033306⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 9533276733415464216 129099651710055840 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,203520,3837,26,683,284,547,799,497,994,11⟩,666,683,553,5,4,0,1620,144657,1194860,47137,1038631,40974,1616,⟨3285,6,512,88,38,58,14,106,39,3004400770058,574,191⟩,⟨83265,6,512,170,801,471,26,867,112,56,1884,450⟩,5039,1678,2753,298⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 273768 228587781110451316 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 273768 228587781110451316 ⟨11,683,30,21897346178070276⟩ ⟨12,580,28,18148245902745200⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 9533276733415464216 129099651710055840 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨388509,90208686771556943,177782058424004003⟩,⟨310002,59134364954284647,208856380241276299⟩,⟨273768,39402964085109630,228587781110451316⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204369948275536300501,202371480263875051,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[57442],[65813,45547],[75810,62549,53045]],[]⟩,928183⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 157288613762697647105094516996345790 361330434762869724336562468662000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s2 921154453493888092131968573498018493 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,428448,428448⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 203520 12710599286220758880 := approveClipFast 3300 1068 534 203520 94 677 2688 12710599286220758880 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 6017 303983654887279512 := approveClipFast 3300 1068 534 6017 94 677 2688 303983654887279512 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,203520,6017,26,773,320,550,907,534,1068,11⟩,756,773,558,8,7,0,1860,127268,2679354,105700,2188001,86316,3405,⟨1821,6,550,63,29,69,11,109,31,3003500530015,424,137⟩,⟨46144,6,550,125,632,412,24,709,104,52,1456,352⟩,3300,1086,2475,273⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 448899 175910485240656784 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 448899 175910485240656784 ⟨13,773,29,19759645308522870⟩ ⟨10,698,37,37167863332770801⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 12710599286220758880 303983654887279512 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1068 534 4124 185070406024658304 := approveClipFast 3300 1068 534 4124 94 677 2688 185070406024658304 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,203520,4124,26,737,307,563,861,534,1068,11⟩,720,737,570,6,5,0,1866,144933,1842340,72680,1545176,60957,2404,⟨2648,6,550,81,33,53,13,95,36,3003900700053,527,175⟩,⟨67108,6,550,153,710,471,26,867,112,56,1782,416⟩,4371,1452,2471,272⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 350262 192930930598879858 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 350262 192930930598879858 ⟨12,737,30,22333919821159380⟩ ⟨11,627,33,28145408897371777⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 12710599286220758880 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,203520,4124,26,737,307,600,861,534,1068,11⟩,720,737,606,5,4,0,1974,176676,1408284,55556,1216690,47998,1893,⟨3464,6,550,95,37,61,14,111,39,3004200840061,615,205⟩,⟨87793,6,550,176,795,471,26,867,112,56,1920,462⟩,5466,1822,2826,307⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 275781 255303601702356991 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 275781 255303601702356991 ⟨12,737,30,22333919821159380⟩ ⟨14,627,27,16628038537270322⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 12710599286220758880 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨448899,91563973839768162,175910485240656784⟩,⟨350262,74543528481545088,192930930598879858⟩,⟨275781,12170857378067955,255303601702356991⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253970535460114945045,233887562908952455,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[36018],[66151,62317],[70867,67562,40314]],[]⟩,929525⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 348652859032364535557618262787849472 676452742915129588223517595461623770 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s3 1946260055441382215913104431747491735 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,458459,458459⟩
def g1 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35644548968002872
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1132 566 203520 16060182380504498376 := approveClipFast 3500 1132 566 203520 99 718 2851 16060182380504498376 (by decide +kernel)
theorem e1 : Band.Earn 3500 1132 566 5430 331957225267795656 := approveClipFast 3500 1132 566 5430 99 718 2851 331957225267795656 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,203520,5430,26,807,335,587,945,566,1132,11⟩,790,807,595,8,7,0,2167,148749,2879308,113588,2348023,92629,3654,⟨2022,6,584,67,31,69,11,109,31,3003700570015,448,147⟩,⟨51244,6,584,131,694,412,24,709,104,52,1492,364⟩,3500,1152,2405,267⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 442860 176652042861366141 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 442860 176652042861366141 ⟨13,807,30,22604603421651493⟩ ⟨11,713,36,35099535049083309⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 16060182380504498376 331957225267795656 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3500 1132 566 4374 248111469480376008 := approveClipFast 3500 1132 566 4374 99 718 2851 248111469480376008 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,203520,4374,26,784,326,619,917,566,1132,11⟩,767,784,625,6,5,0,2035,182261,1975546,77935,1660202,65495,2583,⟨2947,6,584,86,35,59,13,102,37,3004000750059,564,185⟩,⟨74687,6,584,161,758,471,26,867,112,56,1830,432⟩,4757,1562,2606,287⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 332145 214012664335787156 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 332145 214012664335787156 ⟨13,784,30,22604603421651493⟩ ⟨13,667,29,21452533234340743⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 16060182380504498376 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,203520,4374,26,784,326,639,917,566,1132,11⟩,767,784,645,5,4,0,2241,200939,1708663,67406,1459021,57558,2270,⟨3407,6,584,100,34,60,14,110,39,3003900880060,641,213⟩,⟨86353,6,584,178,735,471,26,867,112,56,1932,466⟩,5695,1894,2803,306⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 291885 263393042153817362 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 291885 263393042153817362 ⟨13,784,30,22604603421651493⟩ ⟨15,667,26,16215660687739394⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 16060182380504498376 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨442860,90311155214646805,176652042861366141⟩,⟨332145,52950533740225790,214012664335787156⟩,⟨291885,3570155922195584,263393042153817362⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨303088350717905928193,263130002714128897,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[22467],[55614,54329],[66503,65611,49480]],[]⟩,942244⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 612830818530732906249478074641940480 157659026538604846200311400014573098 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s4 2716749900510719968362893906404005313 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,488442,488442⟩
def g1 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 203520 20075319956928863592 := approveClipFast 3700 1198 599 203520 105 759 3014 20075319956928863592 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5096 374827462961292648 := approveClipFast 3700 1198 599 5096 105 759 3014 374827462961292648 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,203520,5096,26,842,350,625,985,599,1198,11⟩,825,842,632,8,7,0,2219,172758,3092648,122005,2518838,99368,3920,⟨2225,6,617,71,32,69,11,109,31,3003800600015,466,155⟩,⟨56378,6,617,138,706,412,24,709,104,52,1534,378⟩,3700,1218,2377,265⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 436821 178968615304087080 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 436821 178968615304087080 ⟨14,842,30,22982341508369973⟩ ⟨12,731,35,33375600639504168⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 20075319956928863592 374827462961292648 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 4624 327965024661728616 := approveClipFast 3700 1198 599 4624 105 759 3014 327965024661728616 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,203520,4624,26,831,346,646,971,599,1198,11⟩,814,831,652,7,6,0,2173,194727,2525527,99632,2089268,82421,3251,⟨2724,6,617,80,35,55,13,97,36,3004000700055,526,174⟩,⟨69038,6,617,153,774,471,26,867,112,56,1782,416⟩,4300,1424,2506,278⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 372405 198719708583005590 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 372405 198719708583005590 ⟨14,831,30,22982341508369973⟩ ⟨13,707,31,25705738817906931⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 20075319956928863592 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,203520,4624,26,831,346,667,971,599,1198,11⟩,814,831,673,6,5,0,2397,215074,2209922,87181,1852166,73068,2882,⟨3113,6,617,91,35,55,14,104,38,3004000790055,593,195⟩,⟨78898,6,617,167,750,471,26,867,112,56,1866,444⟩,5054,1662,2679,295⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 330132 233548863142115986 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 330132 233548863142115986 ⟨14,831,30,22982341508369973⟩ ⟨15,707,28,19615676353094171⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 20075319956928863592 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨436821,87421319733881866,178968615304087080⟩,⟨372405,67670226454963356,198719708583005590⟩,⟨330132,32841071895852960,233548863142115986⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨358162819049690753869,294094432769887927,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[44821],[57109,45713],[62222,53141,37791]],[]⟩,945373⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 925019167706756274130973230919760000 214440894413057845025384025263976000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s5 3856209962630534087519251162587741313 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,524608,524608⟩
def g1 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64377092606417448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1274 637 203520 25749990016085730240 := approveClipFast 3940 1274 637 203520 112 809 3210 25749990016085730240 (by decide +kernel)
theorem e1 : Band.Earn 3940 1274 637 5362 503981925690239136 := approveClipFast 3940 1274 637 5362 112 809 3210 503981925690239136 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,203520,5362,26,898,373,667,1051,637,1274,11⟩,881,898,674,8,8,0,2526,197040,3779172,149088,3051422,120378,4748,⟨2201,6,657,75,30,69,11,109,31,3003500650015,496,161⟩,⟨55787,6,657,137,712,412,24,709,104,52,1528,376⟩,3940,1298,2349,263⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 465003 186331398643221101 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 465003 186331398643221101 ⟨15,898,30,23830190051495216⟩ ⟨13,778,35,33923617123878479⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 25749990016085730240 503981925690239136 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3940 1274 637 4924 448179225099835392 := approveClipFast 3940 1274 637 4924 112 809 3210 448179225099835392 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,203520,4924,26,887,369,690,1037,637,1274,11⟩,870,887,696,7,6,0,2479,222479,3095928,122134,2536236,100054,3947,⟨2687,6,657,85,32,54,13,96,36,3003700740054,549,183⟩,⟨68098,6,657,154,718,471,26,867,112,56,1788,418⟩,4493,1498,2487,277⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 396561 207399500821480850 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 396561 207399500821480850 ⟨15,887,30,23830190051495216⟩ ⟨14,756,31,26452201564510612⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 25749990016085730240 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,203520,4924,26,887,369,724,1037,637,1274,11⟩,870,887,729,6,5,0,2450,258074,2511289,99070,2098611,82790,3266,⟨3312,6,657,97,34,58,14,107,39,3004000850058,629,207⟩,⟨83952,6,657,173,762,471,26,867,112,56,1902,456⟩,5433,1788,2762,305⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 328119 259932022866392839 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 328119 259932022866392839 ⟨15,887,30,23830190051495216⟩ ⟨17,756,26,17739197643338726⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 25749990016085730240 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨465003,79278774046107845,186331398643221101⟩,⟨396561,58210671867848096,207399500821480850⟩,⟨328119,5678149822936107,259932022866392839⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨433076068163085808429,333689863950421687,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[23326],[50969,49246],[56524,55135,36250]],[]⟩,937954⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1489785293595938227440342288498000000 299921447017159512353197680289680000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s6 5645916703243631827312791131375421313 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,554514,554514⟩
def g1 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82577795969366832
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1340 670 203520 31414590620439570288 := approveClipFast 4140 1340 670 203520 118 850 3372 31414590620439570288 (by decide +kernel)
theorem e1 : Band.Earn 4140 1340 670 5562 635035688463517344 := approveClipFast 4140 1340 670 5562 118 850 3372 635035688463517344 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,203520,5562,26,943,392,701,1103,670,1340,11⟩,926,943,708,9,8,0,2785,217598,4390067,173188,3523119,138987,5483,⟨2199,6,690,71,31,69,11,109,31,2003200690015,520,167⟩,⟨55723,6,690,137,709,412,24,709,104,52,1528,376⟩,4140,1364,2333,262⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 487146 196273464768365152 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 487146 196273464768365152 ⟨16,943,30,24414820689023439⟩ ⟨13,815,36,37967069012306714⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 31414590620439570288 635035688463517344 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4140 1340 670 5174 574707400070996160 := approveClipFast 4140 1340 670 5174 118 850 3372 574707400070996160 (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,203520,5174,26,934,388,727,1093,670,1340,11⟩,917,934,733,7,7,0,2755,247495,3636902,143475,2957827,116686,4603,⟨2654,6,690,89,30,53,13,96,38,3003500770053,570,191⟩,⟨67262,6,690,151,765,471,26,867,112,56,1770,412⟩,4677,1568,2472,277⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 416691 215973682614840105 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 416691 215973682614840105 ⟨15,934,30,25689084625642531⟩ ⟨15,796,31,26921897359131755⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 31414590620439570288 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,203520,5174,26,934,388,751,1093,670,1340,11⟩,917,934,757,6,6,0,3043,273700,3177614,125356,2614966,103160,4069,⟨3037,6,690,101,30,54,14,102,38,3003500890054,642,215⟩,⟨76984,6,690,163,780,471,26,867,112,56,1842,436⟩,5506,1844,2645,294⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 368379 256161321194404435 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 368379 256161321194404435 ⟨15,934,30,25689084625642531⟩ ⟨17,796,28,21205693033269886⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 31414590620439570288 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨487146,68614027990111794,196273464768365152⟩,⟨416691,48913810143636841,215973682614840105⟩,⟨368379,8726171564072511,256161321194404435⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨502505301035884482337,368451044412056425,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[25653],[45757,42841],[51250,48968,33728]],[]⟩,951220⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2099006551022967209118710803940352000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s7 7744923254266599036431501935315773313 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 636 48365 1908 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,203520,585516,585516⟩
def g1 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105739412564249544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1408 704 203520 38270675515071598560 := approveClipFast 4350 1408 704 203520 123 893 3543 38270675515071598560 (by decide +kernel)
theorem e1 : Band.Earn 4350 1408 704 5461 740569227372346392 := approveClipFast 4350 1408 704 5461 123 893 3543 740569227372346392 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,203520,5461,26,983,409,741,1149,704,1408,11⟩,966,983,748,9,8,0,3157,247061,4776936,188450,3825847,150929,5954,⟨2340,6,725,75,32,69,11,109,31,3003300730015,544,175⟩,⟨59316,6,725,142,711,412,24,709,104,52,1558,386⟩,4350,1432,2327,262⟩
theorem ts0 : SoundFracSemi r0 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 636 671 48365 1908 487146 202993757521942267 :=
  widthWindow (d:=d0) r0 g0 g0loss 636 671 48365 1908 487146 202993757521942267 ⟨16,983,30,26375696077549710⟩ ⟨14,839,35,36635104186159388⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 636 671 g0 g1 g0loss 38270675515071598560 740569227372346392 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4350 1408 704 5437 736021478717123544 := approveClipFast 4350 1408 704 5437 123 893 3543 736021478717123544 (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,203520,5437,26,982,408,764,1149,704,1408,11⟩,965,982,770,8,7,0,3036,273077,4263082,168178,3442990,135826,5358,⟨2623,6,725,83,32,69,11,109,31,3003700720015,538,179⟩,⟨66466,6,725,152,712,412,24,709,104,52,1618,406⟩,4350,1438,2458,276⟩
theorem ts1 : SoundFracSemi r1 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 636 671 48365 1908 438834 208963354131263384 :=
  widthWindow (d:=d0) r1 g0 g0loss 636 671 48365 1908 438834 208963354131263384 ⟨16,982,30,26375696077549710⟩ ⟨16,838,31,27594845924819531⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 636 671 g0 g1 g0loss 38270675515071598560 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,203520,5437,26,982,408,789,1149,704,1408,11⟩,965,982,795,7,6,0,3351,301749,3732968,147265,3048234,120252,4743,⟨2995,6,725,93,32,59,13,102,37,3003700820059,597,199⟩,⟨75904,6,725,164,732,471,26,867,112,56,1848,438⟩,4975,1660,2627,293⟩
theorem ts2 : SoundFracSemi r2 671 48365 1908 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 636 671 48365 1908 388509 242552072391075645 :=
  widthWindow (d:=d0) r2 g0 g0loss 636 671 48365 1908 388509 242552072391075645 ⟨16,982,30,26375696077549710⟩ ⟨18,838,28,22044954720598411⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 636 671 g0 g1 g0loss 38270675515071598560 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨487146,61065798436310679,202993757521942267⟩,⟨438834,55096201826989562,208963354131263384⟩,⟨388509,21507483567177301,242552072391075645⟩]
theorem gate : doorsRank d0 636 671 48365 1908 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨582046761166017839233,406507393808809777,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 636 671 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 671 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48365,1908,stops,ticket,⟨[[],[33076],[45342,38412],[46932,40577,21496]],[]⟩,952140⟩
theorem okPage : ValidRank page 636 671 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2649292067750290674667327539965952000 15708958809916538646437047260470784000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 636 671 270118005630602946 page s8 26103174131933428357535876735752509313 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 636 671 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan636to671
