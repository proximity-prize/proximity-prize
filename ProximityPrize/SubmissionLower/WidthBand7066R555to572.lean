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
namespace Koala7054.Scan555to572
def s8 : List Frame := [⟨0,324324,0,716,370,0,[]⟩,
⟨324324,118844,2850,469,130,1137636728766322666676208706663,[813115653393300236750684060160,715310226496328105171722152960,688773867371821625547651498000,502988306667569547186482920800,389103309193751107824066232320,379881537880183263682124739840,302769957325958921237591880000]⟩,
⟨443168,72072,3070,505,111,1211011480077584277214924292446,[573747432366001619556861882624,440827594026226810741342996992,459896154019562188507295316600,329071170487385274962421537360,238475504938682327521305821073,229848585975444877117678194048]⟩,
⟨515240,89991,3300,543,92,1226432941800523265239147530576,[385160307488744770131604405248,323513779373359346031990073344,287965503696588317822909887200,200593870288754903435922511680,132945646855853720412528574372]⟩,
⟨605231,100925,3272,576,94,975307825979415548203409739709,[310916625759071130990331120128,252818421086170932003415692288,251609717149117828097409212400,142544407580667852357731364000]⟩,
⟨706156,190916,2632,576,148,511329822673540139854163866642,[374764353506536598872655668224,292059400591313598676694317056,226361816528654813936162032800,143972961029547054479684406720]⟩,
⟨897072,177507,2072,649,195,105275152425545620637732528790,[251888380453219858161573876480,170263659491778122896389603840]⟩,
⟨1074579,334103,1432,682,249,9046255030685315399438536863,[115823894120027822144792118528]⟩,
⟨1408682,2130792233,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,330887,330887⟩
def g1 : Grid := ⟨2650,870,1947,⟨421252736,1293541974040,476467645200,9210235068530976⟩,2825929002024⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 9100826731902360
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 870 435 177600 4707696473030112912 := approveClipFast 2650 870 435 177600 69 567 2151 4707696473030112912 (by decide +kernel)
theorem e1 : Band.Earn 2650 870 435 4332 90187687012056336 := approveClipFast 2650 870 435 4332 69 567 2151 90187687012056336 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,177600,4332,29,635,262,447,747,435,870,11⟩,616,635,456,6,5,0,1059,83319,1283821,44270,1068990,36862,1271,⟨1967,6,442,66,30,46,12,84,33,3003500570046,432,145⟩,⟨57042,6,442,138,744,491,26,894,113,56,1719,387⟩,3417,1148,2605,286⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 322608 192609512733298576 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 322608 192609512733298576 ⟨9,635,32,24284787824378199⟩ ⟨6,568,42,56773463552242584⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 4707696473030112912 90187687012056336 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 870 435 3444 66522914509435920 := approveClipFast 2650 870 435 3444 69 567 2151 66522914509435920 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,177600,3444,29,617,256,467,723,435,870,11⟩,598,617,474,4,4,0,989,99206,935055,32243,803260,27699,955,⟨2701,6,442,91,30,54,13,96,36,3003400800054,585,194⟩,⟨78319,6,442,162,863,491,26,894,113,56,1863,435⟩,5096,1690,2722,296⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 257400 216760674221115512 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 257400 216760674221115512 ⟨9,617,32,24284787824378199⟩ ⟨8,532,35,31611905304611955⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 4707696473030112912 66522914509435920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,177600,3444,29,617,256,490,723,435,870,11⟩,598,617,496,4,3,0,996,115373,772130,26625,680910,23480,809,⟨3271,6,442,91,36,58,14,104,40,3004200790058,590,197⟩,⟨94845,6,442,182,844,465,27,898,114,57,1987,476⟩,5292,1768,2996,322⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 217932 242502699207730168 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 217932 242502699207730168 ⟨9,617,32,24284787824378199⟩ ⟨9,532,30,21722065508304159⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 4707696473030112912 66522914509435920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨322608,76139815383674370,192609512733298576⟩,⟨257400,51988653895857434,216760674221115512⟩,⟨217932,26246628909242778,242502699207730168⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131293908792654084865,150585030942767713,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[58091],[73052,57714],[83011,72051,56492]],[]⟩,0⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,361021,361021⟩
def g1 : Grid := ⟨2850,934,2094,⟨522153216,1723987001880,634090694640,13206978922284576⟩,3768501576996⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 13050700256358648
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 934 467 177600 6278370153248721168 := approveClipFast 2850 934 467 177600 74 610 2315 6278370153248721168 (by decide +kernel)
theorem e1 : Band.Earn 2850 934 467 3949 104171637194128728 := approveClipFast 2850 934 467 3949 74 610 2315 104171637194128728 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,177600,3949,29,673,278,487,791,467,934,11⟩,654,673,495,6,5,0,1157,102469,1430322,49322,1186805,40925,1411,⟨2197,6,475,70,32,50,12,90,35,3003800600050,459,153⟩,⟨63712,6,475,146,780,491,26,894,113,56,1767,403⟩,3658,1220,2535,280⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 319176 190651813826723323 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 319176 190651813826723323 ⟨9,673,32,26527707294558313⟩ ⟨7,587,41,51471504778614663⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 6278370153248721168 104171637194128728 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 934 467 3704 95460609693950928 := approveClipFast 2850 934 467 3704 74 610 2315 95460609693950928 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,177600,3704,29,667,276,514,783,467,934,11⟩,648,667,521,5,4,0,1221,123072,1126756,38854,958883,33065,1140,⟨2789,6,475,82,34,56,13,99,37,3004000710056,540,177⟩,⟨80877,6,475,166,828,491,26,894,113,56,1887,443⟩,4563,1496,2766,302⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 262548 208537628796043676 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 262548 208537628796043676 ⟨9,667,32,26527707294558313⟩ ⟨9,575,33,27972455648340163⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 6278370153248721168 95460609693950928 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,177600,3704,29,667,276,538,783,467,934,11⟩,648,667,544,4,3,0,1220,141742,926445,31947,809447,27912,962,⟨3392,6,475,98,35,60,14,109,39,3004000860060,634,209⟩,⟨98362,6,475,188,814,481,27,914,116,57,2039,490⟩,5737,1892,3051,329⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 221364 265136655497710129 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 221364 265136655497710129 ⟨9,667,32,26527707294558313⟩ ⟨11,575,28,17729871728726101⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 6278370153248721168 95460609693950928 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨319176,77763031140805623,190651813826723323⟩,⟨262548,59877216171485270,208537628796043676⟩,⟨221364,3278189469818817,265136655497710129⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163380064732118723497,174200708276229493,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[26822],[71209,69878],[77723,76610,47484]],[]⟩,929067⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 677709826358031978431786698627872000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s1 677709826358031978431786698627872000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,393954,393954⟩
def g1 : Grid := ⟨3070,1006,2256,⟨652313088,2319960684384,853244324352,19143371024858304⟩,5073142097472⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18916954196672448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 1006 503 177600 8445243010367225592 := approveClipFast 3070 1006 503 177600 80 657 2494 8445243010367225592 (by decide +kernel)
theorem e1 : Band.Earn 3070 1006 503 3990 138383995930169112 := approveClipFast 3070 1006 503 3990 80 657 2494 138383995930169112 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,177600,3990,29,721,298,539,847,503,1006,11⟩,702,721,547,6,5,0,1465,130666,1609891,55514,1332100,45935,1584,⟨2438,6,512,76,32,50,13,91,35,3003800660050,496,165⟩,⟨70700,6,512,154,814,491,26,894,113,56,1815,419⟩,4004,1332,2587,286⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 312312 191486094234859985 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 312312 191486094234859985 ⟨10,721,32,26485781275172579⟩ ⟨9,623,37,37345113763376456⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 8445243010367225592 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,177600,3990,29,721,298,556,847,503,1006,11⟩,702,721,563,5,4,0,1426,144248,1443009,49759,1208355,41668,1436,⟨2720,6,512,88,31,55,13,97,36,3003600770055,565,189⟩,⟨78877,6,512,166,768,491,26,894,113,56,1887,443⟩,4760,1594,2732,301⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 283140 216067565668699901 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 283140 216067565668699901 ⟨10,721,32,26485781275172579⟩ ⟨10,623,33,27900574718907915⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 8445243010367225592 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,177600,3990,29,721,298,574,847,503,1006,11⟩,702,721,580,4,4,0,1368,159259,1266316,43666,1077326,37149,1281,⟨3100,6,512,105,30,55,14,102,39,3003400920055,669,221⟩,⟨89884,6,512,175,874,491,26,894,113,56,1941,461⟩,5990,1980,2917,319⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 252252 264673799314772587 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 252252 264673799314772587 ⟨10,721,32,26485781275172579⟩ ⟨11,623,29,20691271860679316⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 8445243010367225592 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨312312,76504650960700961,191486094234859985⟩,⟨283140,51923179526861045,216067565668699901⟩,⟨252252,3316945880788359,264673799314772587⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204062925557473641001,202067497374704101,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[25005],[63039,61659],[71777,70720,49059]],[]⟩,928183⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 294402121701902055196837056432000000 300193419222122897892831778368000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s2 1272305367282056931521455533427872000 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,428554,428554⟩
def g1 : Grid := ⟨3300,1082,2425,⟨810788640,3099856333918,1140662315756,27488370364240176⟩,6777002100492⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 27162936112074672
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1082 541 177600 11274566331885623784 := approveClipFast 3300 1082 541 177600 86 706 2680 11274566331885623784 (by decide +kernel)
theorem e1 : Band.Earn 3300 1082 541 4390 205131639201364584 := approveClipFast 3300 1082 541 4390 86 706 2680 205131639201364584 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,177600,4390,29,781,323,566,917,541,1082,11⟩,762,781,574,7,6,0,1550,138334,2280264,78631,1843555,63572,2192,⟨2139,6,550,71,30,49,12,87,33,3003500620049,462,155⟩,⟨62029,6,550,144,772,491,26,894,113,56,1755,399⟩,3594,1206,2451,274⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 368940 193632360617588435 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 368940 193632360617588435 ⟨11,781,32,26714044869566329⟩ ⟨8,678,42,56539201370479368⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 11274566331885623784 205131639201364584 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1082 541 4289 198676972011473064 := approveClipFast 3300 1082 541 4289 86 706 2680 198676972011473064 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,177600,4289,29,778,322,591,913,541,1082,11⟩,759,778,598,6,5,0,1578,159824,1939618,66884,1591455,54878,1892,⟨2515,6,550,81,31,51,13,92,35,3003600710051,524,175⟩,⟨72924,6,550,158,775,491,26,894,113,56,1839,427⟩,4248,1420,2627,292⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 320892 201753711199836735 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 320892 201753711199836735 ⟨11,778,32,26714044869566329⟩ ⟨10,673,35,33747961774115774⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 11274566331885623784 198676972011473064 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,177600,4289,29,778,322,620,913,541,1082,11⟩,759,778,626,5,4,0,1591,185660,1606785,55407,1345965,46413,1600,⟨3036,6,550,94,33,54,14,102,38,3003800820054,603,201⟩,⟨88029,6,550,177,783,491,26,894,113,56,1953,465⟩,5167,1724,2886,318⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 271128 242560001314068548 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 271128 242560001314068548 ⟨11,778,32,26714044869566329⟩ ⟨12,673,29,21137227666030346⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 11274566331885623784 198676972011473064 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨368940,73842098462836511,193632360617588435⟩,⟨320892,65720747880588211,201753711199836735⟩,⟨271128,24914457766356398,242560001314068548⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253588998327269629609,233536239582207229,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[45838],[63450,54086],[65975,57478,31452]],[]⟩,929525⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 496521923260173367321868009753088000 389750818137242709615575734985688000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s3 2158578108679473008458899278166648000 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,458578,458578⟩
def g1 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 36465544062340800
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 574 177600 14263935431181752232 := approveClipFast 3500 1148 574 177600 91 749 2842 14263935431181752232 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 574 4549 266694536878421256 := approveClipFast 3500 1148 574 4549 91 749 2842 266694536878421256 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,177600,4549,29,828,342,610,973,574,1148,11⟩,809,828,618,7,6,0,1834,164342,2613984,90139,2102376,72497,2499,⟨2227,6,584,75,30,51,12,90,34,3003500650051,486,163⟩,⟨64575,6,584,148,747,491,26,894,113,56,1779,407⟩,3800,1276,2471,277⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 374088 193904580074864113 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 374088 193904580074864113 ⟨12,828,32,26772709049072598⟩ ⟨9,716,39,47963151378579910⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 14263935431181752232 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,177600,4549,29,828,342,640,973,574,1148,11⟩,809,828,647,6,5,0,1886,191639,2221887,76618,1814379,62566,2157,⟨2620,6,584,86,31,53,13,95,36,3003600750053,554,185⟩,⟨75971,6,584,162,773,491,26,894,113,56,1863,435⟩,4529,1514,2681,299⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 322608 212141453740151360 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 322608 212141453740151360 ⟨12,828,32,26772709049072598⟩ ⟨12,716,33,28137518560067598⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 14263935431181752232 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,177600,4549,29,828,342,670,973,574,1148,11⟩,809,828,676,5,4,0,1887,220736,1829790,63097,1526383,52634,1815,⟨3182,6,584,100,32,56,14,104,39,3003700880056,638,213⟩,⟨92250,6,584,182,789,491,26,894,113,56,1983,475⟩,5531,1848,2954,326⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 271128 264694098291010230 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 271128 264694098291010230 ⟨12,828,32,26772709049072598⟩ ⟨14,716,28,19096601276291738⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 14263935431181752232 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨374088,73058618001148833,193904580074864113⟩,⟨322608,54821744335861586,212141453740151360⟩,⟨271128,2269099785002716,264694098291010230⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302633024433216159745,262734754203113473,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[19287],[56294,55502],[61978,61326,38918]],[]⟩,942244⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 642178934471593070684590764482651772 599063483919863552799648428658540872 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s4 3399820527070929631943138471307840644 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,488575,488575⟩
def g1 : Grid := ⟨3700,1214,2719,⟨1143740416,4903314787840,1805403499200,48736000748762880⟩,10717502296536⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 48158331288414024
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1214 607 177600 17810916412236918336 := approveClipFast 3700 1214 607 177600 96 792 3004 17810916412236918336 (by decide +kernel)
theorem e1 : Band.Earn 3700 1214 607 4809 352182759671245248 := approveClipFast 3700 1214 607 4809 96 792 3004 352182759671245248 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,177600,4809,29,878,362,658,1033,607,1214,11⟩,859,878,665,7,6,0,1925,195703,2982780,102856,2388111,82350,2839,⟨2307,6,617,79,29,53,12,93,34,3003400690053,513,170⟩,⟨66874,6,617,151,749,491,26,894,113,56,1797,413⟩,4035,1338,2515,283⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 377520 198767854508845179 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 377520 198767854508845179 ⟨12,878,32,28870789318129835⟩ ⟨11,759,37,39401524083973937⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 17810916412236918336 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,177600,4809,29,878,362,679,1033,607,1214,11⟩,859,878,686,6,5,0,2123,216218,2672683,92163,2161188,74525,2569,⟨2574,6,617,90,29,52,13,94,36,3003300780052,574,191⟩,⟨74633,6,617,163,719,491,26,894,113,56,1869,437⟩,4686,1560,2657,298⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 341484 219413210968941902 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 341484 219413210968941902 ⟨12,878,32,28870789318129835⟩ ⟨12,759,32,28870789318129835⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 17810916412236918336 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,177600,4809,29,878,362,700,1033,607,1214,11⟩,859,878,706,5,5,0,2030,237615,2362596,81470,1934259,66699,2300,⟨2912,6,617,105,28,58,13,102,38,2003200920058,663,221⟩,⟨84429,6,617,171,811,491,26,894,113,56,1917,453⟩,5705,1902,2826,315⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 305448 261728472500217213 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 305448 261728472500217213 ⟨12,878,32,28870789318129835⟩ ⟨14,759,29,21819545557975109⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 17810916412236918336 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨377520,67622080529123767,198767854508845179⟩,⟨341484,46976724069027044,219413210968941902⟩,⟨305448,4661462537751733,261728472500217213⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357624754998975409177,293652672465523933,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[23263],[50561,48821],[57124,55773,38376]],[]⟩,945373⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1208469616937240229832727815064640000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s5 4608290144008169861775866286372480644 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,524759,524759⟩
def g1 : Grid := ⟨3940,1292,2895,⟨1379316655,6296340667118,2317232737326,66648410229633984⟩,13760360121300⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 65859581493362232
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1292 646 177600 22867454734129911816 := approveClipFast 3940 1292 646 177600 102 843 3200 22867454734129911816 (by decide +kernel)
theorem e1 : Band.Earn 3940 1292 646 5121 481750065329328144 := approveClipFast 3940 1292 646 5121 102 843 3200 481750065329328144 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,177600,5121,29,937,387,692,1101,646,1292,11⟩,918,937,700,8,7,0,2355,212036,3826439,131948,3023233,104251,3594,⟨2174,6,657,75,29,50,12,89,34,2003200680050,494,168⟩,⟨63033,6,657,146,745,491,26,894,113,56,1767,403⟩,3940,1298,2441,276⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 420420 200146156021335953 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 420420 200146156021335953 ⟨13,937,32,29469270101239358⟩ ⟨11,812,39,46649678178495977⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 22867454734129911816 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,177600,5121,29,937,387,725,1101,646,1292,11⟩,918,937,732,7,6,0,2412,246089,3270173,112766,2617677,90266,3112,⟨2544,6,657,84,30,51,13,93,35,3003500740051,540,181⟩,⟨73755,6,657,159,777,491,26,894,113,56,1845,429⟩,4302,1442,2640,297⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 363792 212738907274595106 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 363792 212738907274595106 ⟨13,937,32,29469270101239358⟩ ⟨13,812,32,29469270101239358⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 22867454734129911816 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,177600,5121,29,937,387,748,1101,646,1292,11⟩,918,937,754,6,5,0,2312,271110,2882475,99397,2335019,80519,2776,⟨2886,6,657,96,30,58,13,101,37,3003400850058,611,205⟩,⟨83675,6,657,173,756,491,26,894,113,56,1929,457⟩,5085,1706,2812,315⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 324324 247988416045198231 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 324324 247988416045198231 ⟨13,937,32,29469270101239358⟩ ⟨15,812,29,22669360155685475⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 22867454734129911816 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨420420,65464016667992993,200146156021335953⟩,⟨363792,52871265414733840,212738907274595106⟩,⟨324324,17621756644130715,247988416045198231⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432425462764898523097,333188627125932253,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[34157],[49377,43103],[53040,47751,30511]],[]⟩,937954⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1772099500365718561880307193528800000 178679191898203084719250693192152000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s6 6559068836272091508375424173093432644 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,554681,554681⟩
def g1 : Grid := ⟨4140,1358,3042,⟨1600828800,7678758437600,2826763423120,85396599605249088⟩,16780265125128⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 84385286210183568
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1358 679 177600 27871262218141865856 := approveClipFast 4140 1358 679 177600 108 886 3362 27871262218141865856 (by decide +kernel)
theorem e1 : Band.Earn 4140 1358 679 5381 617218539527577528 := approveClipFast 4140 1358 679 5381 108 886 3362 617218539527577528 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,177600,5381,29,987,407,729,1161,679,1358,11⟩,968,987,737,8,7,0,2613,235766,4506221,155390,3535211,121906,4203,⟨2142,6,690,79,27,77,10,115,28,2003100700014,532,167⟩,⟨62105,6,690,146,709,427,25,767,107,53,1640,397⟩,4140,1364,2422,275⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 442728 205118580137804550 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 442728 205118580137804550 ⟨14,987,32,29781718007257972⟩ ⟨12,855,39,46160550487758765⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 27871262218141865856 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,177600,5381,29,987,407,765,1161,679,1358,11⟩,968,987,772,7,6,0,2690,274966,3830285,132081,3043829,104961,3619,⟨2520,6,690,89,28,51,13,92,35,3003300780051,569,189⟩,⟨73065,6,690,160,734,491,26,894,113,56,1851,431⟩,4554,1514,2628,297⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 380952 220954724770518372 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 380952 220954724770518372 ⟨14,987,32,29781718007257972⟩ ⟨14,855,32,29781718007257972⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 27871262218141865856 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,177600,5381,29,987,407,788,1161,679,1358,11⟩,968,987,794,6,6,0,2567,301367,3398442,117190,2729894,94136,3246,⟨2840,6,690,101,28,57,13,100,37,2003200890057,640,213⟩,⟨82349,6,690,168,822,491,26,894,113,56,1899,447⟩,5346,1780,2790,314⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 341484 256467219776286658 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 341484 256467219776286658 ⟨14,987,32,29781718007257972⟩ ⟨16,855,29,23266834631675192⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 27871262218141865856 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨442728,59768912620672396,205118580137804550⟩,⟨380952,43932767987958574,220954724770518372⟩,⟨341484,8420272982190288,256467219776286658⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501750392867307135553,367897592675562769,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[25360],[44162,41121],[48960,46531,31359]],[]⟩,951220⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2059785033443658712622012016314880000 133089693962571111192201001683456000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s7 8751943563678321332189637191091768644 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 555 48284 1665 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,177600,585701,585701⟩
def g1 : Grid := ⟨4350,1426,3196,⟨1854637848,9346716182454,3439036930952,109233767314534800⟩,20424249196260⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107941999148942616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1426 713 177600 33923282314413845880 := approveClipFast 4350 1426 713 177600 113 931 3533 33923282314413845880 (by decide +kernel)
theorem e1 : Band.Earn 4350 1426 713 5654 789711662259489384 := approveClipFast 4350 1426 713 5654 113 931 3533 789711662259489384 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,177600,5654,29,1038,428,779,1221,713,1426,11⟩,1019,1038,786,8,8,0,2687,274532,5017415,173017,3924758,135339,4666,⟨2228,6,725,83,27,77,10,115,28,2003000740014,556,175⟩,⟨64607,6,725,147,787,427,25,767,107,53,1646,399⟩,4350,1432,2472,281⟩
theorem ts0 : SoundFracSemi r0 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 555 572 48284 1665 444444 212342041305679619 :=
  widthWindow (d:=d0) r0 g0 g0loss 555 572 48284 1665 444444 212342041305679619 ⟨15,1038,32,30326917078406441⟩ ⟨13,900,36,40615102362412921⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 555 572 g0 g1 g0loss 33923282314413845880 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,177600,5654,29,1038,428,804,1221,713,1426,11⟩,1019,1038,811,7,7,0,2965,303454,4496938,155070,3547370,122325,4218,⟨2486,6,725,93,27,50,13,92,37,2003100810050,590,197⟩,⟨72084,6,725,157,773,491,26,894,113,56,1833,425⟩,4734,1582,2611,296⟩
theorem ts1 : SoundFracSemi r1 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 555 572 48284 1665 401544 228158243061279052 :=
  widthWindow (d:=d0) r1 g0 g0loss 555 572 48284 1665 401544 228158243061279052 ⟨15,1038,32,30326917078406441⟩ ⟨15,900,32,30326917078406441⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 555 572 g0 g1 g0loss 33923282314413845880 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,177600,5654,29,1038,428,829,1221,713,1426,11⟩,1019,1038,835,7,6,0,2838,333626,3976462,137122,3169992,109312,3769,⟨2812,6,725,93,30,56,13,99,37,3003500820056,594,199⟩,⟨81519,6,725,169,776,491,26,894,113,56,1905,449⟩,4827,1618,2777,313⟩
theorem ts2 : SoundFracSemi r2 572 48284 1665 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 555 572 48284 1665 358644 244755990050857404 :=
  widthWindow (d:=d0) r2 g0 g0loss 555 572 48284 1665 358644 244755990050857404 ⟨15,1038,32,30326917078406441⟩ ⟨17,900,29,24042175742364745⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 555 572 g0 g1 g0loss 33923282314413845880 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨444444,51717514652573327,212342041305679619⟩,⟨401544,35901312896973894,228158243061279052⟩,⟨358644,19303565907395542,244755990050857404⟩]
theorem gate : doorsRank d0 555 572 48284 1665 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨581172358739630625025,405896777589265633,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 555 572 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 572 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48284,1665,stops,ticket,⟨[[],[31913],[39299,30335],[44413,37975,29848]],[]⟩,952140⟩
theorem okPage : ValidRank page 555 572 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2694580001057269327850415788639232000 14545661125292984908345892262663168000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 555 572 270118005630602946 page s8 25992184690028575568385945242394168644 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 555 572 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan555to572
