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
namespace Koala7054.Scan591to599
def s8 : List Frame := [⟨0,336039,0,716,370,0,[]⟩,
⟨336039,127014,2850,469,130,1137750895694672095788043074310,[813115653393300236750684060160,641626188211953413628803804160,684225958231713970640129562000,498810425861677166094918060000,390227492554212603967423119360,374540229042545847474024848640,301896816794185846556536200000]⟩,
⟨463053,95458,3070,505,112,1211133010490044046318596402254,[570811206116806441366761517056,436173876612477154486620020736,392447063280596862473029987200,274825544091417671504310385920,227986652982291203644251438992,181684044434743887768664375296]⟩,
⟨558511,159360,3272,543,94,1197704810938213381107512854334,[381342374478669415793593763328,279787742583327919596781052928,237761070312734945463465039600,160062008961489098438900772000,123211580478008576206581006242]⟩,
⟨717871,182721,2312,576,175,335636612719175887625042610746,[408271675691944191546561811200,264297839470399070352771955200,238840421711537600886070755000,145767053268254720053982538000]⟩,
⟨900592,151382,1912,649,209,76618303917986307978514645485,[226384096255604649850448116992,153429798672375715670144380416]⟩,
⟨1051974,325908,1432,682,250,9047162862793583286454718367,[114229921661093071741627968000]⟩,
⟨1377882,2130751358,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,330935,330935⟩
def g1 : Grid := ⟨2650,858,1945,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2756399068452⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 189120 4923745584426604944 := approveClipFast 2650 858 429 189120 75 544 2158 4923745584426604944 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4043 81040964689814472 := approveClipFast 2650 858 429 4043 75 544 2158 81040964689814472 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,189120,4043,28,621,257,448,729,429,858,11⟩,602,621,456,6,5,0,1099,86199,1173645,43064,1053043,38639,1417,⟨2152,6,442,66,33,49,12,87,33,3003900570049,438,145⟩,⟨58640,6,442,140,750,477,25,832,110,55,1669,388⟩,3739,1238,2552,270⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 310881 178729102982484370 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 310881 178729102982484370 ⟨9,621,31,22991455983959989⟩ ⟨7,549,39,43288469017905069⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 4923745584426604944 81040964689814472 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3444 65367595944793008 := approveClipFast 2650 858 429 3444 75 544 2158 65367595944793008 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,189120,3444,28,609,253,467,713,429,858,11⟩,590,609,474,4,4,0,1128,100609,897423,32929,829030,30419,1116,⟨2814,6,442,91,31,56,13,100,39,3003600790056,583,195⟩,⟨76688,6,442,161,826,477,25,832,110,55,1795,430⟩,5463,1828,2694,282⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 255174 218760338332707524 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 255174 218760338332707524 ⟨9,609,32,24294018374757664⟩ ⟨8,523,33,28499810776863254⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g1 g0loss 4923745584426604944 65367595944793008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,189120,3444,28,609,253,489,713,429,858,11⟩,590,609,495,4,3,0,1128,116118,738678,27104,700600,25707,943,⟨3419,6,442,91,38,60,14,110,39,3004400800060,593,197⟩,⟨93169,6,442,181,825,488,26,869,116,57,1952,476⟩,5725,1902,2969,307⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 215640 245381586331068815 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 215640 245381586331068815 ⟨9,609,32,24294018374757664⟩ ⟨10,523,28,17588205872155128⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g1 g0loss 4923745584426604944 65367595944793008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨310881,90020225134488576,178729102982484370⟩,⟨255174,49988989784265422,218760338332707524⟩,⟨215640,23367741785904131,245381586331068815⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131347768106316781441,150646796210729521,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[55862],[72088,58360],[87786,79381,66916]],[]⟩,0⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,361077,361077⟩
def g1 : Grid := ⟨2850,922,2092,⟨510131160,1681451249478,611765521136,12928609132058928⟩,3682084948080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12779872776207096
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 922 461 189120 6574799660719341312 := approveClipFast 2850 922 461 189120 81 585 2322 6574799660719341312 (by decide +kernel)
theorem e1 : Band.Earn 2850 922 461 3982 103632240332992896 := approveClipFast 2850 922 461 3982 81 585 2322 103632240332992896 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,189120,3982,28,664,275,486,779,461,922,11⟩,645,664,494,6,5,0,1310,103233,1392375,51090,1238062,45428,1666,⟨2257,6,475,70,33,52,12,91,34,3003900600052,460,153⟩,⟨61507,6,475,144,744,477,25,832,110,55,1693,396⟩,3930,1308,2501,266⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 319866 177774019036235220 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 319866 177774019036235220 ⟨10,664,31,22878473232482750⟩ ⟨8,579,38,39865094996006307⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 6574799660719341312 103632240332992896 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 922 461 3704 93915247911840000 := approveClipFast 2850 922 461 3704 81 585 2322 93915247911840000 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,189120,3704,28,657,273,504,769,461,922,11⟩,638,657,511,5,4,0,1309,117148,1145046,42015,1039437,38139,1399,⟨2745,6,475,82,34,55,13,97,36,3004000710055,538,177⟩,⟨74792,6,475,160,785,477,25,832,110,55,1789,428⟩,4847,1596,2660,281⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 274941 201735205929603928 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 274941 201735205929603928 ⟨10,657,32,24151990492782364⟩ ⟨9,566,33,27983020173538045⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g1 g0loss 6574799660719341312 93915247911840000 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,189120,3704,28,657,273,528,769,461,922,11⟩,638,657,534,4,3,0,1313,135410,939983,34490,876402,32157,1179,⟨3343,6,475,98,34,59,14,108,39,3004000860059,636,209⟩,⟨91110,6,475,183,754,477,26,862,115,57,1957,479⟩,6145,2020,2936,306⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 231813 257731349439073493 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 231813 257731349439073493 ⟨10,657,32,24151990492782364⟩ ⟨11,566,28,17736269820113320⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g1 g0loss 6574799660719341312 93915247911840000 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨319866,90640825931293726,177774019036235220⟩,⟨274941,66679639037925018,201735205929603928⟩,⟨231813,10683495528455453,257731349439073493⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163447086410683686661,174272159959134571,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[39929],[73812,69618],[81803,78440,52375]],[]⟩,929067⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 690234963478046551179396603983952000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s1 690234963478046551179396603983952000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,394018,394018⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 189120 8855101075114267416 := approveClipFast 3070 994 497 189120 87 630 2500 8855101075114267416 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 4460 158440168037947896 := approveClipFast 3070 994 497 4460 87 630 2500 158440168037947896 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,189120,4460,28,722,299,522,847,497,994,11⟩,703,722,530,7,6,0,1483,117140,1886282,69213,1644777,60351,2214,⟨2081,6,512,67,32,48,12,86,33,3003700580048,440,147⟩,⟨56707,6,512,138,723,477,25,832,110,55,1657,384⟩,3656,1222,2449,263⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 359400 176965589036315703 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 359400 176965589036315703 ⟨11,722,31,23093914884221839⟩ ⟨8,634,39,45541081407669470⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 8855101075114267416 158440168037947896 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 3990 136305268079506056 := approveClipFast 3070 994 497 3990 87 630 2500 136305268079506056 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,189120,3990,28,711,295,546,833,497,994,11⟩,692,711,553,5,5,0,1536,137830,1471799,54004,1314173,48220,1769,⟨2667,6,512,88,30,54,13,96,36,3003500770054,564,189⟩,⟨72677,6,512,156,832,477,25,832,110,55,1765,420⟩,5066,1698,2622,279⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 296505 210877178770114906 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 296505 210877178770114906 ⟨10,711,32,26495533290914524⟩ ⟨10,612,33,27910907110423228⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g1 g0loss 8855101075114267416 136305268079506056 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,189120,3990,28,711,295,564,833,497,994,11⟩,692,711,570,5,4,0,1477,152534,1290361,47347,1170820,42960,1576,⟨3042,6,512,88,35,54,14,102,38,3004000770054,570,191⟩,⟨82896,6,512,170,792,477,25,832,110,55,1849,448⟩,5217,1748,2801,296⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 264159 226968201183138461 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 264159 226968201183138461 ⟨10,711,32,26495533290914524⟩ ⟨11,612,29,20698666881976339⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g1 g0loss 8855101075114267416 136305268079506056 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨359400,91025156159245243,176965589036315703⟩,⟨296505,57113566425446040,210877178770114906⟩,⟨264159,41022544012422485,226968201183138461⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204146636136399922501,202150379136017251,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[58244],[65074,42548],[76067,62239,54643]],[]⟩,928183⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 306921300204676746749687341364160000 359097059519805625020597082752000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s2 1356253323202528922949681028100112000 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,428629,428629⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 189120 11806029405807792480 := approveClipFast 3300 1068 534 189120 94 677 2688 11806029405807792480 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 4706 221630105358015696 := approveClipFast 3300 1068 534 4706 94 677 2688 221630105358015696 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,189120,4706,28,777,321,562,913,534,1068,11⟩,758,777,570,7,6,0,1719,136232,2382287,87412,2051258,75266,2761,⟨2048,6,550,71,29,47,12,85,33,3003400610047,466,153⟩,⟨55798,6,550,138,681,477,25,832,110,55,1657,384⟩,3860,1268,2406,260⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 386355 183321486440193325 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 386355 183321486440193325 ⟨11,777,31,25371929603254825⟩ ⟨9,680,40,46715988771920927⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 11806029405807792480 221630105358015696 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1068 534 4289 195435269237723544 := approveClipFast 3300 1068 534 4289 94 677 2688 195435269237723544 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,189120,4289,28,767,318,580,899,534,1068,11⟩,748,767,587,6,5,0,1700,152787,1982767,72753,1734137,63630,2334,⟨2460,6,550,81,31,50,13,91,35,3003500710050,523,175⟩,⟨67041,6,550,152,730,477,25,832,110,55,1741,412⟩,4518,1512,2518,271⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 336039 196671115382198507 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 336039 196671115382198507 ⟨11,767,32,26723645291818450⟩ ⟨10,661,35,33760422759384679⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g1 g0loss 11806029405807792480 195435269237723544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,189120,4289,28,767,318,618,899,534,1068,11⟩,748,767,624,5,4,0,1799,186300,1534319,56298,1381770,50701,1860,⟨3179,6,550,94,34,56,14,104,39,3004000820056,611,201⟩,⟨86636,6,550,175,787,455,26,843,112,56,1890,460⟩,5640,1856,2863,304⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 267753 247710331732255562 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 267753 247710331732255562 ⟨11,767,32,26723645291818450⟩ ⟨13,661,28,18693298526366555⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g1 g0loss 11806029405807792480 195435269237723544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨386355,84152972640231621,183321486440193325⟩,⟨336039,70803343698226439,196671115382198507⟩,⟨267753,19764127348169384,247710331732255562⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253693025464003650181,233632028842551631,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[42404],[65044,58290],[68917,63008,37168]],[]⟩,929525⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 520787288032626546111271980070656000 434463527171418965850271472640000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s3 2311504138406574434911224480810768000 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,458662,458662⟩
def g1 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 36465544062340800
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 574 189120 15195774417439234320 := approveClipFast 3500 1148 574 189120 99 718 2842 15195774417439234320 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 574 4935 297955019996130240 := approveClipFast 3500 1148 574 4935 99 718 2842 297955019996130240 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,189120,4935,28,825,341,597,969,574,1148,11⟩,806,825,605,8,7,0,1935,153670,2874211,105463,2451475,89951,3300,⟨2026,6,584,67,31,47,12,85,33,3003600580047,439,147⟩,⟨55192,6,584,136,719,425,25,763,107,53,1576,377⟩,3567,1196,2380,259⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 409716 181569537908163136 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 409716 181569537908163136 ⟨12,825,31,25458737974446090⟩ ⟨9,722,40,50138424206790016⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 15195774417439234320 297955019996130240 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 35644548968002872
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3500 1132 566 189120 14916831165221503176 := approveClipFast 3500 1132 566 189120 99 718 2851 14916831165221503176 (by decide +kernel)
theorem e3 : Band.Earn 3500 1132 566 4549 262006362721662408 := approveClipFast 3500 1132 566 4549 99 718 2851 262006362721662408 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,189120,4549,28,816,338,618,957,566,1132,11⟩,797,816,625,7,6,0,1931,173921,2402775,88164,2079603,76306,2799,⟨2423,6,584,76,32,49,13,90,35,3003800660049,495,165⟩,⟨66022,6,584,149,779,477,25,832,110,55,1723,406⟩,4179,1394,2499,270⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 355806 189189357901630423 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 355806 189189357901630423 ⟨12,816,32,26782095991221667⟩ ⟨11,704,35,33449812643669386⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g2 g0loss 14916831165221503176 262006362721662408 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,189120,4549,28,816,338,658,957,566,1132,11⟩,797,816,664,5,4,0,2039,211517,1865881,68464,1659509,60892,2234,⟨3120,6,584,100,31,55,14,104,38,3003600880055,638,213⟩,⟨85019,6,584,177,725,446,26,834,111,56,1893,463⟩,5898,1970,2836,303⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 283926 257941199092280167 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 283926 257941199092280167 ⟨12,816,32,26782095991221667⟩ ⟨14,704,28,19102879539149341⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g2 g0loss 14916831165221503176 262006362721662408 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨409716,85393660167849810,181569537908163136⟩,⟨355806,77773840174382523,189189357901630423⟩,⟨283926,9021998983732779,257941199092280167⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302757170382845706241,262842519784389121,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[30716],[63281,60721],[65292,62896,29019]],[]⟩,942244⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 792428507933750200413539099486959072 254496294328421693194731053758747266 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s4 3358428940668746328519494634056474338 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,488669,488669⟩
def g1 : Grid := ⟨3700,1214,2719,⟨1143740416,4903314787840,1805403499200,48736000748762880⟩,10717502296536⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 48158331288414024
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1214 607 189120 18974925868503030264 := approveClipFast 3700 1214 607 189120 105 759 3004 18974925868503030264 (by decide +kernel)
theorem e1 : Band.Earn 3700 1214 607 5154 387092376621170424 := approveClipFast 3700 1214 607 5154 105 759 3004 387092376621170424 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,189120,5154,28,873,361,632,1025,607,1214,11⟩,854,873,640,8,7,0,2163,172158,3429569,125840,2900629,106432,3905,⟨2006,6,617,71,28,46,12,84,33,3003400610046,465,153⟩,⟨54660,6,617,136,691,425,25,763,107,53,1576,377⟩,3783,1246,2354,257⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 433077 184338988785022760 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 433077 184338988785022760 ⟨13,873,31,25682605607975500⟩ ⟨10,763,40,48902165309233544⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 18974925868503030264 387092376621170424 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 47132818850509584
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 189120 18645618449484537192 := approveClipFast 3700 1198 599 189120 105 759 3014 18645618449484537192 (by decide +kernel)
theorem e3 : Band.Earn 3700 1198 599 4809 346332717639311976 := approveClipFast 3700 1198 599 4809 105 759 3014 346332717639311976 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,189120,4809,28,865,358,656,1015,599,1198,11⟩,846,865,663,7,6,0,2177,196423,2878260,105611,2468113,90562,3322,⟨2390,6,617,80,30,49,13,90,36,3003500690049,516,173⟩,⟨65130,6,617,150,715,477,25,832,110,55,1729,408⟩,4358,1462,2482,270⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 375573 193309356393893136 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 375573 193309356393893136 ⟨13,865,32,26981657048932750⟩ ⟨12,746,34,31811939963768005⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g2 g0loss 18645618449484537192 346332717639311976 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,189120,4809,28,865,358,687,1015,599,1198,11⟩,846,865,693,6,5,0,2187,227017,2408681,88381,2102052,77130,2830,⟨2856,6,617,91,32,57,13,100,37,3003600800057,583,195⟩,⟨77827,6,617,166,742,477,25,832,110,55,1825,440⟩,5160,1726,2713,293⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 319866 228397443051495575 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 319866 228397443051495575 ⟨13,865,32,26981657048932750⟩ ⟨14,746,29,21826658167368393⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g2 g0loss 18645618449484537192 346332717639311976 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨433077,82050946252946186,184338988785022760⟩,⟨375573,73080578644075810,193309356393893136⟩,⟨319866,37992491986473371,228397443051495575⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357771459625489754461,293773119613729471,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[47082],[58620,45843],[60938,49479,28997]],[]⟩,945373⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1145142411296933101874751330009840000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s5 4503571351965679430394245964066314338 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,524865,524865⟩
def g1 : Grid := ⟨3940,1292,2896,⟨1379316655,6296340667118,2317232737326,66648410229633984⟩,13771652272632⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 65859581493362232
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1292 646 189120 24362624085404530680 := approveClipFast 3940 1292 646 189120 112 809 3200 24362624085404530680 (by decide +kernel)
theorem e1 : Band.Earn 3940 1292 646 5427 521533841373749016 := approveClipFast 3940 1292 646 5427 112 809 3200 521533841373749016 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,189120,5427,28,931,385,674,1093,646,1292,11⟩,912,931,682,9,8,0,2454,195730,4197216,154007,3517741,129076,4736,⟨1982,6,657,68,29,71,11,111,31,3003300620015,480,153⟩,⟨54005,6,657,134,738,425,25,763,107,53,1564,373⟩,3940,1298,2325,255⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 461829 188293615451144607 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 461829 188293615451144607 ⟨14,931,31,26429218057708217⟩ ⟨11,812,40,48690236245864036⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 24362624085404530680 521533841373749016 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 64377092606417448
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3940 1274 637 189120 23915380681606703040 := approveClipFast 3940 1274 637 189120 112 809 3210 23915380681606703040 (by decide +kernel)
theorem e3 : Band.Earn 3940 1274 637 5121 473277700022916528 := approveClipFast 3940 1274 637 5121 112 809 3210 473277700022916528 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,189120,5121,28,923,382,711,1083,637,1274,11⟩,904,923,718,7,6,0,2598,234936,3341802,122620,2850546,104594,3837,⟨2489,6,657,84,30,50,13,91,35,3003400740050,541,181⟩,⟨67828,6,657,154,710,477,25,832,110,55,1753,416⟩,4595,1538,2532,276⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 380964 205583919104032689 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 380964 205583919104032689 ⟨14,923,32,27720311345693837⟩ ⟨13,798,32,29479109624304831⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g2 g0loss 23915380681606703040 473277700022916528 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,189120,5121,28,923,382,745,1083,637,1274,11⟩,904,923,751,6,5,0,2611,271516,2753131,101020,2393411,87821,3222,⟨3021,6,657,96,32,54,14,101,38,3003700840054,614,205⟩,⟨82331,6,657,172,743,477,25,832,110,55,1861,452⟩,5488,1834,2790,302⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 319866 249717967299094415 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 319866 249717967299094415 ⟨14,923,32,27720311345693837⟩ ⟨16,798,27,19518405940401034⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g2 g0loss 23915380681606703040 473277700022916528 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨461829,77316557238184339,188293615451144607⟩,⟨380964,60026253585296257,205583919104032689⟩,⟨319866,15892205390234531,249717967299094415⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432602852095819977661,333325290709076671,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[32987],[51515,46470],[56072,51913,33935]],[]⟩,937954⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1655452804419688331334275294373000000 101562553865340978294644435568816000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s6 6260586710250708740023165694008130338 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,554798,554798⟩
def g1 : Grid := ⟨4140,1358,3043,⟨1600828800,7678758437600,2826763423120,85396599605249088⟩,16793370499032⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 84385286210183568
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1358 679 189120 29694110782884347088 := approveClipFast 4140 1358 679 189120 118 850 3362 29694110782884347088 (by decide +kernel)
theorem e1 : Band.Earn 4140 1358 679 5381 617300465897192040 := approveClipFast 4140 1358 679 5381 118 850 3362 617300465897192040 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,189120,5381,28,972,402,714,1141,679,1358,11⟩,953,972,722,9,8,0,2799,223772,4604903,168967,3849005,141231,5182,⟨2096,6,690,71,30,71,11,111,31,2003200660015,504,161⟩,⟨57115,6,690,139,708,425,25,763,107,53,1594,383⟩,4140,1364,2323,256⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 463626 194722442879648922 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 463626 194722442879648922 ⟨14,972,32,29791356046879909⟩ ⟨12,840,39,46176840777048875⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 29694110782884347088 617300465897192040 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 82577795969366832
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 4140 1340 670 189120 29175602597624351088 := approveClipFast 4140 1340 670 189120 118 850 3372 29175602597624351088 (by decide +kernel)
theorem e3 : Band.Earn 4140 1340 670 5381 606892852898964936 := approveClipFast 4140 1340 670 5381 118 850 3372 606892852898964936 (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,189120,5381,28,972,402,750,1141,670,1340,11⟩,953,972,756,7,7,0,2522,262072,3911315,143517,3311961,121525,4459,⟨2468,6,690,88,28,50,13,91,35,2003200770050,562,187⟩,⟨67243,6,690,151,764,477,25,832,110,55,1735,410⟩,4779,1592,2521,276⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 398934 213595963236115035 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 398934 213595963236115035 ⟨14,972,32,29791356046879909⟩ ⟨14,840,32,29791356046879909⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g2 g0loss 29175602597624351088 606892852898964936 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,189120,5381,28,972,402,785,1141,670,1340,11⟩,953,972,791,6,5,0,2899,301793,3236993,118774,2789836,102367,3756,⟨2982,6,690,101,30,59,13,102,37,3003400890059,645,213⟩,⟨81251,6,690,174,696,477,25,832,110,55,1873,456⟩,5788,1912,2771,301⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 336039 261053047477875009 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 336039 261053047477875009 ⟨14,972,32,29791356046879909⟩ ⟨17,840,27,20202232071745635⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g2 g0loss 29175602597624351088 606892852898964936 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨463626,70165049878828024,194722442879648922⟩,⟨398934,51291529522361911,213595963236115035⟩,⟨336039,3834445280601937,261053047477875009⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501956220632192245921,368048492796446281,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[19453],[46508,45312],[51654,50691,33258]],[]⟩,951220⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 1860060884569133561486304500150784000 66974169682995167279877974784000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s7 8187621764502837468789348168942914338 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 591 48320 1773 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189120,585830,585830⟩
def g1 : Grid := ⟨4350,1426,3197,⟨1854637848,9346716182454,3439036930952,109233767314534800⟩,20439431482092⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107941999148942616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1426 713 189120 36143205911824821048 := approveClipFast 4350 1426 713 189120 123 893 3533 36143205911824821048 (by decide +kernel)
theorem e1 : Band.Earn 4350 1426 713 5654 789825967672142952 := approveClipFast 4350 1426 713 5654 123 893 3533 789825967672142952 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,189120,5654,28,1023,423,764,1201,713,1426,11⟩,1004,1023,771,9,8,0,2889,261603,5136866,188486,4280687,157070,5763,⟨2177,6,725,75,29,71,11,111,31,2003200700015,528,169⟩,⟨59304,6,725,142,710,425,25,763,107,53,1612,389⟩,4350,1432,2368,261⟩
theorem ts0 : SoundFracSemi r0 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 591 599 48320 1773 465423 200702873636251020 :=
  widthWindow (d:=d0) r0 g0 g0loss 591 599 48320 1773 465423 200702873636251020 ⟨15,1023,32,30336401909433129⟩ ⟨13,885,36,40628740385264392⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 591 599 g0 g1 g0loss 36143205911824821048 789825967672142952 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,189120,5654,28,1023,423,789,1201,713,1426,11⟩,1004,1023,795,8,7,0,2787,289901,4601804,168853,3867514,141910,5207,⟨2430,6,725,83,29,49,13,90,35,3003400720049,537,177⟩,⟨66200,6,725,151,726,425,25,763,107,53,1666,407⟩,4478,1476,2502,275⟩
theorem ts1 : SoundFracSemi r1 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 591 599 48320 1773 420498 207281735509785442 :=
  widthWindow (d:=d0) r1 g0 g0loss 591 599 48320 1773 420498 207281735509785442 ⟨15,1023,32,30336401909433129⟩ ⟨15,885,32,30336401909433129⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 591 599 g0 g1 g0loss 36143205911824821048 789825967672142952 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 105739412564249544
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 4350 1408 704 189120 35542026321937889760 := approveClipFast 4350 1408 704 189120 123 893 3543 35542026321937889760 (by decide +kernel)
theorem e3 : Band.Earn 4350 1408 704 5654 777140706141430128 := approveClipFast 4350 1408 704 5654 123 893 3543 777140706141430128 (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,189120,5654,28,1023,423,814,1201,704,1408,11⟩,1004,1023,820,7,6,0,3067,319448,4066743,149220,3454341,126749,4650,⟨2749,6,725,93,30,55,13,97,36,3003400810055,598,197⟩,⟨74910,6,725,164,710,477,25,832,110,55,1813,436⟩,5177,1706,2662,291⟩
theorem ts2 : SoundFracSemi r2 599 48320 1773 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 591 599 48320 1773 375573 237218940545593301 :=
  widthWindow (d:=d0) r2 g0 g0loss 591 599 48320 1773 375573 237218940545593301 ⟨15,1023,32,30336401909433129⟩ ⟨17,885,29,24049134734263347⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 591 599 g0 g2 g0loss 35542026321937889760 777140706141430128 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨465423,63356682322001926,200702873636251020⟩,⟨420498,56777820448467504,207281735509785442⟩,⟨375573,26840615412659645,237218940545593301⟩]
theorem gate : doorsRank d0 591 599 48320 1773 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨581410766938832615041,406063263761892721,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 591 599 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 599 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48320,1773,stops,ticket,⟨[[],[35641],[45818,36971],[47532,39518,22219]],[]⟩,952140⟩
theorem okPage : ValidRank page 591 599 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2666612450309748012889696327051008000 15071069112622961469443042420706048000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 591 599 270118005630602946 page s8 25925303327435546951122086916699970338 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 591 599 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan591to599
