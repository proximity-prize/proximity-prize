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
namespace Koala7054.Scan497to500
def s8 : List Frame := [⟨0,259500,0,716,370,0,[]⟩,
⟨259500,112229,2650,436,146,1036282697712098909877501100636,[913191426118629496658460559872,803348408218953102731318725632,865634023621530367896054963600,637512018157154358545950355040,568611347097402699776413138944,502399420982289845263440592128,408006053618071324646816352000,326860512626670741720270486000]⟩,
⟨371729,80458,2850,469,130,1137332395608428421631918489521,[744466474371189256766318952960,584586225659376196418737935360,619379140238560920677208750000,449202986048855606031844380000,345326730881275162045065461760,334995030119793407703778632960,265724638602835064824679040000]⟩,
⟨452187,95458,3300,543,92,1226104854458856267544121806791,[436116433652647544310518608896,370949509561200701121920337408,342898737043140983669614927200,243875252358429917930860034880,211242703019802154602923556864]⟩,
⟨547645,95458,3272,543,94,1197264257941446838571677668414,[361645220214184590478757119488,298788417677105481515732229888,264808898624128714066370451600,183558669067350491665226747040,155512169122425274153851420672]⟩,
⟨643103,110458,2952,543,121,892210562940850953687662824976,[368728849522212683911609323264,293612168695733174247127719552,246152985908033001501605147400,164706301040050855509974771760,135236798207114349244015706112]⟩,
⟨753561,175916,2392,576,168,375917683783495327166954804660,[393214899702818782669881894912,250085432207478951369388118016,231634863529950958244677540800,147199897011697995482710197120]⟩,
⟨929477,143187,1832,649,215,64038987535395540583661132780,[259395585377933975178831409920,167447371913613174156904690560]⟩,
⟨1072664,380603,1432,649,249,19056323519692096397691114964,[149521491642039759487314240768,74005418543744532329057244672]⟩,
⟨1453267,2130772433,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,330956,330956⟩
def g1 : Grid := ⟨2650,870,1947,⟨421252736,1293541974040,476467645200,9210235068530976⟩,2825929002024⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 9100826731902360
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 870 435 159040 4213081408110478992 := approveClipFast 2650 870 435 159040 69 567 2151 4213081408110478992 (by decide +kernel)
theorem e1 : Band.Earn 2650 870 435 3577 70067300481112176 := approveClipFast 2650 870 435 3577 69 567 2151 70067300481112176 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,159040,3577,33,648,266,477,765,435,870,10⟩,626,648,485,5,4,0,913,101325,1038438,32105,930808,28777,889,⟨2432,6,442,76,32,49,13,90,35,3003800660049,495,165⟩,⟨78656,6,442,162,882,492,26,895,113,56,1864,435⟩,4327,1444,2780,295⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 256500 212768971944972638 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 256500 212768971944972638 ⟨8,648,35,31579337874802395⟩ ⟨6,566,41,54265675962039065⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 4213081408110478992 70067300481112176 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,159040,3577,33,648,266,498,765,435,870,10⟩,626,648,505,4,3,0,923,116255,892114,27581,816521,25244,780,⟨2831,6,442,91,31,57,13,100,37,3003600800057,583,195⟩,⟨91558,6,442,179,826,492,26,895,113,56,1966,469⟩,5410,1810,3000,315⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 225000 237142828547733761 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 225000 237142828547733761 ⟨8,648,35,31579337874802395⟩ ⟨8,566,35,31579337874802395⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 4213081408110478992 70067300481112176 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,159040,3577,33,648,266,509,765,435,870,10⟩,626,648,516,4,3,0,986,124427,815469,25211,756656,23393,723,⟨3097,6,442,91,34,55,14,103,38,3004000790055,592,195⟩,⟨100165,6,442,186,891,490,27,922,117,58,2035,487⟩,5581,1840,3138,328⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 208500 251349869027545953 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 208500 251349869027545953 ⟨8,648,35,31579337874802395⟩ ⟨8,566,33,28459722152053328⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 4213081408110478992 70067300481112176 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨256500,55980356172000308,212768971944972638⟩,⟨225000,31606499569239185,237142828547733761⟩,⟨208500,17399459089426993,251349869027545953⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131150337955851112705,150420385487718433,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[50622],[61850,47290],[74912,66126,56687]],[]⟩,0⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 700753846057837628875841479901184000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s0 700753846057837628875841479901184000 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,361101,361101⟩
def g1 : Grid := ⟨2850,934,2094,⟨522153216,1723987001880,634090694640,13206978922284576⟩,3768501576996⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 13050700256358648
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 934 467 159040 5618465376092394768 := approveClipFast 2850 934 467 159040 74 610 2315 5618465376092394768 (by decide +kernel)
theorem e1 : Band.Earn 2850 934 467 3847 100545005336911848 := approveClipFast 2850 934 467 3847 74 610 2315 100545005336911848 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,159040,3847,33,701,287,511,829,467,934,10⟩,679,701,519,5,4,0,1035,115188,1382822,42752,1212507,37487,1158,⟨2273,6,475,81,28,52,12,91,34,3003300700052,520,173⟩,⟨73503,6,475,159,768,492,26,895,113,56,1846,429⟩,4494,1496,2687,289⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 285000 216869361668336224 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 285000 216869361668336224 ⟨8,701,35,34405964256428703⟩ ⟨7,613,43,56080332380108973⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 5618465376092394768 100545005336911848 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,159040,3847,33,701,287,540,829,467,934,10⟩,679,701,547,4,4,0,1087,137400,1144169,35374,1027473,31766,982,⟨2747,6,475,97,28,55,13,97,36,3003300850055,616,205⟩,⟨88833,6,475,173,901,492,26,895,113,56,1930,457⟩,5688,1894,2955,314⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 241500 246135928913674028 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 241500 246135928913674028 ⟨8,701,35,34405964256428703⟩ ⟨9,613,35,30963846750119325⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 5618465376092394768 100545005336911848 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,159040,3847,33,701,287,552,829,467,934,10⟩,679,701,558,4,3,0,1011,147083,1045416,32321,950908,29399,908,⟨3006,6,475,97,31,53,14,101,38,3003600850053,620,207⟩,⟨97224,6,475,187,807,476,27,910,116,57,2029,488⟩,5812,1942,3091,326⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 223500 260149157667313289 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 223500 260149157667313289 ⟨8,701,35,34405964256428703⟩ ⟨9,613,32,26501125662163935⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 5618465376092394768 100545005336911848 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨285000,51545483299192722,216869361668336224⟩,⟨241500,22278916053854918,246135928913674028⟩,⟨223500,8265687300215657,260149157667313289⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163201407452232587257,174010242092982013,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[36646],[51137,43764],[67747,63893,56038]],[]⟩,929067⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 257300931822751622019293286525864000 394346683037276213402613424115328000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s1 1352401460917865464297748190542376000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,394047,394047⟩
def g1 : Grid := ⟨3070,1006,2256,⟨652313088,2319960684384,853244324352,19143371024858304⟩,5073142097472⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18916954196672448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 1006 503 159040 7557187579758667512 := approveClipFast 3070 1006 503 159040 80 657 2494 7557187579758667512 (by decide +kernel)
theorem e1 : Band.Earn 3070 1006 503 4143 145704711494991816 := approveClipFast 3070 1006 503 4143 80 657 2494 145704711494991816 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,159040,4143,33,758,310,554,897,503,1006,10⟩,736,758,562,6,5,0,1218,135961,1764608,54556,1523281,47095,1456,⟨2225,6,512,75,30,51,12,90,34,3003500650051,486,163⟩,⟨71942,6,512,155,838,492,26,895,113,56,1822,421⟩,4078,1368,2659,288⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 306000 210747075231288031 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 306000 210747075231288031 ⟨9,758,35,33863334804907364⟩ ⟨7,664,42,58471683526407979⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 7557187579758667512 145704711494991816 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,159040,4143,33,758,310,578,897,503,1006,10⟩,736,758,585,5,4,0,1230,155735,1531956,47363,1344101,41555,1284,⟨2562,6,512,88,29,75,11,115,31,3003400760015,568,187⟩,⟨82868,6,512,170,791,492,26,895,113,56,1912,451⟩,5010,1650,2854,306⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 270000 225849819543804982 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 270000 225849819543804982 ⟨9,758,35,33863334804907364⟩ ⟨9,664,36,35561404658344802⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 7557187579758667512 145704711494991816 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,159040,4143,33,758,310,590,897,503,1006,10⟩,736,758,597,4,4,0,1310,166054,1415630,43766,1254512,38785,1199,⟨2773,6,512,104,27,75,11,115,31,2003000920015,664,217⟩,⟨89678,6,512,175,867,492,26,895,113,56,1942,461⟩,6168,2016,2969,317⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 252000 259829889897065919 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 252000 259829889897065919 ⟨9,758,35,33863334804907364⟩ ⟨10,664,33,27873032034177107⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 7557187579758667512 145704711494991816 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨306000,57243669964272915,210747075231288031⟩,⟨270000,42140925651755964,225849819543804982⟩,⟨252000,8160855298495027,259829889897065919⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨203839781275669851001,201846562442225101,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[33882],[58801,54707],[65157,61884,41673]],[]⟩,928183⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 478089922808774309929364048112000000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s2 1830491383726639774227112238654376000 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,428661,428661⟩
def g1 : Grid := ⟨3300,1082,2425,⟨810788640,3099856333918,1140662315756,27488370364240176⟩,6777002100492⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 27162936112074672
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1082 541 159040 10088441351248132584 := approveClipFast 3300 1082 541 159040 86 706 2680 10088441351248132584 (by decide +kernel)
theorem e1 : Band.Earn 3300 1082 541 4454 209221725341493864 := approveClipFast 3300 1082 541 4454 86 706 2680 209221725341493864 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,159040,4454,33,818,334,605,969,541,1082,10⟩,796,818,613,6,5,0,1471,164815,2172050,67153,1854274,57328,1772,⟨2246,6,550,81,28,51,12,91,35,3003300700051,520,173⟩,⟨72632,6,550,158,765,492,26,895,113,56,1840,427⟩,4375,1456,2671,291⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 319500 209324123076129597 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 319500 209324123076129597 ⟨10,818,35,33714744973514668⟩ ⟨9,717,40,46650946769054138⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 10088441351248132584 209221725341493864 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,159040,4454,33,818,334,625,969,541,1082,10⟩,796,818,632,5,5,0,1440,182773,1944651,60122,1680192,51946,1606,⟨2509,6,550,94,27,51,13,92,35,2003000830051,596,199⟩,⟨81125,6,550,165,873,492,26,895,113,56,1882,441⟩,5250,1754,2823,305⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 289500 233698931295450934 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 289500 233698931295450934 ⟨10,818,35,33714744973514668⟩ ⟨10,717,36,35374096621824868⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 10088441351248132584 209221725341493864 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,159040,4454,33,818,334,645,969,541,1082,10⟩,796,818,651,5,4,0,1380,201531,1717252,53092,1506109,46564,1439,⟨2841,6,550,94,30,57,13,100,37,3003500830057,601,201⟩,⟨91867,6,550,179,833,492,26,895,113,56,1966,469⟩,5387,1802,3005,323⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 259500 247997725465202535 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 259500 247997725465202535 ⟨10,818,35,33714744973514668⟩ ⟨11,717,32,26688453368994469⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 10088441351248132584 209221725341493864 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨319500,58150336004295349,209324123076129597⟩,⟨289500,33775527784974012,233698931295450934⟩,⟨259500,19476733615222411,247997725465202535⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253311696927466148089,233280897593437909,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[42217],[50782,38055],[60924,53141,45519]],[]⟩,929525⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 593521306624763975937600545332608000 1215733766083038302568181744621343312 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s3 3639746456434442052732894528608327312 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,458699,458699⟩
def g1 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 36465544062340800
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 574 159040 12762708677229045672 := approveClipFast 3500 1148 574 159040 91 749 2842 12762708677229045672 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 574 4724 280849422758902056 := approveClipFast 3500 1148 574 4724 91 749 2842 280849422758902056 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,159040,4724,33,871,355,631,1033,574,1148,10⟩,849,871,639,7,6,0,1561,175046,2827221,87409,2371723,73326,2267,⟨2059,6,584,75,28,48,12,86,33,2003200650048,485,161⟩,⟨66592,6,584,150,769,492,26,895,113,56,1792,411⟩,3949,1312,2558,281⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 360000 211825065387649351 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 360000 211825065387649351 ⟨11,871,35,33405473037916867⟩ ⟨8,763,44,65749354657064504⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 12762708677229045672 280849422758902056 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,159040,4724,33,871,355,666,1033,574,1148,10⟩,849,871,673,6,5,0,1636,208083,2373380,73377,2025896,62634,1936,⟨2453,6,584,86,29,50,13,91,35,3003300750050,550,183⟩,⟨79326,6,584,165,803,492,26,895,113,56,1882,441⟩,4688,1560,2792,304⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 307500 221742477026343410 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 307500 221742477026343410 ⟨11,871,35,33405473037916867⟩ ⟨10,763,36,38076094490195479⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 12762708677229045672 280849422758902056 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,159040,4724,33,871,355,688,1033,574,1148,10⟩,849,871,694,5,4,0,1574,230102,2088109,64557,1808519,55913,1728,⟨2788,6,584,100,28,56,13,99,37,2003200880056,633,211⟩,⟨90164,6,584,181,764,492,26,895,113,56,1978,473⟩,5682,1894,2976,322⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 274500 256395922254130825 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 274500 256395922254130825 ⟨11,871,35,33405473037916867⟩ ⟨12,763,32,26747686614739272⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 12762708677229045672 280849422758902056 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨360000,55138132688363595,211825065387649351⟩,⟨307500,45220721049669536,221742477026343410⟩,⟨274500,10567275821882121,256395922254130825⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302302093036918800385,262447487366049793,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[32410],[52796,48289],[56423,52540,31725]],[]⟩,942244⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 1151373606410840171579568200613888000 245939852184234017499061386314745328 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s4 5037059915029516241811524115536960640 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,488710,488710⟩
def g1 : Grid := ⟨3700,1214,2719,⟨1143740416,4903314787840,1805403499200,48736000748762880⟩,10717502296536⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 48158331288414024
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1214 607 159040 15935621422384328256 := approveClipFast 3700 1214 607 159040 96 792 3004 15935621422384328256 (by decide +kernel)
theorem e1 : Band.Earn 3700 1214 607 4994 370875085809323328 := approveClipFast 3700 1214 607 4994 96 792 3004 370875085809323328 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,159040,4994,33,923,376,684,1095,607,1214,10⟩,901,923,692,7,6,0,1881,211643,3174022,98131,2653197,82028,2536,⟨2168,6,617,79,28,50,12,90,35,2003200680050,507,169⟩,⟨70094,6,617,154,786,492,26,895,113,56,1816,419⟩,4154,1386,2624,289⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 358500 210056146107053280 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 358500 210056146107053280 ⟨11,923,35,35904613864461497⟩ ⟨10,810,40,48835806926817848⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 15935621422384328256 370875085809323328 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,159040,4994,33,923,376,706,1095,607,1214,10⟩,901,923,713,6,5,0,1837,233993,2852283,88183,2409004,74479,2302,⟨2412,6,617,90,27,49,13,89,35,2003100790049,572,191⟩,⟨78001,6,617,166,747,492,26,895,113,56,1888,443⟩,4873,1628,2768,303⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 325500 227691035429435927 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 325500 227691035429435927 ⟨11,923,35,35904613864461497⟩ ⟨11,810,35,35904613864461497⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 15935621422384328256 370875085809323328 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,159040,4994,33,923,376,721,1095,607,1214,10⟩,901,923,727,6,5,0,1707,249787,2632915,81401,2242510,69331,2143,⟨2613,6,617,90,29,75,11,115,31,3003400780015,580,191⟩,⟨84500,6,617,171,813,492,26,895,113,56,1918,453⟩,4993,1644,2881,314⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 303000 235657048536277264 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 303000 235657048536277264 ⟨11,923,35,35904613864461497⟩ ⟨12,810,33,30285466481834486⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 15935621422384328256 370875085809323328 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨358500,56333788930915666,210056146107053280⟩,⟨325500,38698899608533019,227691035429435927⟩,⟨303000,30732886501691682,235657048536277264⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357233689748433233737,293331600831252853,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[43873],[47398,27875],[53754,41265,36412]],[]⟩,945373⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1512005244742651866202498688927280000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s5 6549065159772168108014022804464240640 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,524912,524912⟩
def g1 : Grid := ⟨3940,1292,2895,⟨1379316655,6296340667118,2317232737326,66648410229633984⟩,13760360121300⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 65859581493362232
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1292 646 159040 20458589430800585736 := approveClipFast 3940 1292 646 159040 102 843 3200 20458589430800585736 (by decide +kernel)
theorem e1 : Band.Earn 3940 1292 646 5318 507318301576950840 := approveClipFast 3940 1292 646 5318 102 843 3200 507318301576950840 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,159040,5318,33,986,401,716,1171,646,1292,10⟩,964,986,724,8,7,0,2011,226549,4161901,128673,3424279,105868,3273,⟨1999,6,657,75,27,75,11,115,31,2003200630015,490,161⟩,⟨64637,6,657,148,750,492,26,895,113,56,1780,407⟩,3940,1298,2519,279⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 405000 210036598950515096 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 405000 210036598950515096 ⟨12,986,35,36231937482805828⟩ ⟨10,866,43,59787986275873714⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 20458589430800585736 507318301576950840 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,159040,5318,33,986,401,755,1171,646,1292,10⟩,964,986,762,6,6,0,2103,268353,3507498,108441,2929724,90578,2800,⟨2372,6,657,96,25,48,13,88,35,2002800840048,604,201⟩,⟨76697,6,657,162,796,492,26,895,113,56,1864,435⟩,5160,1718,2744,302⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 346500 236234690990142597 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 346500 236234690990142597 ⟨12,986,35,36231937482805828⟩ ⟨12,866,35,36231937482805828⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 20458589430800585736 507318301576950840 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,159040,5318,33,986,401,780,1171,646,1292,10⟩,964,986,786,6,5,0,2024,296750,3088010,95471,2612701,80776,2497,⟨2694,6,657,96,28,54,13,96,36,2003200840054,609,203⟩,⟨87116,6,657,176,780,492,26,895,113,56,1948,463⟩,5283,1762,2924,320⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 309000 249786660129495800 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 309000 249786660129495800 ⟨12,986,35,36231937482805828⟩ ⟨14,866,31,26397636251156130⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 20458589430800585736 507318301576950840 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨405000,55573573738813850,210036598950515096⟩,⟨346500,29375481699186349,236234690990142597⟩,⟨309000,15823512559833146,249786660129495800⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨431952602400583262857,332824327923840373,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[32956],[40562,31284],[50227,44892,39034]],[]⟩,937954⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 2140704223134653450619765072160200000 218326776346504374239901005823971612 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s6 8908096159253325932873688882448412252 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,554850,554850⟩
def g1 : Grid := ⟨4140,1358,3042,⟨1600828800,7678758437600,2826763423120,85396599605249088⟩,16780265125128⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 84385286210183568
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1358 679 159040 24934100518938635136 := approveClipFast 4140 1358 679 159040 108 886 3362 24934100518938635136 (by decide +kernel)
theorem e1 : Band.Earn 4140 1358 679 5588 649976754599510112 := approveClipFast 4140 1358 679 5588 108 886 3362 649976754599510112 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,159040,5588,33,1038,422,771,1233,679,1358,10⟩,1016,1038,778,8,7,0,2118,270172,4571928,141350,3753699,116052,3587,⟨2111,6,690,79,27,49,12,87,33,2003100690049,507,169⟩,⟨68274,6,690,152,775,492,26,895,113,56,1804,415⟩,4140,1364,2588,287⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 400500 212515531847980343 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 400500 212515531847980343 ⟨13,1038,35,36249434849941108⟩ ⟨11,912,39,49698817859827169⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 24934100518938635136 649976754599510112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,159040,5588,33,1038,422,796,1233,679,1358,10⟩,1016,1038,803,7,6,0,2339,298845,4105470,126928,3402274,105187,3252,⟨2351,6,690,88,27,48,13,89,34,2003100770048,560,187⟩,⟨76031,6,690,163,754,492,26,895,113,56,1870,437⟩,4657,1556,2732,302⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 363000 225666664210629667 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 363000 225666664210629667 ⟨13,1038,35,36249434849941108⟩ ⟨13,912,35,36249434849941108⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 24934100518938635136 649976754599510112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,159040,5588,33,1038,422,822,1233,679,1358,10⟩,1016,1038,828,6,5,0,2249,329990,3620354,111930,3036792,93888,2902,⟨2666,6,690,101,26,54,13,97,38,2003000880054,637,213⟩,⟨86219,6,690,177,747,492,26,895,113,56,1954,465⟩,5550,1856,2909,320⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 324000 260985667846218704 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 324000 260985667846218704 ⟨13,1038,35,36249434849941108⟩ ⟨14,912,31,28401434378794758⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 24934100518938635136 649976754599510112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨400500,52371960910496603,212515531847980343⟩,⟨363000,39220828547847279,225666664210629667⟩,⟨324000,3901824912258242,260985667846218704⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501201725191612116673,367495343646460849,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[19577],[42529,41061],[46857,45657,29473]],[]⟩,951220⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2422184978557060400810638328648832000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s7 11330281137810386333684327211097244252 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 497 48226 1491 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,159040,585887,585887⟩
def g1 : Grid := ⟨4350,1426,3196,⟨1854637848,9346716182454,3439036930952,109233767314534800⟩,20424249196260⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107941999148942616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1426 713 159040 30346816032534739320 := approveClipFast 4350 1426 713 159040 113 931 3533 30346816032534739320 (by decide +kernel)
theorem e1 : Band.Earn 4350 1426 713 5871 831527027731890576 := approveClipFast 4350 1426 713 5871 113 931 3533 831527027731890576 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,159040,5871,33,1093,444,812,1299,713,1426,10⟩,1071,1093,819,8,7,0,2348,299967,5377786,166264,4382648,135498,4189,⟨2079,6,725,82,25,75,11,115,31,2003000710015,538,173⟩,⟨67231,6,725,152,736,492,26,895,113,56,1804,415⟩,4350,1432,2570,286⟩
theorem ts0 : SoundFracSemi r0 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 497 500 48226 1491 421500 219885471706057346 :=
  widthWindow (d:=d0) r0 g0 g0loss 497 500 48226 1491 421500 219885471706057346 ⟨13,1093,35,38860133767850617⟩ ⟨12,960,39,49251719016125584⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 497 500 g0 g1 g0loss 30346816032534739320 831527027731890576 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,159040,5871,33,1093,444,838,1299,713,1426,10⟩,1071,1093,845,7,6,0,2591,331371,4838002,149576,3977186,122962,3801,⟨2311,6,725,93,25,75,11,115,31,2002900800015,592,195⟩,⟨74731,6,725,164,706,492,26,895,113,56,1876,439⟩,4945,1630,2709,301⟩
theorem ts1 : SoundFracSemi r1 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 497 500 48226 1491 382500 235052736494554349 :=
  widthWindow (d:=d0) r1 g0 g0loss 497 500 48226 1491 382500 235052736494554349 ⟨13,1093,35,38860133767850617⟩ ⟨14,960,35,36558957807506549⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 497 500 g0 g1 g0loss 30346816032534739320 831527027731890576 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,159040,5871,33,1093,444,856,1299,713,1426,10⟩,1071,1093,862,7,6,0,2410,353905,4464306,138022,3696481,114283,3533,⟨2504,6,725,93,27,51,13,92,35,2003100820051,590,197⟩,⟨80987,6,725,169,764,492,26,895,113,56,1906,449⟩,4968,1660,2820,312⟩
theorem ts2 : SoundFracSemi r2 500 48226 1491 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 497 500 48226 1491 355500 242549626742052517 :=
  widthWindow (d:=d0) r2 g0 g0loss 497 500 48226 1491 355500 242549626742052517 ⟨13,1093,35,38860133767850617⟩ ⟨15,960,32,30301633705210031⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 497 500 g0 g1 g0loss 30346816032534739320 831527027731890576 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨421500,44174084252195600,219885471706057346⟩,⟨382500,29006819463698597,235052736494554349⟩,⟨355500,21509929216200429,242549626742052517⟩]
theorem gate : doorsRank d0 497 500 48226 1491 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨580536842571071902465,405452981382171553,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 497 500 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 500 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48226,1491,stops,ticket,⟨[[],[33106],[36600,23230],[42143,33692,29441]],[]⟩,952140⟩
theorem okPage : ValidRank page 497 500 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 3132129946974803169626132951108352000 11638358746233795783586040632704000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 497 500 270118005630602946 page s8 26100769831018985286896500794909596252 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 497 500 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan497to500
