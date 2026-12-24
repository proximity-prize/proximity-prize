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
namespace Koala7054.Scan573to590
def s8 : List Frame := [⟨0,323788,0,716,370,0,[]⟩,
⟨323788,56762,2850,469,130,1137712837505938268978898688400,[813115653393300236750684060160,715310226496328105171722152960,687081641369094307602988722000,500911428046996004770711980000,443059849159375672202750853120,377131720067143550123413443840,303480428425124913485644680000]⟩,
⟨380550,77697,2850,469,130,1137712837505938268978898688400,[740052365574069696007818216960,645004181655936273509999781120,608203182636806466173413950000,438348434420728232663581519200,329239282685795730186373693440,318364191456287179526915604480,247231926816144326337132540000]⟩,
⟨458247,95458,3070,505,111,1211092497642399259542840298606,[572442998948627462952119357184,439989401174584172447751126912,396932608494637743885459240600,278133762482624056175813313360,237929901900624229564743155712,184228440426797288675303167488]⟩,
⟨553705,155516,3272,543,94,1197664747268815636737674776442,[391546486918344000641351456256,289338775205938999791155313408,246416341231674574410690147600,166184130887672314177133604000,137490651042210876392667611136]⟩,
⟨709221,185728,2632,576,148,511364031017335223389601947582,[369908722606599760840036353024,289961710718582887949935466496,217140770182159685694857824800,133494769768482097349482342080]⟩,
⟨894949,190916,1992,649,202,90356336539804567905504152879,[253857662559949534783802331648,173526569527031803408236438528]⟩,
⟨1085865,334103,1432,682,249,9046860231845947215574125226,[108913018689854899593156211968]⟩,
⟨1419968,2130750683,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,330890,330890⟩
def g1 : Grid := ⟨2650,858,1946,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2759762505780⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 183360 4773098344062110328 := approveClipFast 2650 858 429 183360 69 567 2158 4773098344062110328 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4215 85529990154439008 := approveClipFast 2650 858 429 4215 69 567 2158 85529990154439008 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,183360,4215,29,627,259,447,737,429,858,11⟩,608,627,455,6,5,0,1017,84663,1216894,43307,1052910,37471,1333,⟨2076,6,442,66,32,48,12,87,34,3003800560048,435,145⟩,⟨58311,6,442,139,787,520,26,931,115,57,1762,391⟩,3578,1194,2598,280⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 318600 185476539621202195 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 318600 185476539621202195 ⟨9,627,32,24290941314299396⟩ ⟨7,558,41,47417363173775662⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 4773098344062110328 85529990154439008 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3444 65355744705987672 := approveClipFast 2650 858 429 3444 69 567 2158 65355744705987672 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,183360,3444,29,611,254,461,715,429,858,11⟩,592,611,468,5,4,0,1015,96086,933843,33234,829576,29523,1050,⟨2705,6,442,77,36,54,13,96,36,3004200670054,507,169⟩,⟨75984,6,442,160,831,520,26,931,115,57,1888,433⟩,4416,1472,2681,287⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 265500 197764261959283697 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 265500 197764261959283697 ⟨9,611,33,25634671188411671⟩ ⟨8,526,36,33250901588060468⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 4773098344062110328 65355744705987672 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,183360,3444,29,611,254,491,715,429,858,11⟩,592,611,497,4,3,0,1071,117084,720147,25629,663770,23622,840,⟨3507,6,442,91,39,61,14,110,40,3004500800061,593,199⟩,⟨98531,6,442,185,871,520,26,931,115,57,2038,483⟩,5571,1870,3054,321⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 212400 255310016157066948 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 212400 255310016157066948 ⟨9,611,33,25634671188411671⟩ ⟨10,526,29,18657265512258624⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 4773098344062110328 65355744705987672 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨318600,83272788495770751,185476539621202195⟩,⟨265500,70985066157689249,197764261959283697⟩,⟨212400,13439311959905998,255310016157066948⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131329813774498210945,150626206380662353,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[46394],[81077,75573],[85529,80634,45018]],[]⟩,0⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,361024,361024⟩
def g1 : Grid := ⟨2850,924,2092,⟨512127541,1688507440160,615452838770,12974865336016608⟩,3695030466372⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12824919873527208
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 924 462 183360 6391891520645531832 := approveClipFast 2850 924 462 183360 74 610 2321 6391891520645531832 (by decide +kernel)
theorem e1 : Band.Earn 2850 924 462 3892 100749630622122072 := approveClipFast 2850 924 462 3892 74 610 2321 100749630622122072 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,183360,3892,29,665,275,487,781,462,924,11⟩,646,665,495,6,5,0,1241,103933,1357360,48306,1170317,41649,1482,⟨2316,6,475,71,33,47,13,88,34,3003900610047,466,155⟩,⟨65052,6,475,147,819,520,26,931,115,57,1810,407⟩,3870,1288,2543,275⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 315060 185325081718421767 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 315060 185325081718421767 ⟨10,665,32,24148986007834361⟩ ⟨8,578,40,43713672750457087⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 6391891520645531832 100749630622122072 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 924 462 3704 94159404646881912 := approveClipFast 2850 924 462 3704 74 610 2321 94159404646881912 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,183360,3704,29,660,274,507,773,462,924,11⟩,641,660,514,5,4,0,1250,118860,1122981,39965,988236,35169,1251,⟨2799,6,475,82,35,56,13,99,37,3004000720056,534,179⟩,⟨78628,6,475,164,807,520,26,931,115,57,1912,441⟩,4665,1564,2727,293⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 270810 208793479459757626 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 270810 208793479459757626 ⟨10,660,33,25462752780122520⟩ ⟨9,569,34,29469107826220181⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 6391891520645531832 94159404646881912 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,183360,3704,29,660,274,531,773,462,924,11⟩,641,660,537,4,3,0,1252,137242,921998,32812,833318,29656,1055,⟨3409,6,475,98,35,60,14,110,39,3004000860060,635,209⟩,⟨95769,6,475,186,795,520,26,931,115,57,2044,485⟩,5946,1958,3010,319⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 228330 265219643306740869 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 228330 265219643306740869 ⟨10,660,33,25462752780122520⟩ ⟨11,569,29,18790203344148959⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 6391891520645531832 94159404646881912 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨315060,83089763249107179,185325081718421767⟩,⟨270810,59621365507771320,208793479459757626⟩,⟨228330,3195201660788077,265219643306740869⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163424744323973689117,174248341103366983,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[26588],[71100,69800],[79459,78423,52013]],[]⟩,929067⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 666208652183307354527377681964803200 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s1 666208652183307354527377681964803200 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,393957,393957⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 183360 8583982087737174336 := approveClipFast 3070 994 497 183360 80 657 2500 8583982087737174336 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 4665 168071098173740496 := approveClipFast 3070 994 497 4665 80 657 2500 168071098173740496 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,183360,4665,29,729,301,520,857,497,994,11⟩,710,729,528,7,6,0,1366,114608,1965028,69932,1652973,58827,2093,⟨1998,6,512,66,31,46,12,84,33,3003600570046,435,145⟩,⟨56124,6,512,137,732,520,26,931,115,57,1750,387⟩,3479,1160,2492,272⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 369930 187056285173890239 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 369930 187056285173890239 ⟨10,729,32,26492282396786400⟩ ⟨8,645,42,52001530501960400⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 8583982087737174336 168071098173740496 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 3990 136280953413364896 := approveClipFast 3070 994 497 3990 80 657 2500 136280953413364896 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,183360,3990,29,714,296,549,837,497,994,11⟩,695,714,556,5,4,0,1465,139686,1442166,51324,1248431,44429,1581,⟨2722,6,512,88,31,55,13,97,36,3003600770055,565,189⟩,⟨76472,6,512,164,746,520,26,931,115,57,1912,441⟩,4921,1648,2690,291⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 292050 218060414746315399 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 292050 218060414746315399 ⟨10,714,33,27907462744479259⟩ ⟨10,616,34,29366187102870360⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 8583982087737174336 136280953413364896 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,183360,3990,29,714,296,567,837,497,994,11⟩,695,714,573,5,4,0,1407,154480,1264485,45001,1112320,39585,1408,⟨3104,6,512,88,36,55,14,103,38,3004100770055,571,191⟩,⟨87217,6,512,173,844,520,26,931,115,57,1966,459⟩,5067,1696,2873,309⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 260190 234460411972487175 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 260190 234460411972487175 ⟨10,714,33,27907462744479259⟩ ⟨11,616,30,21873704329002426⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 8583982087737174336 136280953413364896 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨369930,80934460021670707,187056285173890239⟩,⟨292050,49930330449245547,218060414746315399⟩,⟨260190,33530333223073771,234460411972487175⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204118730702621473501,202122749993662351,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[54438],[62212,42823],[73136,61139,53027]],[]⟩,928183⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 280592646107499178202730641625900000 385119794183060830325116302882000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s2 1331921092473867363055224626472703200 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,428558,428558⟩
def g1 : Grid := ⟨3300,1070,2423,⟨794660736,3033767471840,1105938689200,26987857631603136⟩,6642723632832⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26676017772409056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1070 535 183360 11472856343617402656 := approveClipFast 3300 1070 535 183360 86 706 2687 11472856343617402656 (by decide +kernel)
theorem e1 : Band.Earn 3300 1070 535 4594 215078680228782096 := approveClipFast 3300 1070 535 4594 86 706 2687 215078680228782096 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,183360,4594,29,778,322,563,913,535,1070,11⟩,759,778,571,7,6,0,1621,136474,2315244,82396,1933380,68806,2448,⟨2107,6,550,71,30,49,12,87,33,3003500620049,462,155⟩,⟨59195,6,550,141,739,520,26,931,115,57,1774,395⟩,3713,1246,2449,269⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 380550 188442533202500665 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 380550 188442533202500665 ⟨11,778,32,26720444932307884⟩ ⟨9,679,41,48795292972206366⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 11472856343617402656 215078680228782096 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1070 535 4289 195871324314718296 := approveClipFast 3300 1070 535 4289 86 706 2687 195871324314718296 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,183360,4289,29,771,319,594,905,535,1070,11⟩,752,771,601,6,5,0,1717,164203,1832459,65214,1563667,55648,1980,⟨2662,6,550,81,33,54,13,96,36,3003900700054,528,175⟩,⟨74791,6,550,159,815,520,26,931,115,57,1882,431⟩,4456,1478,2660,290⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 313290 204915147433012057 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 313290 204915147433012057 ⟨11,771,33,28114881594122509⟩ ⟨11,665,33,28114881594122509⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 11472856343617402656 195871324314718296 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,183360,4289,29,771,319,622,905,535,1070,11⟩,752,771,628,5,4,0,1720,189373,1507922,53664,1316445,46850,1667,⟨3235,6,550,94,35,57,14,107,38,3004000820057,611,201⟩,⟨90888,6,550,179,810,520,26,931,115,57,2002,471⟩,5467,1800,2933,316⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 263730 253857659226009510 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 263730 253857659226009510 ⟨11,771,33,28114881594122509⟩ ⟨13,665,28,18691182828308801⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 11472856343617402656 195871324314718296 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨380550,79031925877924281,188442533202500665⟩,⟨313290,62559311647412889,204915147433012057⟩,⟨263730,13616799854415436,253857659226009510⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253658347381346387869,233600096906403139,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[37418],[62406,57479],[67487,63346,39890]],[]⟩,929525⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 513376933782073912866694715380992000 448995488222717515278949310208000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s3 2294293514478658791200868652061695200 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,458583,458583⟩
def g1 : Grid := ⟨3500,1134,2570,⟨946578816,3832388390880,1396216891440,36164009522886336⟩,8394317994852⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35746959380070960
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1134 567 183360 14493579330480742800 := approveClipFast 3500 1134 567 183360 91 749 2850 14493579330480742800 (by decide +kernel)
theorem e1 : Band.Earn 3500 1134 567 5122 308155975914831408 := approveClipFast 3500 1134 567 5122 91 749 2850 308155975914831408 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,183360,5122,29,833,344,595,979,567,1134,11⟩,814,833,603,8,7,0,1780,150176,2983677,106184,2457182,87447,3112,⟨1951,6,584,67,29,45,12,82,32,3003500580045,439,147⟩,⟨54817,6,584,135,744,440,25,782,108,54,1589,376⟩,3500,1154,2416,267⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 421260 191198197321292563 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 421260 191198197321292563 ⟨12,833,32,26778966796609913⟩ ⟨9,733,43,56930742584022321⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 14493579330480742800 308155975914831408 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3500 1134 567 4549 262552638903833376 := approveClipFast 3500 1134 567 4549 91 749 2850 262552638903833376 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,183360,4549,29,820,339,632,963,567,1134,11⟩,801,820,639,6,5,0,1943,186083,2227444,79271,1879633,66893,2380,⟨2614,6,584,86,31,53,13,95,36,3003500750053,554,185⟩,⟨73428,6,584,160,744,520,26,931,115,57,1888,433⟩,4680,1564,2635,289⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 332760 211998119953076954 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 332760 211998119953076954 ⟨12,820,33,28144149542442413⟩ ⟨12,708,33,28144149542442413⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 14493579330480742800 262552638903833376 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,183360,4549,29,820,339,662,963,567,1134,11⟩,801,820,668,5,4,0,1949,214790,1832270,65207,1579849,56224,2000,⟨3177,6,584,100,32,56,14,104,39,3003700880056,638,213⟩,⟨89265,6,584,180,761,520,26,931,115,57,2008,473⟩,5718,1910,2906,315⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 279660 264433889814484740 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 279660 264433889814484740 ⟨12,820,33,28144149542442413⟩ ⟨14,708,28,19100786641803943⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 14493579330480742800 262552638903833376 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨421260,75765000754720383,191198197321292563⟩,⟨332760,54965078122935992,211998119953076954⟩,⟨279660,2529308261528206,264433889814484740⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302715785570786279425,262806595468365313,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[20006],[56338,55456],[62731,62022,40670]],[]⟩,942244⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 822313223668671754915551669387264000 282653872157359956445427087130608896 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s4 3399260610304690502561847408579568096 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,488581,488581⟩
def g1 : Grid := ⟨3700,1198,2717,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10471402442808⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 183360 18074072246370955704 := approveClipFast 3700 1198 599 183360 96 792 3014 18074072246370955704 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5024 367617523627330488 := approveClipFast 3700 1198 599 5024 96 792 3014 367617523627330488 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,183360,5024,29,874,361,633,1027,599,1198,11⟩,855,874,641,8,7,0,2046,173064,3339050,118832,2738666,97465,3468,⟨2060,6,617,71,29,48,12,86,33,3003400620048,461,155⟩,⟨57884,6,617,139,750,440,25,782,108,54,1613,384⟩,3700,1224,2391,265⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 426570 191827803922917402 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 426570 191827803922917402 ⟨13,874,32,26978588715528694⟩ ⟨10,761,42,53199470355731506⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 18074072246370955704 367617523627330488 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 4809 346270808632097448 := approveClipFast 3700 1198 599 4809 96 792 3014 346270808632097448 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,183360,4809,29,869,359,670,1021,599,1198,11⟩,850,869,677,6,6,0,2181,209331,2675443,95215,2235527,79559,2831,⟨2571,6,617,90,29,52,13,94,36,3003300780052,574,191⟩,⟨72241,6,617,156,810,520,26,931,115,57,1864,425⟩,4842,1612,2614,288⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 352230 218994198780932428 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 352230 218994198780932428 ⟨13,869,33,28318696676233658⟩ ⟨12,751,33,30320620713453302⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 18074072246370955704 346270808632097448 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,183360,4809,29,869,359,691,1021,599,1198,11⟩,850,869,697,6,5,0,2089,230412,2363479,84112,1999734,71167,2532,⟨2911,6,617,91,32,58,13,101,37,3003700800058,584,195⟩,⟨81777,6,617,169,783,520,26,931,115,57,1942,451⟩,5013,1674,2781,305⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 315060 235650667162682475 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 315060 235650667162682475 ⟨13,869,33,28318696676233658⟩ ⟨14,751,30,22959599110414458⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 18074072246370955704 346270808632097448 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨426570,74562131115051544,191827803922917402⟩,⟨352230,47395736257036518,218994198780932428⟩,⟨315060,30739267875286471,235650667162682475⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357722554740435819397,293732967819760723,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[43856],[50707,35704],[59018,49392,42075]],[]⟩,945373⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1162355119368534182100903264811440000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s5 4561615729673224684662750673391008096 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,524765,524765⟩
def g1 : Grid := ⟨3940,1276,2893,⟨1348684263,6146488950894,2238537424662,65293421844709440⟩,13463342912580⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64541234042306184
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1276 638 183360 23230266317829907056 := approveClipFast 3940 1276 638 183360 102 843 3209 23230266317829907056 (by decide +kernel)
theorem e1 : Band.Earn 3940 1276 638 5121 474148772111454696 := approveClipFast 3940 1276 638 5121 102 843 3209 474148772111454696 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,183360,5121,29,928,384,694,1089,638,1276,11⟩,909,928,701,8,7,0,2252,216123,3653698,130029,2994023,106553,3792,⟨2277,6,657,75,31,52,12,91,34,3003600650052,487,163⟩,⟨63963,6,657,147,753,440,25,782,108,54,1661,400⟩,3940,1300,2458,273⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 414180 195886803422170914 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 414180 195886803422170914 ⟨13,928,33,30902863441555302⟩ ⟨12,802,37,39678529301091593⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 23230266317829907056 474148772111454696 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,183360,5121,29,928,384,728,1089,638,1276,11⟩,909,928,734,6,6,0,2278,251479,3076170,109476,2559178,91077,3241,⟨2704,6,657,96,28,54,13,97,37,3003300840054,610,203⟩,⟨75972,6,657,161,799,520,26,931,115,57,1894,435⟩,5206,1734,2680,296⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 354000 238762164122561391 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 354000 238762164122561391 ⟨13,928,33,30902863441555302⟩ ⟨14,802,31,26426346002791940⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 23230266317829907056 474148772111454696 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,183360,5121,29,928,384,750,1089,638,1276,11⟩,909,928,756,6,5,0,2493,275589,2702475,96177,2277807,81063,2884,⟨3078,6,657,96,32,55,14,101,39,3003700840055,614,205⟩,⟨86477,6,657,175,783,520,26,931,115,57,1978,463⟩,5321,1778,2859,314⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 315060 259038834541641697 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 315060 259038834541641697 ⟨13,928,33,30902863441555302⟩ ⟨16,802,28,20510867606214083⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 23230266317829907056 474148772111454696 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨414180,69723369267158032,195886803422170914⟩,⟨354000,26848008566767555,238762164122561391⟩,⟨315060,6571338147687249,259038834541641697⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432543718276767175717,333279733067279443,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[24512],[39338,35801],[54167,52400,46024]],[]⟩,937954⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1685031752264714315984273872843800000 166324387575388590506524121411328000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s6 6412971869513327591153548667646136096 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,554688,554688⟩
def g1 : Grid := ⟨4140,1342,3040,⟨1566996480,7504832122368,2735381594176,83744469550420224⟩,16435571573700⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82777959914870928
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1342 671 183360 28336688472286987704 := approveClipFast 4140 1342 671 183360 108 886 3371 28336688472286987704 (by decide +kernel)
theorem e1 : Band.Earn 4140 1342 671 5381 607954929811510752 := approveClipFast 4140 1342 671 5381 108 886 3371 607954929811510752 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,183360,5381,29,977,404,719,1147,671,1342,11⟩,958,977,727,8,8,0,2677,227497,4516674,160742,3660489,130271,4636,⟨2137,6,690,79,27,74,11,114,31,2003200680015,519,169⟩,⟨60037,6,690,142,745,440,25,782,108,54,1631,390⟩,4140,1364,2382,266⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 456660 204138750430429409 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 456660 204138750430429409 ⟨14,977,33,31187650487973764⟩ ⟨12,845,40,48134033029648910⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 28336688472286987704 607954929811510752 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,183360,5381,29,977,404,755,1147,671,1342,11⟩,958,977,762,7,6,0,2764,266085,3836620,136539,3149919,112101,3989,⟨2516,6,690,89,28,51,13,92,35,3003300780051,569,189⟩,⟨70679,6,690,158,710,520,26,931,115,57,1876,429⟩,4705,1564,2584,287⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 392940 222227564800856594 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 392940 222227564800856594 ⟨14,977,33,31187650487973764⟩ ⟨14,845,33,31187650487973764⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 28336688472286987704 607954929811510752 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,183360,5381,29,977,404,778,1147,671,1342,11⟩,958,977,784,6,6,0,2641,292095,3402141,121077,2823721,100492,3576,⟨2837,6,690,101,28,57,13,100,37,2003200890057,640,213⟩,⟨79705,6,690,166,791,520,26,931,115,57,1924,445⟩,5524,1840,2745,304⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 352230 257394289865872476 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 352230 257394289865872476 ⟨14,977,33,31187650487973764⟩ ⟨16,845,30,24392384525373218⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 28336688472286987704 607954929811510752 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨456660,60748742328047537,204138750430429409⟩,⟨392940,42659927957620352,222227564800856594⟩,⟨352230,7493202892604470,257394289865872476⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501887606687139664993,367998189317668729,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[24381],[43725,40983],[49223,47099,32789]],[]⟩,951220⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2082781401722739703700232661503360000 125520773781129537256815114729984000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s7 8621274045017196832110596443879480096 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 573 48302 1719 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,183360,585708,585708⟩
def g1 : Grid := ⟨4350,1410,3194,⟨1817297656,9145033326470,3333102036200,107220661777189968⟩,20024589132600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105983711947191864
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1410 705 183360 34515955676521377000 := approveClipFast 4350 1410 705 183360 113 931 3542 34515955676521377000 (by decide +kernel)
theorem e1 : Band.Earn 4350 1410 705 5654 778419627156316152 := approveClipFast 4350 1410 705 5654 113 931 3542 778419627156316152 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,183360,5654,29,1028,425,769,1207,705,1410,11⟩,1009,1028,776,8,8,0,2760,265623,5035645,179211,4068807,144803,5153,⟨2220,6,725,83,27,74,11,114,31,2003200710015,537,177⟩,⟨62374,6,725,145,749,440,25,782,108,54,1649,396⟩,4350,1432,2429,272⟩
theorem ts0 : SoundFracSemi r0 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 573 590 48302 1719 458430 210553226508793829 :=
  widthWindow (d:=d0) r0 g0 g0loss 573 590 48302 1719 458430 210553226508793829 ⟨15,1028,33,31711830873622599⟩ ⟨13,890,37,42393638070717762⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 573 590 g0 g1 g0loss 34515955676521377000 778419627156316152 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,183360,5654,29,1028,425,794,1207,705,1410,11⟩,1009,1028,801,8,7,0,3052,294120,4511314,160551,3676215,130831,4656,⟨2478,6,725,83,30,50,13,91,35,3003500730050,535,179⟩,⟨69623,6,725,154,767,440,25,782,108,54,1703,414⟩,4350,1450,2566,286⟩
theorem ts1 : SoundFracSemi r1 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 573 590 48302 1719 414180 215139992085343479 :=
  widthWindow (d:=d0) r1 g0 g0loss 573 590 48302 1719 414180 215139992085343479 ⟨15,1028,33,31711830873622599⟩ ⟨15,890,33,31711830873622599⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 573 590 g0 g1 g0loss 34515955676521377000 778419627156316152 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,183360,5654,29,1028,425,819,1207,705,1410,11⟩,1009,1028,825,7,6,0,2926,323867,3986984,141891,3283623,116859,4158,⟨2804,6,725,93,30,56,13,99,37,3003500820056,594,199⟩,⟨78779,6,725,167,747,520,26,931,115,57,1930,447⟩,4987,1672,2730,303⟩
theorem ts2 : SoundFracSemi r2 590 48302 1719 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 573 590 48302 1719 369930 244180118014824630 :=
  widthWindow (d:=d0) r2 g0 g0loss 573 590 48302 1719 369930 244180118014824630 ⟨15,1028,33,31711830873622599⟩ ⟨17,890,29,24046814911726195⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 573 590 g0 g1 g0loss 34515955676521377000 778419627156316152 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨458430,53506329449459117,210553226508793829⟩,⟨414180,48919563872909467,215139992085343479⟩,⟨369930,19879437943428316,244180118014824630⟩]
theorem gate : doorsRank d0 573 590 48302 1719 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨581331292106614226305,406007764577382673,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 573 590 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 590 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48302,1719,stops,ticket,⟨[[],[32227],[43589,36597],[44918,38442,19677]],[]⟩,952140⟩
theorem okPage : ValidRank page 573 590 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2787683845102394147265806511641088000 14521621971967430709733167338658816000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 573 590 270118005630602946 page s8 25930579862087021689109570294179384096 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 573 590 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan573to590
