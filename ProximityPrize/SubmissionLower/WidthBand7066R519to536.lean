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
namespace Koala7054.Scan519to536
def s8 : List Frame := [⟨0,321600,0,716,370,0,[]⟩,
⟨321600,76162,2850,469,130,1137484541831347411390140133124,[813115653393300236750684060160,715310226496328105171722152960,691667625538796343187873122000,505314804328805007130927132800,390362214624318577187236085760,389188013217651079912266958080,314500505447633563332464245640]⟩,
⟨397762,91731,2850,469,130,1137484541831347411390140133124,[742490830390372563523724413440,582117154832922980758222095360,616848565556493295100317242000,391524913924425224628071587200,338041404245337628952824381440,335061757490693657652853597440,219937671550257478438152702820]⟩,
⟨489493,77695,3070,505,111,1210849477462239118716743742726,[521586770832401437507661961984,395020925590658889342226678272,409897770662453285931153435000,290365674089619593431797138000,208930794183703620776568029184,204043105431135106575933057408]⟩,
⟨567188,47729,3500,576,75,1176687665388630091358391215960,[283891666138950382410891974400,235407398947841466084913574400,207926354275951296117987855000,143094096729179271588468402000]⟩,
⟨614917,88515,3272,576,94,975177354533707086788455254125,[316344519525285878914931983872,258044549884690726885232913408,221987000324798449398089031600,150001321465532862008107079040]⟩,
⟨703432,76162,2712,576,141,561047117775092286498035663885,[418797469536914109892612960512,287223682524056659543346376192,231075724164621982618857885000,148768285040241606488509992000]⟩,
⟨779594,95458,2392,609,168,285349103672793157115735458660,[378654818653981256888080484352,240983383323343332370483040256,222918119788163298079465684800]⟩,
⟨875052,180171,1992,609,202,148013206125278016313825137992,[330538851335097969849895358976,189332035983094003052397087744,161975127799426609966617118800]⟩,
⟨1055223,418816,1672,682,229,20668733903901401170569805852,[159701920880262558442448955648]⟩,
⟨1474039,2130746633,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,330881,330881⟩
def g1 : Grid := ⟨2650,870,1947,⟨421252736,1293541974040,476467645200,9210235068530976⟩,2825929002024⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 9100826731902360
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 870 435 166080 4400694018942064272 := approveClipFast 2650 870 435 166080 69 567 2151 4400694018942064272 (by decide +kernel)
theorem e1 : Band.Earn 2650 870 435 3444 66522914509435920 := approveClipFast 2650 870 435 3444 69 567 2151 66522914509435920 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,166080,3444,31,630,260,465,741,435,870,11⟩,609,630,473,5,4,0,949,95986,997823,32200,889251,28696,926,⟨2531,6,442,76,34,51,13,92,35,3003900660051,497,165⟩,⟨78424,6,442,162,868,497,27,943,116,58,1912,438⟩,4322,1436,2724,290⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 265320 204794471608069277 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 265320 204794471608069277 ⟨8,630,34,30012006949258463⟩ ⟨7,545,41,47380024838354355⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 4400694018942064272 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,166080,3444,31,630,260,480,741,435,870,11⟩,609,630,487,4,3,0,926,106290,894565,28868,808932,26104,842,⟨2823,6,442,91,31,56,13,100,39,3003600790056,583,195⟩,⟨87476,6,442,176,788,497,27,943,116,58,1996,466⟩,5346,1788,2877,305⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 241200 230479133380947727 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 241200 230479133380947727 ⟨8,630,34,30012006949258463⟩ ⟨8,545,36,33225133584979796⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 4400694018942064272 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,166080,3444,31,630,260,495,741,435,870,11⟩,609,630,502,4,3,0,1017,117044,791391,25538,728549,23510,758,⟨3191,6,442,91,35,56,14,106,38,3004100800056,589,197⟩,⟨98882,6,442,185,880,497,27,943,116,58,2050,484⟩,5513,1844,3059,321⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 217080 244833260929566878 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 217080 244833260929566878 ⟨8,630,34,30012006949258463⟩ ⟨9,545,32,24272483368517163⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 4400694018942064272 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨265320,63954856508903669,204794471608069277⟩,⟨241200,38270194736025219,230479133380947727⟩,⟨217080,23916067187406068,244833260929566878⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131222113556137892353,150502696955937217,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[56317],[65935,47445],[78316,66942,57681]],[]⟩,0⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,361014,361014⟩
def g1 : Grid := ⟨2850,934,2094,⟨522153216,1723987001880,634090694640,13206978922284576⟩,3768501576996⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 13050700256358648
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 934 467 166080 5868774084668932368 := approveClipFast 2850 934 467 166080 74 610 2315 5868774084668932368 (by decide +kernel)
theorem e1 : Band.Earn 2850 934 467 3704 95460609693950928 := approveClipFast 2850 934 467 3704 74 610 2315 95460609693950928 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,166080,3704,31,681,281,512,801,467,934,11⟩,660,681,520,5,4,0,1170,119004,1206310,38928,1063873,34332,1107,⟨2605,6,475,82,32,53,13,96,38,3003800700053,531,177⟩,⟨80723,6,475,166,823,497,27,943,116,58,1936,446⟩,4639,1548,2763,296⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 271752 211505661888992942 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 271752 211505661888992942 ⟨9,681,34,29446760796212168⟩ ⟨8,589,38,39829135595014468⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 5868774084668932368 95460609693950928 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,166080,3704,31,681,281,528,801,467,934,11⟩,660,681,535,4,4,0,1137,131178,1076731,34746,963784,31102,1003,⟨2919,6,475,97,30,58,13,101,37,3003400860058,617,207⟩,⟨90439,6,475,174,933,497,27,943,116,58,1984,462⟩,5688,1910,2925,311⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 246024 245084973613629449 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 246024 245084973613629449 ⟨9,681,34,29446760796212168⟩ ⟨9,589,34,29446760796212168⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 5868774084668932368 95460609693950928 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,166080,3704,31,681,281,544,801,467,934,11⟩,660,681,550,4,3,0,1083,143865,947251,30568,863619,27869,899,⟨3318,6,475,98,34,58,14,107,39,3003900860058,629,209⟩,⟨102800,6,475,191,851,470,28,947,117,59,2090,497⟩,5931,1972,3119,329⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 220296 265234049282321602 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 220296 265234049282321602 ⟨9,681,34,29446760796212168⟩ ⟨10,589,30,21626755967275478⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 5868774084668932368 95460609693950928 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨271752,56909183078536004,211505661888992942⟩,⟨246024,23329871353899497,245084973613629449⟩,⟨220296,3180795685207344,265234049282321602⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163290723874668910129,174105462159545257,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[26555],[51924,49432],[70019,68683,58671]],[]⟩,929067⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 907724281383506658978387103042224000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s1 907724281383506658978387103042224000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,393946,393946⟩
def g1 : Grid := ⟨3070,1006,2256,⟨652313088,2319960684384,853244324352,19143371024858304⟩,5073142097472⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18916954196672448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 1006 503 166080 7894036191368810232 := approveClipFast 3070 1006 503 166080 80 657 2494 7894036191368810232 (by decide +kernel)
theorem e1 : Band.Earn 3070 1006 503 3990 138383995930169112 := approveClipFast 3070 1006 503 3990 80 657 2494 138383995930169112 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,166080,3990,31,737,304,537,867,503,1006,11⟩,716,737,545,6,5,0,1237,125879,1718001,55441,1473145,47539,1534,⟨2285,6,512,76,30,52,12,92,34,3003500660052,494,165⟩,⟨70794,6,512,154,820,497,27,943,116,58,1864,422⟩,4130,1380,2588,281⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 321600 209177886377954321 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 321600 209177886377954321 ⟨10,737,34,29344329588918314⟩ ⟨7,638,43,61044595070595822⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 7894036191368810232 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,166080,3990,31,737,304,563,867,503,1006,11⟩,716,737,570,5,4,0,1269,146625,1469877,47434,1282609,41390,1335,⟨2671,6,512,88,31,54,13,96,36,3003500770054,564,189⟩,⟨82744,6,512,170,788,497,27,943,116,58,1960,454⟩,4950,1660,2798,302⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 279792 220824584338371740 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 279792 220824584338371740 ⟨10,737,34,29344329588918314⟩ ⟨9,638,35,33880350560514158⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 7894036191368810232 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,166080,3990,31,737,304,581,867,503,1006,11⟩,716,737,587,4,4,0,1216,161779,1298019,41888,1150637,37131,1198,⟨3024,6,512,105,29,54,14,100,39,3003300920054,664,221⟩,⟨93699,6,512,178,914,497,27,943,116,58,2008,470⟩,6187,2060,2978,319⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 250848 266157892808886502 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 250848 266157892808886502 ⟨10,737,34,29344329588918314⟩ ⟨10,638,32,26472781698514634⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 7894036191368810232 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨321600,58812858817606625,209177886377954321⟩,⟨279792,47166160857189206,220824584338371740⟩,⟨250848,1832852386674444,266157892808886502⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨203951338156814238001,201957014799793801,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[20465],[61052,60247],[65738,65044,38181]],[]⟩,928183⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 345138220579848288190012685304926320 272828590040705209699161187035000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s2 1525691092004060156867560975382150320 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,428545,428545⟩
def g1 : Grid := ⟨3300,1082,2425,⟨810788640,3099856333918,1140662315756,27488370364240176⟩,6777002100492⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 27162936112074672
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1082 541 166080 10538350826662353384 := approveClipFast 3300 1082 541 166080 86 706 2680 10538350826662353384 (by decide +kernel)
theorem e1 : Band.Earn 3300 1082 541 4289 198676972011473064 := approveClipFast 3300 1082 541 4289 86 706 2680 198676972011473064 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,166080,4289,31,795,327,589,937,541,1082,11⟩,774,795,597,6,5,0,1517,155154,2081377,67167,1768334,57065,1841,⟨2344,6,550,81,29,48,13,89,34,3003400710048,521,175⟩,⟨72616,6,550,158,765,497,27,943,116,58,1888,430⟩,4370,1468,2621,286⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 331248 209366788824002646 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 331248 209366788824002646 ⟨10,795,34,32117859209462583⟩ ⟨9,690,40,46674592746067310⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 10538350826662353384 198676972011473064 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,166080,4289,31,795,327,608,937,541,1082,11⟩,774,795,615,5,5,0,1481,171720,1868816,60308,1605966,51825,1672,⟨2610,6,550,94,28,53,13,95,36,2003200820053,599,199⟩,⟨80875,6,550,165,861,497,27,943,116,58,1930,444⟩,5253,1746,2766,300⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 300696 231229456721511354 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 300696 231229456721511354 ⟨10,795,34,32117859209462583⟩ ⟨10,690,35,33731351102278983⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 10538350826662353384 198676972011473064 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,166080,4289,31,795,327,627,937,541,1082,11⟩,774,795,633,5,4,0,1417,189009,1656255,53448,1443702,46589,1503,⟨2945,6,550,94,32,59,13,102,37,3003600830059,603,201⟩,⟨91255,6,550,179,819,497,27,943,116,58,2014,472⟩,5375,1792,2939,317⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 270144 245125704429623856 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 270144 245125704429623856 ⟨10,795,34,32117859209462583⟩ ⟨11,690,31,25350824806735627⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 10538350826662353384 198676972011473064 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨331248,58107670256422300,209366788824002646⟩,⟨300696,36245002358913592,231229456721511354⟩,⟨270144,22348754650801090,245125704429623856⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253450328664067178545,233408551126219705,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[44204],[51988,37685],[60898,51753,43879]],[]⟩,929525⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 607258579125239001773400989652480000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s3 2132949671129299158640961965034630320 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,458568,458568⟩
def g1 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 36465544062340800
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 574 166080 13332139514935244712 := approveClipFast 3500 1148 574 166080 91 749 2842 13332139514935244712 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 574 4549 266694536878421256 := approveClipFast 3500 1148 574 4549 91 749 2842 266694536878421256 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,166080,4549,31,846,348,618,997,574,1148,11⟩,825,846,626,7,6,0,1638,167732,2646982,85420,2214707,71470,2306,⟨2199,6,584,75,30,50,12,90,35,3003500650050,486,163⟩,⟨68142,6,584,151,808,497,27,943,116,58,1846,416⟩,3953,1326,2539,279⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 366624 203092417669751981 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 366624 203092417669751981 ⟨11,846,34,31852919998615309⟩ ⟨9,734,42,54568518636778405⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 13332139514935244712 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,166080,4549,31,846,348,658,997,574,1148,11⟩,825,846,665,5,5,0,1762,204928,2137923,68992,1827832,58985,1903,⟨2723,6,584,99,27,55,13,97,36,2003200870055,628,209⟩,⟨84368,6,584,169,863,497,27,943,116,58,1954,452⟩,5552,1848,2825,308⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 302304 245443156096770644 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 302304 245443156096770644 ⟨11,846,34,31852919998615309⟩ ⟨11,734,33,30329716098190809⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 13332139514935244712 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,166080,4549,31,846,348,678,997,574,1148,11⟩,825,846,684,5,4,0,1681,224726,1883471,60781,1634454,52745,1702,⟨3091,6,584,100,31,55,14,103,38,3003600880055,637,213⟩,⟨95765,6,584,185,810,497,27,943,116,58,2050,484⟩,5743,1922,3010,326⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 270144 265607261973404320 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 270144 265607261973404320 ⟨11,846,34,31852919998615309⟩ ⟨13,734,30,22566162770456942⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 13332139514935244712 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨366624,63870780406260965,203092417669751981⟩,⟨302304,21520041979242302,245443156096770644⟩,⟨270144,1355936102608626,265607261973404320⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302467536104270856193,262591101139792897,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[16204],[41149,40260],[59261,58836,51639]],[]⟩,942244⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 613470168039606598095665529618432000 651512435501680690715945252733493418 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s4 3397932274670586447452572747386555738 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,488564,488564⟩
def g1 : Grid := ⟨3700,1214,2719,⟨1143740416,4903314787840,1805403499200,48736000748762880⟩,10717502296536⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 48158331288414024
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1214 607 166080 16646940211638758976 := approveClipFast 3700 1214 607 166080 96 792 3004 16646940211638758976 (by decide +kernel)
theorem e1 : Band.Earn 3700 1214 607 4809 352182759671245248 := approveClipFast 3700 1214 607 4809 96 792 3004 352182759671245248 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,166080,4809,31,897,368,667,1059,607,1214,11⟩,876,897,675,7,6,0,1949,200379,3021448,97504,2515742,81184,2619,⟨2277,6,617,79,29,52,12,91,34,3003400680052,514,169⟩,⟨70545,6,617,155,773,497,27,943,116,58,1870,424⟩,4202,1382,2583,285⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 369840 206011327116883184 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 369840 206011327116883184 ⟨12,897,34,31785904480589865⟩ ⟨10,779,39,46788681230010449⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 16646940211638758976 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,166080,4809,31,897,368,688,1059,607,1214,11⟩,876,897,695,6,5,0,1900,221146,2719198,87750,2287086,73806,2381,⟨2530,6,617,90,28,51,13,92,35,2003200790051,575,191⟩,⟨78386,6,617,166,756,497,27,943,116,58,1936,446⟩,4883,1622,2723,299⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 336072 225527165616411263 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 336072 225527165616411263 ⟨12,897,34,31785904480589865⟩ ⟨11,779,35,35921708284797749⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 16646940211638758976 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,166080,4809,31,897,368,709,1059,607,1214,11⟩,876,897,715,5,5,0,1814,242795,2417123,78002,2058298,66422,2143,⟨2846,6,617,105,27,57,13,101,38,2003100920057,662,221⟩,⟨88182,6,617,174,847,497,27,943,116,58,1984,462⟩,5922,1978,2888,315⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 302304 262321103602162718 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 302304 262321103602162718 ⟨12,897,34,31785904480589865⟩ ⟨13,779,31,25662374423148682⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 16646940211638758976 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨369840,60378607921085762,206011327116883184⟩,⟨336072,40862769421557683,225527165616411263⟩,⟨302304,4068831435806228,262321103602162718⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357429195630644428369,293492114691853177,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[22224],[48261,46594],[55007,53736,37665]],[]⟩,945373⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1088226261468604273392628185211200000 312768076377657901581089408560092552 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s5 4798926612516848622426290341157848290 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,524746,524746⟩
def g1 : Grid := ⟨3940,1292,2895,⟨1379316655,6296340667118,2317232737326,66648410229633984⟩,13760360121300⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 65859581493362232
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1292 646 166080 21372296959649640456 := approveClipFast 3940 1292 646 166080 102 843 3200 21372296959649640456 (by decide +kernel)
theorem e1 : Band.Earn 3940 1292 646 5121 481750065329328144 := approveClipFast 3940 1292 646 5121 102 843 3200 481750065329328144 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,166080,5121,31,958,393,701,1131,646,1292,10⟩,937,958,709,8,7,0,2107,216896,3905009,126017,3204452,103410,3337,⟨2130,6,657,75,29,71,11,111,31,3003400640015,492,161⟩,⟨66000,6,657,149,778,452,26,839,111,55,1730,407⟩,3940,1298,2497,277⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 413256 207015979832972861 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 413256 207015979832972861 ⟨13,958,34,32351753819530117⟩ ⟨10,832,42,57444444771098384⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 21372296959649640456 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,166080,5121,31,958,393,735,1131,646,1292,10⟩,937,958,742,6,6,0,2164,252422,3344796,107939,2782152,89782,2897,⟨2487,6,657,96,26,50,13,91,35,2002900850050,607,203⟩,⟨77054,6,657,162,808,497,27,943,116,58,1912,438⟩,5175,1732,2699,298⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 358584 235343988561816983 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 358584 235343988561816983 ⟨13,958,34,32351753819530117⟩ ⟨12,832,35,36248724466497604⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 21372296959649640456 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,166080,5121,31,958,393,758,1131,646,1292,10⟩,937,958,764,6,5,0,2072,277766,2965893,95711,2496527,80564,2599,⟨2805,6,657,96,29,56,13,99,37,3003400840056,615,203⟩,⟨86898,6,657,175,792,497,27,943,116,58,1990,464⟩,5316,1756,2866,315⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 321600 247300790169742622 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 321600 247300790169742622 ⟨13,958,34,32351753819530117⟩ ⟨14,832,31,26409117795986392⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 21372296959649640456 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨413256,58594192856356085,207015979832972861⟩,⟨358584,30266184127511963,235343988561816983⟩,⟨321600,18309382519586324,247300790169742622⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432189000246109022929,333006452612226937,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[34605],[40963,29989],[51116,45085,40064]],[]⟩,937954⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1864700341528687934951524235391000000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s6 6663626954045536557377814576548848290 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,554667,554667⟩
def g1 : Grid := ⟨4140,1358,3042,⟨1600828800,7678758437600,2826763423120,85396599605249088⟩,16780265125128⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 84385286210183568
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1358 679 166080 26048196335877791616 := approveClipFast 4140 1358 679 166080 108 886 3362 26048196335877791616 (by decide +kernel)
theorem e1 : Band.Earn 4140 1358 679 5381 617218539527577528 := approveClipFast 4140 1358 679 5381 108 886 3362 617218539527577528 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,166080,5381,31,1008,414,750,1189,679,1358,10⟩,987,1008,758,8,7,0,2452,253061,4350340,140388,3557989,114819,3705,⟨2219,6,690,79,28,71,11,111,31,3003400670015,513,169⟩,⟨68741,6,690,153,763,452,26,839,111,55,1754,415⟩,4140,1364,2549,284⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 414864 209312868613207221 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 414864 209312868613207221 ⟨13,1008,34,34675349373898772⟩ ⟨12,877,39,46138835298816231⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 26048196335877791616 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,166080,5381,31,1008,414,774,1189,679,1358,10⟩,987,1008,781,7,6,0,2395,279747,3911716,126234,3228334,104180,3361,⟨2468,6,690,88,28,50,13,91,35,2003200770050,562,187⟩,⟨76449,6,690,163,765,497,27,943,116,58,1918,440⟩,4657,1550,2688,298⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 376272 224416936828708610 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 376272 224416936828708610 ⟨13,1008,34,34675349373898772⟩ ⟨13,877,34,34675349373898772⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 26048196335877791616 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,166080,5381,31,1008,414,797,1189,679,1358,10⟩,987,1008,803,6,5,0,2283,306401,3491154,112662,2912422,93986,3033,⟨2765,6,690,101,27,55,13,98,36,2003100890055,638,213⟩,⟨85658,6,690,177,736,497,27,943,116,58,2002,468⟩,5531,1848,2845,314⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 339288 257955062634846583 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 339288 257955062634846583 ⟨13,1008,34,34675349373898772⟩ ⟨15,877,31,26879495505990005⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 26048196335877791616 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨414864,55574624145269725,209312868613207221⟩,⟨376272,40470555929768336,224416936828708610⟩,⟨339288,6932430123630363,257955062634846583⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501476021508732606337,367696440653147425,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[23758],[42971,40348],[47790,45703,30870]],[]⟩,951220⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 1960067334823795030031581176009216000 213677126001039288525919511642112000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s7 8837371414870370875935315264200176290 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 519 48248 1557 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166080,585685,585685⟩
def g1 : Grid := ⟨4350,1426,3196,⟨1854637848,9346716182454,3439036930952,109233767314534800⟩,20424249196260⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107941999148942616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1426 713 166080 31703406691178538360 := approveClipFast 4350 1426 713 166080 113 931 3533 31703406691178538360 (by decide +kernel)
theorem e1 : Band.Earn 4350 1426 713 5654 789711662259489384 := approveClipFast 4350 1426 713 5654 113 931 3533 789711662259489384 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,166080,5654,31,1061,435,802,1253,713,1426,10⟩,1040,1061,809,8,7,0,2528,295474,4859567,156821,3961515,127841,4125,⟨2301,6,725,83,28,71,11,111,31,3003300710015,534,177⟩,⟨71279,6,725,156,771,452,26,839,111,55,1772,421⟩,4350,1432,2596,290⟩
theorem ts0 : SoundFracSemi r0 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 519 536 48248 1557 416472 215862592266395531 :=
  widthWindow (d:=d0) r0 g0 g0loss 519 536 48248 1557 416472 215862592266395531 ⟨14,1061,34,35015271575409098⟩ ⟨13,923,36,40596922682620367⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 519 536 g0 g1 g0loss 31703406691178538360 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,166080,5654,31,1061,435,815,1253,713,1426,10⟩,1040,1061,822,7,7,0,2658,310864,4595145,148288,3763551,121452,3919,⟨2433,6,725,93,26,49,13,91,37,2003000810049,589,197⟩,⟨75381,6,725,160,806,497,27,943,116,58,1900,434⟩,4905,1642,2670,297⟩
theorem ts1 : SoundFracSemi r1 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 519 536 48248 1557 395568 232536060008569353 :=
  widthWindow (d:=d0) r1 g0 g0loss 519 536 48248 1557 395568 232536060008569353 ⟨14,1061,34,35015271575409098⟩ ⟨14,923,34,35015271575409098⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 519 536 g0 g1 g0loss 31703406691178538360 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,166080,5654,31,1061,435,827,1253,713,1426,10⟩,1040,1061,834,7,6,0,2780,325371,4351311,140420,3580643,115550,3728,⟨2569,6,725,93,28,52,13,94,36,2003200810052,592,197⟩,⟨79604,6,725,167,767,497,27,943,116,58,1942,448⟩,4957,1650,2744,305⟩
theorem ts2 : SoundFracSemi r2 536 48248 1557 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 519 536 48248 1557 376272 238398696494541213 :=
  widthWindow (d:=d0) r2 g0 g0loss 519 536 48248 1557 376272 238398696494541213 ⟨14,1061,34,35015271575409098⟩ ⟨15,923,33,31691733906441517⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 519 536 g0 g1 g0loss 31703406691178538360 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨416472,48196963691857415,215862592266395531⟩,⟨395568,31523495949683593,232536060008569353⟩,⟨376272,25660859463711733,238398696494541213⟩]
theorem gate : doorsRank d0 519 536 48248 1557 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨580854557195476127233,405674849136643777,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 519 536 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 536 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48248,1557,stops,ticket,⟨[[],[35119],[37629,21380],[43384,33622,30387]],[]⟩,952140⟩
theorem okPage : ValidRank page 519 536 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2872194757062671533952911406390016000 14423491995332519167634954402611200000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 519 536 270118005630602946 page s8 26133058167265561577523181073201392290 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 519 536 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan519to536
