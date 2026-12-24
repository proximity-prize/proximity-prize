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
namespace Koala7054.Scan672to707
def s8 : List Frame := [⟨0,368000,0,716,371,0,[]⟩,
⟨368000,73181,2850,469,131,1138207792643315401668335397262,[819370389188633315494920091392,643583824941851197742179505664,686704922344254472070986035000,499798514963485254364561098000,376426516031103721725254172672,347773305596689484942064795648,246620228875417957658407101000]⟩,
⟨441181,114560,3070,505,112,1211619376160234283731841871909,[565595047957156689625271881728,487953155835422939647843393536,447437135052723946539097180800,316323125208669418303715032320,271157934360159024873058861056,224311722263875814125362223104]⟩,
⟨555741,95445,3272,543,95,1198185784124491523834706271153,[377527143242474766539821551360,274432182906065543480629347840,277128011070020208860545707000,188304692275062644651206174800,123144388557317645487078113280]⟩,
⟨651186,102888,2792,576,135,613566635261091042922070049158,[408615060502207338828440336640,280413250817633464374781217280,271148839676005032514867941000,173985158546081792056494824400]⟩,
⟨754074,135757,2472,609,162,318530066311714058039150786514,[357757669601767374767100209664,226658316693297372614450463744,205593116996971644171896926800]⟩,
⟨889831,112426,1832,649,216,64088277909979181863772950686,[264011052316704325406670587904,136649934301971942411446734848]⟩,
⟨1002257,334103,1432,649,250,19070991042721774403497898436,[131488237403994959532468672000,72166482086291955302548608000]⟩,
⟨1336360,2130837935,0,716,371,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,330827,330827⟩
def g1 : Grid := ⟨2650,858,1945,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2756399068452⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 215040 5601965480705330064 := approveClipFast 2650 858 429 215040 75 544 2158 5601965480705330064 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4316 88184252949231600 := approveClipFast 2650 858 429 4316 75 544 2158 88184252949231600 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,215040,4316,25,598,249,443,699,429,858,11⟩,581,598,450,6,5,0,1255,86571,1108740,46181,1010182,42076,1752,⟨2278,6,442,66,35,52,12,92,34,3004200570052,440,147⟩,⟨54682,6,442,135,733,475,26,873,112,56,1680,380⟩,3821,1278,2546,267⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 328755 170653602680383410 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 328755 170653602680383410 ⟨10,598,29,18687334142411065⟩ ⟨9,530,32,24330959506135709⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 5601965480705330064 88184252949231600 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3311 61887532433794920 := approveClipFast 2650 858 429 3311 75 544 2158 61887532433794920 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,215040,3311,25,577,241,460,673,429,858,11⟩,560,577,466,4,3,0,1273,101409,744091,30992,708354,29504,1228,⟨3394,6,442,91,38,60,14,109,39,3004400800060,592,197⟩,⟨81481,6,442,172,726,475,26,873,112,56,1902,454⟩,5738,1910,2722,282⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 248157 231189089556554106 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 248157 231189089556554106 ⟨10,577,30,19798117654215306⟩ ⟨10,488,28,17614204308973070⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 5601965480705330064 61887532433794920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,215040,3311,25,577,241,475,673,429,858,11⟩,560,577,480,4,3,0,1194,111848,632486,26344,617546,25722,1071,⟨3993,6,442,92,44,69,14,121,41,3005100810069,610,201⟩,⟨95857,6,442,183,848,469,27,894,116,58,1989,480⟩,6105,2012,2953,302⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 216342 265359809399054811 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 216342 265359809399054811 ⟨10,577,30,19798117654215306⟩ ⟨12,488,25,12437678073219413⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 5601965480705330064 61887532433794920 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨328755,98095725436589536,170653602680383410⟩,⟨248157,37560238560418840,231189089556554106⟩,⟨216342,3389518717918135,265359809399054811⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131563315814758015105,150893983949767633,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[29157],[65466,63422],[90297,89241,76820]],[]⟩,0⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,360952,360952⟩
def g1 : Grid := ⟨2850,922,2092,⟨510131160,1681451249478,611765521136,12928609132058928⟩,3682084948080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12779872776207096
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 922 461 215040 7480786867756330752 := approveClipFast 2850 922 461 215040 81 585 2322 7480786867756330752 (by decide +kernel)
theorem e1 : Band.Earn 2850 922 461 5183 145611045720779328 := approveClipFast 2850 922 461 5183 81 585 2322 145611045720779328 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,215040,5183,25,653,271,474,765,461,922,11⟩,636,653,481,7,6,0,1401,96890,1566376,65242,1394333,58076,2419,⟨2007,6,475,62,33,46,12,84,33,3003900530046,414,137⟩,⟨48165,6,475,127,672,475,26,873,112,56,1632,364⟩,3472,1150,2525,267⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 379659 167567189670458274 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 379659 167567189670458274 ⟨11,653,29,18819819340670499⟩ ⟨9,588,33,28025299939883274⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 7480786867756330752 145611045720779328 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 922 461 3934 101954486245887360 := approveClipFast 2850 922 461 3934 81 585 2322 101954486245887360 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,215040,3934,25,632,263,481,739,461,922,11⟩,615,632,488,5,5,0,1523,105547,1208256,50326,1099668,45803,1907,⟨2601,6,475,82,32,52,13,94,36,3003700710052,532,177⟩,⟨62441,6,475,145,753,475,26,873,112,56,1740,400⟩,4801,1598,2504,264⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 320271 192724481178862037 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 320271 192724481178862037 ⟨11,632,29,18819819340670499⟩ ⟨10,546,32,24188060331088360⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 7480786867756330752 101954486245887360 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2850 922 461 3561 88916938860671424 := approveClipFast 2850 922 461 3561 81 585 2322 88916938860671424 (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,215040,3561,25,623,260,505,727,461,922,11⟩,606,623,511,4,3,0,1557,124463,882095,36741,833345,34710,1445,⟨3563,6,475,98,37,62,14,110,41,3004200860062,632,211⟩,⟨85528,6,475,179,709,475,26,873,112,56,1944,468⟩,6192,2068,2789,290⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 250278 256538935269666425 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 250278 256538935269666425 ⟨11,623,30,19914884217873736⟩ ⟨12,527,27,15507792009878898⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 7480786867756330752 88916938860671424 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨379659,100847655297070672,167567189670458274⟩,⟨320271,75690363788666909,192724481178862037⟩,⟨250278,11875909697862521,256538935269666425⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163715310571894423357,174558113222685463,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[41353],[76970,72694],[84732,81251,53209]],[]⟩,929067⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 421007266518171785283978856991232000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s1 421007266518171785283978856991232000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,393873,393873⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 215040 10075817260056421656 := approveClipFast 3070 994 497 215040 87 630 2500 10075817260056421656 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 6443 251830607649841872 := approveClipFast 3070 994 497 6443 87 630 2500 251830607649841872 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,215040,6443,25,716,297,509,839,497,994,11⟩,699,716,517,8,7,0,1775,108619,2223735,92623,1939234,80773,3364,⟨1765,6,512,59,30,42,12,78,31,3003600510042,393,131⟩,⟨42375,6,512,119,634,443,24,748,106,53,1459,342⟩,3202,1068,2545,271⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 439047 168075162186353396 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 439047 168075162186353396 ⟨12,716,28,18156731501737393⟩ ⟨10,655,34,29413575809973396⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 10075817260056421656 251830607649841872 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 4142 143463788917129800 := approveClipFast 3070 994 497 4142 87 630 2500 143463788917129800 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,215040,4142,25,681,284,519,795,497,994,11⟩,664,681,526,6,5,0,1766,122707,1523887,63473,1367701,56967,2372,⟨2576,6,512,76,34,52,13,94,36,3004000660052,502,166⟩,⟨61835,6,512,146,700,475,26,873,112,56,1746,402⟩,4406,1458,2464,262⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 343602 182208714274633314 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 343602 182208714274633314 ⟨12,681,29,19208679091728716⟩ ⟨11,586,32,24387009671625236⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 10075817260056421656 143463788917129800 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 3070 994 497 3837 129099651710055840 := approveClipFast 3070 994 497 3837 87 630 2500 129099651710055840 (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,215040,3837,25,673,281,546,785,497,994,11⟩,656,673,552,5,4,0,1816,145487,1127117,46946,1046284,43579,1815,⟨3483,6,512,89,40,61,14,108,41,3004600780061,582,195⟩,⟨83604,6,512,170,811,475,26,873,112,56,1890,450⟩,5481,1838,2758,289⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 269367 236623308150895518 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 269367 236623308150895518 ⟨12,673,30,20297537123474122⟩ ⟨13,570,26,15090347060309088⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 10075817260056421656 129099651710055840 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨439047,99915583009207550,168075162186353396⟩,⟨343602,85782030920927632,182208714274633314⟩,⟨269367,31367437044665428,236623308150895518⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204481650124377013501,202482076153816351,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[53203],[74530,63992],[78435,69138,40711]],[]⟩,928183⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 139000600190087528576527395336915000 584968237249066148434937927040000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s2 1144976103957325462295444179368147000 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,428461,428461⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 215040 13434255190551132000 := approveClipFast 3300 1068 534 215040 94 677 2688 13434255190551132000 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 5700 284070554047632960 := approveClipFast 3300 1068 534 5700 94 677 2688 284070554047632960 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,215040,5700,25,757,314,550,887,534,1068,11⟩,740,757,557,8,7,0,1878,130573,2494712,103909,2167715,90289,3760,⟨1956,6,550,64,31,45,12,83,33,3003700550045,422,141⟩,⟨46940,6,550,125,681,443,24,748,106,53,1495,354⟩,3469,1160,2429,261⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 439047 168095956123828322 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 439047 168095956123828322 ⟨13,757,29,19768687750756752⟩ ⟨11,678,34,29598880588391944⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 13434255190551132000 284070554047632960 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1068 534 4124 185070406024658304 := approveClipFast 3300 1068 534 4124 94 677 2688 185070406024658304 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,215040,4124,25,726,303,580,847,534,1068,11⟩,709,726,586,5,5,0,2013,161501,1546668,64421,1400135,58318,2429,⟨3154,6,550,94,34,56,14,103,39,3003900820056,604,201⟩,⟨75712,6,550,160,819,475,26,873,112,56,1830,430⟩,5597,1864,2624,278⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 309666 231230248256867786 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 309666 231230248256867786 ⟨13,726,30,20855519057454702⟩ ⟨13,616,28,18718698183268902⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 13434255190551132000 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,215040,4124,25,726,303,599,847,534,1068,11⟩,709,726,604,5,4,0,1892,178182,1318879,54934,1217936,50729,2112,⟨3699,6,550,95,40,64,14,113,41,3004500840064,617,207⟩,⟨88787,6,550,177,799,475,26,873,112,56,1932,464⟩,5873,1972,2842,299⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 269367 264995644933813060 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 269367 264995644933813060 ⟨13,726,30,20855519057454702⟩ ⟨15,616,25,14030438400383351⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 13434255190551132000 185070406024658304 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨439047,99378502956596624,168095956123828322⟩,⟨309666,36244210823557160,231230248256867786⟩,⟨269367,2478814146611886,264995644933813060⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨254109347348072723389,234015382326961459,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[21064],[51943,50723],[72823,72210,62560]],[]⟩,929525⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 436040271291035118865558322731991040 232763840586634139009248805004752685 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s3 1813780215834994720170251307104890725 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,458473,458473⟩
def g1 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35644548968002872
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1132 566 215040 16974863352730894536 := approveClipFast 3500 1132 566 215040 99 718 2851 16974863352730894536 (by decide +kernel)
theorem e1 : Band.Earn 3500 1132 566 5279 319967917385314248 := approveClipFast 3500 1132 566 5279 99 718 2851 319967917385314248 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,215040,5279,25,793,330,588,927,566,1132,11⟩,776,793,595,8,7,0,2188,152535,2710064,112879,2350389,97898,4077,⟨2148,6,584,67,33,49,12,87,33,3003800580049,441,147⟩,⟨51566,6,584,132,674,443,24,748,106,53,1537,368⟩,3647,1216,2379,256⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 434805 168032259727647019 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 434805 168032259727647019 ⟨14,793,29,20167389078198172⟩ ⟨12,696,33,28187273026536283⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 16974863352730894536 319967917385314248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3500 1132 566 4374 248111469480376008 := approveClipFast 3500 1132 566 4374 99 718 2851 248111469480376008 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,215040,4374,25,772,322,597,901,566,1132,11⟩,755,772,603,7,6,0,2057,165031,2151400,89610,1898467,79075,3293,⟨2706,6,584,76,36,54,13,96,36,3004200660054,501,167⟩,⟨64956,6,584,148,764,475,26,873,112,56,1758,406⟩,4325,1442,2430,261⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 371175 185590714741731629 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 371175 185590714741731629 ⟨13,772,30,22614860918107099⟩ ⟨13,655,31,23806635360736849⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 16974863352730894536 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,215040,4374,25,772,322,627,901,566,1132,11⟩,755,772,633,5,5,0,2390,192148,1742928,72596,1573031,65519,2729,⟨3340,6,584,100,34,59,14,106,40,3003900870059,640,213⟩,⟨80180,6,584,166,805,475,26,873,112,56,1866,442⟩,6010,2000,2701,287⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 307545 256614687158096549 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 307545 256614687158096549 ⟨13,772,30,22614860918107099⟩ ⟨15,655,26,16222472837876936⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 16974863352730894536 248111469480376008 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨434805,98930938348365927,168032259727647019⟩,⟨371175,81372483334281317,185590714741731629⟩,⟨307545,10348510917916397,256614687158096549⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨303254008777825910785,263273803113364993,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[32148],[64211,61352],[68551,66062,38399]],[]⟩,942244⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 618919939271451934729325336007278592 222485492148172055445821794025472000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s4 2655185647254618710345398437137641317 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,488458,488458⟩
def g1 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 215040 21219081162884324712 := approveClipFast 3700 1198 599 215040 105 759 3014 21219081162884324712 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5523 417222084050093160 := approveClipFast 3700 1198 599 5523 105 759 3014 417222084050093160 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,215040,5523,25,839,349,622,981,599,1198,11⟩,822,839,629,8,8,0,2444,170684,3238815,134903,2785787,116033,4833,⟨2124,6,617,71,30,49,12,87,33,3003500620049,462,155⟩,⟨50988,6,617,130,731,443,24,748,106,53,1525,364⟩,3825,1284,2353,255⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 460257 173323661789005440 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 460257 173323661789005440 ⟨15,839,29,20654077588468176⟩ ⟨13,736,33,28360984057619703⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 21219081162884324712 417222084050093160 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 4624 327965024661728616 := approveClipFast 3700 1198 599 4624 105 759 3014 327965024661728616 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,215040,4624,25,818,341,633,955,599,1198,11⟩,801,818,639,7,6,0,2312,185743,2578260,107389,2254118,93888,3910,⟨2668,6,617,80,34,54,13,96,36,3003900700054,525,174⟩,⟨64051,6,617,149,703,475,26,873,112,56,1764,408⟩,4535,1504,2413,260⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 392385 192148839348198334 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 392385 192148839348198334 ⟨14,818,30,22992453730493716⟩ ⟨14,695,31,24168337847221736⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 21219081162884324712 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,215040,4624,25,818,341,665,955,599,1198,11⟩,801,818,670,6,5,0,2294,216428,2087187,86935,1864235,77649,3234,⟨3296,6,617,91,37,58,14,107,39,3004200800058,590,197⟩,⟨79121,6,617,167,755,475,26,873,112,56,1872,444⟩,5363,1792,2682,286⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 324513 240152004619636236 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 324513 240152004619636236 ⟨14,818,30,22992453730493716⟩ ⟨16,695,26,16795398822539350⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 21219081162884324712 327965024661728616 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨460257,93066273248963506,173323661789005440⟩,⟨392385,74241095689770612,192148839348198334⟩,⟨324513,26237930418332710,240152004619636236⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨358358578990970932837,294255155217572803,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[41562],[58898,50894],[63528,56859,37180]],[]⟩,945373⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 924544245584904107015358630321120000 183010575928722324660350414609976000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s5 3762740468768245142021107482068737317 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,524626,524626⟩
def g1 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64377092606417448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1274 637 215040 27217677483668952000 := approveClipFast 3940 1274 637 215040 112 809 3210 27217677483668952000 (by decide +kernel)
theorem e1 : Band.Earn 3940 1274 637 5804 560294239984664832 := approveClipFast 3940 1274 637 5804 112 809 3210 560294239984664832 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,215040,5804,25,894,372,663,1045,637,1274,11⟩,877,894,670,9,8,0,2770,193868,3947535,164422,3366266,140211,5840,⟨2107,6,657,68,31,89,10,130,28,3003700580014,478,147⟩,⟨50584,6,657,131,659,443,24,748,106,53,1531,366⟩,3940,1298,2327,253⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 489951 180297106176803435 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 489951 180297106176803435 ⟨16,894,29,21570288608071754⟩ ⟨13,783,34,32421616945053908⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 27217677483668952000 560294239984664832 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3940 1274 637 4924 448179225099835392 := approveClipFast 3940 1274 637 4924 112 809 3210 448179225099835392 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,215040,4924,25,874,364,677,1021,637,1274,11⟩,857,874,683,7,7,0,2645,212870,3167561,131935,2742074,114212,4757,⟨2626,6,657,85,31,53,13,95,36,3003600740053,548,183⟩,⟨63039,6,657,146,746,443,24,748,106,53,1621,396⟩,4739,1584,2393,259⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 417837 200438219968906200 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 417837 200438219968906200 ⟨15,874,30,23840284511000447⟩ ⟨15,742,31,25014182336990751⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 27217677483668952000 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,215040,4924,25,874,364,711,1021,637,1274,11⟩,857,874,716,6,5,0,2623,247751,2569272,107015,2268843,94501,3936,⟨3238,6,657,97,34,57,14,107,38,3003900850057,623,207⟩,⟨77719,6,657,168,709,475,26,873,112,56,1878,446⟩,5679,1888,2658,285⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 345723 251825260231719030 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 345723 251825260231719030 ⟨15,874,30,23840284511000447⟩ ⟨17,742,26,17746014800199588⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 27217677483668952000 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨489951,85313066512525511,180297106176803435⟩,⟨417837,65171952720422746,200438219968906200⟩,⟨345723,13784912457609916,251825260231719030⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨433312773206614333957,333872225309072323,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[31431],[52924,48874],[57919,54600,35700]],[]⟩,937954⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1498646711252998094103699176316600000 183827486288857243627307589602328000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s6 5445214666310100479752114247987665317 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,554534,554534⟩
def g1 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82577795969366832
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1340 670 215040 33205781038691745648 := approveClipFast 4140 1340 670 215040 118 850 3372 33205781038691745648 (by decide +kernel)
theorem e1 : Band.Earn 4140 1340 670 5644 647785481371215120 := approveClipFast 4140 1340 670 5644 118 850 3372 647785481371215120 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,215040,5644,25,931,387,700,1089,670,1340,11⟩,914,931,707,9,8,0,3139,220091,4293301,178824,3653326,152168,6338,⟨2248,6,690,72,32,51,12,90,34,3003500660051,483,164⟩,⟨53966,6,690,135,691,443,24,748,106,53,1555,374⟩,4140,1364,2313,252⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 489951 185586808431988212 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 489951 185586808431988212 ⟨16,931,29,23301931460705633⟩ ⟨14,805,33,31231923610295306⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 33205781038691745648 647785481371215120 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4140 1340 670 5174 574707400070996160 := approveClipFast 4140 1340 670 5174 118 850 3372 574707400070996160 (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,215040,5174,25,920,383,725,1075,670,1340,11⟩,903,920,731,7,7,0,3089,248993,3481252,145001,3008345,125303,5219,⟨2773,6,690,89,31,56,13,98,36,3003600780056,572,191⟩,⟨66554,6,690,150,767,443,24,748,106,53,1645,404⟩,4990,1668,2459,267⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 413595 216236547610369942 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 413595 216236547610369942 ⟨16,920,30,24424796746556135⟩ ⟨16,782,29,23301931460705633⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 33205781038691745648 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,215040,5174,25,920,383,748,1075,670,1340,11⟩,903,920,753,6,6,0,2899,274106,3031449,126266,2653530,110524,4603,⟨3184,6,690,101,32,56,14,106,38,3003600890056,643,215⟩,⟨76430,6,690,163,764,475,26,873,112,56,1848,436⟩,5868,1962,2635,284⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 364812 259604145909491837 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 364812 259604145909491837 ⟨16,920,30,24424796746556135⟩ ⟨18,782,26,18483232925946759⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 33205781038691745648 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨489951,79300684326488734,185586808431988212⟩,⟨413595,48650945148107004,216236547610369942⟩,⟨364812,5283346848985109,259604145909491837⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨502779953799911659873,368652402743454649,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[21661],[45666,43940],[53786,52558,39113]],[]⟩,951220⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 1705574125276197646905523209977856000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s7 7150788791586298126657637457965521317 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 672 48401 2016 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,215040,585538,585538⟩
def g1 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105739412564249544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1408 704 215040 40453594869578565600 := approveClipFast 4350 1408 704 215040 123 893 3543 40453594869578565600 (by decide +kernel)
theorem e1 : Band.Earn 4350 1408 704 5863 816744017347329096 := approveClipFast 4350 1408 704 5863 123 893 3543 816744017347329096 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,215040,5863,25,978,407,736,1143,704,1408,11⟩,961,978,743,9,9,0,3464,243185,4989248,207812,4220045,175773,7321,⟨2241,6,725,75,30,89,10,130,28,3003500660014,523,161⟩,⟨53789,6,725,134,722,443,24,748,106,53,1549,372⟩,4350,1432,2297,251⟩
theorem ts0 : SoundFracSemi r0 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 672 707 48401 2016 513282 192207102387761581 :=
  widthWindow (d:=d0) r0 g0 g0loss 672 707 48401 2016 513282 192207102387761581 ⟨17,978,29,24076984973243346⟩ ⟨15,844,33,31755402585094134⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 672 707 g0 g1 g0loss 40453594869578565600 816744017347329096 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4350 1408 704 5437 736021478717123544 := approveClipFast 4350 1408 704 5437 123 893 3543 736021478717123544 (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,215040,5437,25,967,402,762,1131,704,1408,11⟩,950,967,768,8,7,0,3413,275415,4076475,169793,3497505,145678,6067,⟨2743,6,725,83,33,55,13,97,36,3003900720055,538,179⟩,⟨65833,6,725,151,714,443,24,748,106,53,1651,406⟩,4589,1528,2447,266⟩
theorem ts1 : SoundFracSemi r1 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 672 707 48401 2016 434805 208488293060890008 :=
  widthWindow (d:=d0) r1 g0 g0loss 672 707 48401 2016 434805 208488293060890008 ⟨17,967,30,25191261514958921⟩ ⟨17,823,29,24076984973243346⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 672 707 g0 g1 g0loss 40453594869578565600 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,215040,5437,25,967,402,787,1131,704,1408,11⟩,950,967,792,7,6,0,3215,304137,3534414,147215,3070997,127913,5327,⟨3163,6,725,93,34,56,14,103,39,3004000810056,604,199⟩,⟨75930,6,725,164,733,475,26,873,112,56,1854,438⟩,5365,1768,2628,285⟩
theorem ts2 : SoundFracSemi r2 707 48401 2016 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 672 707 48401 2016 381780 247528570625231180 :=
  widthWindow (d:=d0) r2 g0 g0loss 672 707 48401 2016 381780 247528570625231180 ⟨17,967,30,25191261514958921⟩ ⟨19,823,26,19370141450623522⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 672 707 g0 g1 g0loss 40453594869578565600 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨513282,71852453570491365,192207102387761581⟩,⟨434805,55571262897362938,208488293060890008⟩,⟨381780,16530985333021766,247528570625231180⟩]
theorem gate : doorsRank d0 672 707 48401 2016 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨582364888659235860865,406729549879492753,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 672 707 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 707 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48401,2016,stops,ticket,⟨[[],[30273],[45465,40391],[49551,45396,30119]],[]⟩,952140⟩
theorem okPage : ValidRank page 672 707 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2339906374994015287027326676993536000 16504493327992434868438007525376000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 672 707 270118005630602946 page s8 25995188494572748282122971660335057317 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 672 707 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan672to707
