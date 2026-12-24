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
namespace Koala7054.Scan708to743
def s8 : List Frame := [⟨0,340648,0,716,371,0,[]⟩,
⟨340648,93618,2850,469,131,1138360173183892702139491797277,[819370389188633315494920091392,720812612853992167519196938752,686897697830759321143641881400,499541521637414433032935223760,477887346989160817513886908285,424134528720130347927716513533,298328683994095500930629484000]⟩,
⟨434266,57565,3070,505,112,1211781584868263297737433314130,[568560593815250253073342918656,489108553885200918107167432704,447868827560819300976552643200,315756205445119707844752718080,268079756977151845209571590048,210121791752062466771872978832]⟩,
⟨491831,85622,3070,505,112,1211781584868263297737433314130,[507737082496827885078900461568,431034273412609276828175966208,385243044890431905262174320000,266384857129482703918987296000,189899940851862547376036118432,149555337710244015235467350016]⟩,
⟨577453,105294,3032,543,115,965112048858144498665067162202,[407031053891046362758532762880,334625223347972583036206676480,281485500846050264050201761000,185059840976999766681837872400,116099707040112079159165676835]⟩,
⟨682747,85622,2712,576,142,561479009751213647093894128754,[378902081502544413678620637696,298501338726852101152612844544,230635451376552077643667849200,140562552651803654269204248480]⟩,
⟨768369,143187,2152,609,189,197588171054826448266672089725,[362906262499661700453617695488,269425728854428902049811252736,183169346267863317350826545400]⟩,
⟨911556,417496,1832,649,216,64096857895545711226711236436,[222108499303407053058921412608,141784921759782032545443581952]⟩,
⟨1329052,2130836635,0,716,371,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,330834,330834⟩
def g1 : Grid := ⟨2650,856,1945,⟨409123143,1253635883214,455519522172,8967392327740704⟩,2745999631116⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8864532577829928
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 856 428 226560 5885058606062719824 := approveClipFast 2650 856 428 226560 66 504 2160 5885058606062719824 (by decide +kernel)
theorem e1 : Band.Earn 2650 856 428 5559 120332861668514664 := approveClipFast 2650 856 428 5559 66 504 2160 120332861668514664 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,226560,5559,23,606,252,439,709,428,856,11⟩,591,606,446,7,6,0,1331,82711,1335601,58567,1102372,48339,2119,⟨1891,6,442,58,33,44,12,81,32,3003900500044,393,130⟩,⟨43118,6,442,120,641,431,25,773,107,53,1490,345⟩,3029,1002,2566,282⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 372243 161576824809672737 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 372243 161576824809672737 ⟨11,606,26,14318772366958731⟩ ⟨9,553,30,21773895892745313⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 5885058606062719824 120332861668514664 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 856 428 3697 71763310688826744 := approveClipFast 2650 856 428 3697 66 504 2160 71763310688826744 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,226560,3697,23,579,241,447,677,428,856,11⟩,564,579,453,5,4,0,1292,92726,934836,40993,794919,34857,1528,⟨2702,6,442,77,36,54,13,96,36,3004200670054,507,169⟩,⟨61602,6,442,146,692,431,25,773,107,53,1646,397⟩,4229,1410,2501,273⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 294228 183921532504518331 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 294228 183921532504518331 ⟨10,579,27,16586833234007745⟩ ⟨10,499,28,17622875191453995⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g1 g0loss 5885058606062719824 71763310688826744 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2650 856 428 3311 61694649744594984 := approveClipFast 2650 856 428 3311 66 504 2160 61694649744594984 (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,226560,3311,23,569,237,467,665,428,856,12⟩,554,569,472,4,3,0,1279,108097,673182,29519,594098,26051,1142,⟨3752,6,442,92,42,65,14,113,42,3004800800065,602,201⟩,⟨85547,6,442,175,763,449,26,815,114,56,1862,462⟩,5436,1816,2790,300⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 227358 249934767927129477 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 227358 249934767927129477 ⟨10,569,28,17622875191453995⟩ ⟨12,480,24,11662535850287842⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g1 g0loss 5885058606062719824 61694649744594984 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨372243,107172503307300209,161576824809672737⟩,⟨294228,84827795612454615,183921532504518331⟩,⟨227358,18814560189843469,249934767927129477⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131635204323363918721,150976424900003761,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[51905],[85994,79068],[92995,87176,54989]],[]⟩,0⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,360960,360960⟩
def g1 : Grid := ⟨2850,920,2092,⟨508137711,1674408329590,608091592700,12882408551742816⟩,3669152901336⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12734920676493792
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 920 460 226560 7860693868493844096 := approveClipFast 2850 920 460 226560 71 542 2323 7860693868493844096 (by decide +kernel)
theorem e1 : Band.Earn 2850 920 460 4953 137173532920620696 := approveClipFast 2850 920 460 4953 71 542 2323 137173532920620696 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,226560,4953,23,642,267,475,751,460,920,11⟩,627,642,482,7,6,0,1594,99474,1504725,65983,1237132,54249,2378,⟨2089,6,475,62,34,48,12,86,33,3004000540048,416,139⟩,⟨47624,6,475,126,681,431,25,773,107,53,1526,357⟩,3228,1080,2454,271⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 372243 160376734693129185 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 372243 160376734693129185 ⟨12,642,27,15515118237812353⟩ ⟨10,574,30,21687999425881215⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 7860693868493844096 137173532920620696 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 920 460 3905 100648290885483096 := approveClipFast 2850 920 460 3905 71 542 2323 100648290885483096 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,226560,3905,23,623,260,481,727,460,920,11⟩,608,623,487,5,5,0,1488,106993,1178540,51679,988162,43331,1900,⟨2667,6,475,82,33,54,13,96,36,3003800710054,531,177⟩,⟨60806,6,475,143,746,431,25,773,107,53,1628,391⟩,4414,1472,2462,271⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 316518 188814293898618720 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 316518 188814293898618720 ⟨11,623,27,16749034147908328⟩ ⟨11,536,28,17770415134258640⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g1 g0loss 7860693868493844096 100648290885483096 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2850 920 460 3561 88659089301430296 := approveClipFast 2850 920 460 3561 71 542 2323 88659089301430296 (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,226560,3561,23,615,257,505,717,460,920,12⟩,600,615,510,4,3,0,1488,125981,859302,37681,746599,32738,1435,⟨3657,6,475,98,38,64,14,112,41,3004400860064,634,211⟩,⟨83394,6,475,177,697,438,26,806,113,55,1865,465⟩,5716,1904,2754,298⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 245190 259732041787825267 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 245190 259732041787825267 ⟨11,615,28,17770415134258640⟩ ⟨13,519,24,12032232689173226⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g1 g0loss 7860693868493844096 88659089301430296 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨372243,108038110274399761,160376734693129185⟩,⟨316518,79600551068910226,188814293898618720⟩,⟨245190,8682803179703679,259732041787825267⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163804767495658316581,174653483077444411,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[37212],[78265,75296],[86692,84295,55432]],[]⟩,929067⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 636146116452526540154005941264000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s1 636146116452526540154005941264000000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,393883,393883⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 226560 10618357786697379096 := approveClipFast 3070 994 497 226560 87 630 2500 10618357786697379096 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 6029 232333057473682464 := approveClipFast 3070 994 497 6029 87 630 2500 232333057473682464 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,226560,6029,23,703,292,510,823,497,994,11⟩,688,703,517,8,7,0,1789,111897,2126834,93263,1715837,75240,3299,⟨1846,6,512,59,32,43,12,80,32,3003800510043,395,133⟩,⟨42084,6,512,119,615,440,24,742,106,53,1453,342⟩,3070,1010,2453,272⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 430197 159337875311710579 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 430197 159337875311710579 ⟨13,703,26,15097178798268990⟩ ⟨11,638,30,21918373361711376⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 10618357786697379096 232333057473682464 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3070,992,2253,⟨636048175,2257978925538,820730396976,18706375136246784⟩,4943694771924⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 18491802801804336
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3070 992 496 226560 10589967563911470000 := approveClipFast 3070 992 496 226560 77 583 2502 10589967563911470000 (by decide +kernel)
theorem e3 : Band.Earn 3070 992 496 4168 144296932566662064 := approveClipFast 3070 992 496 4168 77 583 2502 144296932566662064 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,226560,4168,23,673,281,519,785,496,992,11⟩,658,673,525,6,5,0,1724,124267,1512271,66314,1250139,54819,2403,⟨2596,6,512,76,35,52,13,94,36,3004100660052,499,167⟩,⟨59186,6,512,143,680,431,25,773,107,53,1628,391⟩,4034,1352,2419,268⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 343266 178251256486099664 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 343266 178251256486099664 ⟨12,673,27,17149627636811360⟩ ⟨12,578,28,18165219419190456⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g2 g0loss 10589967563911470000 144296932566662064 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e4 : Band.Earn 3070 992 496 3837 128749984029956016 := approveClipFast 3070 992 496 3837 77 583 2502 128749984029956016 (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,226560,3837,23,664,277,537,775,496,992,12⟩,649,664,542,5,4,0,1657,140403,1188032,52096,1004231,44036,1931,⟨3304,6,512,88,38,58,14,107,39,3004400770058,575,191⟩,⟨75339,6,512,164,719,431,25,773,107,53,1754,433⟩,4911,1632,2618,287⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 283083 222839402816364676 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 283083 222839402816364676 ⟨12,664,28,18165219419190456⟩ ⟨13,561,25,14222714705129586⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 10589967563911470000 128749984029956016 g0ok g2ok g0lossok fp e2 e4 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨430197,108652869883850367,159337875311710579⟩,⟨343266,89739488709461282,178251256486099664⟩,⟨283083,45151342379196270,222839402816364676⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204593382492732742501,202592702261099251,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[60102],[75651,59850],[80652,67378,44888]],[]⟩,928183⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 232882545278513996101065746157696000 570445190286537810180157663563000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s2 1439473852017578346435229350984696000 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,428472,428472⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 226560 14157911094881505120 := approveClipFast 3300 1068 534 226560 94 677 2688 14157911094881505120 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 5468 269496928196535168 := approveClipFast 3300 1068 534 5468 94 677 2688 269496928196535168 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,226560,5468,23,744,309,551,871,534,1068,11⟩,729,744,558,8,7,0,2137,134122,2390146,104809,1921936,84278,3695,⟨2041,6,550,64,32,47,12,85,33,3003800550047,424,141⟩,⟨46537,6,550,125,653,440,24,742,106,53,1489,354⟩,3300,1086,2369,265⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 430197 161558999703360496 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 430197 161558999703360496 ⟨14,744,27,16642743850460404⟩ ⟨12,661,30,22354773482421122⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 14157911094881505120 269496928196535168 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3300,1066,2422,⟨789311808,3011879883534,1094508018812,26821709328106992⟩,6596067886200⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 26514289679293848
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3300 1066 533 226560 14122622779711672032 := approveClipFast 3300 1066 533 226560 82 627 2689 14122622779711672032 (by decide +kernel)
theorem e3 : Band.Earn 3300 1066 533 4397 201708034833426696 := approveClipFast 3300 1066 533 4397 82 627 2689 201708034833426696 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,226560,4397,23,724,302,559,845,533,1066,11⟩,709,724,565,6,6,0,2000,144465,1898328,83243,1551187,68020,2982,⟨2570,6,550,81,32,52,13,94,36,3003800700052,526,175⟩,⟨58593,6,550,141,710,431,25,773,107,53,1616,387⟩,4251,1416,2384,266⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 367785 185527802954753157 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 367785 185527802954753157 ⟨13,724,27,17713467933285891⟩ ⟨13,620,29,19777732663593891⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g2 g0loss 14122622779711672032 201708034833426696 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e4 : Band.Earn 3300 1066 533 4124 184601632213045440 := approveClipFast 3300 1066 533 4124 82 627 2689 184601632213045440 (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,226560,4124,23,717,299,590,837,533,1066,11⟩,702,717,595,5,4,0,2031,172554,1392128,61045,1171243,51359,2252,⟨3504,6,550,95,37,61,14,109,41,3004300830061,616,205⟩,⟨79899,6,550,170,724,420,26,790,110,54,1807,448⟩,5335,1776,2696,297⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 283083 251815169005068901 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 283083 251815169005068901 ⟨13,717,28,18727169363347855⟩ ⟨15,606,24,13246160560192405⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 14122622779711672032 184601632213045440 g0ok g2ok g0lossok fp e2 e4 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨430197,105915459377064450,161558999703360496⟩,⟨367785,81946656125671789,185527802954753157⟩,⟨283083,15659290075356045,251815169005068901⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨254248197162631922341,234143236668176191,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[39186],[68257,63578],[74379,70500,45207]],[]⟩,929525⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 530943988770754691076532461060216342 241061491903072518919835448240753318 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s3 2211479332691405556431597260285665660 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,458486,458486⟩
def g1 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35644548968002872
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1132 566 226560 17889544324957290696 := approveClipFast 3500 1132 566 226560 99 718 2851 17889544324957290696 (by decide +kernel)
theorem e1 : Band.Earn 3500 1132 566 5287 320603112504915912 := approveClipFast 3500 1132 566 5287 99 718 2851 320603112504915912 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,226560,5287,23,782,325,587,915,566,1132,11⟩,767,782,594,8,7,0,2458,154628,2676180,117352,2144246,94026,4123,⟨2175,6,584,67,33,50,12,89,34,3003800590050,446,150⟩,⟨49601,6,584,129,677,440,24,742,106,53,1513,362⟩,3500,1152,2335,262⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 434655 167194503757921835 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 434655 167194503757921835 ⟨14,782,27,18132923331094317⟩ ⟨13,686,30,22625121217146729⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 17889544324957290696 320603112504915912 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3500,1130,2569,⟨940565216,3806292995310,1382596075500,35953883413047024⟩,8338677469200⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 35542374611428656
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3500 1130 565 226560 17847566844715095048 := approveClipFast 3500 1130 565 226560 88 665 2853 17847566844715095048 (by decide +kernel)
theorem e3 : Band.Earn 3500 1130 565 4374 247519846435697064 := approveClipFast 3500 1130 565 4374 88 665 2853 247519846435697064 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,226560,4374,23,762,318,597,889,565,1130,11⟩,747,762,603,6,6,0,2313,167423,2108174,92445,1717708,75322,3302,⟨2762,6,584,86,32,55,13,97,36,3003800750055,556,185⟩,⟨62964,6,584,146,742,431,25,773,107,53,1646,397⟩,4540,1512,2393,268⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 367785 197540142878547018 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 367785 197540142878547018 ⟨14,762,28,19136385352771817⟩ ⟨14,645,28,19136385352771817⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g2 g0loss 17847566844715095048 247519846435697064 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,226560,4374,23,762,318,627,889,565,1130,11⟩,747,762,632,5,5,0,2289,194660,1686604,73958,1405441,61629,2702,⟨3452,6,584,100,35,60,14,109,40,3004000870060,646,213⟩,⟨78703,6,584,165,785,414,26,784,109,54,1771,437⟩,5610,1850,2676,296⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 300915 261951518243481549 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 300915 261951518243481549 ⟨14,762,28,19136385352771817⟩ ⟨16,645,24,13799737234308786⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 17847566844715095048 247519846435697064 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨434655,99768694318091111,167194503757921835⟩,⟨367785,69423055197465928,197540142878547018⟩,⟨300915,5011679832531397,261951518243481549⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨303419712099339141121,263417642802178561,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[25180],[60874,59366],[68733,67557,46130]],[]⟩,942244⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 732927377925221568533895379933061430 137858306920715677762197211056085228 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s4 3082265017537342802727689851274812318 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,488472,488472⟩
def g1 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 226560 22362842368839785832 := approveClipFast 3700 1198 599 226560 105 759 3014 22362842368839785832 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5161 381280976710173288 := approveClipFast 3700 1198 599 5161 105 759 3014 381280976710173288 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,226560,5161,23,820,341,624,959,599,1198,11⟩,805,820,630,8,7,0,2450,177482,2964938,130014,2368758,103871,4554,⟨2320,6,617,71,33,47,13,88,34,3003900620047,469,157⟩,⟨52905,6,617,134,673,440,24,742,106,53,1543,372⟩,3700,1218,2317,261⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 436884 172244776283497506 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 436884 172244776283497506 ⟨15,820,27,18637771748786339⟩ ⟨14,710,29,21864616718978293⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 22362842368839785832 381280976710173288 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3700,1196,2716,⟨1113359503,4763762844094,1732154187582,47550706895720256⟩,10433964297780⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 47005158829726680
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3700 1196 598 226560 22313062462053280104 := approveClipFast 3700 1196 598 226560 92 703 3015 22313062462053280104 (by decide +kernel)
theorem e3 : Band.Earn 3700 1196 598 4624 327216642514032744 := approveClipFast 3700 1196 598 4624 92 703 3015 327216642514032744 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,226560,4624,23,807,336,643,943,598,1196,11⟩,792,807,649,6,6,0,2734,198332,2359999,103487,1918068,84108,3688,⟨2915,6,617,91,32,58,13,101,37,3003700800058,584,195⟩,⟨66466,6,617,151,735,431,25,773,107,53,1676,407⟩,4818,1610,2458,275⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 365556 215188169527644620 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 365556 215188169527644620 ⟨15,807,28,19632274288127432⟩ ⟨16,683,26,16802176027933567⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g2 g0loss 22313062462053280104 327216642514032744 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,226560,4624,23,807,336,664,943,598,1196,11⟩,792,807,669,6,5,0,2570,218763,2027434,88904,1672496,73340,3216,⟨3393,6,617,91,38,60,14,109,39,3004400800060,592,197⟩,⟨77369,6,617,165,749,407,26,778,108,54,1765,436⟩,4973,1656,2653,295⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 318747 243740794081612654 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 318747 243740794081612654 ⟨15,807,28,19632274288127432⟩ ⟨17,683,24,14421053579744255⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 22313062462053280104 327216642514032744 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨436884,94145158754471440,172244776283497506⟩,⟨365556,51201765510324326,215188169527644620⟩,⟨318747,22649140956356292,243740794081612654⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨358554392418370897981,294415921578328111,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[39554],[51996,42750],[63762,58149,49020]],[]⟩,945373⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 977125711535393687478614717622000000 189347305104086606538311082177576000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s5 4248738034176823096744615651074388318 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,524642,524642⟩
def g1 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64377092606417448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1274 637 226560 28685364951252173760 := approveClipFast 3940 1274 637 226560 112 809 3210 28685364951252173760 (by decide +kernel)
theorem e1 : Band.Earn 3940 1274 637 5413 510479500416519024 := approveClipFast 3940 1274 637 5413 112 809 3210 510479500416519024 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,226560,5413,23,874,364,666,1021,637,1274,11⟩,859,874,672,8,8,0,2785,202080,3598929,157815,2852694,125092,5485,⟨2311,6,657,75,31,47,13,88,34,3003500670047,487,167⟩,⟨52702,6,657,133,698,440,24,742,106,53,1537,370⟩,3940,1298,2294,259⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 463632 180812386626290930 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 463632 180812386626290930 ⟨16,874,27,19549496555658619⟩ ⟨15,754,29,22714351948223714⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 28685364951252173760 510479500416519024 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨3940,1272,2892,⟨1341066545,6109279163988,2219119848036,64956141172304928⟩,13384005638940⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 64213080911000184
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e2 : Band.Earn 3940 1272 636 226560 28625419459458296352 := approveClipFast 3940 1272 636 226560 98 749 3211 28625419459458296352 (by decide +kernel)
theorem e3 : Band.Earn 3940 1272 636 4924 447222030366388896 := approveClipFast 3940 1272 636 4924 98 749 3211 447222030366388896 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,226560,4924,23,862,359,688,1007,636,1272,11⟩,847,862,694,7,6,0,3129,227347,2882236,126388,2321371,101793,4463,⟨2886,6,657,85,34,58,13,101,37,3004000740058,557,183⟩,⟨65806,6,657,152,693,431,25,773,107,53,1682,409⟩,4491,1476,2445,275⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 387846 208471455662814319 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 387846 208471455662814319 ⟨16,862,28,20546212614165178⟩ ⟨17,730,26,17752833819664545⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g2 g0loss 28625419459458296352 447222030366388896 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,226560,4924,23,862,359,710,1007,636,1272,11⟩,847,862,715,6,5,0,2936,250246,2483494,108903,2027904,88925,3899,⟨3349,6,657,97,35,59,14,108,39,3004000850059,630,207⟩,⟨76372,6,657,167,696,402,26,774,108,54,1773,440⟩,5320,1748,2634,294⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 338808 256416105017564776 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 338808 256416105017564776 ⟨16,862,28,20546212614165178⟩ ⟨19,730,23,14081505295346890⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 28625419459458296352 447222030366388896 g0ok g2ok g0lossok fp e2 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨463632,84797786063038016,180812386626290930⟩,⟨387846,57138717026514627,208471455662814319⟩,⟨338808,9194067671764170,256416105017564776⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨433549542923406599581,334054636493041711,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[27424],[50634,47743],[57791,55612,39702]],[]⟩,937954⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1551153902299198266780280152475200000 216619744383054910852675455803904000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s6 6016511680859076274377571259353492318 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,554552,554552⟩
def g1 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82577795969366832
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1340 670 226560 34996971456943921008 := approveClipFast 4140 1340 670 226560 118 850 3372 34996971456943921008 (by decide +kernel)
theorem e1 : Band.Earn 4140 1340 670 5656 649651304723561136 := approveClipFast 4140 1340 670 5656 118 850 3372 649651304723561136 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,226560,5656,23,919,383,700,1073,670,1340,11⟩,904,919,706,9,8,0,3069,222895,4213563,184768,3319180,145548,6382,⟨2291,6,690,72,32,92,10,133,28,3003500670014,532,160⟩,⟨52230,6,690,133,673,440,24,742,106,53,1537,370⟩,4140,1364,2277,258⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 488151 187786226633778682 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 488151 187786226633778682 ⟨17,919,27,20233069150906693⟩ ⟨16,793,29,23311296690594931⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 34996971456943921008 649651304723561136 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4140 1340 670 5174 574707400070996160 := approveClipFast 4140 1340 670 5174 118 850 3372 574707400070996160 (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,226560,5174,23,907,378,712,1059,670,1340,11⟩,892,907,718,8,7,0,3285,238831,3619267,158707,2878790,126237,5535,⟨2667,6,690,79,34,54,13,96,36,3004000690054,516,173⟩,⟨60807,6,690,145,689,440,24,742,106,53,1609,394⟩,4140,1364,2350,266⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 434655 194371384726870493 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 434655 194371384726870493 ⟨17,907,28,21222196000845943⟩ ⟨17,769,28,21222196000845943⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g1 g0loss 34996971456943921008 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨4140,1338,3039,⟨1558580800,7461629940350,2712819141980,83333137661217072⟩,16343467181160⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 82377782431108560
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e3 : Band.Earn 4140 1338 669 226560 34927875325182766032 := approveClipFast 4140 1338 669 226560 104 787 3373 34927875325182766032 (by decide +kernel)
theorem e4 : Band.Earn 4140 1338 669 5174 573541006774134384 := approveClipFast 4140 1338 669 5174 104 787 3373 573541006774134384 (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,226560,5174,23,907,378,735,1059,669,1338,11⟩,892,907,740,7,6,0,3090,263461,3156864,138430,2539280,111349,4882,⟨3057,6,690,89,35,54,14,102,38,3004000780054,576,193⟩,⟨69714,6,690,157,704,431,25,773,107,53,1712,419⟩,4688,1572,2517,283⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 383388 228441698830110406 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 383388 228441698830110406 ⟨17,907,28,21222196000845943⟩ ⟨19,769,25,16958437536444136⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 34927875325182766032 573541006774134384 g0ok g2ok g0lossok fp e3 e4 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨488151,77101266124698264,187786226633778682⟩,⟨434655,70516108031606453,194371384726870493⟩,⟨383388,36445793928366540,228441698830110406⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨503054681605392876961,368853816090581641,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[41444],[51703,40518],[53272,42991,23325]],[]⟩,951220⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2060566895939386308752830025650176000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s7 8077078576798462583130401285003668318 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 708 48437 2124 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,226560,585558,585558⟩
def g1 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105739412564249544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1408 704 226560 42636514224085532640 := approveClipFast 4350 1408 704 226560 123 893 3543 42636514224085532640 (by decide +kernel)
theorem e1 : Band.Earn 4350 1408 704 6295 898603493141340360 := approveClipFast 4350 1408 704 6295 123 893 3543 898603493141340360 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,226560,6295,23,974,405,732,1139,704,1408,11⟩,959,974,739,10,9,0,3796,240399,5288843,231919,4126548,180952,7934,⟨2114,6,725,68,32,92,10,133,28,14,538,162⟩,⟨48198,6,725,128,639,440,24,742,106,53,1507,360⟩,4350,1432,2252,256⟩
theorem ts0 : SoundFracSemi r0 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 708 743 48437 2124 539418 197030071469310984 :=
  widthWindow (d:=d0) r0 g0 g0loss 708 743 48437 2124 539418 197030071469310984 ⟨18,974,27,21076776443075246⟩ ⟨16,850,30,26396728235983307⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 708 743 g0 g1 g0loss 42636514224085532640 898603493141340360 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4350 1408 704 5437 736021478717123544 := approveClipFast 4350 1408 704 5437 123 893 3543 736021478717123544 (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,226560,5437,23,954,397,749,1115,704,1408,11⟩,939,954,755,8,8,0,3638,264723,4240667,185956,3351705,146974,6444,⟨2636,6,725,83,32,53,13,95,36,3003700730053,539,181⟩,⟨60111,6,725,143,714,440,24,742,106,53,1597,390⟩,4350,1432,2338,265⟩
theorem ts1 : SoundFracSemi r1 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 708 743 48437 2124 456945 202828491452473545 :=
  widthWindow (d:=d0) r1 g0 g0loss 708 743 48437 2124 456945 202828491452473545 ⟨18,954,28,22061376396676101⟩ ⟨18,809,28,22061376396676101⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 708 743 g0 g1 g0loss 42636514224085532640 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g2 : Grid := ⟨4350,1406,3193,⟨1808007168,9094921099264,3306930716672,106719358219820544⟩,19917769218012⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 105495641949061152
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e3 : Band.Earn 4350 1406 703 226560 42555926935945233432 := approveClipFast 4350 1406 703 226560 109 826 3544 42555926935945233432 (by decide +kernel)
theorem e4 : Band.Earn 4350 1406 703 5437 734581510565933736 := approveClipFast 4350 1406 703 5437 109 826 3544 734581510565933736 (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,226560,5437,23,954,397,786,1115,703,1406,11⟩,939,954,791,7,6,0,3595,306899,3414953,149748,2746831,120450,5281,⟨3274,6,725,93,36,58,14,106,39,3004100820058,601,201⟩,⟨74646,6,725,163,720,431,25,773,107,53,1748,431⟩,4946,1654,2606,293⟩
theorem ts2 : SoundFracSemi r2 743 48437 2124 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 708 743 48437 2124 374472 252242936606365572 :=
  widthWindow (d:=d0) r2 g0 g0loss 708 743 48437 2124 374472 252242936606365572 ⟨18,954,28,22061376396676101⟩ ⟨21,809,23,15818699340391694⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 708 743 g0 g2 g0loss 42555926935945233432 734581510565933736 g0ok g2ok g0lossok fp e3 e4 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨539418,67029484488941962,197030071469310984⟩,⟨456945,61231064505779401,202828491452473545⟩,⟨374472,11816619351887374,252242936606365572⟩]
theorem gate : doorsRank d0 708 743 48437 2124 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨582683103072204155521,406951766648325361,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 708 743 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 743 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48437,2124,stops,ticket,⟨[[],[27039],[46957,43703],[48402,45358,21278]],[]⟩,952140⟩
theorem okPage : ValidRank page 708 743 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2571323379976468273569509006737920000 15277778921722736285499104313870336000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 708 743 270118005630602946 page s8 25926180878497667142199014605611924318 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 708 743 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan708to743
