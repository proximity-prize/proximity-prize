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
namespace Koala7054.Scan744to779
def s8 : List Frame := [⟨0,363224,0,716,371,0,[]⟩,
⟨363224,106154,2850,469,131,1138512594530618630695450616032,[819370389188633315494920091392,720812612853992167519196938752,684489949583152612105496921400,498016300067577778677176946960,373787620447288638685191340032,366043446898286824358578196352,297744367885101562686874236000]⟩,
⟨469378,76762,3070,505,112,1211943837014336457831198401034,[563689229088927041472581357568,425711084974821918535283564544,442487639884234512531363523200,312399090783381307325857332480,221063685924428810856909766656,208169291374103908422980130816]⟩,
⟨546140,103458,3272,543,95,1198506647582553870296484499383,[374662237413077035918257135360,313843039429270162774999196160,271165292489352878531338347000,183672181668913237810787230800,151490946216281639062174433280]⟩,
⟨649598,87458,3032,576,115,784337561015152462076714594726,[343545967050871055927143752960,277549635858990050623321013760,222626328997799980931192361000,141909139188101020298812880400]⟩,
⟨737056,143187,2392,609,169,285607000730271528553726622133,[365643190559673894044423171328,281020042523130078857912391168,202007620594180070458453665000]⟩,
⟨880243,132850,1992,649,203,90419852668382764049083557088,[238858798568510044347691037952,162086041344618784294764774912]⟩,
⟨1013093,286374,1432,649,250,19076098083896624429713012119,[122056593280877423953908672000,61986028699968295811720832000]⟩,
⟨1299467,2130851327,0,716,371,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,330841,330841⟩
def g1 : Grid := ⟨2650,858,1945,⟨410847800,1259302405350,458477310720,9001950251696688⟩,2756399068452⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 8898201585080640
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 858 429 238080 6204827610730863504 := approveClipFast 2650 858 429 238080 75 544 2158 6204827610730863504 (by decide +kernel)
theorem e1 : Band.Earn 2650 858 429 4273 87059119633645752 := approveClipFast 2650 858 429 4273 75 544 2158 87059119633645752 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,238080,4273,22,583,243,443,681,429,858,11⟩,568,583,449,6,5,0,1372,89235,1063810,48984,942440,43395,1998,⟨2374,6,442,66,37,48,13,88,35,3004300570048,442,147⟩,⟨51553,6,442,132,673,478,25,833,110,55,1622,372⟩,3735,1244,2460,262⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 327180 161955246356039561 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 327180 161955246356039561 ⟨11,583,26,14325657848710551⟩ ⟨11,514,27,15241328173069614⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 6204827610730863504 87059119633645752 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2650 858 429 3445 65393761835853144 := approveClipFast 2650 858 429 3445 75 544 2158 65393761835853144 (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,238080,3445,22,566,236,449,661,429,858,12⟩,551,566,455,5,4,0,1478,96290,816403,37592,742315,34180,1573,⟨3094,6,442,77,41,55,14,101,39,3004800670055,512,171⟩,⟨67175,6,442,152,734,478,25,833,110,55,1742,412⟩,4578,1530,2521,267⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 273429 189004173730666767 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 273429 189004173730666767 ⟨11,566,27,15241328173069614⟩ ⟨11,480,26,14325657848710551⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 6204827610730863504 65393761835853144 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2650 858 429 3311 61887532433794920 := approveClipFast 2650 858 429 3311 75 544 2158 61887532433794920 (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,238080,3311,22,562,235,460,655,429,858,12⟩,547,562,465,4,3,0,1360,104175,684881,31536,636853,29324,1350,⟨3688,6,442,92,41,64,14,115,40,3004700810064,601,201⟩,⟨80075,6,442,171,713,478,25,833,110,55,1856,450⟩,5718,1914,2699,283⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 238374 242025940340191263 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 238374 242025940340191263 ⟨11,562,27,15241328173069614⟩ ⟨12,473,24,11667984832230648⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 6204827610730863504 61887532433794920 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨327180,106794081760933385,161955246356039561⟩,⟨273429,79745154386306179,189004173730666767⟩,⟨238374,26723387776781683,242025940340191263⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131707112468199235201,151058888368851601,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[58381],[84218,73457],[92868,84333,58619]],[]⟩,0⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s0 0 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,360968,360968⟩
def g1 : Grid := ⟨2850,922,2092,⟨510131160,1681451249478,611765521136,12928609132058928⟩,3682084948080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 12779872776207096
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 922 461 238080 8286108829566988032 := approveClipFast 2850 922 461 238080 81 585 2322 8286108829566988032 (by decide +kernel)
theorem e1 : Band.Earn 2850 922 461 4912 136138725770662656 := approveClipFast 2850 922 461 4912 81 585 2322 136138725770662656 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,238080,4912,22,634,264,475,741,461,922,11⟩,619,634,481,7,6,0,1549,100901,1458581,67162,1265464,58269,2683,⟨2155,6,475,62,36,49,12,87,33,3004200540049,417,139⟩,⟨46788,6,475,125,670,478,25,833,110,55,1580,358⟩,3415,1140,2422,260⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 371583 156855140539439316 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 371583 156855140539439316 ⟨12,634,26,14613421065062015⟩ ⟨11,565,28,17778957294395010⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 8286108829566988032 136138725770662656 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 922 461 3881 100101966108041664 := approveClipFast 2850 922 461 3881 81 585 2322 100101966108041664 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,238080,3881,22,615,257,481,717,461,922,12⟩,600,615,487,5,5,0,1662,108439,1129117,51991,1001983,46137,2124,⟨2784,6,475,82,34,56,13,99,37,3004000710056,540,177⟩,⟨60441,6,475,143,728,478,25,833,110,55,1688,394⟩,4761,1562,2447,261⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 313158 188729063017301484 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 313158 188729063017301484 ⟨12,615,26,14613421065062015⟩ ⟨12,527,26,14613421065062015⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 8286108829566988032 100101966108041664 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 2850 922 461 3561 88916938860671424 := approveClipFast 2850 922 461 3561 81 585 2322 88916938860671424 (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,238080,3561,22,607,253,497,709,461,922,12⟩,592,607,502,4,4,0,1590,121997,879289,40488,802952,36972,1702,⟨3574,6,475,98,37,62,14,112,40,3004300860062,634,211⟩,⟨77613,6,475,163,800,478,25,833,110,55,1808,434⟩,6009,2000,2657,281⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 257070 249777700005641073 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 257070 249777700005641073 ⟨12,607,27,15522446466893073⟩ ⟨13,511,23,11289136723955102⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 8286108829566988032 88916938860671424 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨371583,111559704428089630,156855140539439316⟩,⟨313158,79685781950227462,188729063017301484⟩,⟨257070,18637144961887873,249777700005641073⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163894248854435700301,174748878982324351,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[48094],[78279,71597],[87611,82412,57583]],[]⟩,929067⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 0 601411265035774690503884109750000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s1 601411265035774690503884109750000000 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,393892,393892⟩
def g1 : Grid := ⟨3070,994,2254,⟨638362296,2266787353830,825328557480,18768594938237904⟩,4965078886236⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18552337928935056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 994 497 238080 11160898313338336536 := approveClipFast 3070 994 497 238080 87 630 2500 11160898313338336536 (by decide +kernel)
theorem e1 : Band.Earn 3070 994 497 5683 216038003461723152 := approveClipFast 3070 994 497 5683 87 630 2500 216038003461723152 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,238080,5683,22,690,287,510,807,497,994,11⟩,675,690,516,8,7,0,1753,114452,1990044,91634,1698159,78193,3600,⟨1973,6,512,60,34,46,12,85,34,3004000510046,406,134⟩,⟨42832,6,512,120,623,398,24,693,103,51,1410,341⟩,3253,1074,2403,260⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 420660 154900047934001353 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 420660 154900047934001353 ⟨13,690,26,15104012402307022⟩ ⟨12,621,28,18173709655104392⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 11160898313338336536 216038003461723152 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3070 994 497 4136 143181215726170968 := approveClipFast 3070 994 497 4136 87 630 2500 143181215726170968 (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,238080,4136,22,664,277,519,775,497,994,12⟩,649,664,525,6,5,0,1932,126347,1446863,66622,1265331,58263,2682,⟨2713,6,512,76,36,54,13,96,36,3004300660054,501,167⟩,⟨58912,6,512,143,672,478,25,833,110,55,1688,394⟩,4288,1430,2404,259⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 338865 177765065669867496 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 338865 177765065669867496 ⟨13,664,27,16013265630053326⟩ ⟨13,568,26,15104012402307022⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 11160898313338336536 143181215726170968 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 3070 994 497 3837 129099651710055840 := approveClipFast 3070 994 497 3837 87 630 2500 129099651710055840 (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,238080,3837,22,656,274,538,765,497,994,12⟩,641,656,543,5,4,0,1858,142820,1117355,51450,1004409,46249,2129,⟨3513,6,512,89,40,61,14,109,41,3004700780061,583,195⟩,⟨76285,6,512,164,741,478,25,833,110,55,1814,436⟩,5319,1780,2635,281⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 275766 231797312746479232 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 275766 231797312746479232 ⟨13,656,27,16013265630053326⟩ ⟨14,553,23,11827938633100884⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 11160898313338336536 129099651710055840 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨420660,113090697261559593,154900047934001353⟩,⟨338865,90225679525693450,177765065669867496⟩,⟨275766,36193432449081714,231797312746479232⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204705145380603487501,202703358585723751,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[55798],[75774,63818],[81725,71825,47831]],[]⟩,928183⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 242599908075162700697570957999328000 259874976747953487005405074444787076 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s2 1103886149858890878206860142194115076 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,428483,428483⟩
def g1 : Grid := ⟨3300,1068,2422,⟨791984575,3022814783150,1100214378590,26904740320433856⟩,6616134679008⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 26595160430053224
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1068 534 238080 14881566999211878240 := approveClipFast 3300 1068 534 238080 94 677 2688 14881566999211878240 (by decide +kernel)
theorem e1 : Band.Earn 3300 1068 534 5452 268491850551631872 := approveClipFast 3300 1068 534 5452 94 677 2688 268491850551631872 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,238080,5452,22,735,306,551,859,534,1068,11⟩,720,735,557,8,7,0,2075,135778,2319846,106820,1968389,90636,4173,⟨2103,6,550,64,34,48,12,86,33,3004000550048,431,141⟩,⟨45660,6,550,124,640,398,24,693,103,51,1434,349⟩,3467,1136,2343,255⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 430008 157939044493366241 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 430008 157939044493366241 ⟨14,735,26,15737884555371756⟩ ⟨13,652,28,18735642857315893⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 14881566999211878240 268491850551631872 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1068 534 4386 201528552459949776 := approveClipFast 3300 1068 534 4386 94 677 2688 201528552459949776 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,238080,4386,22,714,298,558,833,534,1068,12⟩,699,714,564,6,6,0,2226,145884,1821775,83885,1572080,72388,3333,⟨2678,6,550,81,33,54,13,96,36,3003900700054,528,175⟩,⟨58144,6,550,140,723,478,25,833,110,55,1670,388⟩,4509,1496,2371,257⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 364572 185575231198495506 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 364572 185575231198495506 ⟨14,714,27,16650099520016256⟩ ⟨14,610,27,16650099520016256⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 14881566999211878240 201528552459949776 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 3300 1068 534 4124 185070406024658304 := approveClipFast 3300 1068 534 4124 94 677 2688 185070406024658304 (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,238080,4124,22,708,295,581,827,534,1068,12⟩,693,708,586,5,4,0,2169,167017,1424327,65584,1261264,58076,2674,⟨3425,6,550,95,36,60,14,110,39,3004200840060,614,205⟩,⟨74369,6,550,166,672,478,25,833,110,55,1826,440⟩,5595,1868,2601,279⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 296799 242183369827817869 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 296799 242183369827817869 ⟨13,708,27,17721387674254286⟩ ⟨16,597,23,11868867572916473⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 14881566999211878240 185070406024658304 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨430008,109535414587058705,157939044493366241⟩,⟨364572,81899227881929440,185575231198495506⟩,⟨296799,25291089252607077,242183369827817869⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨254387084903792541901,234271125932596651,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[46020],[68231,60292],[75206,68879,47410]],[]⟩,929525⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 453084162131637643600648064100593664 336021812361960847056238043074032000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s3 1892992124352489368863746249368740740 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,458498,458498⟩
def g1 : Grid := ⟨3500,1132,2569,⟨943570215,3819330684918,1389396390606,36058894965628416⟩,8362613149332⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 35644548968002872
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1132 566 238080 18804225297183686856 := approveClipFast 3500 1132 566 238080 99 718 2851 18804225297183686856 (by decide +kernel)
theorem e1 : Band.Earn 3500 1132 566 5692 352759865434750152 := approveClipFast 3500 1132 566 5692 99 718 2851 352759865434750152 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,238080,5692,22,780,325,585,911,566,1132,11⟩,765,780,591,8,8,0,2333,152930,2790108,128474,2347926,108113,4978,⟨2087,6,584,67,32,48,12,86,33,3003700580048,440,147⟩,⟨45307,6,584,123,659,398,24,693,103,51,1428,347⟩,3530,1180,2315,253⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 455715 161464875174668983 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 455715 161464875174668983 ⟨15,780,26,16236102721860452⟩ ⟨14,690,28,19144767528558646⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 18804225297183686856 352759865434750152 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3500 1132 566 4590 265261737709620936 := approveClipFast 3500 1132 566 4590 99 718 2851 265261737709620936 (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,238080,4590,22,758,316,593,885,566,1132,12⟩,743,758,599,7,6,0,2515,165115,2193471,101001,1875550,86362,3976,⟨2654,6,584,76,36,53,13,95,36,3004200660053,500,167⟩,⟨57630,6,584,141,674,478,25,833,110,55,1676,390⟩,4183,1398,2345,256⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 385605 178323678699153251 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 385605 178323678699153251 ⟨15,758,27,17143134646933109⟩ ⟨15,646,27,17143134646933109⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 18804225297183686856 265261737709620936 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 3500 1132 566 4374 248111469480376008 := approveClipFast 3500 1132 566 4374 99 718 2851 248111469480376008 (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,238080,4374,22,752,314,617,877,566,1132,12⟩,737,752,622,5,5,0,2437,187853,1724738,79417,1510122,69535,3201,⟨3375,6,584,100,34,59,14,109,39,3003900880059,640,213⟩,⟨73293,6,584,160,740,478,25,833,110,55,1790,428⟩,5832,1942,2582,279⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 315495 251683893457119488 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 315495 251683893457119488 ⟨14,752,27,18140757347346146⟩ ⟨17,635,23,12456049374140126⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 18804225297183686856 248111469480376008 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨455715,105498322901343963,161464875174668983⟩,⟨385605,88639519376859695,178323678699153251⟩,⟨315495,15279304618893458,251683893457119488⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨303585460682445619201,263561521780569601,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[36633],[66052,61998],[70017,66444,37864]],[]⟩,942244⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 628623373567422708530388061422354432 174803700101224225556856148328448000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s4 2696419198021136302950990459119543172 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,488485,488485⟩
def g1 : Grid := ⟨3700,1198,2716,⟨1116720000,4779179340000,1740202580400,47681920512000960⟩,10462259400840⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 47132818850509584
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1198 599 238080 23506603574795246952 := approveClipFast 3700 1198 599 238080 105 759 3014 23506603574795246952 (by decide +kernel)
theorem e1 : Band.Earn 3700 1198 599 5939 458524572042929256 := approveClipFast 3700 1198 599 5939 105 759 3014 458524572042929256 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,238080,5939,22,825,343,619,965,599,1198,11⟩,810,825,625,9,8,0,2615,171722,3327092,153200,2779123,127968,5892,⟨2068,6,617,64,33,91,10,132,28,3003900550014,459,141⟩,⟨44898,6,617,123,633,398,24,693,103,51,1428,347⟩,3700,1218,2290,251⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 481422 165921294359837738 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 481422 165921294359837738 ⟨16,825,26,16808955084510435⟩ ⟨15,729,28,19640576656382772⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 23506603574795246952 458524572042929256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3700 1198 599 4797 345141299716441704 := approveClipFast 3700 1198 599 4797 105 759 3014 345141299716441704 (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,238080,4797,22,802,334,628,937,599,1198,12⟩,787,802,634,7,7,0,2822,185536,2610419,120200,2215736,102026,4697,⟨2635,6,617,80,33,53,13,95,36,3003900690053,521,173⟩,⟨57225,6,617,139,713,478,25,833,110,55,1664,386⟩,4364,1450,2323,254⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 406638 185794766317659054 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 406638 185794766317659054 ⟨15,802,27,18645530851788241⟩ ⟨15,682,27,18645530851788241⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 23506603574795246952 345141299716441704 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e3 : Band.Earn 3700 1198 599 4624 327965024661728616 := approveClipFast 3700 1198 599 4624 105 759 3014 327965024661728616 (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,238080,4624,22,797,332,654,931,599,1198,12⟩,782,797,659,6,5,0,2741,211543,2076477,95613,1799718,82870,3815,⟨3313,6,617,91,37,58,14,107,39,3004200800058,590,197⟩,⟨71940,6,617,161,691,478,25,833,110,55,1796,430⟩,5205,1738,2558,277⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 334191 234061045689017325 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 334191 234061045689017325 ⟨15,797,27,18645530851788241⟩ ⟨18,673,23,13107131390171203⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 23506603574795246952 327965024661728616 g0ok g1ok g0lossok fp e0 e3 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨481422,100468640678131208,165921294359837738⟩,⟨406638,80595168720309892,185794766317659054⟩,⟨334191,32328889348951621,234061045689017325⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨358750259331890649301,294576731852153851,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[44561],[60518,50968],[65152,57210,37848]],[]⟩,945373⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 925618325911214988670188797761920000 281238384952019983718257834653000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s5 3903275908884371275339437091534463172 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,524657,524657⟩
def g1 : Grid := ⟨3940,1274,2892,⟨1344873376,6127871373470,2228815849260,65124708040366128⟩,13418140871772⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 64377092606417448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1274 637 238080 30153052418835395520 := approveClipFast 3940 1274 637 238080 112 809 3210 30153052418835395520 (by decide +kernel)
theorem e1 : Band.Earn 3940 1274 637 5778 556981750908522144 := approveClipFast 3940 1274 637 5778 112 809 3210 556981750908522144 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,238080,5778,22,871,363,663,1017,637,1274,11⟩,856,871,669,9,8,0,3038,199844,3750640,172702,3122358,143772,6620,⟨2218,6,657,68,33,91,10,132,28,3003800600014,489,149⟩,⟨48159,6,657,128,637,398,24,693,103,51,1458,357⟩,3940,1298,2266,249⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 486096 173555336216059673 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 486096 173555336216059673 ⟨17,871,26,17759654701733598⟩ ⟨16,759,28,20554535052303466⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 30153052418835395520 556981750908522144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3940 1274 637 4924 448179225099835392 := approveClipFast 3940 1274 637 4924 112 809 3210 448179225099835392 (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,238080,4924,22,851,355,677,993,637,1274,12⟩,836,851,683,7,7,0,3324,218972,2944332,135575,2491766,114736,5283,⟨2825,6,657,85,34,56,13,99,37,3003900740056,552,183⟩,⟨61347,6,657,144,736,478,25,833,110,55,1694,396⟩,4672,1550,2361,259⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 406638 201449347995766939 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 406638 201449347995766939 ⟨16,851,27,19557274519368025⟩ ⟨17,719,26,17759654701733598⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 30153052418835395520 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,238080,4924,22,851,355,699,993,637,1274,12⟩,836,851,704,6,6,0,3125,241475,2539416,116930,2176753,100231,4615,⟨3276,6,657,97,34,58,14,106,39,3003900850058,622,207⟩,⟨71129,6,657,157,742,478,25,833,110,55,1772,422⟩,5504,1832,2542,277⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 355224 247231428003061713 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 355224 247231428003061713 ⟨16,851,27,19557274519368025⟩ ⟨19,719,23,14086362090200910⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 30153052418835395520 448179225099835392 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨486096,92054836473269273,173555336216059673⟩,⟨406638,64160824693562007,201449347995766939⟩,⟨355224,18378744686267233,247231428003061713⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨433786377313462605301,334237097502329851,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[34606],[52629,47002],[59391,55124,39807]],[]⟩,937954⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 1493705636491344449070183352327800000 164225811141025479500436009204262506 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s6 5561207356516741203910056453066525678 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,554569,554569⟩
def g1 : Grid := ⟨4140,1340,3039,⟨1562786511,7483217033270,2724086244550,83538718413101952⟩,16383091137660⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 82577795969366832
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1340 670 238080 36788161875196096368 := approveClipFast 4140 1340 670 238080 118 850 3372 36788161875196096368 (by decide +kernel)
theorem e1 : Band.Earn 4140 1340 670 6038 709046681439909312 := approveClipFast 4140 1340 670 6038 118 850 3372 709046681439909312 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,238080,6038,22,916,381,697,1071,670,1340,11⟩,901,916,703,9,9,0,3359,221243,4401307,202663,3641055,167656,7719,⟨2193,6,690,71,31,91,10,132,28,3003500640014,513,154⟩,⟨47618,6,690,126,681,398,24,693,103,51,1446,353⟩,4140,1364,2247,248⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 511803 180218667680264150 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 511803 180218667680264150 ⟨18,916,26,18496806417023134⟩ ⟨17,798,28,21230450865914867⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 36788161875196096368 709046681439909312 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4140 1340 670 5174 574707400070996160 := approveClipFast 4140 1340 670 5174 118 850 3372 574707400070996160 (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,238080,5174,22,895,373,712,1045,670,1340,12⟩,880,895,718,8,7,0,3676,242395,3451704,158938,2900597,133561,6150,⟨2796,6,690,80,36,56,13,99,37,3004100700056,525,175⟩,⟨60718,6,690,145,686,398,24,693,103,51,1560,391⟩,4363,1456,2349,259⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 427671 196349927245628529 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 427671 196349927245628529 ⟨17,895,27,20240783687291117⟩ ⟨18,757,26,18496806417023134⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 36788161875196096368 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,238080,5174,22,895,373,735,1045,670,1340,12⟩,880,895,740,7,6,0,3454,267141,2981896,137305,2536083,116777,5377,⟨3237,6,690,89,37,57,14,105,39,3004300780057,579,193⟩,⟨70285,6,690,158,701,478,25,833,110,55,1778,424⟩,4987,1664,2527,277⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 373920 234361966618366256 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 373920 234361966618366256 ⟨17,895,27,20240783687291117⟩ ⟨20,757,23,14887820902823166⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 36788161875196096368 574707400070996160 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨511803,84668825078212796,180218667680264150⟩,⟨427671,68537565512848417,196349927245628529⟩,⟨373920,30525526140110690,234361966618366256⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨503329484452328133601,369055284453437401,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[39046],[51203,42026],[54958,47315,31521]],[]⟩,951220⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 1843911165725050128924353211339264000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s7 7405118522241791332834409664405789678 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 744 48473 2232 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,238080,585576,585576⟩
def g1 : Grid := ⟨4350,1408,3193,⟨1812650175,9119961758850,3320000784320,106969911178672128⟩,19963725375600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 105739412564249544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1408 704 238080 44819433578592499680 := approveClipFast 4350 1408 704 238080 123 893 3543 44819433578592499680 (by decide +kernel)
theorem e1 : Band.Earn 4350 1408 704 6291 897845535032136552 := approveClipFast 4350 1408 704 6291 123 893 3543 897845535032136552 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,238080,6291,22,962,401,732,1123,704,1408,11⟩,947,962,738,10,9,0,3691,243331,5119185,235719,4211108,193905,8928,⟨2184,6,725,69,32,91,10,132,28,3003300680014,537,162⟩,⟨47421,6,725,127,632,398,24,693,103,51,1452,355⟩,4350,1432,2234,247⟩
theorem ts0 : SoundFracSemi r0 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 744 779 48473 2232 537510 188872766560720198 :=
  widthWindow (d:=d0) r0 g0 g0loss 744 779 48473 2232 537510 188872766560720198 ⟨19,962,26,19383687900077880⟩ ⟨17,837,28,23017883426760468⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 744 779 g0 g1 g0loss 44819433578592499680 897845535032136552 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 4350 1408 704 5437 736021478717123544 := approveClipFast 4350 1408 704 5437 123 893 3543 736021478717123544 (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,238080,5437,22,942,393,749,1099,704,1408,12⟩,927,942,755,8,7,0,4056,267723,4057609,186837,3386253,155924,7179,⟨2755,6,725,83,34,55,13,97,36,3003900720055,538,179⟩,⟨59828,6,725,145,659,398,24,693,103,51,1560,391⟩,4464,1486,2332,258⟩
theorem ts1 : SoundFracSemi r1 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 744 779 48473 2232 451041 201360391120296797 :=
  widthWindow (d:=d0) r1 g0 g0loss 744 779 48473 2232 451041 201360391120296797 ⟨18,942,27,21084452789954890⟩ ⟨19,797,26,19383687900077880⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 744 779 g0 g1 g0loss 44819433578592499680 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,238080,5437,22,942,393,774,1099,704,1408,12⟩,927,942,779,7,6,0,3825,296020,3487787,160599,2947667,135729,6249,⟨3205,6,725,93,35,57,14,106,38,3004000810057,604,199⟩,⟨69602,6,725,159,670,478,25,833,110,55,1784,426⟩,5220,1720,2516,276⟩
theorem ts2 : SoundFracSemi r2 779 48473 2232 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 744 779 48473 2232 392616 243680167453967835 :=
  widthWindow (d:=d0) r2 g0 g0loss 744 779 48473 2232 392616 243680167453967835 ⟨18,942,27,21084452789954890⟩ ⟨21,797,23,15823575322552892⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 744 779 g0 g1 g0loss 44819433578592499680 736021478717123544 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨537510,75186789397532748,188872766560720198⟩,⟨451041,62699164837956149,201360391120296797⟩,⟨392616,20379388504285111,243680167453967835⟩]
theorem gate : doorsRank d0 744 779 48473 2232 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨583001404404922723201,407174044115307601,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 744 779 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 779 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48473,2232,stops,ticket,⟨[[],[32465],[47323,41483],[50291,45238,27540]],[]⟩,952140⟩
theorem okPage : ValidRank page 744 779 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 2325518456396107774930172775122688000 16290293708061750441993279471187968000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 744 779 270118005630602946 page s8 26020930686699649549757861910716445678 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 744 779 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan744to779
