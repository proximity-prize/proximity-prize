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
namespace Koala7054.Scan537to554
def s8 : List Frame := [⟨0,262596,0,716,370,0,[]⟩,
⟨262596,68142,2650,436,147,1036490654126867864436641157795,[919446161913962575402696591104,808850794576617165078793511424,871563023783321671785753970200,641878538829463634974347275280,572505945365193129226936516608,501442264057931674826146573824,406894336285811295411008064000,329464402995413086550765693784]⟩,
⟨330738,95458,2850,469,130,1137560630208806767468057921640,[813115653393300236750684060160,645814215240592405836294385920,691386105252597892577377938000,504162423430390140478849987200,388292367606421897568782909440,381902961762240110587967120640,306213368387608788841804680000]⟩,
⟨426196,78838,2850,469,130,1137560630208806767468057921640,[674358927912776107537579829760,517476515182289436972891813120,545562471738252659500759950000,388486135983706338733774819200,285926855245219728255898091520,272601075836099669666835559680,211944358373627605835084040000]⟩,
⟨505034,112078,3300,543,92,1226350903505344267835396852878,[431583446643196433803791227904,324572338668726456961018189824,295106113412305926026457823200,203722560763135913957120974080,170277180662322776840997961728]⟩,
⟨617112,95458,2952,543,121,892389607626531614544080745341,[405601635702597244056126258432,282412515309855564889105538688,284528704801668108082988009400,188304409927059359121567973440,119245979400334551056910385152]⟩,
⟨712570,95458,2632,576,148,511295618906259776684319915910,[382453064251695710327083877376,247840793889567226066627324416,240949869412234876454535559200,150061978791623938118518897920]⟩,
⟨808028,143187,2072,609,195,171817624902771992872724603778,[373622416266125666392226922240,219275021486984938427981508480,202285867445267452598789037000]⟩,
⟨951215,466125,1752,649,222,52683290856933509818157313466,[244412301495141927496663985664,111934420761496093361546609664]⟩,
⟨1417340,2130769589,0,716,370,0,[]⟩]
def s7 : List Frame := nextFrames s8
def s6 : List Frame := nextFrames s7
def s5 : List Frame := nextFrames s6
def s4 : List Frame := nextFrames s5
def s3 : List Frame := nextFrames s4
def s2 : List Frame := nextFrames s3
def s1 : List Frame := nextFrames s2
def s0 : List Frame := nextFrames s1
namespace Box0
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2650,872,1948,⟨422996335,1299288528478,479506740036,9245105016038688⟩,2839897931724⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 9134716870318032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,330884,330884⟩
def g1 : Grid := ⟨2650,870,1947,⟨421252736,1293541974040,476467645200,9210235068530976⟩,2825929002024⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 9100826731902360
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2650 870 435 171840 4554195245986088592 := approveClipFast 2650 870 435 171840 69 567 2151 4554195245986088592 (by decide +kernel)
theorem e1 : Band.Earn 2650 870 435 3444 66522914509435920 := approveClipFast 2650 870 435 3444 69 567 2151 66522914509435920 (by decide +kernel)
def r0 : Suite := ⟨⟨2650,872,171840,3444,30,623,258,458,731,435,870,11⟩,603,623,466,5,4,0,976,92249,1014572,33863,883524,29489,984,⟨2489,6,442,76,33,50,13,91,35,3003900660050,496,165⟩,⟨74573,6,442,159,806,511,27,961,117,58,1912,433⟩,4214,1402,2656,287⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 274230 201497593448709223 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 274230 201497593448709223 ⟨8,623,33,28481584936696214⟩ ⟨7,538,41,47392469248251909⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 4554195245986088592 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨2650,872,171840,3444,30,623,258,481,731,435,870,11⟩,603,623,488,4,3,0,1004,107957,854568,28523,761173,25406,847,⟨2955,6,442,91,33,59,13,102,37,3003800800059,585,195⟩,⟨88534,6,442,177,794,511,27,961,117,58,2020,469⟩,5287,1764,2894,309⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 236004 234203476409838215 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 236004 234203476409838215 ⟨8,623,33,28481584936696214⟩ ⟨8,538,34,30019716174106631⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 4554195245986088592 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2650,872,171840,3444,30,623,258,496,731,435,870,11⟩,603,623,502,4,3,0,958,118771,750494,25049,681241,22738,758,⟨3365,6,442,91,38,59,14,109,39,3004300800059,592,197⟩,⟨100812,6,442,186,908,511,27,961,117,58,2074,487⟩,5468,1820,3089,327⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 211074 251894193845593114 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 211074 251894193845593114 ⟨8,623,33,28481584936696214⟩ ⟨9,538,30,21716613592276622⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 4554195245986088592 66522914509435920 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨274230,67251734668263723,201497593448709223⟩,⟨236004,34545851707134731,234203476409838215⟩,⟨211074,16855134271379832,251894193845593114⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨131258008719867312001,150543861134526001,1001680,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[50071],[63705,50891],[79638,72301,62546]],[]⟩,0⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s0 0 459952984595854102200233826816000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s0 459952984595854102200233826816000000 :=
  last_rank_page okPage tabs (by decide +kernel)
end Box0

namespace Box1
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨2850,938,2095,⟨526183800,1738271267350,641639988080,13300211961904752⟩,3798934799172⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 13141369173611448
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,361018,361018⟩
def g1 : Grid := ⟨2850,934,2094,⟨522153216,1723987001880,634090694640,13206978922284576⟩,3768501576996⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 13050700256358648
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 2850 934 467 171840 6073572118958826768 := approveClipFast 2850 934 467 171840 74 610 2315 6073572118958826768 (by decide +kernel)
theorem e1 : Band.Earn 2850 934 467 3985 105451624908440568 := approveClipFast 2850 934 467 3985 74 610 2315 105451624908440568 (by decide +kernel)
def r0 : Suite := ⟨⟨2850,938,171840,3985,30,680,281,486,799,467,934,11⟩,660,680,495,6,5,0,1184,100311,1461574,48783,1237872,41317,1379,⟨2150,6,475,70,31,49,12,89,35,3003700600049,458,153⟩,⟨64416,6,475,147,776,511,27,961,117,58,1840,409⟩,3725,1246,2560,279⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 322428 197355665017231046 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 322428 197355665017231046 ⟨9,680,33,27965413835183447⟩ ⟨7,595,44,58540959253018283⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 6073572118958826768 105451624908440568 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 2850 934 467 3704 95460609693950928 := approveClipFast 2850 934 467 3704 74 610 2315 95460609693950928 (by decide +kernel)
def r1 : Suite := ⟨⟨2850,938,171840,3704,30,674,279,521,791,467,934,11⟩,654,674,528,4,4,0,1175,126833,1097298,36625,959210,32016,1068,⟨2864,6,475,97,30,57,13,100,37,3003400850057,622,205⟩,⟨85799,6,475,170,886,511,27,961,117,58,1978,455⟩,5600,1846,2849,307⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 254286 238718936699793615 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 254286 238718936699793615 ⟨9,674,33,27965413835183447⟩ ⟨9,582,33,27965413835183447⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 6073572118958826768 95460609693950928 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨2850,938,171840,3704,30,674,279,537,791,467,934,11⟩,654,674,543,4,3,0,1121,139328,966448,32257,859671,28693,957,⟨3252,6,475,98,33,57,14,106,39,3003800860057,628,209⟩,⟨97417,6,475,187,811,511,27,961,117,58,2080,489⟩,5777,1924,3036,324⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 227694 260012402751931538 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 227694 260012402751931538 ⟨9,674,33,27965413835183447⟩ ⟨10,582,30,21632077664462688⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 6073572118958826768 95460609693950928 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨322428,71059179950297900,197355665017231046⟩,⟨254286,29695908267735331,238718936699793615⟩,⟨227694,8402442215597408,260012402751931538⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨163335391249017130501,174153081961622251,1001562,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[36839],[56297,50352],[75419,72306,62913]],[]⟩,929067⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s1 154193492707264422902795854281096672 877199222617979779295970267134642960 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s1 1491345699921098304398999948231739632 :=
  next_rank_page okPage tabs Box0.passPage (by decide +kernel) (by decide +kernel)
end Box1

namespace Box2
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3070,1010,2256,⟨656988376,2337807747990,862674390600,19268850150824208⟩,5105801230992⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 19038985552352424
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,393950,393950⟩
def g1 : Grid := ⟨3070,1006,2256,⟨652313088,2319960684384,853244324352,19143371024858304⟩,5073142097472⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 18916954196672448
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3070 1006 503 171840 8169639600868017912 := approveClipFast 3070 1006 503 171840 80 657 2494 8169639600868017912 (by decide +kernel)
theorem e1 : Band.Earn 3070 1006 503 3990 138383995930169112 := approveClipFast 3070 1006 503 3990 80 657 2494 138383995930169112 (by decide +kernel)
def r0 : Suite := ⟨⟨3070,1010,171840,3990,30,729,301,538,857,503,1006,11⟩,709,729,546,6,5,0,1345,128269,1660776,55432,1401184,46768,1561,⟨2364,6,512,76,31,48,13,89,36,3003700650048,494,165⟩,⟨70805,6,512,154,820,511,27,961,117,58,1882,423⟩,4064,1358,2588,284⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 317442 198686283670847146 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 317442 198686283670847146 ⟨10,729,33,27893687635092028⟩ ⟨8,630,40,47612961607315187⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 8169639600868017912 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3070,1010,171840,3990,30,729,301,555,857,503,1006,11⟩,709,729,562,5,4,0,1311,141765,1496439,49947,1277257,42631,1422,⟨2623,6,512,88,30,53,13,96,38,3003500760053,564,189⟩,⟨78580,6,512,166,761,511,27,961,117,58,1954,447⟩,4842,1624,2727,297⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 289188 217138345834480507 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 289188 217138345834480507 ⟨10,729,33,27893687635092028⟩ ⟨9,630,35,33888860183994077⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 8169639600868017912 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3070,1010,171840,3990,30,729,301,573,857,503,1006,11⟩,709,729,579,5,4,0,1258,156686,1322820,44152,1145732,38241,1276,⟨2968,6,512,88,34,53,14,101,37,3003900770053,569,189⟩,⟨88894,6,512,175,843,511,27,961,117,58,2008,465⟩,4963,1650,2901,314⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 259272 228863062922411362 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 259272 228863062922411362 ⟨10,729,33,27893687635092028⟩ ⟨10,630,31,25108394652590210⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 8169639600868017912 138383995930169112 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨317442,69304461524713800,198686283670847146⟩,⟨289188,50852399361080439,217138345834480507⟩,⟨259272,39127682273149584,228863062922411362⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨204007128042204562501,202012252310081251,1001451,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[57341],[62606,38263],[69447,52558,44560]],[]⟩,928183⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s2 541999246668239488864334822496000000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s2 2033344946589337793263334770727739632 :=
  next_rank_page okPage tabs Box1.passPage (by decide +kernel) (by decide +kernel)
end Box2

namespace Box3
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3300,1086,2425,⟨816191488,3122027585024,1152381104192,27655895437909248⟩,6817565756556⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 27325888439220096
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,428550,428550⟩
def g1 : Grid := ⟨3300,1082,2425,⟨810788640,3099856333918,1140662315756,27488370364240176⟩,6777002100492⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 27162936112074672
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3300 1082 541 171840 10906458579273988584 := approveClipFast 3300 1082 541 171840 86 706 2680 10906458579273988584 (by decide +kernel)
theorem e1 : Band.Earn 3300 1082 541 4415 206729329099852584 := approveClipFast 3300 1082 541 4415 86 706 2680 206729329099852584 (by decide +kernel)
def r0 : Suite := ⟨⟨3300,1086,171840,4415,30,790,326,566,929,541,1082,11⟩,770,790,575,7,6,0,1599,136633,2338680,78059,1928664,64374,2148,⟨2086,6,550,71,30,48,12,86,33,3003400620048,461,155⟩,⟨62484,6,550,145,755,511,27,961,117,58,1828,405⟩,3657,1230,2467,273⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 372288 197292923633987985 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 372288 197292923633987985 ⟨11,790,33,28101319930348585⟩ ⟨8,687,44,61441876457069112⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 10906458579273988584 206729329099852584 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem e2 : Band.Earn 3300 1082 541 4289 198676972011473064 := approveClipFast 3300 1082 541 4289 86 706 2680 198676972011473064 (by decide +kernel)
def r1 : Suite := ⟨⟨3300,1086,171840,4289,30,786,324,599,925,541,1082,11⟩,766,786,606,6,5,0,1526,165583,1898003,63350,1596390,53283,1778,⟨2570,6,550,81,32,52,13,94,36,3003800700052,526,175⟩,⟨76992,6,550,161,839,511,27,961,117,58,1924,437⟩,4373,1456,2699,296⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 310794 205741340526577234 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 310794 205741340526577234 ⟨11,786,33,28101319930348585⟩ ⟨10,681,35,33739655870313319⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 10906458579273988584 198676972011473064 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3300,1086,171840,4289,30,786,324,628,925,541,1082,11⟩,766,786,634,5,4,0,1535,191825,1570433,52417,1350164,45065,1504,⟨3106,6,550,94,33,55,14,103,38,3003900820055,604,201⟩,⟨93050,6,550,180,842,511,27,961,117,58,2038,475⟩,5312,1768,2967,322⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 262596 248821607014820845 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 262596 248821607014820845 ⟨11,786,33,28101319930348585⟩ ⟨12,681,30,22300056922540973⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 10906458579273988584 198676972011473064 g0ok g1ok g0lossok fp e0 e2 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨372288,70181535446436961,197292923633987985⟩,⟨310794,61733118553847712,205741340526577234⟩,⟨262596,18652852065604101,248821607014820845⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨253519658754843226501,233472390988812751,1001349,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[41598],[62140,55083],[64867,58490,31876]],[]⟩,929525⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s3 678190354261882665229426898221056000 710656404148083133891849119049440000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s3 3422191704999303592384610787998235632 :=
  next_rank_page okPage tabs Box2.passPage (by decide +kernel) (by decide +kernel)
end Box3

namespace Box4
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3500,1152,2573,⟨973817325,3950805852348,1458512239296,37114663087056672⟩,8634941964216⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 36671691373442784
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,458573,458573⟩
def g1 : Grid := ⟨3500,1148,2572,⟨967739375,3924351453750,1444526864550,36902689074625920⟩,8578575696588⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 36465544062340800
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3500 1148 574 171840 13798037473058498472 := approveClipFast 3500 1148 574 171840 91 749 2842 13798037473058498472 (by decide +kernel)
theorem e1 : Band.Earn 3500 1148 574 4549 266694536878421256 := approveClipFast 3500 1148 574 4549 91 749 2842 266694536878421256 (by decide +kernel)
def r0 : Suite := ⟨⟨3500,1152,171840,4549,30,837,345,619,985,574,1148,11⟩,817,837,627,7,6,0,1777,170482,2560252,85454,2108590,70379,2349,⟨2274,6,584,75,31,52,12,91,34,3003600650052,487,163⟩,⟨68115,6,584,151,806,511,27,961,117,58,1864,417⟩,3900,1306,2538,282⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 362316 199356770850390652 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 362316 199356770850390652 ⟨11,837,33,30336931801438626⟩ ⟨9,725,39,47951160625441472⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 13798037473058498472 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3500,1152,171840,4549,30,837,345,649,985,574,1148,11⟩,817,837,656,6,5,0,1822,198230,2174333,72573,1819758,60739,2027,⟨2677,6,584,86,31,54,13,96,36,3003600750054,555,185⟩,⟨80205,6,584,166,806,511,27,961,117,58,1954,447⟩,4651,1552,2754,303⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 312456 220700211382052630 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 312456 220700211382052630 ⟨11,837,33,30336931801438626⟩ ⟨11,725,33,30336931801438626⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 13798037473058498472 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3500,1152,171840,4549,30,837,345,669,985,574,1148,11⟩,817,837,675,5,4,0,1740,217728,1917224,63992,1627331,54316,1812,⟨3036,6,584,100,30,54,14,102,38,3003500880054,636,213⟩,⟨90960,6,584,182,764,511,27,961,117,58,2050,479⟩,5607,1878,2934,321⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 279216 259700363971036600 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 279216 259700363971036600 ⟨11,837,33,30336931801438626⟩ ⟨13,725,29,21421261009172945⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 13798037473058498472 266694536878421256 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨362316,67606427225622294,199356770850390652⟩,⟨312456,46262986693960316,220700211382052630⟩,⟨279216,7262834104976346,259700363971036600⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨302550274611044352001,262662922760256001,1001272,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[28560],[53186,50227],[60394,58138,41032]],[]⟩,942244⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s4 1025417617183830916317885593812992000 146299057305846377866517326801358476 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s4 4593908379488980886569013708612586108 :=
  next_rank_page okPage tabs Box3.passPage (by decide +kernel) (by decide +kernel)
end Box4

namespace Box5
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3700,1218,2720,⟨1150533200,4934571219150,1821930355140,49000731985568976⟩,10784095206360⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 48415831365537768
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,488570,488570⟩
def g1 : Grid := ⟨3700,1214,2719,⟨1143740416,4903314787840,1805403499200,48736000748762880⟩,10717502296536⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 48158331288414024
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3700 1214 607 171840 17228928311937838656 := approveClipFast 3700 1214 607 171840 96 792 3004 17228928311937838656 (by decide +kernel)
theorem e1 : Band.Earn 3700 1214 607 4809 352182759671245248 := approveClipFast 3700 1214 607 4809 96 792 3004 352182759671245248 (by decide +kernel)
def r0 : Suite := ⟨⟨3700,1218,171840,4809,30,887,365,667,1045,607,1214,11⟩,867,887,674,7,6,0,1859,202383,2918319,97406,2392198,79845,2665,⟨2357,6,617,79,30,48,13,90,37,3003500680048,510,171⟩,⟨70616,6,617,155,776,511,27,961,117,58,1888,425⟩,4107,1378,2584,287⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 365640 202492597741197512 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 365640 202492597741197512 ⟨12,887,33,30306556136169720⟩ ⟨11,769,37,39392027130262751⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 17228928311937838656 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3700,1218,171840,4809,30,887,365,678,1045,607,1214,11⟩,867,887,685,6,6,0,1957,213184,2758421,92069,2272980,75866,2532,⟨2494,6,617,90,28,51,13,93,37,2003200780051,573,191⟩,⟨74709,6,617,159,812,511,27,961,117,58,1912,433⟩,4765,1590,2658,295⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 347358 218138206694224739 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 347358 218138206694224739 ⟨12,887,33,30306556136169720⟩ ⟨12,769,34,31793341918630297⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 17228928311937838656 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3700,1218,171840,4809,30,887,365,699,1045,607,1214,11⟩,867,887,705,6,5,0,1872,234476,2453737,81899,2045811,68284,2279,⟨2804,6,617,91,31,56,13,100,39,3003600790056,583,195⟩,⟨83986,6,617,171,799,511,27,961,117,58,1984,457⟩,4929,1650,2819,311⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 312456 234162665073711745 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 312456 234162665073711745 ⟨12,887,33,30306556136169720⟩ ⟨13,769,31,25668153773683659⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 17228928311937838656 352182759671245248 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨365640,63897337296771434,202492597741197512⟩,⟨347358,48251728343744207,218138206694224739⟩,⟨312456,32227269964257201,234162665073711745⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨357526968629044945501,293572388089554751,1001203,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[44565],[51021,35249],[56055,44305,34967]],[]⟩,945373⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s5 1396867768574597112201032023771680000 224114257758799035191299615742016000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s5 6214890405822377033961345348126282108 :=
  next_rank_page okPage tabs Box4.passPage (by decide +kernel) (by decide +kernel)
end Box5

namespace Box6
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3940,1298,2896,⟨1390870000,6352951458750,2347167494100,67158943664801040⟩,13875258743880⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 66355976534035656
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,524753,524753⟩
def g1 : Grid := ⟨3940,1292,2895,⟨1379316655,6296340667118,2317232737326,66648410229633984⟩,13760360121300⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 65859581493362232
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 3940 1292 646 171840 22119875846889776136 := approveClipFast 3940 1292 646 171840 102 843 3200 22119875846889776136 (by decide +kernel)
theorem e1 : Band.Earn 3940 1292 646 5121 481750065329328144 := approveClipFast 3940 1292 646 5121 102 843 3200 481750065329328144 (by decide +kernel)
def r0 : Suite := ⟨⟨3940,1298,171840,5121,30,947,390,690,1115,646,1292,11⟩,927,947,698,8,7,0,2159,207970,3951843,131902,3181259,106182,3544,⟨2105,6,657,75,28,73,11,113,31,3003300650015,500,161⟩,⟨63055,6,657,146,746,447,26,831,111,55,1704,401⟩,3940,1298,2441,274⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 427134 206358664750405486 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 427134 206358664750405486 ⟨13,947,33,30888965186737231⟩ ⟨10,822,42,57458585726732563⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 22119875846889776136 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨3940,1298,171840,5121,30,947,390,735,1115,646,1292,11⟩,927,947,742,6,6,0,2331,254630,3204432,106956,2626194,87655,2925,⟨2596,6,657,96,27,52,13,94,36,2003100840052,610,203⟩,⟨77762,6,657,163,805,511,27,961,117,58,1936,441⟩,5128,1708,2711,302⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 352344 236632358327843883 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 352344 236632358327843883 ⟨13,947,33,30888965186737231⟩ ⟨13,822,33,30888965186737231⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 22119875846889776136 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨3940,1298,171840,5121,30,947,390,758,1115,646,1292,11⟩,927,947,764,6,5,0,2231,280042,2822745,94216,2342734,78194,2609,⟨2947,6,657,96,31,59,13,102,37,3003500850059,612,205⟩,⟨88277,6,657,177,788,511,27,961,117,58,2020,469⟩,5219,1750,2889,320⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 314118 252852788890688269 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 314118 252852788890688269 ⟨13,947,33,30888965186737231⟩ ⟨15,822,29,22664627575028557⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 22119875846889776136 481750065329328144 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨427134,59251507938923460,206358664750405486⟩,⟨352344,28977814361485063,236632358327843883⟩,⟨314118,12757383798640677,252852788890688269⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨432307223421345805501,333097533640914751,1001129,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[30647],[40366,33222],[51303,47300,40963]],[]⟩,937954⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s6 2130471153369095999858850788195400000 351050732886815415290942498151000000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s6 8696412292078288449111138634472682108 :=
  next_rank_page okPage tabs Box5.passPage (by decide +kernel) (by decide +kernel)
end Box6

namespace Box7
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4140,1364,3043,⟨1613585451,7744440457950,2861499825690,86018946914351040⟩,16913567843460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 84990469074700848
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,554674,554674⟩
def g1 : Grid := ⟨4140,1358,3042,⟨1600828800,7678758437600,2826763423120,85396599605249088⟩,16780265125128⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 84385286210183568
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4140 1358 679 171840 26959729277009828736 := approveClipFast 4140 1358 679 171840 108 886 3362 26959729277009828736 (by decide +kernel)
theorem e1 : Band.Earn 4140 1358 679 5381 617218539527577528 := approveClipFast 4140 1358 679 5381 108 886 3362 617218539527577528 (by decide +kernel)
def r0 : Suite := ⟨⟨4140,1364,171840,5381,30,997,410,739,1175,679,1358,11⟩,977,997,747,8,7,0,2528,244175,4415724,147385,3542977,118255,3947,⟨2186,6,690,79,28,73,11,113,31,2003200690015,524,169⟩,⟨65478,6,690,149,754,447,26,831,111,55,1722,407⟩,4140,1364,2487,280⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 428796 206289269613647865 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 428796 206289269613647865 ⟨14,997,33,31174035900437648⟩ ⟨12,866,39,46149692150890696⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 26959729277009828736 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4140,1364,171840,5381,30,997,410,775,1175,679,1358,11⟩,977,997,782,7,6,0,2596,283987,3750554,125184,3050456,101816,3398,⟨2574,6,690,89,29,52,13,94,36,3003300780052,568,191⟩,⟨77090,6,690,164,762,511,27,961,117,58,1942,443⟩,4657,1566,2699,301⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 368964 225675102625981851 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 368964 225675102625981851 ⟨14,997,33,31174035900437648⟩ ⟨14,866,32,29775293745595148⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 26959729277009828736 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4140,1364,171840,5381,30,997,410,798,1175,679,1358,11⟩,977,997,804,6,5,0,2473,310779,3325114,110984,2735986,91320,3048,⟨2903,6,690,101,29,58,13,101,37,3003300890058,641,213⟩,⟨86954,6,690,178,746,511,27,961,117,58,2026,471⟩,5485,1824,2867,318⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 330738 262727788334950794 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 330738 262727788334950794 ⟨14,997,33,31174035900437648⟩ ⟨15,866,29,24464246691279377⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 26959729277009828736 617218539527577528 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨428796,58598223144829081,206289269613647865⟩,⟨368964,39212390132495095,225675102625981851⟩,⟨330738,2159704423526152,262727788334950794⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨501613197807838116001,367797009787389001,1001074,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[16027],[42515,41715],[48641,48033,33566]],[]⟩,951220⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s7 2337076580631151127566745523768192000 0 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s7 11033488872709439576677884158240874108 :=
  next_rank_page okPage tabs Box6.passPage (by decide +kernel) (by decide +kernel)
end Box7

namespace Box8
theorem fp : FracPrice 537 48266 1611 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4350,1432,3197,⟨1868713515,9422854836018,3479279306956,109991928764173056⟩,20578763252232⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 108679192247953032
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,171840,585693,585693⟩
def g1 : Grid := ⟨4350,1426,3196,⟨1854637848,9346716182454,3439036930952,109233767314534800⟩,20424249196260⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107941999148942616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
theorem e0 : Band.Earn 4350 1426 713 171840 32813344502796192120 := approveClipFast 4350 1426 713 171840 113 931 3533 32813344502796192120 (by decide +kernel)
theorem e1 : Band.Earn 4350 1426 713 5654 789711662259489384 := approveClipFast 4350 1426 713 5654 113 931 3533 789711662259489384 (by decide +kernel)
def r0 : Suite := ⟨⟨4350,1432,171840,5654,30,1049,431,790,1237,713,1426,11⟩,1029,1049,797,8,7,0,2603,284731,4924294,164360,3939468,131489,4388,⟨2270,6,725,83,27,73,11,113,31,2003200720015,542,177⟩,⟨68009,6,725,153,737,447,26,831,111,55,1746,415⟩,4350,1432,2536,286⟩
theorem ts0 : SoundFracSemi r0 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f0 : windowRank d0 537 554 48266 1611 430458 215065634386099147 :=
  widthWindow (d:=d0) r0 g0 g0loss 537 554 48266 1611 430458 215065634386099147 ⟨14,1049,33,33507943705200838⟩ ⟨13,911,36,40606011900991491⟩ g0ok g0lossok ts0
    (prepareViewsRank r0 537 554 g0 g1 g0loss 32813344502796192120 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r1 : Suite := ⟨⟨4350,1432,171840,5654,30,1049,431,803,1237,713,1426,11⟩,1029,1049,810,7,7,0,2739,299862,4658024,155473,3742254,124907,4169,⟨2400,6,725,93,26,49,13,91,37,2003000810049,589,197⟩,⟨71897,6,725,157,766,447,26,831,111,55,1770,423⟩,4812,1610,2608,293⟩
theorem ts1 : SoundFracSemi r1 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f1 : windowRank d0 537 554 48266 1611 408852 229493013553825708 :=
  widthWindow (d:=d0) r1 g0 g0loss 537 554 48266 1611 408852 229493013553825708 ⟨14,1049,33,33507943705200838⟩ ⟨14,911,34,35022857867329588⟩ g0ok g0lossok ts1
    (prepareViewsRank r1 537 554 g0 g1 g0loss 32813344502796192120 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def r2 : Suite := ⟨⟨4350,1432,171840,5654,30,1049,431,828,1237,713,1426,11⟩,1029,1049,834,7,6,0,2623,329909,4145213,138356,3363598,112268,3747,⟨2697,6,725,93,29,54,13,96,36,3003400810054,597,197⟩,⟨80792,6,725,168,778,511,27,961,117,58,1966,451⟩,4935,1630,2764,309⟩
theorem ts2 : SoundFracSemi r2 554 48266 1611 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem f2 : windowRank d0 537 554 48266 1611 367302 242436416522805448 :=
  widthWindow (d:=d0) r2 g0 g0loss 537 554 48266 1611 367302 242436416522805448 ⟨14,1049,33,33507943705200838⟩ ⟨16,911,31,27558528806070506⟩ g0ok g0lossok ts2
    (prepareViewsRank r2 537 554 g0 g1 g0loss 32813344502796192120 789711662259489384 g0ok g1ok g0lossok fp e0 e1 (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
def stops : List Stop := [⟨430458,48993921572153799,215065634386099147⟩,⟨408852,34566542404427238,229493013553825708⟩,⟨367302,21623139435447498,242436416522805448⟩]
theorem gate : doorsRank d0 537 554 48266 1611 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨581013447102584592001,405785805775686001,1001023,[]⟩
theorem fit : fitAllPlus d0 g0loss 537 554 270118005630602946 stops = true := by decide +kernel
theorem fees : ticket.ready d0 554 = true := by decide +kernel
def page : Sheet := ⟨d0,g0loss,48266,1611,stops,ticket,⟨[[],[33155],[38806,27906],[43620,35884,28943]],[]⟩,952140⟩
theorem okPage : ValidRank page 537 554 270118005630602946 := ⟨g0ok,g0lossok,fp,gate,fees,fit,by decide +kernel,by decide +kernel⟩
theorem tabs : Tabs page.parcel page.volume s8 3312200200522681812776756402684928000 11777211766188862572587899522102272000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem passPage : Certified 537 554 270118005630602946 page s8 26122900839420983962042540083028074108 :=
  next_rank_page okPage tabs Box7.passPage (by decide +kernel) (by decide +kernel)
end Box8
theorem cert : Works 537 554 270118005630602946 :=
  adaptive_rank Box8.okPage Box8.passPage (by decide +kernel)
end Koala7054.Scan537to554
