import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x12
import ProximityPrize.SubmissionBinaryLower.PriceRate74x49
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.Rates85AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.Rates85EvenSpan70
import ProximityPrize.SubmissionBinaryLower.Rates85Join70A64
import ProximityPrize.SubmissionBinaryLower.Rates85LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalE64At64x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x259
import ProximityPrize.SubmissionBinaryLower.Rates85PointP6463
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x80q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLiveA64x89q3N70
import ProximityPrize.SubmissionBinaryLower.Rates85PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85Special
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryP64Fit65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem kDD (z:Site74) (pay:_P1 .even 256 z):xOp z:=by
 have h:=pay ⟨63377455,49400371,-100000000,30644425,19491420,-19241904,-28322309,-2069515,6576694,12306372,0,100000000,135845,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1219⟩⟩
 change 29555649675264+((-13153388)*z.cr+(218205158*z.db+((-225396458)*z.dt+(96132660*z.du+((-24612744)*z.joint+((-30644425)*z.x10+((-56644618)*z.x14+((-499032)*z.x15+((-38982840)*z.x17+(28186464*z.x18+((-66171240)*z.x19+((-4139030)*z.x27+((-126754910)*z.x4+((-98800742)*z.x5+(200000000*z.x6+(4139030*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDe (z:Site74) (pay:_P1 .even 256 z):Q_l z:=by
 have h:=pay ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbZ⟩⟩
 change 0x9561684b00000+((-1258703206)*z.cr+(18816787584*z.db+(16247427192*z.dt+(8766053894*z.du+((-240)*z.joint+((-2519177770)*z.x10+((-5012378150)*z.x14+((-2443018160)*z.x15+((-3727698354)*z.x17+(2506188875*z.x18+((-1347850909)*z.x19+((-14267915394)*z.x4+((-11132582702)*z.x5+(10711495906*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDE (z:Site74) (pay:_P1 .even 256 z):Q_m z:=by
 have h:=pay ⟨89085663,100000000,-100000000,44514287,33078550,-75637976,-44482519,24539739,11416629,100000000,0,-48901763,88857,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1204⟩⟩
 change 46550128525312+((-22833258)*z.cr+(333179286*z.db+(483170462*z.dt+(155185674*z.du+((-200000000)*z.joint+((-44514287)*z.x10+((-88965038)*z.x14+(85118852*z.x15+((-66157100)*z.x17+(44393662*z.x18+((-280788466)*z.x19+(49079478*z.x27+((-178171326)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-49079478)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDF (z:Site74) (pay:_P1 .even 256 z):Q_n z:=by
 have h:=pay ⟨94887606,100000000,-100000000,47403165,35299058,-74173202,-47423886,19006090,100000000,100000000,0,-37891070,60555,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1205⟩⟩
 change 49664052166656+((-200000000)*z.cr+(355058548*z.db+(458123516*z.dt+(165404446*z.du+((-200000000)*z.joint+((-47403165)*z.x10+((-94847772)*z.x14+(77748288*z.x15+((-70598116)*z.x17+(47363331*z.x18+((-273458023)*z.x19+(38012180*z.x27+((-189775212)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-38012180)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDf (z:Site74) (pay:_P1 .even 256 z):Q_o z:=by
 have h:=pay ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩
 change 47205129912320+((-2744010)*z.back+((-29462474)*z.cr+(304794258*z.db+((-101112058)*z.dt+(150920550*z.du+((-141178784)*z.joint+((-31855513)*z.x10+((-90162682)*z.x14+(57048460*z.x15+((-87209524)*z.x17+(45018320*z.x18+((-246324764)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDg (z:Site74) (pay:_P1 .even 256 z):Q_p z:=by
 have h:=pay ⟨100000000,100000000,-11965247,-30099015,100000000,-21246892,-51345908,-23888315,33026611,-57935738,8747311,100000000,438731,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDr⟩⟩
 change 53380044029952+((-17494622)*z.back+((-66053222)*z.cr+(182295756*z.db+((-118641136)*z.dt+(92025340*z.du+(115871476*z.joint+(30099015*z.x10+((-102691816)*z.x14+((-157506216)*z.x15+((-200000000)*z.x17+(50907177*z.x18+(64105255*z.x19+((-47776630)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(23930494*z.x6+(47776630*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDG (z:Site74) (pay:_P1 .even 256 z):Q_q z:=by
 have h:=pay ⟨57696068,63441284,-100000000,29060578,20984897,-49045013,-28590014,4935596,7157290,51265612,0,100000000,45476,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1217⟩⟩
 change 0xd9c70d00000+((-7157290)*z.cr+(107696067*z.db+((-107514167)*z.dt+(50045475*z.du+((-51265612)*z.joint+((-14530289)*z.x10+((-28590014)*z.x14+(28060116*z.x15+((-20984897)*z.x17+(14272269*z.x18+((-91377398)*z.x19+(4935596*z.x27+((-57696068)*z.x4+((-63441284)*z.x5+(100000000*z.x6+((-4935596)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kCF (z:Site74) (pay:_P1 .even 32 z):xDV z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,k_s⟩⟩
 change 74448896+((-36)*z.cr+(520*z.db+(544*z.dt+(248*z.du+((-224)*z.joint+((-65)*z.x10+((-142)*z.x14+(130*z.x15+((-118)*z.x17+(71*z.x18+((-449)*z.x19+(24*z.x27+((-272)*z.x4+((-272)*z.x5+(496*z.x6+((-24)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCG (z:Site74) (pay:_P1 .even 32 z):xOu z:=by
 have h:=pay ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K0J⟩⟩
 change 0xb6b7a9d00000+((-73822408)*z.cr+(1473552910*z.db+((-18689442374)*z.dt+(696027634*z.du+((-100)*z.joint+((-193693297)*z.x10+((-390138682)*z.x14+(387385396*z.x15+((-308641040)*z.x17+(191593117*z.x18+((-1275004949)*z.x19+(40749170*z.x27+((-1000000900)*z.x4+((-782617370)*z.x5+(999999800*z.x6+((-40749170)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDH (z:Site74) (pay:_P1 .even 32 z):Q_r z:=by
 have h:=pay ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbW⟩⟩
 change 0xf7cce90700000+((-95707496)*z.back+((-1875403068)*z.cr+(31753899614*z.db+(27416080674*z.dt+(14792495272*z.du+((-240)*z.joint+((-4285009282)*z.x10+((-8391385778)*z.x14+((-4252237794)*z.x15+((-6222476708)*z.x17+(4157401351*z.x18+((-1875402471)*z.x19+(1324658106*z.x27+((-20884649892)*z.x4+((-1688508726)*z.x5+(27873171674*z.x6+((-1324658106)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDh (z:Site74) (pay:_P1 .even 32 z):xOw z:=by
 have h:=pay ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbX⟩⟩
 change 33161740288000+((-17063686)*z.cr+(237817253*z.db+(200011999*z.dt+(109460313*z.du+((-2000)*z.joint+((-32549970)*z.x10+((-63257000)*z.x14+((-29464593)*z.x15+((-44360373)*z.x17+(31625500*z.x18+((-17056687)*z.x19+(10235403*z.x27+((-201320523)*z.x4+((-140648635)*z.x5+(145932044*z.x6+((-10235403)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDi (z:Site74) (pay:_P1 .even 32 z):xDY z:=by
 have h:=pay ⟨100000000,82768016,-100000000,26944233,23421376,-50000000,-28684681,5171771,1413134,-100000000,0,100000000,4865780,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_72⟩⟩
 change 24975927934976+((-2826268)*z.cr+(211989046*z.db+((-209064174)*z.dt+(100731218*z.du+(200000000*z.joint+((-26944233)*z.x10+((-57369362)*z.x14+(53157248*z.x15+((-46842752)*z.x17+(23818901*z.x18+((-176976149)*z.x19+(10343542*z.x27+((-200000000)*z.x4+((-165536032)*z.x5+(200000000*z.x6+((-10343542)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDI (z:Site74) (pay:_P1 .even 32 z):xOy z:=by
 have h:=pay ⟨100000000,100000000,-100000000,52222648,29351737,368745,-47512643,9080453,13583256,100000000,0,-15579991,264709,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1076⟩⟩
 change 24771524820992+((-13583256)*z.cr+(181309676*z.db+(176147846*z.dt+(81574385*z.du+((-100000000)*z.joint+((-26111324)*z.x10+((-47512643)*z.x14+((-29720482)*z.x15+((-29351737)*z.x17+(23623967*z.x18+(6465260*z.x19+(9080453*z.x27+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-9080453)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDJ (z:Site74) (pay:_P1 .even 32 z):xOA z:=by
 have h:=pay ⟨100000000,87901121,-100000000,52203803,29408749,99498643,-47544465,20698293,100000000,-13085,0,-38942194,251732,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1077⟩⟩
 change 49590024798208+((-200000000)*z.cr+(362721640*z.db+(445947552*z.dt+(163225104*z.du+(26170*z.joint+((-52203803)*z.x10+((-95088930)*z.x14+((-257814784)*z.x15+((-58817498)*z.x17+(47292733*z.x18+(409519337*z.x19+(41396586*z.x27+((-200000000)*z.x4+((-175802242)*z.x5+(200000000*z.x6+((-41396586)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDj (z:Site74) (pay:_P1 .even 32 z):xOB z:=by
 have h:=pay ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K6P⟩⟩
 change 64740265033728+((-34621322)*z.cr+(463464248*z.db+((-19614085888)*z.dt+(212344590*z.du+((-182231782)*z.joint+((-63818651)*z.x10+((-123482356)*z.x14+(64856288*z.x15+((-84707288)*z.x17+(61741128*z.x18+((-276160992)*z.x19+(3692930*z.x27+((-368015828)*z.x4+((-242455998)*z.x5+(307791112*z.x6+((-3692930)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDk (z:Site74) (pay:_P1 .even 32 z):xOC z:=by
 have h:=pay ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K6Q⟩⟩
 change 64740265033728+((-34621322)*z.cr+(463464248*z.db+((-19614085888)*z.dt+(212344590*z.du+((-182231782)*z.joint+((-63818651)*z.x10+((-123482356)*z.x14+(64856288*z.x15+((-84707288)*z.x17+(61741128*z.x18+((-276160992)*z.x19+(3692930*z.x27+((-484953408)*z.x4+((-242455998)*z.x5+(307791112*z.x6+((-3692930)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDl (z:Site74) (pay:_P1 .even 32 z):xE1 z:=by
 have h:=pay ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,kUU⟩⟩
 change 416460984811520+((-23367056)*z.back+((-268812681)*z.cr+(2764266957*z.db+(2209909557*z.dt+(1319882919*z.du+((-1788309899)*z.joint+((-325019874)*z.x10+((-794344290)*z.x14+(418550345*z.x15+((-669843171)*z.x17+(397168145*z.x18+((-1904112006)*z.x19+(4380964*z.x27+((-1832886221)*z.x4+((-1700111931)*z.x5+(1597977550*z.x6+((-4380964)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDK (z:Site74) (pay:_P1 .even 32 z):xOE z:=by
 have h:=pay ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K3L⟩⟩
 change 849102544830464+((-54426934)*z.back+((-562835312)*z.cr+(5577603540*z.db+(5031706108*z.dt+(2676289842*z.du+((-3945648550)*z.joint+((-640883560)*z.x10+((-1619546578)*z.x14+(932307890*z.x15+((-1394522722)*z.x17+(809767289*z.x18+((-4068905791)*z.x19+(25163120*z.x27+((-4035740944)*z.x4+((-2472530182)*z.x5+(4644487010*z.x6+((-25163120)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDm (z:Site74) (pay:_P1 .even 32 z):xE3 z:=by
 have h:=pay ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,Kfj⟩⟩
 change 881045961441280+((-52345680)*z.back+((-446479740)*z.cr+(6218291978*z.db+(5335306002*z.dt+(2967703394*z.du+((-760041308)*z.x10+((-1730505968)*z.x14+(954295274*z.x15+((-1447620778)*z.x17+(840230905*z.x18+((-4196442231)*z.x19+(7246824*z.x27+((-4738588434)*z.x4+((-3827895998)*z.x5+(3591176004*z.x6+((-7246824)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDL (z:Site74) (pay:_P1 .even 32 z):xOG z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+(3930380*z.x27+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6+((-3930380)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDn (z:Site74) (pay:_P1 .even 32 z):xE5 z:=by
 have h:=pay ⟨95062765,69665083,-82995677,32112600,35323303,-61020313,-40900806,1187765,14367165,100000000,1434019,149976,2910,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1081⟩⟩
 change 21442276098048+((-1434019)*z.back+((-14367165)*z.cr+(140449309*z.db+(128994351*z.dt+(67435903*z.du+((-100000000)*z.joint+((-16056300)*z.x10+((-40900806)*z.x14+(25697010*z.x15+((-35323303)*z.x17+(20448948*z.x18+((-107166271)*z.x19+(1187765*z.x27+((-95062765)*z.x4+((-69665083)*z.x5+(82995677*z.x6+((-1187765)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDM (z:Site74) (pay:_P1 .even 32 z):xOI z:=by
 have h:=pay ⟨1600002000,787412158,-1599999000,620734352,455783559,-729247294,-629409867,0,182311824,1108634808,3472806,50069406,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K5t⟩⟩
 change 659977789243392+((-6945612)*z.back+((-364623648)*z.cr+(4653324260*z.db+(3758541404*z.dt+(2153035822*z.du+((-2217269616)*z.joint+((-620734352)*z.x10+((-1258819734)*z.x14+(546927470*z.x15+((-911567118)*z.x17+(629403867*z.x18+((-2634825925)*z.x19+((-3200004000)*z.x4+((-1574824316)*z.x5+(3199998000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDN (z:Site74) (pay:_P1 .even 32 z):xOK z:=by
 have h:=pay ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K1A⟩⟩
 change 0xbcee7400000+((-476242)*z.back+((-7504544)*z.cr+(90731628*z.db+(48504108*z.dt+(42024106*z.du+((-34870444)*z.joint+((-11971899)*z.x10+((-24763724)*z.x14+(16026382*z.x15+((-18080308)*z.x17+(12381812*z.x18+((-62514884)*z.x19+(1363004*z.x27+((-82051256)*z.x4+((-54266808)*z.x5+(50702576*z.x6+((-1363004)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDO (z:Site74) (pay:_P1 .even 32 z):xOM z:=by
 have h:=pay ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K3J⟩⟩
 change 805327756853248+((-54768828)*z.back+((-539612496)*z.cr+(5259393086*z.db+(4732651542*z.dt+(2532525096*z.du+((-3970124120)*z.joint+((-595407597)*z.x10+((-1536052796)*z.x14+(860764124*z.x15+((-1341709902)*z.x17+(768020398*z.x18+((-3831258548)*z.x19+(14674680*z.x27+((-3161691924)*z.x4+((-2188822504)*z.x5+(4630146260*z.x6+((-14674680)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDP (z:Site74) (pay:_P1 .even 32 z):xOO z:=by
 have h:=pay ⟨100000000,51350294,-47328685,23955958,23398760,-47302652,-28611226,2645282,9893767,47328685,1268955,-3863651,52066,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1078⟩⟩
 change 0xd9e39c00000+((-1268955)*z.back+((-9893767)*z.cr+(99921902*z.db+(97224272*z.dt+(47354718*z.du+((-47328685)*z.joint+((-11977979)*z.x10+((-28611226)*z.x14+(23903892*z.x15+((-23398760)*z.x17+(14279580*z.x18+((-85486124)*z.x19+(2645282*z.x27+((-100000000)*z.x4+((-51350294)*z.x5+(47328685*z.x6+((-2645282)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDo (z:Site74) (pay:_P1 .even 512 z):Q_s z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 0xd9775800000+((-7051567)*z.cr+(107072946*z.db+((-107833762)*z.dt+(49607333*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+((-404926)*z.x27+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6+(404926*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDp (z:Site74) (pay:_P1 .even 512 z):Q_t z:=by
 have h:=pay ⟨100000000,36310402,-100000000,36872760,26572950,-63417018,-36235819,4852954,100000000,100000000,0,-9648523,28693,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1326⟩⟩
 change 18982961676288+((-100000000)*z.cr+(136554289*z.db+(136525597*z.dt+(63445710*z.du+((-100000000)*z.joint+((-18436380)*z.x10+((-36235819)*z.x14+(36844068*z.x15+((-26572950)*z.x17+(18103563*z.x18+((-118364649)*z.x19+(4852954*z.x27+((-100000000)*z.x4+((-36310402)*z.x5+(100000000*z.x6+((-4852954)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kCI (z:Site74) (pay:_P1 .even 512 z):Q_u z:=by
 have h:=pay ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbE⟩⟩
 change 0xb440fd0600000+((-411447546)*z.back+((-2346015690)*z.cr+(18584098460*z.db+(19565816556*z.dt+(9750617742*z.du+((-80000000240)*z.joint+((-1392582201)*z.x10+((-6048316316)*z.x14+(2785163602*z.x15+((-6965453340)*z.x17+(3024157958*z.x18+((-15559938502)*z.x19+((-10732412830)*z.x4+((-6000)*z.x5+(12665079200*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDQ (z:Site74) (pay:_P1 .even 512 z):Q_v z:=by
 have h:=pay ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeN⟩⟩
 change 0x2111f405e200000+((-70739495672)*z.cr+(0xf83c91a592*z.db+(923436113518*z.dt+(497401051248*z.du+((-4000)*z.joint+((-142348376383)*z.x10+((-284070263460)*z.x14+(6315437040*z.x15+((-212704298482)*z.x17+(142035125730*z.x18+((-367370298292)*z.x19+((-808974286044)*z.x4+((-631681682420)*z.x5+(754594782682*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDR (z:Site74) (pay:_P1 .even 512 z):Q_w z:=by
 have h:=pay ⟨100000000,80194487,-100000000,36819780,26642215,-63437724,-36256229,4825211,100000000,100000000,0,-9601878,24272,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1327⟩⟩
 change 37991960543232+((-200000000)*z.cr+(273076008*z.db+(273027464*z.dt+(126923990*z.du+((-200000000)*z.joint+((-36819780)*z.x10+((-72512458)*z.x14+(73591018*z.x15+((-53284430)*z.x17+(36231957*z.x18+((-236698423)*z.x19+(9650422*z.x27+((-200000000)*z.x4+((-160388974)*z.x5+(200000000*z.x6+((-9650422)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDq (z:Site74) (pay:_P1 .even 512 z):Q_x z:=by
 have h:=pay ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbF⟩⟩
 change 4763104020791296+((-279134692)*z.back+((-2819276464)*z.cr+(31209918492*z.db+(29564180600*z.dt+(15352408338*z.du+((-240)*z.joint+((-3384421588)*z.x10+((-9088666978)*z.x14+(5758637942*z.x15+((-8583565162)*z.x17+(4542449971*z.x18+((-24643291017)*z.x19+((-20000006000)*z.x4+((-19581303976)*z.x5+(18796225682*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDS (z:Site74) (pay:_P1 .even 512 z):Q_y z:=by
 have h:=pay ⟨89670683,100000000,-100000000,39786668,41848422,-63491516,-47811626,-912367,100000000,100000000,886457,100000000,123827,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1328⟩⟩
 change 50004281524224+((-1772914)*z.back+((-200000000)*z.cr+(338466768*z.db+((-89035516)*z.dt+(161445446*z.du+((-200000000)*z.joint+((-39786668)*z.x10+((-95623252)*z.x14+(43286188*z.x15+((-83696844)*z.x17+(47687799*z.x18+((-217957019)*z.x19+((-1824734)*z.x27+((-179341366)*z.x4+((-200000000)*z.x5+(200000000*z.x6+(1824734*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDr (z:Site74) (pay:_P1 .even 512 z):Q_z z:=by
 have h:=pay ⟨100000000,100000000,-100000000,43399145,33863106,-34731349,-44367590,-3496220,100000000,100000000,148897,7175120,90768,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1331⟩⟩
 change 46427612905472+((-297794)*z.back+((-200000000)*z.cr+(330057972*z.db+(245354676*z.dt+(147532062*z.du+((-200000000)*z.joint+((-43399145)*z.x10+((-88735180)*z.x14+(1736486*z.x15+((-67726212)*z.x17+(44276822*z.x18+((-115476006)*z.x19+((-6992440)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+(6992440*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDs (z:Site74) (pay:_P1 .even 512 z):Q_A z:=by
 have h:=pay ⟨95294095,64248797,-100000000,26527870,37814265,-64328670,-38557953,381943,12780504,100000000,1524001,852343,13465,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1332⟩⟩
 change 20208412524544+((-1524001)*z.back+((-12780504)*z.cr+(129427958*z.db+(126235896*z.dt+(64342135*z.du+((-100000000)*z.joint+((-13263935)*z.x10+((-38557953)*z.x14+(26514405*z.x15+((-37814265)*z.x17+(19272244*z.x18+((-110115319)*z.x19+(381943*z.x27+((-95294095)*z.x4+((-64248797)*z.x5+(100000000*z.x6+((-381943)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDT (z:Site74) (pay:_P1 .even 512 z):Q_B z:=by
 have h:=pay ⟨57278579,64488647,-100000000,28637902,21391694,-50000000,-28551889,3602294,6963646,0,0,100000000,113152,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1525⟩⟩
 change 29820177088512+((-13927292)*z.cr+(214438774*z.db+((-214202006)*z.dt+(100059192*z.du+((-28637902)*z.x10+((-57103778)*z.x14+(57216612*z.x15+((-42783388)*z.x17+(28438737*z.x18+((-185655349)*z.x19+(7204588*z.x27+((-114557158)*z.x4+((-128977294)*z.x5+(200000000*z.x6+((-7204588)*z.x8)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDt (z:Site74) (pay:_P1 .even 64 z):Q_C z:=by
 have h:=pay ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbV⟩⟩
 change 57887578652672+((-29356922)*z.cr+(410956624*z.db+(355062040*z.dt+(191510666*z.du+((-4000)*z.joint+((-54511082)*z.x10+((-110423794)*z.x14+((-54175738)*z.x15+((-82488502)*z.x17+(55205897*z.x18+((-29342923)*z.x19+(9252852*z.x27+((-326436920)*z.x4+((-243190358)*z.x5+(382609862*z.x6+((-9252852)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDu (z:Site74) (pay:_P1 .even 64 z):Q_D z:=by
 have h:=pay ⟨100000000,88943766,-100000000,49468760,34137994,-48398486,-48109464,-1208690,12613274,64789535,0,100000000,2198,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1100⟩⟩
 change 25222062276608+((-12613274)*z.cr+(181184978*z.db+((-49175342)*z.dt+(82398064*z.du+((-64789535)*z.joint+((-24734380)*z.x10+((-48109464)*z.x14+(14260492*z.x15+((-34137994)*z.x17+(24053633*z.x18+((-86712611)*z.x19+((-1208690)*z.x27+((-100000000)*z.x4+((-88943766)*z.x5+(100000000*z.x6+(1208690*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kCM (z:Site74) (pay:_P1 .even 64 z):Q_E z:=by
 have h:=pay ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeD⟩⟩
 change 287043564339200+((-20418184)*z.back+((-187961480)*z.cr+(1839877052*z.db+(1747946604*z.dt+(907078820*z.du+((-1846191422)*z.joint+((-192647041)*z.x10+((-547504150)*z.x14+(352986264*z.x15+((-521784738)*z.x17+(273746075*z.x18+((-1501503341)*z.x19+(4798752*z.x27+((-1705596980)*z.x4+((-41879320)*z.x5+(1814087638*z.x6+((-4798752)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDv (z:Site74) (pay:_P1 .even 64 z):Q_F z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-94294816)*z.dt+(166959450*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+((-1583910)*z.x27+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6+(1583910*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDU (z:Site74) (pay:_P1 .even 64 z):Q_G z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 0xdc032600000+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+(14393139*z.x27+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6+((-14393139)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDw (z:Site74) (pay:_P1 .even 64 z):Q_H z:=by
 have h:=pay ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KeV⟩⟩
 change 804905810919424+((-57498643)*z.back+((-540250782)*z.cr+(5093022774*z.db+(4842262512*z.dt+(2530222014*z.du+((-3544084980)*z.joint+((-513782281)*z.x10+((-1535236198)*z.x14+(962406271*z.x15+((-1502657452)*z.x17+(767617999*z.x18+((-4195087993)*z.x19+((-3513088182)*z.x4+((-2733838471)*z.x5+(3104216793*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kDx (z:Site74) (pay:_P1 .even 64 z):Q_I z:=by
 have h:=pay ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,KbY⟩⟩
 change 4772268992364544+((-279134692)*z.back+((-2852354742)*z.cr+(31950316354*z.db+(27575715974*z.dt+(15352408338*z.du+((-17786154352)*z.joint+((-3747763439)*z.x10+((-9102381138)*z.x14+(5004525918*z.x15+((-7856881460)*z.x17+(4551190369*z.x18+((-22417123665)*z.x19+((-16597913616)*z.x4+((-19581303976)*z.x5+(30704809074*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCD (z:Site74) (pay:_P1 .f 1024 z):Q_J z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(KbP (P:=1024) (by decide))⟩
 change 0xe4fc435c40800+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCN (z:Site74) (pay:_P1 .f 1024 z):Q_K z:=by
 have h:=pay ⟨100000000,25948,-100000000,23430194,27659621,-49818364,-9586565,0,8106462,-25462333,0,100000000,-19177178,0,1423412,0,474037⟩ ⟨by decide,by decide,by decide,uDEo⟩
 change 30163885727744+((-16212924)*z.cr+(168213148*z.db+((-159494628)*z.dt+(102179630*z.du+(50924666*z.joint+((-948074)*z.sr+((-23430194)*z.x10+((-19173130)*z.x14+(44317486*z.x15+((-55319242)*z.x17+(28763743*z.x18+((-172717957)*z.x19+((-200000000)*z.x4+((-51896)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCO (z:Site74) (pay:_P1 .f 1024 z):Q_L z:=by
 have h:=pay ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,KeE⟩
 change 881540205051904+((-57068678)*z.back+((-676885016)*z.cr+(3591180724*z.db+(7502171956*z.dt+(2815950632*z.du+((-601700848)*z.joint+((-37604724)*z.sr+((-342288099)*z.x10+((-90653894)*z.x14+((-693509098)*z.x15+((-2131374434)*z.x17+(836195211*z.x18+((-1580551449)*z.x19+((-3014835024)*z.x4+((-2502592290)*z.x5+(3430934724*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDy (z:Site74) (pay:_P1 .f 1024 z):Q_M z:=by
 have h:=pay ⟨100000000,24021,-100000000,23567443,27441449,-49831851,-9639732,0,100000000,100000000,0,100000000,-19196713,0,1369004,0,475922⟩ ⟨by decide,by decide,by decide,rate74_1369⟩
 change 30240007872512+((-200000000)*z.cr+(168432134*z.db+((-160360998)*z.dt+(102017784*z.du+((-200000000)*z.joint+((-951844)*z.sr+((-23567443)*z.x10+((-19279464)*z.x14+(44780804*z.x15+((-54882898)*z.x17+(28836445*z.x18+((-173280951)*z.x19+((-200000000)*z.x4+((-48042)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCW (z:Site74) (pay:_P1 .f 1024 z):Q_N z:=by
 have h:=pay ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ ⟨by decide,by decide,by decide,uDEp⟩
 change 29904964591616+((-17410410)*z.cr+(163463536*z.db+((-162336232)*z.dt+(100281826*z.du+((-967082)*z.sr+((-22894090)*z.x10+((-17393530)*z.x14+(45459384*z.x15+((-54493646)*z.x17+(28516983*z.x18+((-173929397)*z.x19+((-200000000)*z.x4+((-131322884)*z.x5+(200000000*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDz (z:Site74) (pay:_P1 .f 1024 z):Q_O z:=by
 have h:=pay ⟨40000003000,12558142535,-39999997000,9147287022,10852713378,-20000000000,-3410852713,0,3488372093,26976744306,0,40000000200,-7984495924,10,542635659,0,193798450⟩ ⟨by decide,by decide,by decide,(K9s (P:=1024) (by decide))⟩
 change 0x2a747649845800+((-6976744186)*z.cr+(65116280270*z.db+((-65116277870)*z.dt+(40000000800*z.du+((-53953488612)*z.joint+((-387596900)*z.sr+((-9147287022)*z.x10+((-6821705426)*z.x14+(18294573244*z.x15+((-21705426756)*z.x17+(11395348627*z.x18+((-69689921871)*z.x19+((-80000006000)*z.x4+((-25116285070)*z.x5+(79999994000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDA (z:Site74) (pay:_P1 .f 1024 z):Q_P z:=by
 have h:=pay ⟨100000000,100000000,-44316070,6572837,100000000,-100000000,6531736,0,30932019,-100000000,3957331,100000000,-72234764,0,4955959,0,1790913⟩ ⟨by decide,by decide,by decide,rate74_309⟩
 change 68904768092160+((-7914662)*z.back+((-61864038)*z.cr+(213227876*z.db+(239354820*z.dt+(213145674*z.du+(200000000*z.joint+((-3581826)*z.sr+((-6572837)*z.x10+(13063472*z.x14+((-200000000)*z.x17+(65703028*z.x18+((-265703028)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(88632140*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDV (z:Site74) (pay:_P1 .f 1024 z):Q_Q z:=by
 have h:=pay ⟨59669176,100000000,-45780101,6447113,100000000,-100000000,6402332,0,100000000,100000000,3954195,100000000,-72070137,0,5027821,9009,1772116⟩ ⟨by decide,by decide,by decide,rate74_1344⟩
 change 68867981273088+((-7908390)*z.back+((-200000000)*z.cr+(212983788*z.db+(238593116*z.dt+(212894226*z.du+((-200000000)*z.joint+((-3544232)*z.sr+((-6447113)*z.x10+(12804664*z.x14+((-200000000)*z.x17+(65667805*z.x18+((-265667805)*z.x19+((-119338352)*z.x4+((-200000000)*z.x5+(91560202*z.x6+((-18018)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDB (z:Site74) (pay:_P1 .f 1024 z):Q_R z:=by
 have h:=pay ⟨100000000,77489332,-100000000,5290325,94834924,-100000000,5227700,0,28129946,-61143122,3822232,5950027,-66689090,0,4712009,238386,1635221⟩ ⟨by decide,by decide,by decide,rate74_1345⟩
 change 64456588675072+((-7644464)*z.back+((-56259892)*z.cr+(200375748*z.db+(576826136*z.dt+(200250498*z.du+(122286244*z.joint+((-3270442)*z.sr+((-5290325)*z.x10+(10455400*z.x14+(10330152*z.x15+((-189669848)*z.x17+(61461390*z.x18+((-271791542)*z.x19+((-200000000)*z.x4+((-154978664)*z.x5+(200000000*z.x6+((-476772)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDC (z:Site74) (pay:_P1 .f 1024 z):Q_S z:=by
 have h:=pay ⟨100000000,100000000,-100000000,6038887,100000000,-100000000,5985846,0,100000000,100000000,3996360,6152749,-71360939,0,4983601,175476,1745996⟩ ⟨by decide,by decide,by decide,rate74_1346⟩
 change 68560959932416+((-7992720)*z.back+((-200000000)*z.cr+(212183856*z.db+(611516244*z.dt+(212077774*z.du+((-200000000)*z.joint+((-3491992)*z.sr+((-6038887)*z.x10+(11971692*z.x14+((-200000000)*z.x17+(65375093*z.x18+((-265375093)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-350952)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kCE (z:Site74) (pay:_P1 .f 128 z):xxB z:=by
 have h:=pay ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,(KbP (P:=128) (by decide))⟩
 change 0xe4f77e37e8100+((-2351865608)*z.cr+(21950746872*z.db+(30312935700*z.dt+(13484030284*z.du+((-18187760940)*z.joint+((-130659200)*z.sr+((-3083557330)*z.x10+((-2299601928)*z.x14+(6167113860*z.x15+((-7316915624)*z.x17+(3841380283*z.x18+((-23492523627)*z.x19+((-8466722188)*z.x4+((-17385755386)*z.x5+(26968052968*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDc (z:Site74) (pay:_P1 .f 128 z):xP0 z:=by
 have h:=pay ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩ ⟨by decide,by decide,by decide,(K6B (P:=128) (by decide))⟩
 change 4632383984056320+((-2641981318)*z.cr+(25679009722*z.db+((-163081198250)*z.dt+(15649453068*z.du+((-10564888754)*z.joint+((-146776740)*z.sr+((-3613606071)*z.x10+((-2802344512)*z.x14+(7227211344*z.x15+((-8422240926)*z.x17+(4417735881*z.x18+((-27294399495)*z.x19+((-11622358598)*z.x4+((-6000)*z.x5+(18935831246*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kDd (z:Site74) (pay:_P1 .f 128 z):xP1 z:=by
 have h:=pay ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,(Kav (P:=128) (by decide))⟩
 change 0xfd9a0ad4d8600+((-2579062004)*z.cr+(24483132576*z.db+(35764389288*z.dt+(15061883426*z.du+((-6625911864)*z.joint+((-145455590)*z.sr+((-3383300220)*z.x10+((-2654648710)*z.x14+(3385927636*z.x15+((-8295282986)*z.x17+(4254682147*z.x18+((-19321820405)*z.x19+((-12607258736)*z.x4+((-9466843764)*z.x5+(30078187760*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
