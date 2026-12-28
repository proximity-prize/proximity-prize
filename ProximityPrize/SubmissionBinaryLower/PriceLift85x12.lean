import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x24
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x49
import ProximityPrize.SubmissionBinaryLower.PriceRate74x41
import ProximityPrize.SubmissionBinaryLower.PriceRate74x12
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem kmN (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUd z:=by
 have h:=pay ⟨100000000,95826,-100000000,26620503,23475323,-48083478,-8237241,47913,100000000,100000000,0,100000000,-19821861,100000000,1261262,0,229521⟩ (924608) ⟨by decide,by decide,by decide,rate74_1373⟩
 change 29427267067904+((-200000000)*z.cr+(169907140*z.db+((-169140532)*z.dt+(100191652*z.du+((-200000000)*z.joint+((-1849216)*z.mix+((-459042)*z.sr+((-26620503)*z.x10+((-16474482)*z.x14+(49216310*z.x15+((-46950646)*z.x17+((-71940898)*z.x18+((-73442368)*z.x19+((-95826)*z.x20+((-200000000)*z.x4+((-191652)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kmO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 2048 d C E->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUe z:=by
 have h:=pay ⟨100000000,76485105,-100000000,29138607,23672076,-52514821,-14107345,100000000,100000000,100000000,0,100000000,-19560842,100000000,4926035,0,0⟩ (0) (76492427) ⟨by decide,by decide,by decide,rate74_1374⟩
 change 35323829891072+((-200000000)*z.cr+(192113270*z.db+((-169627806)*z.dt+(105621366*z.du+((-200000000)*z.joint+((-29138607)*z.x10+((-28214690)*z.x14+(57685490*z.x15+((-47344152)*z.x17+((-66331813)*z.x18+((-96383319)*z.x19+((-200000000)*z.x20+((-152984854)*z.x23+((-200000000)*z.x4+((-152970210)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kmQ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUf z:=by
 have h:=pay ⟨100000000,411908,-100000000,22848385,27254592,-50000000,-14664320,51488,100000000,100000000,0,100000000,-13391162,0,1445321,0,945101⟩ (0) ⟨by decide,by decide,by decide,rate74_1375⟩
 change 29424225128448+((-200000000)*z.cr+(175231364*z.db+((-174407548)*z.dt+(100205954*z.du+((-200000000)*z.joint+((-1890202)*z.sr+((-22848385)*z.x10+((-29328640)*z.x14+(45490816*z.x15+((-54509184)*z.x17+(28055482*z.x18+((-173546298)*z.x19+((-102976)*z.x20+((-200000000)*z.x4+((-823816)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kn1 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 2048 d C E->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUg z:=by
 have h:=pay ⟨100000000,72053461,-100000000,27564252,22802610,-50000000,-14286597,183431,100000000,100000000,0,100000000,-17342831,100000000,5117458,0,0⟩ (0) (75776766) ⟨by decide,by decide,by decide,rate74_1376⟩
 change 0xf1774509000+((-100000000)*z.cr+(92217711*z.db+((-90750263)*z.dt+(50366862*z.du+((-100000000)*z.joint+((-13782126)*z.x10+((-14286597)*z.x14+(27197390*z.x15+((-22802610)*z.x17+((-34185286)*z.x18+((-43012104)*z.x19+((-183431)*z.x20+((-75776766)*z.x23+((-100000000)*z.x4+((-72053461)*z.x5+(100000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kn6 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 2048 d C E->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUh z:=by
 have h:=pay ⟨100000000,97265644,-100000000,50097187,18113928,-67560719,-35587941,9755955,100000000,100000000,0,100000000,-8408576,2759230,0,1357364,951201⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1378⟩
 change 46133691809792+((-200000000)*z.cr+(307792486*z.db+((-162103566)*z.dt+(136422230*z.du+((-200000000)*z.joint+((-1902402)*z.sr+((-50097187)*z.x10+((-71175882)*z.x14+(98893582*z.x15+((-36227856)*z.x17+(41237287*z.x18+((-275252307)*z.x19+((-19511910)*z.x20+((-200000000)*z.x23+((-200000000)*z.x4+((-194531288)*z.x5+(200000000*z.x6+((-2714728)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kn7 (z:Site74) (pay:_P2 .aux 256 z) (ha:z.x20=z.x8-z.x27):xUi z:=by
 have h:=pay ⟨100000000,34915,-100000000,26692474,24285153,-49057288,-7491409,48008,100000000,100000000,0,100000000,-21474114,6088259,1239949,4311,258689⟩ (979795) ⟨by decide,by decide,by decide,rate74_1455⟩
 change 0xdcfe7838d00+((-100000000)*z.cr+(85161510*z.db+((-81251002)*z.dt+(50977627*z.du+((-100000000)*z.joint+((-979795)*z.mix+((-258689)*z.sr+((-13346237)*z.x10+((-7491409)*z.x14+(24772135*z.x15+((-24285153)*z.x17+(11438632*z.x18+((-85268055)*z.x19+((-48008)*z.x20+((-100000000)*z.x4+((-34915)*z.x5+(100000000*z.x6+((-4311)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kn8 (z:Site74) (pay:_P2 .aux 256 z) (ha:z.x20=z.x8-z.x27):xUj z:=by
 have h:=pay ⟨100000000,63898815,-100000000,25786847,24669049,-50439614,-6477383,407,100000000,99983718,0,100000000,-22380783,6038298,1348107,0,264563⟩ (990101) ⟨by decide,by decide,by decide,rate74_1452⟩
 change 30260670502400+((-200000000)*z.cr+(165440252*z.db+((-161793084)*z.dt+(100911792*z.du+((-199967436)*z.joint+((-1980202)*z.mix+((-529126)*z.sr+((-25786847)*z.x10+((-12954766)*z.x14+(51541130*z.x15+((-49338098)*z.x17+(22819868*z.x18+((-175240226)*z.x19+((-814)*z.x20+((-200000000)*z.x4+((-127797630)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kn9 (z:Site74) (pay:_P2 .aux 256 z) (ha:z.x20=z.x8-z.x27):xUk z:=by
 have h:=pay ⟨100000000,38381,-100000000,26786289,24288376,-48963715,-7620322,52774,11196822,100000000,0,100000000,-21372650,6091262,1236190,4738,259661⟩ (976829) ⟨by decide,by decide,by decide,rate74_1456⟩
 change 30401967537152+((-22393644)*z.cr+(170962552*z.db+((-162365232)*z.dt+(102149330*z.du+((-200000000)*z.joint+((-1953658)*z.mix+((-519322)*z.sr+((-26786289)*z.x10+((-15240644)*z.x14+(49350678*z.x15+((-48576752)*z.x17+(22901710*z.x18+((-170179818)*z.x19+((-105548)*z.x20+((-200000000)*z.x4+((-76762)*z.x5+(200000000*z.x6+((-9476)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kna (z:Site74) (pay:_P3 .aux 256 z):xUl z:=by
 have h:=pay ⟨100000000,100000000,-100000000,28382715,25756411,-46747830,-13125571,0,6535581,100000000,0,100000000,-22680564,1208159,6024288,0,0⟩ (53534) (92207170) ⟨by decide,by decide,by decide,rate74_1460⟩
 change 37548538249216+((-13071162)*z.cr+(191294824*z.db+((-158181816)*z.dt+(108278252*z.du+((-200000000)*z.joint+((-107068)*z.mix+((-28382715)*z.x10+((-26251142)*z.x14+(41982838*z.x15+((-51512822)*z.x17+(34597976*z.x18+((-170076474)*z.x19+((-184414340)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knb (z:Site74) (pay:_P3 .aux 256 z):xUm z:=by
 have h:=pay ⟨100000000,53737669,-100000000,27897515,25735129,-47145779,-12903057,0,6265113,0,0,100000000,-22536483,860758,6069856,0,0⟩ (13722) (94419092) ⟨by decide,by decide,by decide,rate74_1462⟩
 change 37164158861312+((-12530226)*z.cr+(188866432*z.db+((-159805280)*z.dt+(107265288*z.du+((-27444)*z.mix+((-27897515)*z.x10+((-25806114)*z.x14+(42821300*z.x15+((-51470258)*z.x17+(34578782*z.x18+((-171691640)*z.x19+((-188838184)*z.x23+((-200000000)*z.x4+((-107475338)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knc (z:Site74) (pay:_P2 .psi 256 z) (ha:z.x20=z.x8-z.x27):xUn z:=by
 have h:=pay ⟨100000000,25914,-100000000,22853531,27522225,-49650158,-14312936,116614,100000000,100000000,0,100000000,-14266383,17207038,1341832,0,921681⟩ (139525) ⟨by decide,by decide,by decide,rate74_1173⟩
 change 29968275017728+((-200000000)*z.cr+(175084446*z.db+((-172078398)*z.dt+(100751512*z.du+((-200000000)*z.joint+((-279050)*z.mix+((-1843362)*z.sr+((-22853531)*z.x10+((-28625872)*z.x14+(44255866*z.x15+((-55044450)*z.x17+(11372281*z.x18+((-154928463)*z.x19+((-233228)*z.x20+((-200000000)*z.x4+((-51828)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knd (z:Site74) (pay:_P2 .psi 256 z) (ha:z.x20=z.x8-z.x27):xUo z:=by
 have h:=pay ⟨100000000,30862,-99166719,22783537,27247325,-50000000,-14172841,138880,1138895,100000000,0,100000000,-14176900,27688,1368163,0,903656⟩ (141517) ⟨by decide,by decide,by decide,rate74_1172⟩
 change 29727558518272+((-2277790)*z.cr+(173974480*z.db+((-173727584)*z.dt+(100061724*z.du+((-200000000)*z.joint+((-283034)*z.mix+((-1807312)*z.sr+((-22783537)*z.x10+((-28345682)*z.x14+(45505350*z.x15+((-54494650)*z.x17+(28322053*z.x18+((-173827403)*z.x19+((-277760)*z.x20+((-200000000)*z.x4+((-61724)*z.x5+(198333438*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kne (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xUp z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(K5Z (P:=256) (by decide))⟩
 change 4602585788928+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knf (z:Site74) (pay:_P3 .psi 256 z):xUq z:=by
 have h:=pay ⟨100000000,100000000,-100000000,27197022,22855169,-50000000,-10828396,0,1918576,-100000000,0,100000000,-18815500,0,2553618,24410,837018⟩ (234068) (27442633) ⟨by decide,by decide,by decide,uDDe⟩
 change 0xe22cab71200+((-1918576)*z.cr+(88077609*z.db+((-87868845)*z.dt+(50052191*z.du+(100000000*z.joint+((-234068)*z.mix+((-837018)*z.sr+((-13598511)*z.x10+((-10828396)*z.x14+(27144831*z.x15+((-22855169)*z.x17+(14821948*z.x18+((-91966779)*z.x19+((-27442633)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-24410)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kng (z:Site74) (pay:_P3 .psi 256 z):xUr z:=by
 have h:=pay ⟨100000000,100000000,-100000000,27394101,24374613,-51646735,-12940244,0,6943889,100000000,0,100000000,-21681642,109436,5596328,0,43795⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1176⟩
 change 36306544054272+((-13887778)*z.cr+(184206118*z.db+((-170056406)*z.dt+(103537428*z.du+((-200000000)*z.joint+((-87590)*z.sr+((-27394101)*z.x10+((-25880488)*z.x14+(54544244*z.x15+((-48749226)*z.x17+(34512450*z.x18+((-192350164)*z.x19+((-200000000)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knh (z:Site74) (pay:_P3 .psi 256 z):xUs z:=by
 have h:=pay ⟨44965747,100000000,-100000000,27610423,24336093,100000000,-13572409,0,100000000,100000000,0,100000000,-21439938,120437,5604232,0,23487⟩ (3302) (100000000) ⟨by decide,by decide,by decide,rate74_1177⟩
 change 36715976134656+((-200000000)*z.cr+(186258696*z.db+((-170686568)*z.dt+(103893032*z.du+((-200000000)*z.joint+((-6604)*z.mix+((-46974)*z.sr+((-27610423)*z.x10+((-27144818)*z.x14+((-248672186)*z.x15+((-48672186)*z.x17+(34891910*z.x18+(413780276*z.x19+((-200000000)*z.x23+((-89931494)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kni (z:Site74) (pay:_P2 .skip 256 z) (ha:z.x20=z.x8-z.x27):xUt z:=by
 have h:=pay ⟨100000000,65497052,-100000000,22357872,27648803,-50000000,-18120664,3337,3284598,0,0,100000000,-10215953,6225,0,1485197,646712⟩ (0) ⟨by decide,by decide,by decide,uBC4⟩
 change 0xd830f480000+((-3284598)*z.cr+(90485211*z.db+((-90458511)*z.dt+(50006675*z.du+((-646712)*z.sr+((-11178936)*z.x10+((-18120664)*z.x14+(22351197*z.x15+((-27648803)*z.x17+(14165196*z.x18+((-86516393)*z.x19+((-3337)*z.x20+((-100000000)*z.x4+((-65497052)*z.x5+(100000000*z.x6+((-1485197)*z.xr))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):xUu z:=by
 have h:=pay ⟨100000000,36184,-100000000,23174892,26861292,-49963816,-18417269,0,100000000,100000000,0,100000000,-9943235,35774,57701,1375368,656887⟩ (0) ⟨by decide,by decide,by decide,rate74_1196⟩
 change 0xd85faa16500+((-100000000)*z.cr+(91628345*z.db+((-91483609)*z.dt+(50036184*z.du+((-100000000)*z.joint+((-656887)*z.sr+((-11587446)*z.x10+((-18417269)*z.x14+(23102524*z.x15+((-26861292)*z.x17+(14162365*z.x18+((-87228705)*z.x19+((-100000000)*z.x4+((-36184)*z.x5+(100000000*z.x6+((-1375368)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knk (z:Site74) (pay:_P2 .skip 256 z) (ha:z.x20=z.x8-z.x27):xUv z:=by
 have h:=pay ⟨100000000,42538,-100000000,23282919,26759618,-50000000,-18516540,21269,3451219,100000000,0,100000000,-9808633,42065,53890,1368815,652163⟩ (0) ⟨by decide,by decide,by decide,rate74_1197⟩
 change 29701124195328+((-6902438)*z.cr+(183683992*z.db+((-183343696)*z.dt+(100085074*z.du+((-200000000)*z.joint+((-1304326)*z.sr+((-23282919)*z.x10+((-37033080)*z.x14+(46480764*z.x15+((-53519236)*z.x17+(28283108*z.x18+((-174763872)*z.x19+((-42538)*z.x20+((-200000000)*z.x4+((-85076)*z.x5+(200000000*z.x6+((-2737630)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knl (z:Site74) (pay:_P2 .skip 256 z) (ha:z.x20=z.x8-z.x27):xUw z:=by
 have h:=pay ⟨100000000,63328202,-100000000,22648254,27357051,-50000000,-17936558,2653,3495270,100000000,0,100000000,-10595648,4374,75785,1407233,679840⟩ (0) ⟨by decide,by decide,by decide,rate74_1192⟩
 change 0xd9af0980900+((-3495270)*z.cr+(90590117*z.db+((-90568897)*z.dt+(50005305*z.du+((-100000000)*z.joint+((-679840)*z.sr+((-11324127)*z.x10+((-17936558)*z.x14+(22642949*z.x15+((-27357051)*z.x17+(14263916*z.x18+((-86906865)*z.x19+((-2653)*z.x20+((-100000000)*z.x4+((-63328202)*z.x5+(100000000*z.x6+((-1407233)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knm (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 256 d C E->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUx z:=by
 have h:=pay ⟨100000000,48996605,-100000000,39309422,11022353,-50000000,-31299334,10725997,17248915,0,0,100000000,-2292227,1428489,0,1760264,0⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1200⟩
 change 17611652333568+((-17248915)*z.cr+(120940531*z.db+((-119613431)*z.dt+(50331775*z.du+((-19654711)*z.x10+((-31299334)*z.x14+(38977647*z.x15+((-11022353)*z.x17+(16081536*z.x18+((-105059183)*z.x19+((-10725997)*z.x20+((-100000000)*z.x23+((-100000000)*z.x4+((-48996605)*z.x5+(100000000*z.x6+((-1760264)*z.xr))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knn (z:Site74) (pay:_P3 .aux 32 z):xUy z:=by
 have h:=pay ⟨100000000,100000000,-100000000,52774460,45505301,-88362446,-26583052,0,7452197,-100000000,0,100000000,-29748614,2833518,8370471,573659,181061⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1002⟩
 change 29534284358880+((-7452197)*z.cr+(177637273*z.db+(15481771*z.dt+(98279761*z.du+(100000000*z.joint+((-181061)*z.sr+((-26387230)*z.x10+((-26583052)*z.x14+(42857145*z.x15+((-45505301)*z.x17+(26749074*z.x18+((-157968665)*z.x19+((-100000000)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-573659)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kno (z:Site74) (pay:_P3 .aux 32 z):xUz z:=by
 have h:=pay ⟨100000000,100000000,-100000000,43928491,36739910,-74653255,-25027078,0,11346246,100000000,0,100000000,-27463615,12406886,7642442,0,132265⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1004⟩
 change 55040970019456+((-22692492)*z.cr+(299247940*z.db+((-53900732)*z.dt+(161336802*z.du+((-200000000)*z.joint+((-264530)*z.sr+((-43928491)*z.x10+((-50054156)*z.x14+(75826690*z.x15+((-73479820)*z.x17+(40083807*z.x18+((-265217007)*z.x19+((-200000000)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUA z:=by
 have h:=pay ⟨100000000,63799692,-100000000,22651849,27389046,-50000000,-13083962,20448,-10769,-622021,0,100000000,-14225337,40256,1517502,0,559626⟩ (581126) ⟨by decide,by decide,by decide,rate74_46⟩
 change 28635972628352+(21538*z.cr+(171553412*z.db+((-171226252)*z.dt+(100081790*z.du+(1244042*z.joint+((-1162252)*z.mix+((-1119252)*z.sr+((-22651849)*z.x10+((-26167924)*z.x14+(45221908*z.x15+((-54778092)*z.x17+(27269043*z.x18+((-172490951)*z.x19+((-40896)*z.x20+((-200000000)*z.x4+((-127599384)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kmL (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xUB z:=by
 have h:=pay ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,K9J⟩
 change 8993069296576+((-432056)*z.cr+(53595794*z.db+((-19931059754)*z.dt+(30634010*z.du+((-21124892)*z.joint+((-513782)*z.sr+((-7130991)*z.x10+((-8699802)*z.x14+(14260784*z.x15+((-16372028)*z.x17+(8576410*z.x18+((-53470006)*z.x19+((-70532546)*z.x4+((-5266522)*z.x5+(61265622*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knq (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):xUC z:=by
 have h:=pay ⟨100000000,100000000,-100000000,45826934,45826934,-91185533,-23230188,0,3420146,-100000000,0,100000000,-29903536,0,8529638,0,0⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1005⟩
 change 27857646836928+((-3420146)*z.cr+(160710990*z.db+(5904482*z.dt+(91653868*z.du+(100000000*z.joint+((-22913467)*z.x10+((-23230188)*z.x14+(45358599*z.x15+((-45826934)*z.x17+(26566862*z.x18+((-163110994)*z.x19+((-100000000)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUD z:=by
 have h:=pay ⟨100000000,67311919,-100000000,25100193,25100193,-50000000,-14330761,3005778,6943601,100000000,0,100000000,-18287097,197254,5022641,0,0⟩ (0) (50452816) ⟨by decide,by decide,by decide,rate74_1535⟩
 change 34202624519232+((-13887202)*z.cr+(179262680*z.db+((-177659592)*z.dt+(100400772*z.du+((-200000000)*z.joint+((-25100193)*z.x10+((-28661522)*z.x14+(49799614*z.x15+((-50200386)*z.x17+(32420604*z.x18+((-182220218)*z.x19+((-6011556)*z.x20+((-100905632)*z.x23+((-200000000)*z.x4+((-134623838)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kns (z:Site74) (pay:_P3 .skip 32 z) (ha:z.x20=z.x8-z.x27):xUE z:=by
 have h:=pay ⟨100000000,74723473,-100000000,42741891,11057596,-53663791,-32231397,10688672,21016008,100000000,0,100000000,-5977319,115084,126650,0,743554⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1016⟩
 change 40064750694016+((-42032016)*z.cr+(257545550*z.db+((-227149654)*z.dt+(107598974*z.du+((-200000000)*z.joint+((-1487108)*z.sr+((-42741891)*z.x10+((-64462794)*z.x14+(85212390*z.x15+((-22115192)*z.x17+(38093632*z.x18+((-230633604)*z.x19+((-21377344)*z.x20+((-200000000)*z.x23+((-200000000)*z.x4+((-149446946)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knt (z:Site74) (pay:_P3 .skip 32 z) (ha:z.x20=z.x8-z.x27):xUF z:=by
 have h:=pay ⟨100000000,100000000,-100000000,63819641,36742669,-100000000,-35618049,95277229,2889780,-100000000,0,100000000,-18419371,2096643,983947,2096643,1472716⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1017⟩
 change 56662404686528+((-5779560)*z.cr+(400000000*z.db+(4498480*z.dt+(201124620*z.du+(200000000*z.joint+((-2945432)*z.sr+((-63819641)*z.x10+((-71236098)*z.x14+(126514662*z.x15+((-73485338)*z.x17+(51940777*z.x18+((-378455439)*z.x19+((-190554458)*z.x20+((-200000000)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-4193286)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUG z:=by
 have h:=pay ⟨100000000,68844247,-100000000,25636827,24376631,-50000000,-6309460,6729,11190581,0,0,100000000,-22164739,5815435,1337110,32805,267369⟩ (967562) ⟨by decide,by decide,by decide,uBC9⟩
 change 29858730891264+((-22381162)*z.cr+(163919490*z.db+((-163811826)*z.dt+(100026916*z.du+((-1935124)*z.mix+((-534738)*z.sr+((-25636827)*z.x10+((-12618920)*z.x14+(51246738*z.x15+((-48753262)*z.x17+(22658764*z.x18+((-173905502)*z.x19+((-13458)*z.x20+((-200000000)*z.x4+((-137688494)*z.x5+(200000000*z.x6+((-65610)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knv (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):xUH z:=by
 have h:=pay ⟨100000000,63355148,-100000000,25616375,24410234,-49973391,-6727792,0,100000000,100000000,0,100000000,-21812690,5839867,1342994,0,274042⟩ (958231) ⟨by decide,by decide,by decide,rate74_1242⟩
 change 29928239679488+((-200000000)*z.cr+(164741552*z.db+((-164528680)*z.dt+(100053218*z.du+((-200000000)*z.joint+((-1916462)*z.mix+((-548084)*z.sr+((-25616375)*z.x10+((-13455584)*z.x14+(51126314*z.x15+((-48820468)*z.x17+(22700615*z.x18+((-173773711)*z.x19+((-200000000)*z.x4+((-126710296)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kmK (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xUI z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(K5Z (P:=512) (by decide))⟩
 change 4602693641216+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knw (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 512 d C E->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):xUJ z:=by
 have h:=pay ⟨100000000,70212122,-100000000,25538738,24587794,-50000000,-12083743,0,100000000,100000000,0,100000000,-21152638,23381,5762653,0,0⟩ (0) (87899800) ⟨by decide,by decide,by decide,rate74_1244⟩
 change 0xfd9dcc4ba00+((-100000000)*z.cr+(87749013*z.db+((-87242885)*z.dt+(50126532*z.du+((-100000000)*z.joint+((-12769369)*z.x10+((-12083743)*z.x14+(25412206*z.x15+((-24587794)*z.x17+(16606500*z.x18+((-92018706)*z.x19+((-87899800)*z.x23+((-100000000)*z.x4+((-70212122)*z.x5+(100000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knx (z:Site74) (pay:_P2 .psi 512 z) (ha:z.x20=z.x8-z.x27):xUK z:=by
 have h:=pay ⟨100000000,66496656,-100000000,22066091,27982002,-50044886,-13525754,1603,861031,-2026831,0,100000000,-14840617,2529,1431234,7933,1013416⟩ (0) ⟨by decide,by decide,by decide,uBDA⟩
 change 29745761421312+((-1722062)*z.cr+(171279876*z.db+((-170895132)*z.dt+(100096186*z.du+(4053662*z.joint+((-2026832)*z.sr+((-22066091)*z.x10+((-27051508)*z.x14+(44125768*z.x15+((-55964004)*z.x17+(28363842*z.x18+((-172579382)*z.x19+((-3206)*z.x20+((-200000000)*z.x4+((-132993312)*z.x5+(200000000*z.x6+((-15866)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kny (z:Site74) (pay:_P2 .psi 512 z) (ha:z.x20=z.x8-z.x27):xUL z:=by
 have h:=pay ⟨100000000,63321451,-99996819,21996781,28003219,-49999894,-13552615,53,100000000,100000000,0,100000000,-14941136,84,1468964,409,1007223⟩ (0) ⟨by decide,by decide,by decide,rate74_1245⟩
 change 29879367667712+((-200000000)*z.cr+(171098792*z.db+((-171098792)*z.dt+(100000000*z.du+((-200000000)*z.joint+((-2014446)*z.sr+((-21996781)*z.x10+((-27105230)*z.x14+(43993350*z.x15+((-56006438)*z.x17+(28493667*z.x18+((-172486805)*z.x19+((-106)*z.x20+((-200000000)*z.x4+((-126642902)*z.x5+(199993638*z.x6+((-818)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knz (z:Site74) (pay:_P3 .psi 512 z):xUM z:=by
 have h:=pay ⟨100000000,76379433,-100000000,27363116,24038203,-45777803,-11914268,0,100000000,100000000,0,100000000,-22233676,5138169,5623515,0,0⟩ (96734) (85849008) ⟨by decide,by decide,by decide,rate74_1246⟩
 change 35812473007104+((-200000000)*z.cr+(181357406*z.db+((-170146854)*z.dt+(102802638*z.du+((-200000000)*z.joint+((-193468)*z.mix+((-27363116)*z.x10+((-23828536)*z.x14+(43479200*z.x15+((-48076406)*z.x17+(29009775*z.x18+((-164044581)*z.x19+((-171698016)*z.x23+((-200000000)*z.x4+((-152758866)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knA (z:Site74) (pay:_P3 .psi 512 z):xUN z:=by
 have h:=pay ⟨100000000,100000000,-100000000,27449721,24146302,-51489622,-11810384,0,5513601,-100000000,0,100000000,-22219420,5852085,5794259,0,0⟩ (0) (88880628) ⟨by decide,by decide,by decide,rate74_1247⟩
 change 35688769080320+((-11027202)*z.cr+(181712256*z.db+((-168944072)*z.dt+(103192046*z.du+(200000000*z.joint+((-27449721)*z.x10+((-23620768)*z.x14+(54686640*z.x15+((-48292604)*z.x17+(28177719*z.x18+((-185843603)*z.x19+((-177761256)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knB (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUO z:=by
 have h:=pay ⟨100000000,65498458,-100000000,22425252,27582607,-50000000,-17979715,3930,3298159,19420886,0,100000000,-10413234,0,54464,1425748,665430⟩ (0) ⟨by decide,by decide,by decide,uBDB⟩
 change 29772220661760+((-6596318)*z.cr+(180825652*z.db+((-180762780)*z.dt+(100015718*z.du+((-38841772)*z.joint+((-1330860)*z.sr+((-22425252)*z.x10+((-35959430)*z.x14+(44834786*z.x15+((-55165214)*z.x17+(28392949*z.x18+((-173227735)*z.x19+((-7860)*z.x20+((-200000000)*z.x4+((-130996916)*z.x5+(200000000*z.x6+((-2851496)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knC (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 512 d C E->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUP z:=by
 have h:=pay ⟨100000000,49204691,-100000000,38031531,12262859,-50000000,-26205043,28291215,14626655,-100000000,0,100000000,-7413694,1620108,1313345,1178058,141739⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1286⟩
 change 35253145633792+((-29253310)*z.cr+(229061928*z.db+((-226706808)*z.dt+(100588780*z.du+(200000000*z.joint+((-283478)*z.sr+((-38031531)*z.x10+((-52410086)*z.x14+(75474282*z.x15+((-24525718)*z.x17+(31998629*z.x18+((-207472911)*z.x19+((-56582430)*z.x20+((-200000000)*z.x23+((-200000000)*z.x4+((-98409382)*z.x5+(200000000*z.x6+((-2356116)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUQ z:=by
 have h:=pay ⟨100000000,8461502,-100000000,26350760,24414749,-50738169,-8156010,568001,11776122,94178177,0,100000000,-21030888,6229921,1046246,0,232366⟩ (1010981) ⟨by decide,by decide,by decide,rate74_1069⟩
 change 30604814676736+((-23552244)*z.cr+(170544558*z.db+((-164420486)*z.dt+(101531018*z.du+((-188356354)*z.joint+((-2021962)*z.mix+((-464732)*z.sr+((-26350760)*z.x10+((-16312020)*z.x14+(52646840*z.x15+((-48829498)*z.x17+(22956977*z.x18+((-177080155)*z.x19+((-1136002)*z.x20+((-200000000)*z.x4+((-16923004)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):xUR z:=by
 have h:=pay ⟨100000000,65944854,-100000000,26796862,23575818,-50359370,-7779527,0,9269054,55947613,0,100000000,-21142479,5051796,1334018,615701,192124⟩ (828656) ⟨by decide,by decide,by decide,uDFa⟩
 change 0xdca89c6c080+((-9269054)*z.cr+(84949069*z.db+((-83458349)*z.dt+(50372680*z.du+((-55947613)*z.joint+((-828656)*z.mix+((-192124)*z.sr+((-13398431)*z.x10+((-7779527)*z.x14+(26783552*z.x15+((-23575818)*z.x17+(11935105*z.x18+((-89078027)*z.x19+((-100000000)*z.x4+((-65944854)*z.x5+(100000000*z.x6+((-615701)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knF (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUS z:=by
 have h:=pay ⟨100000000,58708019,-100000000,30171697,27101857,-44285065,-16161002,649424,9419107,100000000,0,100000000,-21996220,1558619,6156061,0,140947⟩ (0) (90549988) ⟨by decide,by decide,by decide,rate74_1072⟩
 change 40011535191680+((-18838214)*z.cr+(207212506*z.db+((-149024074)*z.dt+(114547108*z.du+((-200000000)*z.joint+((-281894)*z.sr+((-30171697)*z.x10+((-32322004)*z.x14+(34366416*z.x15+((-54203714)*z.x17+(36598603*z.x18+((-159535149)*z.x19+((-1298848)*z.x20+((-181099976)*z.x23+((-200000000)*z.x4+((-117416038)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUT z:=by
 have h:=pay ⟨100000000,6488116,-100000000,23024153,27134127,-50143383,-15126752,1581428,2143082,96976404,0,100000000,-13672903,0,1130021,3377,956935⟩ (93966) ⟨by decide,by decide,by decide,rate74_1057⟩
 change 30198771683968+((-4286164)*z.cr+(176618370*z.db+((-175352130)*z.dt+(100316560*z.du+((-193952808)*z.joint+((-187932)*z.mix+((-1913870)*z.sr+((-23024153)*z.x10+((-30253504)*z.x14+(46018512*z.x15+((-54268254)*z.x17+(28799655*z.x18+((-175104933)*z.x19+((-3162856)*z.x20+((-200000000)*z.x4+((-12976232)*z.x5+(200000000*z.x6+((-6754)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knH (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):xUU z:=by
 have h:=pay ⟨100000000,83578555,-100000000,30608732,28301834,-58700905,-16300051,0,9685644,100000000,0,100000000,-23555654,0,5997329,44804,0⟩ (220903) (94464092) ⟨by decide,by decide,by decide,rate74_1059⟩
 change 41792503384192+((-19371288)*z.cr+(211638698*z.db+((-140354170)*z.dt+(117821132*z.du+((-200000000)*z.joint+((-441806)*z.mix+((-30608732)*z.x10+((-32600102)*z.x14+(60798142*z.x15+((-56603668)*z.x17+(39855705*z.x18+((-218055657)*z.x19+((-188928184)*z.x23+((-200000000)*z.x4+((-167157110)*z.x5+(200000000*z.x6+((-89608)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xUV z:=by
 have h:=pay ⟨100000000,2711368,-100000000,23161397,26853085,-49710355,-18569535,1335476,4066406,99695873,0,100000000,-10139259,14022,11452,739738,889397⟩ (0) ⟨by decide,by decide,by decide,rate74_1084⟩
 change 30103353843200+((-8132812)*z.cr+(183490828*z.db+((-183374972)*z.dt+(100028964*z.du+((-199391746)*z.joint+((-1778794)*z.sr+((-23161397)*z.x10+((-37139070)*z.x14+(45714540*z.x15+((-53706170)*z.x17+(28694772*z.x18+((-173830022)*z.x19+((-2670952)*z.x20+((-200000000)*z.x4+((-5422736)*z.x5+(200000000*z.x6+((-1479476)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knJ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):xUW z:=by
 have h:=pay ⟨100000000,49255786,-100000000,39371454,11155372,-50000000,-35558763,12596815,20154734,100000000,0,100000000,1398612,510102,0,586694,209967⟩ (0) (100000000) ⟨by decide,by decide,by decide,rate74_1087⟩
 change 35819514494976+((-40309468)*z.cr+(250914086*z.db+((-246699478)*z.dt+(101053652*z.du+((-200000000)*z.joint+((-419934)*z.sr+((-39371454)*z.x10+((-71117526)*z.x14+(77689256*z.x15+((-22310744)*z.x17+(33650049*z.x18+((-211339305)*z.x19+((-25193630)*z.x20+((-200000000)*z.x23+((-200000000)*z.x4+((-98511572)*z.x5+(200000000*z.x6+((-1173388)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knK (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d->0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xUX z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(K5W (P:=1024) (by decide))⟩
 change 0x5d676ad94800+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knL (z:Site74) (pay:_P4 .p 1024 z) (ha:z.x20=z.x8-z.x27):xUY z:=by
 have h:=pay ⟨100000000,56972031,-100000000,18755509,33221097,-51975381,-14224473,100000000,4702145,-100000000,0,100000000,-18754382,0,4688632,0,0⟩ (65822648) (by decide) (by decide) (by decide) rate74_1347
 change 34590438178816+((-9404290)*z.cr+(169913176*z.db+((-154100328)*z.dt+(103953212*z.du+(200000000*z.joint+((-18755509)*z.x10+((-28448946)*z.x14+(37508568*z.x15+((-66442194)*z.x17+(32978855*z.x18+((-174438185)*z.x19+((-200000000)*z.x20+((-131645296)*z.x23+((-200000000)*z.x4+((-113944062)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knM (z:Site74) (pay:_P4 .p 1024 z) (ha:z.x20=z.x8-z.x27):xUZ z:=by
 have h:=pay ⟨100000000,60550034,-100000000,18647351,31568283,-50214443,-13558942,100000000,100000000,100000000,0,100000000,-18646256,0,4661600,0,0⟩ (66124732) (by decide) (by decide) (by decide) rate74_1348
 change 33779144654848+((-200000000)*z.cr+(164843854*z.db+((-163118782)*z.dt+(100431268*z.du+((-200000000)*z.joint+((-18647351)*z.x10+((-27117884)*z.x14+(37292320*z.x15+((-63136566)*z.x17+(32205198*z.x18+((-169926404)*z.x19+((-200000000)*z.x20+((-132249464)*z.x23+((-200000000)*z.x4+((-121100068)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knN (z:Site74) (pay:_P1 .p 128 z):xVa z:=by
 have h:=pay ⟨100000000,159059,-100000000,25712359,25401055,-50516942,-18449130,0,100000000,100000000,0,100000000,-10604941,39445,151126,1274451,1069279⟩ ⟨by decide,by decide,by decide,rate74_1135⟩
 change 30465440241152+((-200000000)*z.cr+(190549806*z.db+((-181642494)*z.dt+(102226828*z.du+((-200000000)*z.joint+((-2138558)*z.sr+((-25712359)*z.x10+((-36898260)*z.x14+(50231774*z.x15+((-50802110)*z.x17+(29014626*z.x18+((-180280284)*z.x19+((-200000000)*z.x4+((-318118)*z.x5+(200000000*z.x6+((-2548902)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knO (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):xVb z:=by
 have h:=pay ⟨100000000,164815,-100000000,25752384,25401318,-50535647,-18471044,-41204,3477250,100000000,0,100000000,-10600032,40872,152200,1279241,1066788⟩ ⟨by decide,by decide,by decide,rate74_1136⟩
 change 0xddcb8494400+((-3477250)*z.cr+(95377130*z.db+((-90762322)*z.dt+(51153702*z.du+((-100000000)*z.joint+((-1066788)*z.sr+((-12876192)*z.x10+((-18471044)*z.x14+(25134329*z.x15+((-25401318)*z.x17+(14515102*z.x18+((-90185078)*z.x19+(41204*z.x20+((-100000000)*z.x4+((-164815)*z.x5+(100000000*z.x6+((-1279241)*z.xr)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h+(51153702:ℚ)*hz
theorem knP (z:Site74) (pay:_P1 .p 128 z):xVc z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(K5W (P:=128) (by decide))⟩
 change 0x5d670a672900+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knQ (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 128 d E->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):xAK z:=by
 have h:=pay ⟨100000000,100000000,-100000000,29457010,21755925,-51169616,-13739901,0,5608808,100000000,0,100000000,-18679898,56692097,2881768,1117006,676954⟩ (51286854) (by decide) (by decide) (by decide) rate74_1138
 change 0xf7594b47400+((-5608808)*z.cr+(94409846*z.db+((-89558106)*z.dt+(51212935*z.du+((-100000000)*z.joint+((-676954)*z.sr+((-14728505)*z.x10+((-13739901)*z.x14+(29413691*z.x15+((-21755925)*z.x17+((-12136149)*z.x18+((-68447158)*z.x19+((-51286854)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-1117006)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem knR (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xVd z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(K5W (P:=2048) (by decide))⟩
 change 0x5d67d9129000+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem knS (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 2048 d E->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):xVe z:=by
 have h:=pay ⟨100000000,74080946,-100000000,35958406,26365407,-56234399,-16834887,0,100000000,-100000000,0,100000000,-23289236,111366,6089881,0,111591⟩ (97331151) (by decide) (by decide) (by decide) rate74_1382
 change 42098136551424+((-200000000)*z.cr+(230234212*z.db+((-131643708)*z.dt+(124647626*z.du+(200000000*z.joint+((-223182)*z.sr+((-35958406)*z.x10+((-33669774)*z.x14+(59737984*z.x15+((-52730814)*z.x17+(40012757*z.x18+((-212219539)*z.x19+((-194662302)*z.x23+((-200000000)*z.x4+((-148161892)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
