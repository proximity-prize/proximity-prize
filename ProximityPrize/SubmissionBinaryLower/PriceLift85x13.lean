import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x41
import ProximityPrize.SubmissionBinaryLower.PriceRate74x48
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x44
import ProximityPrize.SubmissionBinaryLower.PriceRate74x19
import ProximityPrize.SubmissionBinaryLower.PriceRate74x49
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseP32x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteP64x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem kMp (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):xVf z:=by
 have h:=pay ⟨100000000,65766768,-100000000,24787271,25443272,-50222310,-16042821,107038,2194995,-8234,0,100000000,-12406401,3356467,543210,944681,1241487⟩ ⟨by decide,by decide,by decide,uBC7⟩
 change 29831449531392+((-4389990)*z.cr+(182121270*z.db+((-180276926)*z.dt+(100461086*z.du+(16468*z.joint+((-2482974)*z.sr+((-24787271)*z.x10+((-32085642)*z.x14+(49558076*z.x15+((-50886544)*z.x17+(25092755*z.x18+((-175095451)*z.x19+((-214076)*z.x20+((-200000000)*z.x4+((-131533536)*z.x5+(200000000*z.x6+((-1889362)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMq (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xVg z:=by
 have h:=pay ⟨100000000,20872,-100000000,24945480,25638922,-49436469,-17229639,0,100000000,100000000,0,100000000,-11489886,0,371368,862733,1256907⟩ ⟨by decide,by decide,by decide,rate74_1209⟩
 change 30114794786816+((-200000000)*z.cr+(185519042*z.db+((-180843826)*z.dt+(101168804*z.du+((-200000000)*z.joint+((-2513814)*z.sr+((-24945480)*z.x10+((-34459278)*z.x14+(47595094*z.x15+((-51277844)*z.x17+(28719525*z.x18+((-175187557)*z.x19+((-200000000)*z.x4+((-41744)*z.x5+(200000000*z.x6+((-1725466)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMr (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 256 d E->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):xVh z:=by
 have h:=pay ⟨100000000,99873964,-100000000,31588365,24447035,-55819850,-14644447,2694375,6371848,-100000000,0,100000000,-21510429,193658,5068519,0,421609⟩ (85777033) (by decide) (by decide) (by decide) rate74_1213
 change 37913730338304+((-12743696)*z.cr+(204536424*z.db+((-156253224)*z.dt+(112070800*z.du+(200000000*z.joint+((-843218)*z.sr+((-31588365)*z.x10+((-29288894)*z.x14+(62745630*z.x15+((-48894070)*z.x17+(35961218*z.x18+((-210346548)*z.x19+((-5388750)*z.x20+((-171554066)*z.x23+((-200000000)*z.x4+((-199747928)*z.x5+(200000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMs (z:Site74) (pay:_P4 .p 256 z):xVi z:=by
 have h:=pay ⟨100000000,100000000,-100000000,32488824,24270017,-23198334,-16277000,0,100000000,100000000,0,100000000,-20693255,110291,4786988,0,498938⟩ (82567719) (by decide) (by decide) (by decide) rate74_1214
 change 19384286522368+((-100000000)*z.cr+(105524665*z.db+((-78489301)*z.dt+(56758841*z.du+((-100000000)*z.joint+((-498938)*z.sr+((-16244412)*z.x10+((-16277000)*z.x14+((-1071683)*z.x15+((-24270017)*z.x17+(18429982*z.x18+((-40556633)*z.x19+((-82567719)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kMt (z:Site74) (pay:_P4 .p 256 z):xVj z:=by
 have h:=pay ⟨100000000,100000000,-100000000,31657024,24495646,100000000,-15842730,0,100000000,100000000,0,100000000,-21380155,0,5030042,0,429736⟩ (89402707) (by decide) (by decide) (by decide) rate74_1215
 change 39033599243264+((-200000000)*z.cr+(207304848*z.db+((-158083488)*z.dt+(112305340*z.du+((-200000000)*z.joint+((-859472)*z.sr+((-31657024)*z.x10+((-31685460)*z.x14+((-248991292)*z.x15+((-48991292)*z.x17+(37222885*z.x18+(411768407*z.x19+((-178805414)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMu (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):xVk z:=by
 have h:=pay ⟨100000000,60384619,-91138695,23773239,22998477,-46721618,-15716271,10714372,4180812,100000000,0,100000000,-12044991,0,1057942,1290573,707016⟩ ⟨by decide,by decide,by decide,rate74_61⟩
 change 29109860771200+((-8361624)*z.cr+(172522452*z.db+((-198348724)*z.dt+(93543432*z.du+((-200000000)*z.joint+((-1414032)*z.sr+((-23773239)*z.x10+((-31432542)*z.x14+(47446282*z.x15+((-45996954)*z.x17+(27761262*z.x18+((-168650780)*z.x19+((-21428744)*z.x20+((-200000000)*z.x4+((-120769238)*z.x5+(182277390*z.x6+((-2581146)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMv (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xVl z:=by
 have h:=pay ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,Kc2⟩
 change 628191577014016+((-124638544)*z.cr+(3792219470*z.db+((-15747259362)*z.dt+(1896109754*z.du+((-34642184)*z.sr+((-439809118)*z.x10+((-786230934)*z.x14+((-689177852)*z.x15+((-1246752064)*z.x17+(576682381*z.x18+((-445078741)*z.x19+((-230260546)*z.x27+((-3040539292)*z.x4+((-2172929734)*z.x5+(2553885590*z.x6+(230260546*z.x8+((-51963276)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMw (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):xVm z:=by
 have h:=pay ⟨100000000,90643972,-100000000,39622122,34976835,-74230035,-25918132,184461,13713818,100000000,0,100000000,-23523491,50167637,6421679,16769,0⟩ (100000000) (by decide) (by decide) (by decide) rate74_1022
 change 25921855133152+((-13713818)*z.cr+(140139211*z.db+((-41743383)*z.dt+(74598957*z.du+((-100000000)*z.joint+((-19811061)*z.x10+((-25918132)*z.x14+(39253200*z.x15+((-34976835)*z.x17+((-363007)*z.x18+((-113120228)*z.x19+((-184461)*z.x20+((-100000000)*z.x23+((-100000000)*z.x4+((-90643972)*z.x5+(100000000*z.x6+((-16769)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kMx (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):xVn z:=by
 have h:=pay ⟨100000000,4069,-100000000,25034259,25372616,-50358050,-17607659,1293862,100000000,100000000,0,100000000,-10972817,100000000,287747,558735,1361231⟩ ⟨by decide,by decide,by decide,rate74_1293⟩
 change 29969095855104+((-200000000)*z.cr+(186097586*z.db+((-182842586)*z.dt+(100813750*z.du+((-200000000)*z.joint+((-2722462)*z.sr+((-25034259)*z.x10+((-35215318)*z.x14+(49970868*z.x15+((-50745232)*z.x17+((-71419524)*z.x18+((-79267444)*z.x19+((-2587724)*z.x20+((-200000000)*z.x4+((-8138)*z.x5+(200000000*z.x6+((-1117470)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMy (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xVo z:=by
 have h:=pay ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,(K5W (P:=512) (by decide))⟩
 change 0x5d6733bca400+((-18893500)*z.cr+(623801024*z.db+((-19298309100)*z.dt+(311900532*z.du+((-5612598)*z.sr+((-70963007)*z.x10+((-131029580)*z.x14+(45694104*z.x15+((-208919416)*z.x17+(97939382*z.x18+((-398247006)*z.x19+((-38944898)*z.x27+((-436661034)*z.x4+((-348431480)*z.x5+(499040684*z.x6+(38944898*z.x8+((-8409468)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMz (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 512 d E->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):xVp z:=by
 have h:=pay ⟨100000000,87847002,-100000000,33513290,25474398,-58490732,-15445097,6455,100000000,100000000,0,100000000,-24422861,100000000,5375659,0,491750⟩ (100000000) (by decide) (by decide) (by decide) rate74_1295
 change 20905044301312+((-100000000)*z.cr+(107946075*z.db+((-71995323)*z.dt+(58987688*z.du+((-100000000)*z.joint+((-491750)*z.sr+((-16756645)*z.x10+((-15445097)*z.x14+(33016334*z.x15+((-25474398)*z.x17+((-30066021)*z.x18+((-61441045)*z.x19+((-6455)*z.x20+((-100000000)*z.x23+((-100000000)*z.x4+((-87847002)*z.x5+(100000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kMA (z:Site74) (pay:_P1 .p 64 z) (ha:z.x20=z.x8-z.x27):xVq z:=by
 have h:=pay ⟨100000000,66363307,-100000000,23827585,26206548,-49317352,-15482704,19672211,2830843,99351484,0,100000000,-13554156,31332,1167561,179913,1421215⟩ ⟨by decide,by decide,by decide,uDFq⟩
 change 30447503959168+((-5661686)*z.cr+(178688844*z.db+((-178415780)*z.dt+(100068266*z.du+((-198702968)*z.joint+((-2842430)*z.sr+((-23827585)*z.x10+((-30965408)*z.x14+(46221608*z.x15+((-52413096)*z.x17+(29005528*z.x18+((-173861840)*z.x19+((-39344422)*z.x20+((-200000000)*z.x4+((-132726614)*z.x5+(200000000*z.x6+((-359826)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMB (z:Site74) (pay:_P1 .p 64 z) (ha:z.x20=z.x8-z.x27):xVr z:=by
 have h:=pay ⟨100000000,5812239,-100000000,24303362,25713548,-49661799,-18266292,3263344,3777525,99122263,0,100000000,-10392127,15523,143844,757749,1270895⟩ ⟨by decide,by decide,by decide,rate74_1091⟩
 change 0xdaa58247900+((-3777525)*z.cr+(92586564*z.db+((-92518924)*z.dt+(50016910*z.du+((-99122263)*z.joint+((-1270895)*z.sr+((-12151681)*z.x10+((-18266292)*z.x14+(23948251*z.x15+((-25713548)*z.x17+(14321448*z.x18+((-87931498)*z.x19+((-3263344)*z.x20+((-100000000)*z.x4+((-5812239)*z.x5+(100000000*z.x6+((-757749)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kMC (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):xVs z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,kVg⟩
 change 4546268448640+((-595210)*z.cr+(28470068*z.db+((-19966257268)*z.dt+(15553200*z.du+((-11637336)*z.joint+((-441608)*z.sr+((-3846751)*z.x10+((-5223366)*z.x14+(7692302*z.x15+((-7859698)*z.x17+(4335634*z.x18+((-27579936)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18817840*z.x6+((-153628)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMD (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0<=d.n->0<=d.p->0<=d.l->RulesSp73 .p 64 d E->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):xVt z:=by
 have h:=pay ⟨100000000,67849432,-100000000,27855034,22393249,-45034329,-15967188,2606978,9906938,100000000,0,100000000,-18100157,1737985,4035129,0,574042⟩ (100000000) (by decide) (by decide) (by decide) rate74_1093
 change 17861358423616+((-9906938)*z.cr+(94070505*z.db+((-93077373)*z.dt+(50248283*z.du+((-100000000)*z.joint+((-574042)*z.sr+((-13927517)*z.x10+((-15967188)*z.x14+(22641080*z.x15+((-22393249)*z.x17+(16164680*z.x18+((-83840089)*z.x19+((-2606978)*z.x20+((-100000000)*z.x23+((-100000000)*z.x4+((-67849432)*z.x5+(100000000*z.x6)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem kME (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d->0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):xVu z:=by
 have h:=pay ⟨100000000,100000000,-100000000,41285958,41195434,-82428086,-9182061,1771875,100000000,100000000,0,-3439803,-37563608,12107600,2158502,0,1975201⟩ ⟨by decide,by decide,by decide,rate74_1470⟩
 change 49020807229440+((-200000000)*z.cr+(265898822*z.db+(407711526*z.dt+(164962784*z.du+((-200000000)*z.joint+((-3950402)*z.sr+((-41285958)*z.x10+((-18364122)*z.x14+(82465304*z.x15+((-82390868)*z.x17+(34638069*z.x18+((-281959545)*z.x19+((-3543750)*z.x20+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem kMF (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):xVv z:=by
 have h:=pay ⟨98514564,75920989,-100000000,35518934,24561224,-59987931,-34431027,6602074,8828009,100000000,0,-13019696,92226,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_1149⟩⟩
 change 36006842597376+((-17656018)*z.cr+(260060238*z.db+(272659810*z.dt+(120160316*z.du+((-200000000)*z.joint+((-35518934)*z.x10+((-68862054)*z.x14+(70853414*z.x15+((-49122448)*z.x17+(34338801*z.x18+((-225168077)*z.x19+((-13204148)*z.x20+((-197029128)*z.x4+((-151841978)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
