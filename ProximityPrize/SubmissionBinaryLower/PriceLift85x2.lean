import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem uCIk (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F456 z:=by
 have h:=pay ⟨100000000,62094167,-100000000,45795518,39079658,-84761384,-16298649,0,6356848,-5498372,0,100000000,-28601835,5384580,1940443,1683161,638099⟩ (783638) ⟨by decide,by decide,by decide,uDDZ⟩
 change 23540816002480+((-6356848)*z.cr+(146969343*z.db+((-7468639)*z.dt+(84875176*z.du+(5498372*z.joint+((-783638)*z.mix+((-638099)*z.sr+((-22897759)*z.x10+((-16298649)*z.x14+(45681726*z.x15+((-39079658)*z.x17+(19757952*z.x18+((-150201062)*z.x19+((-100000000)*z.x4+((-62094167)*z.x5+(100000000*z.x6+((-1683161)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F457 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,19579712,58823709,-38576477,-24422255,0,7352799,0,1425517,100000000,-22188473,0,108432,2997045,1418393⟩ (0) ⟨by decide,by decide,by decide,uDDb⟩
 change 24437473120256+((-1425517)*z.back+((-7352799)*z.cr+(122405388*z.db+((-8791704)*z.dt+(78403421*z.du+((-1418393)*z.sr+((-9789856)*z.x10+((-24422255)*z.x14+((-20247232)*z.x15+((-58823709)*z.x17+(23305364*z.x18+((-41634609)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-2997045)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfe (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F458 z:=by
 have h:=pay ⟨100000000,58156551,-100000000,7809884,68345888,-49755537,2974408,0,21654295,-1,2609226,3928601,-49676022,0,3381673,0,1218676⟩ ⟨by decide,by decide,by decide,uDDl⟩
 change 24485961509120+((-2609226)*z.back+((-21654295)*z.cr+(80991248*z.db+(215774638*z.dt+(76155772*z.du+(z.joint+((-1218676)*z.sr+((-3904942)*z.x10+(2974408*z.x14+((-18590351)*z.x15+((-68345888)*z.x17+(23350807*z.x18+((-54515993)*z.x19+((-100000000)*z.x4+((-58156551)*z.x5+(100000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIl (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=by
 have h:=pay ⟨90249074,82105056,-95804925,19675076,58163586,-77835350,-14899985,0,3368318,100000000,1812613,-18481751,-31840321,0,2986327,0,666658⟩ (1672202) (972922) ⟨by decide,by decide,by decide,uDCi⟩
 change 24505572677056+((-972922)*z.JB+((-1812613)*z.back+((-1812613)*z.boost+((-3368318)*z.cr+(112413723*z.db+(235904427*z.dt+(77838662*z.du+((-100000000)*z.joint+((-1672202)*z.mix+((-666658)*z.sr+((-9837538)*z.x10+((-14899985)*z.x14+(19671764*z.x15+((-58163586)*z.x17+(23370153*z.x18+((-120877267)*z.x19+((-90249074)*z.x4+((-82105056)*z.x5+(95804925*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwU (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F460 z:=by
 have h:=pay ⟨100000000,22155040,-49574790,11240806,27269310,-38446794,-280739,0,100000000,100000000,1344810,2011020,-23134504,3724912,1917347,2630826,535628⟩ ⟨by decide,by decide,by decide,uDEP⟩
 change 24554625207296+((-2689620)*z.back+((-200000000)*z.cr+(100063322*z.db+(199973526*z.dt+(77020232*z.du+((-200000000)*z.joint+((-1071256)*z.sr+((-11240806)*z.x10+((-561478)*z.x14+(22354968*z.x15+((-54538620)*z.x17+(19690331*z.x18+((-118938887)*z.x19+((-200000000)*z.x4+((-44310080)*z.x5+(99149580*z.x6+((-5261652)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwV (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F461 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,3536076,71984647,-75436423,3493926,0,21573300,100000000,3321598,4650237,-50557610,0,3483605,174180,1245505⟩ ⟨by decide,by decide,by decide,uDFm⟩
 change 24675147707712+((-3321598)*z.back+((-21573300)*z.cr+(75562873*z.db+(217219545*z.dt+(75520723*z.du+((-100000000)*z.joint+((-1245505)*z.sr+((-1768038)*z.x10+(3493926*z.x14+(3451776*z.x15+((-71984647)*z.x17+(23531842*z.x18+((-102420041)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-174180)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAff (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F462 z:=by
 have h:=pay ⟨100000000,92878313,-100000000,15762912,63777387,100000000,-16649770,0,5504806,-79540299,2373896,3520520,-31733609,9847383,1828959,1444399,3372603⟩ ⟨by decide,by decide,by decide,uDC2⟩
 change 25367059115904+((-2373896)*z.back+((-5504806)*z.cr+(111952981*z.db+(199167175*z.dt+(79540299*z.du+(79540299*z.joint+((-3372603)*z.sr+((-7881456)*z.x10+((-16649770)*z.x14+((-163777387)*z.x15+((-63777387)*z.x17+(19267998*z.x18+(244509389*z.x19+((-100000000)*z.x4+((-92878313)*z.x5+(100000000*z.x6+((-1444399)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfg (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F463 z:=by
 have h:=pay ⟨75226451,72100982,-100000000,44219726,46915135,-75528543,-27881255,0,1964740,-15606319,0,100000000,-20739263,0,1112071,1250640,2285185⟩ ⟨by decide,by decide,by decide,uDFW⟩
 change 25491171934320+((-1964740)*z.cr+(163235842*z.db+(1303602*z.dt+(91134861*z.du+(15606319*z.joint+((-2285185)*z.sr+((-22109863)*z.x10+((-27881255)*z.x14+(28613408*z.x15+((-46915135)*z.x17+(24310259*z.x18+((-128452210)*z.x19+((-75226451)*z.x4+((-72100982)*z.x5+(100000000*z.x6+((-1250640)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F464 z:=by
 have h:=pay ⟨100000000,0,-100000000,49167612,38239121,2530997,-50092072,13630357,12607075,-51042941,740316,-19853607,1188782,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDO⟩⟩
 change 25639408107520+((-740316)*z.back+((-12607075)*z.cr+(186666417*z.db+(202667729*z.dt+(87406733*z.du+(51042941*z.joint+((-24583806)*z.x10+((-50092072)*z.x14+((-40770118)*z.x15+((-38239121)*z.x17+(24451645*z.x18+(18849470*z.x19+(13630357*z.x27+((-100000000)*z.x4+(100000000*z.x6+((-13630357)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uATo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F465 z:=by
 have h:=pay ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ (157589) ⟨by decide,by decide,by decide,uB7u⟩
 change 25729142732896+((-1117124)*z.cr+(146846976*z.db+(180569920*z.dt+(87968000*z.du+((-315178)*z.mix+((-1130510)*z.sr+((-17961592)*z.x10+((-22955792)*z.x14+(35923184*z.x15+((-52044816)*z.x17+(24537169*z.x18+((-148428353)*z.x19+((-112423104)*z.x4+((-112423104)*z.x5+(106441280*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F466 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,20388320,63097618,-83465763,-16032849,0,2068809,-1970623,1569807,100000000,-33241781,0,3286557,0,1684620⟩ (853305) ⟨by decide,by decide,by decide,uDDx⟩
 change 25834938572032+((-1569807)*z.back+((-2068809)*z.cr+(119907107*z.db+(14036645*z.dt+(83485938*z.du+(1970623*z.joint+((-853305)*z.mix+((-1684620)*z.sr+((-10194160)*z.x10+((-16032849)*z.x14+(20368145*z.x15+((-63097618)*z.x17+(24637315*z.x18+((-128471223)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwX (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F467 z:=by
 have h:=pay ⟨34078148,51390662,-34746608,8977641,31956161,-40874249,-9784514,0,100000000,100000000,1114969,100000000,-14984285,413453,610685,1219784,1509659⟩ ⟨by decide,by decide,by decide,uDEr⟩
 change 25972593521664+((-2229938)*z.back+((-200000000)*z.cr+(119391914*z.db+((-191921498)*z.dt+(81867604*z.du+((-200000000)*z.joint+((-3019318)*z.sr+((-8977641)*z.x10+((-19569028)*z.x14+(17836176*z.x15+((-63912322)*z.x17+(24355346*z.x18+((-123940020)*z.x19+((-68156296)*z.x4+((-102781324)*z.x5+(69493216*z.x6+((-2439568)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F468 z:=by
 have h:=pay ⟨100000000,55441781,-87441830,19787537,23947554,-43720915,-15875362,4313252,100000000,100000000,0,100000000,-9034958,0,67129,1285750,559642⟩ (0) ⟨by decide,by decide,by decide,uBDC⟩
 change 26120432444416+((-200000000)*z.cr+(158795980*z.db+((-208915252)*z.dt+(87470182*z.du+((-200000000)*z.joint+((-1119284)*z.sr+((-19787537)*z.x10+((-31750724)*z.x14+(39546722*z.x15+((-47895108)*z.x17+(24910320*z.x18+((-151898872)*z.x19+((-8626504)*z.x20+((-200000000)*z.x4+((-110883562)*z.x5+(174883660*z.x6+((-2571500)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F469 z:=by
 have h:=pay ⟨100000000,55441781,-87441830,19787537,23947554,-43720915,-15875362,4313252,100000000,100000000,0,100000000,-9034958,0,67129,1285750,559642⟩ (0) ⟨by decide,by decide,by decide,uBDC⟩
 change 26120432444416+((-200000000)*z.cr+(158795980*z.db+((-208915252)*z.dt+(87470182*z.du+((-200000000)*z.joint+((-1119284)*z.sr+((-19787537)*z.x10+((-31750724)*z.x14+(39546722*z.x15+((-47895108)*z.x17+(24910320*z.x18+((-151898872)*z.x19+(8626504*z.x27+((-200000000)*z.x4+((-110883562)*z.x5+(174883660*z.x6+((-8626504)*z.x8+((-2571500)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIp (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F470 z:=by
 have h:=pay ⟨100000000,93265201,-100000000,49486812,37560828,-84859058,-50413707,11574580,13829515,100000000,0,100000000,99481,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBC0⟩⟩
 change 26379144921088+((-13829515)*z.cr+(186948159*z.db+((-38757599)*z.dt+(87047640*z.du+((-100000000)*z.joint+((-24743406)*z.x10+((-50413707)*z.x14+(47298230*z.x15+((-37560828)*z.x17+(25157113*z.x18+((-157314401)*z.x19+((-11574580)*z.x20+((-100000000)*z.x4+((-93265201)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIq (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F471 z:=by
 have h:=pay ⟨100000000,93265201,-100000000,49486812,37560828,-84859058,-50413707,11574580,13829515,100000000,0,100000000,99481,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBC0⟩⟩
 change 26379144921088+((-13829515)*z.cr+(186948159*z.db+((-38757599)*z.dt+(87047640*z.du+((-100000000)*z.joint+((-24743406)*z.x10+((-50413707)*z.x14+(47298230*z.x15+((-37560828)*z.x17+(25157113*z.x18+((-157314401)*z.x19+(11574580*z.x27+((-100000000)*z.x4+((-93265201)*z.x5+(100000000*z.x6+((-11574580)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwY (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F472 z:=by
 have h:=pay ⟨100000000,87465163,-100000000,33581856,52013523,-85548359,-51101197,2355609,16476313,-18,2110486,-1799831,149829,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDM⟩⟩
 change 26713190825984+((-2110486)*z.back+((-16476313)*z.cr+(170278432*z.db+(175702746*z.dt+(85595379*z.du+(18*z.joint+((-16790928)*z.x10+((-51101197)*z.x14+(33534836*z.x15+((-52013523)*z.x17+(25475684*z.x18+((-144558879)*z.x19+(2355609*z.x27+((-100000000)*z.x4+((-87465163)*z.x5+(100000000*z.x6+((-2355609)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfh (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F473 z:=by
 have h:=pay ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩
 change 27017687859200+((-1562330)*z.back+((-17161766)*z.cr+(175650736*z.db+((-231938144)*z.dt+(85928148*z.du+((-200000000)*z.joint+((-19090096)*z.x10+((-51542396)*z.x14+(30550324*z.x15+((-47747956)*z.x17+(25766075*z.x18+((-134614679)*z.x19+((-115895158)*z.x4+((-7609374)*z.x5+(171835802*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwZ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F474 z:=by
 have h:=pay ⟨100000000,91803283,-100000000,23254928,59867554,82281789,-6897549,-420346,16757321,0,1961617,3660517,-44687403,0,4189634,0,954162⟩ ⟨by decide,by decide,by decide,uDFC⟩
 change 27045505382464+((-1961617)*z.back+((-16757321)*z.cr+(113274959*z.db+(211053243*z.dt+(82702136*z.du+((-954162)*z.sr+((-11627464)*z.x10+((-6897549)*z.x14+((-142149343)*z.x15+((-59867554)*z.x17+(25792476*z.x18+(198638656*z.x19+((-420346)*z.x27+((-100000000)*z.x4+((-91803283)*z.x5+(100000000*z.x6+(420346*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F475 z:=by
 have h:=pay ⟨100000000,57695968,-90911266,20084534,25428766,-45509455,-12367858,4488623,100000000,100000000,0,100000000,-13559669,3032,1346607,11546,908134⟩ (0) ⟨by decide,by decide,by decide,uDD8⟩
 change 27188361477120+((-200000000)*z.cr+(155931384*z.db+((-191824984)*z.dt+(91026600*z.du+((-200000000)*z.joint+((-1816268)*z.sr+((-20084534)*z.x10+((-24735716)*z.x14+(40161378*z.x15+((-50857532)*z.x17+(25924495*z.x18+((-157104783)*z.x19+((-8977246)*z.x20+((-200000000)*z.x4+((-115391936)*z.x5+(181822532*z.x6+((-23092)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIs (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F476 z:=by
 have h:=pay ⟨100000000,4697416,-91443938,22213619,23545688,-45104283,-16024688,7547871,3071100,100000000,0,100000000,-10193917,16429,461695,326843,1261917⟩ ⟨by decide,by decide,by decide,uBDX⟩
 change 27492259053440+((-6142200)*z.cr+(167995228*z.db+((-201920772)*z.dt+(91518614*z.du+((-200000000)*z.joint+((-2523834)*z.sr+((-22213619)*z.x10+((-32049376)*z.x14+(43117190*z.x15+((-47091376)*z.x17+(26202176*z.x18+((-159527932)*z.x19+((-15095742)*z.x20+((-200000000)*z.x4+((-9394832)*z.x5+(182887876*z.x6+((-653686)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIt (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F477 z:=by
 have h:=pay ⟨100000000,4697416,-91443938,22213619,23545688,-45104283,-16024688,7547871,3071100,100000000,0,100000000,-10193917,16429,461695,326843,1261917⟩ ⟨by decide,by decide,by decide,uBDX⟩
 change 27492259053440+((-6142200)*z.cr+(167995228*z.db+((-201920772)*z.dt+(91518614*z.du+((-200000000)*z.joint+((-2523834)*z.sr+((-22213619)*z.x10+((-32049376)*z.x14+(43117190*z.x15+((-47091376)*z.x17+(26202176*z.x18+((-159527932)*z.x19+(15095742*z.x27+((-200000000)*z.x4+((-9394832)*z.x5+(182887876*z.x6+((-15095742)*z.x8+((-653686)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIu (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F478 z:=by
 have h:=pay ⟨100000000,59180678,-92752444,23004024,23680485,-46647515,-15121788,4604130,100000000,100000000,0,100000000,-11495079,100000000,500669,961614,1103984⟩ ⟨by decide,by decide,by decide,uDES⟩
 change 27910320616448+((-200000000)*z.cr+(169620642*z.db+((-196144570)*z.dt+(93369018*z.du+((-200000000)*z.joint+((-2207968)*z.sr+((-23004024)*z.x10+((-30243576)*z.x14+(45934060*z.x15+((-47360970)*z.x17+((-73383133)*z.x18+((-65845957)*z.x19+((-9208260)*z.x20+((-200000000)*z.x4+((-118361356)*z.x5+(185504888*z.x6+((-1923228)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIv (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F479 z:=by
 have h:=pay ⟨100000000,50694371,-100000000,10257534,39762095,70301269,-18761143,-10160449,2097337,-100000000,0,100000000,-8117670,0,1150435,5313,136296⟩ ⟨by decide,by decide,by decide,uDDg⟩
 change 28184772731648+((-4194674)*z.cr+(158076612*z.db+((-157919580)*z.dt+(100039258*z.du+(200000000*z.joint+((-272592)*z.sr+((-10257534)*z.x10+((-37522286)*z.x14+((-220126728)*z.x15+((-79524190)*z.x17+(26878813*z.x18+(333850453*z.x19+(20320898*z.x20+((-200000000)*z.x4+((-101388742)*z.x5+(200000000*z.x6+((-10626)*z.xr)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100039258:ℚ)*hz
theorem uCIw (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F480 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 change 28623038085184+((-25222512)*z.cr+(165101428*z.db+((-163808292)*z.dt+(100323284*z.du+((-2150474)*z.sr+((-26621254)*z.x10+((-11535636)*z.x14+(53230962*z.x15+((-47080776)*z.x17+(20810901*z.x18+((-174353601)*z.x19+((-80820)*z.x20+((-200000000)*z.x4+((-16315594)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfi (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F481 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 change 28623038085184+((-25222512)*z.cr+(165101428*z.db+((-163808292)*z.dt+(100323284*z.du+((-2150474)*z.sr+((-26621254)*z.x10+((-11535636)*z.x14+(53230962*z.x15+((-47080776)*z.x17+(20810901*z.x18+((-174353601)*z.x19+(80820*z.x27+((-200000000)*z.x4+((-16315594)*z.x5+(200000000*z.x6+((-80820)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfj (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F482 z:=by
 have h:=pay ⟨100000000,808701,-100000000,-11973302,100000000,-61008879,-12782004,51312436,12170354,-960,10774954,-89789658,-42038779,404351,2234383,4654300,3998426⟩ ⟨by decide,by decide,by decide,uDFY⟩
 change 28741950177760+((-10774954)*z.back+((-12170354)*z.cr+(88835400*z.db+(442850708*z.dt+(88026698*z.du+(960*z.joint+((-3998426)*z.sr+(5986651*z.x10+((-12782004)*z.x14+((-38991121)*z.x15+((-100000000)*z.x17+(27208216*z.x18+((-49225974)*z.x19+(51312436*z.x27+((-100000000)*z.x4+((-808701)*z.x5+(100000000*z.x6+((-51312436)*z.x8+((-4654300)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIx (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F483 z:=by
 have h:=pay ⟨100000000,21846,-100000000,23853532,26168314,-49956308,-9141669,8301160,8146985,-16667858,0,100000000,-18528310,0,1291168,0,467301⟩ ⟨by decide,by decide,by decide,uBC1⟩
 change 29014406438912+((-16293970)*z.cr+(166034094*z.db+((-165859326)*z.dt+(100043692*z.du+(33335716*z.joint+((-934602)*z.sr+((-23853532)*z.x10+((-18283338)*z.x14+(47575988*z.x15+((-52336628)*z.x17+(27669979*z.x18+((-175158583)*z.x19+((-16602320)*z.x20+((-200000000)*z.x4+((-43692)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F484 z:=by
 have h:=pay ⟨100000000,21846,-100000000,23853532,26168314,-49956308,-9141669,8301160,8146985,-16667858,0,100000000,-18528310,0,1291168,0,467301⟩ ⟨by decide,by decide,by decide,uBC1⟩
 change 29014406438912+((-16293970)*z.cr+(166034094*z.db+((-165859326)*z.dt+(100043692*z.du+(33335716*z.joint+((-934602)*z.sr+((-23853532)*z.x10+((-18283338)*z.x14+(47575988*z.x15+((-52336628)*z.x17+(27669979*z.x18+((-175158583)*z.x19+(16602320*z.x27+((-200000000)*z.x4+((-43692)*z.x5+(200000000*z.x6+((-16602320)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F485 z:=by
 have h:=pay ⟨62978071,105541,-100000000,21792847,28312694,-16166069,-14669782,0,882466,0,382066,472129,-13065934,103892,1687570,0,807280⟩ (0) ⟨by decide,by decide,by decide,uDFO⟩
 change 29083114144896+((-764132)*z.back+((-1764932)*z.cr+(173136340*z.db+(225819472*z.dt+(100211082*z.du+((-1614560)*z.sr+((-21792847)*z.x10+((-29339564)*z.x14+((-24293250)*z.x15+((-56625388)*z.x17+(27631824*z.x18+((-35670712)*z.x19+((-125956142)*z.x4+((-211082)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F486 z:=by
 have h:=pay ⟨100000000,45051453,-100000000,23872828,26488182,34361528,-18415374,-4151829,2302113,-81120034,0,100000000,-9351081,698868,170655,1565982,544314⟩ (0) ⟨by decide,by decide,by decide,uDC8⟩
 change 29115282005760+((-4604226)*z.cr+(185298424*z.db+((-182410344)*z.dt+(100722020*z.du+(162240068*z.joint+((-1088628)*z.sr+((-23872828)*z.x10+((-36830748)*z.x14+((-121699420)*z.x15+((-52976364)*z.x17+(27067587*z.x18+(163354889*z.x19+(8303658*z.x20+((-200000000)*z.x4+((-90102906)*z.x5+(200000000*z.x6+((-3131964)*z.xr)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100722020:ℚ)*hz
theorem uCI1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F487 z:=by
 have h:=pay ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ (0) ⟨by decide,by decide,by decide,uBDJ⟩
 change 29295751204864+((-1573420)*z.cr+(175770862*z.db+((-174841190)*z.dt+(100232418*z.du+(61715440*z.joint+((-1870608)*z.sr+((-22950753)*z.x10+((-29636938)*z.x14+(45669088*z.x15+((-54330912)*z.x17+((-72067035)*z.x18+((-73602053)*z.x19+((-116210)*z.x20+((-200000000)*z.x4+((-929674)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F488 z:=by
 have h:=pay ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ (0) ⟨by decide,by decide,by decide,uBDJ⟩
 change 29295751204864+((-1573420)*z.cr+(175770862*z.db+((-174841190)*z.dt+(100232418*z.du+(61715440*z.joint+((-1870608)*z.sr+((-22950753)*z.x10+((-29636938)*z.x14+(45669088*z.x15+((-54330912)*z.x17+((-72067035)*z.x18+((-73602053)*z.x19+(116210*z.x27+((-200000000)*z.x4+((-929674)*z.x5+(200000000*z.x6+((-116210)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI3 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .f 32 d E -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F489 z:=by
 have h:=pay ⟨100000000,65149749,-100000000,23336015,26681877,-49803192,-7934164,1566094,7362618,-5420266,0,100000000,-20020703,0,2047866,11021,400341⟩ (7765851) (by decide) (by decide) (by decide) uDFb
 change 29312933682816+((-14725236)*z.cr+(162576142*z.db+((-162433006)*z.dt+(100035784*z.du+(10840532*z.joint+((-800682)*z.sr+((-23336015)*z.x10+((-15868328)*z.x14+(46242630*z.x15+((-53363754)*z.x17+(27954867*z.x18+((-173803881)*z.x19+((-3132188)*z.x20+((-15531702)*z.x23+((-200000000)*z.x4+((-130299498)*z.x5+(200000000*z.x6+((-22042)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F490 z:=by
 have h:=pay ⟨100000000,155621,-100000000,27344753,22810868,-46887587,-10096735,10600369,3639274,-18660645,0,100000000,-17926739,100000000,1747633,1022301,365622⟩ (353081) ⟨by decide,by decide,by decide,uBDK⟩
 change 29391900577792+((-7278548)*z.cr+(175194218*z.db+((-173949250)*z.dt+(100311242*z.du+(37321290*z.joint+((-706162)*z.mix+((-731244)*z.sr+((-27344753)*z.x10+((-20193470)*z.x14+(48153438*z.x15+((-45621736)*z.x17+((-71976526)*z.x18+((-69952086)*z.x19+((-21200738)*z.x20+((-200000000)*z.x4+((-311242)*z.x5+(200000000*z.x6+((-2044602)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F491 z:=by
 have h:=pay ⟨100000000,155621,-100000000,27344753,22810868,-46887587,-10096735,10600369,3639274,-18660645,0,100000000,-17926739,100000000,1747633,1022301,365622⟩ (353081) ⟨by decide,by decide,by decide,uBDK⟩
 change 29391900577792+((-7278548)*z.cr+(175194218*z.db+((-173949250)*z.dt+(100311242*z.du+(37321290*z.joint+((-706162)*z.mix+((-731244)*z.sr+((-27344753)*z.x10+((-20193470)*z.x14+(48153438*z.x15+((-45621736)*z.x17+((-71976526)*z.x18+((-69952086)*z.x19+(21200738*z.x27+((-200000000)*z.x4+((-311242)*z.x5+(200000000*z.x6+((-21200738)*z.x8+((-2044602)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI6 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F492 z:=by
 have h:=pay ⟨94498754,2633691,-100000000,27272493,22859191,-50000000,-7128005,100000000,13976890,-42423676,0,100000000,-20974010,9794378,1135576,21497,1128099⟩ ⟨by decide,by decide,by decide,uDE4⟩
 change 29471749799936+((-27953780)*z.cr+(169064364*z.db+((-168010892)*z.dt+(100263368*z.du+(84847352*z.joint+((-2256198)*z.sr+((-27272493)*z.x10+((-14256010)*z.x14+(54281618*z.x15+((-45718382)*z.x17+(18307637*z.x18+((-172589255)*z.x19+((-200000000)*z.x20+((-188997508)*z.x4+((-5267382)*z.x5+(200000000*z.x6+((-42994)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwa (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F493 z:=by
 have h:=pay ⟨100000000,85231226,-100000000,14503278,79140419,-93609635,1790674,0,24585123,-28057121,2856521,22527988,-58045554,0,4185489,0,1401116⟩ ⟨by decide,by decide,by decide,uDDY⟩
 change 29494294268032+((-2856521)*z.back+((-24585123)*z.cr+(106356301*z.db+(223162511*z.dt+(93643697*z.du+(28057121*z.joint+((-1401116)*z.sr+((-7251639)*z.x10+(1790674*z.x14+(14469216*z.x15+((-79140419)*z.x17+(28127440*z.x18+((-136206291)*z.x19+((-100000000)*z.x4+((-85231226)*z.x5+(100000000*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCI7 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .a 32 d E -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F494 z:=by
 have h:=pay ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136) (by decide) (by decide) (by decide) uDFV
 change 29520783076160+((-2031914)*z.cr+(173245150*z.db+((-172407270)*z.dt+(100209470*z.du+(200000000*z.joint+((-27117085)*z.x10+((-18801510)*z.x14+(54024700*z.x15+((-45975300)*z.x17+(27245696*z.x18+((-181270396)*z.x19+((-6807778)*z.x20+((-97394272)*z.x23+((-200000000)*z.x4+((-130760898)*z.x5+(200000000*z.x6+((-1821040)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI8 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F495 z:=by
 have h:=pay ⟨100000000,53857816,-100000000,30540275,19734766,-19119861,-28428803,-2019476,6686945,-13,0,100000000,275042,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEt⟩⟩
 change 29521358094336+((-13373890)*z.cr+(218488238*z.db+((-216287910)*z.dt+(100550082*z.du+(26*z.joint+((-30540275)*z.x10+((-56857606)*z.x14+((-1229810)*z.x15+((-39469532)*z.x17+(28153761*z.x18+((-65163673)*z.x19+(4038952*z.x20+((-200000000)*z.x4+((-107715632)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100550082:ℚ)*hz
theorem uAwb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F496 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,22156000,27868332,-50000000,-13922255,0,844992,-100000000,0,100000000,-14255028,0,1393978,15444,994378⟩ (0) ⟨by decide,by decide,by decide,uDEV⟩
 change 29548877565952+((-1689984)*z.cr+(172205174*z.db+((-172010518)*z.dt+(100048664*z.du+(200000000*z.joint+((-1988756)*z.sr+((-22156000)*z.x10+((-27844510)*z.x14+(44263336*z.x15+((-55736664)*z.x17+(28177283*z.x18+((-172440619)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-30888)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI9 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F497 z:=by
 have h:=pay ⟨100000000,20891,-100000000,23906523,26114367,-49958218,-9571593,9836095,8057002,68468899,0,100000000,-18624176,0,1298960,0,468502⟩ ⟨by decide,by decide,by decide,uBC3⟩
 change 29565739208704+((-16114004)*z.cr+(166998012*z.db+((-166830892)*z.dt+(100041780*z.du+((-136937798)*z.joint+((-937004)*z.sr+((-23906523)*z.x10+((-19143186)*z.x14+(47687702*z.x15+((-52228734)*z.x17+(28195769*z.x18+((-175799907)*z.x19+((-19672190)*z.x20+((-200000000)*z.x4+((-41782)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJA (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F498 z:=by
 have h:=pay ⟨100000000,20891,-100000000,23906523,26114367,-49958218,-9571593,9836095,8057002,68468899,0,100000000,-18624176,0,1298960,0,468502⟩ ⟨by decide,by decide,by decide,uBC3⟩
 change 29565739208704+((-16114004)*z.cr+(166998012*z.db+((-166830892)*z.dt+(100041780*z.du+((-136937798)*z.joint+((-937004)*z.sr+((-23906523)*z.x10+((-19143186)*z.x14+(47687702*z.x15+((-52228734)*z.x17+(28195769*z.x18+((-175799907)*z.x19+(19672190*z.x27+((-200000000)*z.x4+((-41782)*z.x5+(200000000*z.x6+((-19672190)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfk (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F499 z:=by
 have h:=pay ⟨100000000,66947749,-100000000,24931691,25090412,-50000000,-16360983,0,2268370,-100000000,0,100000000,-11865791,0,476440,988766,1187725⟩ ⟨by decide,by decide,by decide,uDEb⟩
 change 29598893522944+((-4536740)*z.cr+(182629554*z.db+((-182452730)*z.dt+(100044206*z.du+(200000000*z.joint+((-2375450)*z.sr+((-24931691)*z.x10+((-32721966)*z.x14+(49819176*z.x15+((-50180824)*z.x17+(28226774*z.x18+((-178045950)*z.x19+((-200000000)*z.x4+((-133895498)*z.x5+(200000000*z.x6+((-1977532)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwc (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F500 z:=by
 have h:=pay ⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩ ⟨by decide,by decide,by decide,uDEM⟩
 change 29601800041472+((-16476322)*z.cr+(164575264*z.db+((-164431440)*z.dt+(100035956*z.du+(33718892*z.joint+((-951308)*z.sr+((-23039903)*z.x10+((-18459502)*z.x14+(12360912*z.x15+((-53956150)*z.x17+(28229190*z.x18+((-106907164)*z.x19+((-200000000)*z.x4+((-35956)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJB (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F501 z:=by
 have h:=pay ⟨100000000,50634902,-100000000,29973764,20293133,-8642174,-28504101,-1601569,9136082,0,0,100000000,266896,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDu⟩⟩
 change 29608855470080+((-18272164)*z.cr+(217489524*z.db+((-215354348)*z.dt+(100533794*z.du+((-29973764)*z.x10+((-57008202)*z.x14+((-23301918)*z.x15+((-40586266)*z.x17+(28237205*z.x18+((-22219635)*z.x19+(3203138*z.x20+((-200000000)*z.x4+((-101269804)*z.x5+(200000000*z.x6))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100533794:ℚ)*hz
theorem uCJC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F502 z:=by
 have h:=pay ⟨100000000,63746741,-100000000,22264995,27740021,-7025547,-14790704,-331,1415468,-13088291,0,100000000,-13485812,0,1141498,5999,221779⟩ (1158492) ⟨by decide,by decide,by decide,uDDA⟩
 change 29650112569152+((-2830936)*z.cr+(174121430*z.db+((-174081302)*z.dt+(100010032*z.du+(26176582*z.joint+((-2316984)*z.mix+((-443558)*z.sr+((-22264995)*z.x10+((-29581408)*z.x14+((-41428948)*z.x15+((-55480042)*z.x17+(28276516*z.x18+((-898662)*z.x19+(662*z.x20+((-200000000)*z.x4+((-127493482)*z.x5+(200000000*z.x6+((-11998)*z.xr))))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100010032:ℚ)*hz
theorem uCJD (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F503 z:=by
 have h:=pay ⟨100000000,27894,-100000000,23870035,26157858,-49944212,-10132178,7713320,7758138,99944212,0,100000000,-18151166,0,1305234,0,458902⟩ ⟨by decide,by decide,by decide,uDDf⟩
 change 29657569858048+((-15516276)*z.cr+(168060212*z.db+((-167837068)*z.dt+(100055786*z.du+((-199888424)*z.joint+((-917804)*z.sr+((-23870035)*z.x10+((-20264356)*z.x14+(47572708*z.x15+((-52315716)*z.x17+(28283344*z.x18+((-175744476)*z.x19+((-15426640)*z.x20+((-200000000)*z.x4+((-55788)*z.x5+(200000000*z.x6))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F504 z:=by
 have h:=pay ⟨100000000,9970,-100000000,22685518,27324452,-9839482,-17832317,0,3093512,-7370702,0,100000000,-10467176,9822,72632,1249836,723477⟩ (0) ⟨by decide,by decide,by decide,uDDd⟩
 change 29674206359552+((-6187024)*z.cr+(181055610*z.db+((-180975850)*z.dt+(100019940*z.du+(14741404*z.joint+((-1446954)*z.sr+((-22685518)*z.x10+((-35664634)*z.x14+((-34969940)*z.x15+((-54648904)*z.x17+(28289671*z.x18+((-12998695)*z.x19+((-200000000)*z.x4+((-19940)*z.x5+(200000000*z.x6+((-2499672)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJE (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F505 z:=by
 have h:=pay ⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩ ⟨by decide,by decide,by decide,uBC5⟩
 change 29705831771136+((-17193872)*z.cr+(163783086*z.db+((-163724934)*z.dt+(100014538*z.du+((-971310)*z.sr+((-23131731)*z.x10+((-17505086)*z.x14+((-20787410)*z.x15+((-53751076)*z.x17+(28329051*z.x18+((-40505307)*z.x19+((-16508194)*z.x20+((-200000000)*z.x4+((-10072494)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJF (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F506 z:=by
 have h:=pay ⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩ ⟨by decide,by decide,by decide,uBC5⟩
 change 29705831771136+((-17193872)*z.cr+(163783086*z.db+((-163724934)*z.dt+(100014538*z.du+((-971310)*z.sr+((-23131731)*z.x10+((-17505086)*z.x14+((-20787410)*z.x15+((-53751076)*z.x17+(28329051*z.x18+((-40505307)*z.x19+(16508194*z.x27+((-200000000)*z.x4+((-10072494)*z.x5+(200000000*z.x6+((-16508194)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F507 z:=by
 have h:=pay ⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩ (661304) ⟨by decide,by decide,by decide,uBDF⟩
 change 29713757517504+((-13992940)*z.cr+(170765158*z.db+((-170677382)*z.dt+(100021944*z.du+((-1322608)*z.mix+((-648522)*z.sr+((-27346407)*z.x10+((-16050400)*z.x14+((-14365002)*z.x15+((-45329130)*z.x17+(24303496*z.x18+((-40902622)*z.x19+((-224092)*z.x20+((-175037884)*z.x4+((-47525910)*z.x5+(200000000*z.x6+((-924842)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F508 z:=by
 have h:=pay ⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩ (661304) ⟨by decide,by decide,by decide,uBDF⟩
 change 29713757517504+((-13992940)*z.cr+(170765158*z.db+((-170677382)*z.dt+(100021944*z.du+((-1322608)*z.mix+((-648522)*z.sr+((-27346407)*z.x10+((-16050400)*z.x14+((-14365002)*z.x15+((-45329130)*z.x17+(24303496*z.x18+((-40902622)*z.x19+(224092*z.x27+((-175037884)*z.x4+((-47525910)*z.x5+(200000000*z.x6+((-224092)*z.x8+((-924842)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJI (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F509 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 change 29716882705920+((-16995284)*z.cr+(163200866*z.db+((-163169106)*z.dt+(100007940*z.du+((-955766)*z.sr+((-22886218)*z.x10+((-17420490)*z.x14+(45764496*z.x15+((-54235504)*z.x17+(28339581*z.x18+((-174104077)*z.x19+((-3970)*z.x20+((-200000000)*z.x4+((-130987684)*z.x5+(200000000*z.x6+((-75584)*z.xr))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F510 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 change 29716882705920+((-16995284)*z.cr+(163200866*z.db+((-163169106)*z.dt+(100007940*z.du+((-955766)*z.sr+((-22886218)*z.x10+((-17420490)*z.x14+(45764496*z.x15+((-54235504)*z.x17+(28339581*z.x18+((-174104077)*z.x19+(3970*z.x27+((-200000000)*z.x4+((-130987684)*z.x5+(200000000*z.x6+((-3970)*z.x8+((-75584)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
