import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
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
theorem uCIk (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F456 z:=by
 have h:=pay ⟨100000000,62094167,-100000000,45795518,39079658,-84761384,-16298649,0,6356848,-5498372,0,100000000,-28601835,5384580,1940443,1683161,638099⟩ (783638) ⟨by decide,by decide,by decide,uDDZ⟩
 change 23540816002480+((-6356848)*z.cr+(146969343*z.db+((-7468639)*z.dt+(84875176*z.du+(5498372*z.joint+((-783638)*z.mix+((-638099)*z.sr+((-22897759)*z.x10+((-16298649)*z.x14+(45681726*z.x15+((-39079658)*z.x17+(19757952*z.x18+((-150201062)*z.x19+((-100000000)*z.x4+((-62094167)*z.x5+(100000000*z.x6+((-1683161)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F457 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,19579712,58823709,-38576477,-24422255,0,7352799,0,1425517,100000000,-22188473,0,108432,2997045,1418393⟩ (0) ⟨by decide,by decide,by decide,uDDb⟩
 change 24437473120256+((-1425517)*z.back+((-7352799)*z.cr+(122405388*z.db+((-8791704)*z.dt+(78403421*z.du+((-1418393)*z.sr+((-9789856)*z.x10+((-24422255)*z.x14+((-20247232)*z.x15+((-58823709)*z.x17+(23305364*z.x18+((-41634609)*z.x19+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-2997045)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfe (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F458 z:=by
 have h:=pay ⟨100000000,58156551,-100000000,7809884,68345888,-49755537,2974408,0,21654295,-1,2609226,3928601,-49676022,0,3381673,0,1218676⟩ ⟨by decide,by decide,by decide,uDDl⟩
 change 24485961509120+((-2609226)*z.back+((-21654295)*z.cr+(80991248*z.db+(215774638*z.dt+(76155772*z.du+(z.joint+((-1218676)*z.sr+((-3904942)*z.x10+(2974408*z.x14+((-18590351)*z.x15+((-68345888)*z.x17+(23350807*z.x18+((-54515993)*z.x19+((-100000000)*z.x4+((-58156551)*z.x5+(100000000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIl (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=by
 have h:=pay ⟨90249074,82105056,-95804925,19675076,58163586,-77835350,-14899985,0,3368318,100000000,1812613,-18481751,-31840321,0,2986327,0,666658⟩ (1672202) (972922) ⟨by decide,by decide,by decide,uDCi⟩
 change 24505572677056+((-972922)*z.JB+((-1812613)*z.back+((-1812613)*z.boost+((-3368318)*z.cr+(112413723*z.db+(235904427*z.dt+(77838662*z.du+((-100000000)*z.joint+((-1672202)*z.mix+((-666658)*z.sr+((-9837538)*z.x10+((-14899985)*z.x14+(19671764*z.x15+((-58163586)*z.x17+(23370153*z.x18+((-120877267)*z.x19+((-90249074)*z.x4+((-82105056)*z.x5+(95804925*z.x6)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwU (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F460 z:=by
 exact (le_refl (0:ℚ))
theorem uAwV (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F461 z:=by
 exact (le_refl (0:ℚ))
theorem uAff (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F462 z:=by
 exact (le_refl (0:ℚ))
theorem uAfg (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F463 z:=by
 have h:=pay ⟨75226451,72100982,-100000000,44219726,46915135,-75528543,-27881255,0,1964740,-15606319,0,100000000,-20739263,0,1112071,1250640,2285185⟩ ⟨by decide,by decide,by decide,uDFW⟩
 change 25491171934320+((-1964740)*z.cr+(163235842*z.db+(1303602*z.dt+(91134861*z.du+(15606319*z.joint+((-2285185)*z.sr+((-22109863)*z.x10+((-27881255)*z.x14+(28613408*z.x15+((-46915135)*z.x17+(24310259*z.x18+((-128452210)*z.x19+((-75226451)*z.x4+((-72100982)*z.x5+(100000000*z.x6+((-1250640)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F464 z:=by
 exact (le_refl (0:ℚ))
theorem uATo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F465 z:=by
 have h:=pay ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ (157589) ⟨by decide,by decide,by decide,uB7u⟩
 change 25729142732896+((-1117124)*z.cr+(146846976*z.db+(180569920*z.dt+(87968000*z.du+((-315178)*z.mix+((-1130510)*z.sr+((-17961592)*z.x10+((-22955792)*z.x14+(35923184*z.x15+((-52044816)*z.x17+(24537169*z.x18+((-148428353)*z.x19+((-112423104)*z.x4+((-112423104)*z.x5+(106441280*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F466 z:=by
 exact (le_refl (0:ℚ))
theorem uAwX (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F467 z:=by
 exact (le_refl (0:ℚ))
theorem uCIn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F468 z:=by
 exact (le_refl (0:ℚ))
theorem uCIo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F469 z:=by
 have h:=pay ⟨100000000,55441781,-87441830,19787537,23947554,-43720915,-15875362,4313252,100000000,100000000,0,100000000,-9034958,0,67129,1285750,559642⟩ (0) ⟨by decide,by decide,by decide,uBDC⟩
 change 26120432444416+((-200000000)*z.cr+(158795980*z.db+((-208915252)*z.dt+(87470182*z.du+((-200000000)*z.joint+((-1119284)*z.sr+((-19787537)*z.x10+((-31750724)*z.x14+(39546722*z.x15+((-47895108)*z.x17+(24910320*z.x18+((-151898872)*z.x19+(8626504*z.x27+((-200000000)*z.x4+((-110883562)*z.x5+(174883660*z.x6+((-8626504)*z.x8+((-2571500)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIp (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F470 z:=by
 exact (le_refl (0:ℚ))
theorem uCIq (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F471 z:=by
 exact (le_refl (0:ℚ))
theorem uAwY (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F472 z:=by
 exact (le_refl (0:ℚ))
theorem uAfh (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F473 z:=by
 have h:=pay ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩
 change 27017687859200+((-1562330)*z.back+((-17161766)*z.cr+(175650736*z.db+((-231938144)*z.dt+(85928148*z.du+((-200000000)*z.joint+((-19090096)*z.x10+((-51542396)*z.x14+(30550324*z.x15+((-47747956)*z.x17+(25766075*z.x18+((-134614679)*z.x19+((-115895158)*z.x4+((-7609374)*z.x5+(171835802*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwZ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F474 z:=by
 exact (le_refl (0:ℚ))
theorem uCIr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F475 z:=by
 have h:=pay ⟨100000000,57695968,-90911266,20084534,25428766,-45509455,-12367858,4488623,100000000,100000000,0,100000000,-13559669,3032,1346607,11546,908134⟩ (0) ⟨by decide,by decide,by decide,uDD8⟩
 change 27188361477120+((-200000000)*z.cr+(155931384*z.db+((-191824984)*z.dt+(91026600*z.du+((-200000000)*z.joint+((-1816268)*z.sr+((-20084534)*z.x10+((-24735716)*z.x14+(40161378*z.x15+((-50857532)*z.x17+(25924495*z.x18+((-157104783)*z.x19+((-8977246)*z.x20+((-200000000)*z.x4+((-115391936)*z.x5+(181822532*z.x6+((-23092)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIs (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F476 z:=by
 have h:=pay ⟨100000000,4697416,-91443938,22213619,23545688,-45104283,-16024688,7547871,3071100,100000000,0,100000000,-10193917,16429,461695,326843,1261917⟩ ⟨by decide,by decide,by decide,uBDX⟩
 change 27492259053440+((-6142200)*z.cr+(167995228*z.db+((-201920772)*z.dt+(91518614*z.du+((-200000000)*z.joint+((-2523834)*z.sr+((-22213619)*z.x10+((-32049376)*z.x14+(43117190*z.x15+((-47091376)*z.x17+(26202176*z.x18+((-159527932)*z.x19+((-15095742)*z.x20+((-200000000)*z.x4+((-9394832)*z.x5+(182887876*z.x6+((-653686)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIt (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F477 z:=by
 exact (le_refl (0:ℚ))
theorem uCIu (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F478 z:=by
 have h:=pay ⟨100000000,59180678,-92752444,23004024,23680485,-46647515,-15121788,4604130,100000000,100000000,0,100000000,-11495079,100000000,500669,961614,1103984⟩ ⟨by decide,by decide,by decide,uDES⟩
 change 27910320616448+((-200000000)*z.cr+(169620642*z.db+((-196144570)*z.dt+(93369018*z.du+((-200000000)*z.joint+((-2207968)*z.sr+((-23004024)*z.x10+((-30243576)*z.x14+(45934060*z.x15+((-47360970)*z.x17+((-73383133)*z.x18+((-65845957)*z.x19+((-9208260)*z.x20+((-200000000)*z.x4+((-118361356)*z.x5+(185504888*z.x6+((-1923228)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIv (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F479 z:=by
 exact (le_refl (0:ℚ))
theorem uCIw (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F480 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 change 28623038085184+((-25222512)*z.cr+(165101428*z.db+((-163808292)*z.dt+(100323284*z.du+((-2150474)*z.sr+((-26621254)*z.x10+((-11535636)*z.x14+(53230962*z.x15+((-47080776)*z.x17+(20810901*z.x18+((-174353601)*z.x19+((-80820)*z.x20+((-200000000)*z.x4+((-16315594)*z.x5+(200000000*z.x6)))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfi (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F481 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 change 28623038085184+((-25222512)*z.cr+(165101428*z.db+((-163808292)*z.dt+(100323284*z.du+((-2150474)*z.sr+((-26621254)*z.x10+((-11535636)*z.x14+(53230962*z.x15+((-47080776)*z.x17+(20810901*z.x18+((-174353601)*z.x19+(80820*z.x27+((-200000000)*z.x4+((-16315594)*z.x5+(200000000*z.x6+((-80820)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfj (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F482 z:=by
 exact (le_refl (0:ℚ))
theorem uCIx (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F483 z:=by
 have h:=pay ⟨100000000,21846,-100000000,23853532,26168314,-49956308,-9141669,8301160,8146985,-16667858,0,100000000,-18528310,0,1291168,0,467301⟩ ⟨by decide,by decide,by decide,uBC1⟩
 change 29014406438912+((-16293970)*z.cr+(166034094*z.db+((-165859326)*z.dt+(100043692*z.du+(33335716*z.joint+((-934602)*z.sr+((-23853532)*z.x10+((-18283338)*z.x14+(47575988*z.x15+((-52336628)*z.x17+(27669979*z.x18+((-175158583)*z.x19+((-16602320)*z.x20+((-200000000)*z.x4+((-43692)*z.x5+(200000000*z.x6))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F484 z:=by
 exact (le_refl (0:ℚ))
theorem uCIz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F485 z:=by
 have h:=pay ⟨62978071,105541,-100000000,21792847,28312694,-16166069,-14669782,0,882466,0,382066,472129,-13065934,103892,1687570,0,807280⟩ (0) ⟨by decide,by decide,by decide,uDFO⟩
 change 29083114144896+((-764132)*z.back+((-1764932)*z.cr+(173136340*z.db+(225819472*z.dt+(100211082*z.du+((-1614560)*z.sr+((-21792847)*z.x10+((-29339564)*z.x14+((-24293250)*z.x15+((-56625388)*z.x17+(27631824*z.x18+((-35670712)*z.x19+((-125956142)*z.x4+((-211082)*z.x5+(200000000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F486 z:=by
 exact (le_refl (0:ℚ))
theorem uCI1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F487 z:=by
 have h:=pay ⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩ (0) ⟨by decide,by decide,by decide,uBDJ⟩
 change 29295751204864+((-1573420)*z.cr+(175770862*z.db+((-174841190)*z.dt+(100232418*z.du+(61715440*z.joint+((-1870608)*z.sr+((-22950753)*z.x10+((-29636938)*z.x14+(45669088*z.x15+((-54330912)*z.x17+((-72067035)*z.x18+((-73602053)*z.x19+((-116210)*z.x20+((-200000000)*z.x4+((-929674)*z.x5+(200000000*z.x6))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F488 z:=by
 exact (le_refl (0:ℚ))
theorem uCI3 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F489 z:=by
 exact (le_refl (0:ℚ))
theorem uCI4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F490 z:=by
 have h:=pay ⟨100000000,155621,-100000000,27344753,22810868,-46887587,-10096735,10600369,3639274,-18660645,0,100000000,-17926739,100000000,1747633,1022301,365622⟩ (353081) ⟨by decide,by decide,by decide,uBDK⟩
 change 29391900577792+((-7278548)*z.cr+(175194218*z.db+((-173949250)*z.dt+(100311242*z.du+(37321290*z.joint+((-706162)*z.mix+((-731244)*z.sr+((-27344753)*z.x10+((-20193470)*z.x14+(48153438*z.x15+((-45621736)*z.x17+((-71976526)*z.x18+((-69952086)*z.x19+((-21200738)*z.x20+((-200000000)*z.x4+((-311242)*z.x5+(200000000*z.x6+((-2044602)*z.xr))))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F491 z:=by
 exact (le_refl (0:ℚ))
theorem uCI6 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F492 z:=by
 exact (le_refl (0:ℚ))
theorem uAwa (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F493 z:=by
 have h:=pay ⟨100000000,85231226,-100000000,14503278,79140419,-93609635,1790674,0,24585123,-28057121,2856521,22527988,-58045554,0,4185489,0,1401116⟩ ⟨by decide,by decide,by decide,uDDY⟩
 change 29494294268032+((-2856521)*z.back+((-24585123)*z.cr+(106356301*z.db+(223162511*z.dt+(93643697*z.du+(28057121*z.joint+((-1401116)*z.sr+((-7251639)*z.x10+(1790674*z.x14+(14469216*z.x15+((-79140419)*z.x17+(28127440*z.x18+((-136206291)*z.x19+((-100000000)*z.x4+((-85231226)*z.x5+(100000000*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCI7 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F494 z:=by
 have h:=pay ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136) (by decide) (by decide) (by decide) uDFV
 change 29520783076160+((-2031914)*z.cr+(173245150*z.db+((-172407270)*z.dt+(100209470*z.du+(200000000*z.joint+((-27117085)*z.x10+((-18801510)*z.x14+(54024700*z.x15+((-45975300)*z.x17+(27245696*z.x18+((-181270396)*z.x19+((-6807778)*z.x20+((-97394272)*z.x23+((-200000000)*z.x4+((-130760898)*z.x5+(200000000*z.x6+((-1821040)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCI8 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F495 z:=by
 exact (le_refl (0:ℚ))
theorem uAwb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F496 z:=by
 exact (le_refl (0:ℚ))
theorem uCI9 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F497 z:=by
 have h:=pay ⟨100000000,20891,-100000000,23906523,26114367,-49958218,-9571593,9836095,8057002,68468899,0,100000000,-18624176,0,1298960,0,468502⟩ ⟨by decide,by decide,by decide,uBC3⟩
 change 29565739208704+((-16114004)*z.cr+(166998012*z.db+((-166830892)*z.dt+(100041780*z.du+((-136937798)*z.joint+((-937004)*z.sr+((-23906523)*z.x10+((-19143186)*z.x14+(47687702*z.x15+((-52228734)*z.x17+(28195769*z.x18+((-175799907)*z.x19+((-19672190)*z.x20+((-200000000)*z.x4+((-41782)*z.x5+(200000000*z.x6))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJA (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F498 z:=by
 exact (le_refl (0:ℚ))
theorem uAfk (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F499 z:=by
 exact (le_refl (0:ℚ))
theorem uAwc (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F500 z:=by
 have h:=pay ⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩ ⟨by decide,by decide,by decide,uDEM⟩
 change 29601800041472+((-16476322)*z.cr+(164575264*z.db+((-164431440)*z.dt+(100035956*z.du+(33718892*z.joint+((-951308)*z.sr+((-23039903)*z.x10+((-18459502)*z.x14+(12360912*z.x15+((-53956150)*z.x17+(28229190*z.x18+((-106907164)*z.x19+((-200000000)*z.x4+((-35956)*z.x5+(200000000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJB (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F501 z:=by
 exact (le_refl (0:ℚ))
theorem uCJC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F502 z:=by
 have h:=pay ⟨100000000,63746741,-100000000,22264995,27740021,-7025547,-14790704,-331,1415468,-13088291,0,100000000,-13485812,0,1141498,5999,221779⟩ (1158492) ⟨by decide,by decide,by decide,uDDA⟩
 change 29650112569152+((-2830936)*z.cr+(174121430*z.db+((-174081302)*z.dt+(100010032*z.du+(26176582*z.joint+((-2316984)*z.mix+((-443558)*z.sr+((-22264995)*z.x10+((-29581408)*z.x14+((-41428948)*z.x15+((-55480042)*z.x17+(28276516*z.x18+((-898662)*z.x19+(662*z.x20+((-200000000)*z.x4+((-127493482)*z.x5+(200000000*z.x6+((-11998)*z.xr))))))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (100010032:ℚ)*hz
theorem uCJD (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F503 z:=by
 have h:=pay ⟨100000000,27894,-100000000,23870035,26157858,-49944212,-10132178,7713320,7758138,99944212,0,100000000,-18151166,0,1305234,0,458902⟩ ⟨by decide,by decide,by decide,uDDf⟩
 change 29657569858048+((-15516276)*z.cr+(168060212*z.db+((-167837068)*z.dt+(100055786*z.du+((-199888424)*z.joint+((-917804)*z.sr+((-23870035)*z.x10+((-20264356)*z.x14+(47572708*z.x15+((-52315716)*z.x17+(28283344*z.x18+((-175744476)*z.x19+((-15426640)*z.x20+((-200000000)*z.x4+((-55788)*z.x5+(200000000*z.x6))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F504 z:=by
 exact (le_refl (0:ℚ))
theorem uCJE (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F505 z:=by
 have h:=pay ⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩ ⟨by decide,by decide,by decide,uBC5⟩
 change 29705831771136+((-17193872)*z.cr+(163783086*z.db+((-163724934)*z.dt+(100014538*z.du+((-971310)*z.sr+((-23131731)*z.x10+((-17505086)*z.x14+((-20787410)*z.x15+((-53751076)*z.x17+(28329051*z.x18+((-40505307)*z.x19+((-16508194)*z.x20+((-200000000)*z.x4+((-10072494)*z.x5+(200000000*z.x6)))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJF (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F506 z:=by
 have h:=pay ⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩ ⟨by decide,by decide,by decide,uBC5⟩
 change 29705831771136+((-17193872)*z.cr+(163783086*z.db+((-163724934)*z.dt+(100014538*z.du+((-971310)*z.sr+((-23131731)*z.x10+((-17505086)*z.x14+((-20787410)*z.x15+((-53751076)*z.x17+(28329051*z.x18+((-40505307)*z.x19+(16508194*z.x27+((-200000000)*z.x4+((-10072494)*z.x5+(200000000*z.x6+((-16508194)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F507 z:=by
 have h:=pay ⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩ (661304) ⟨by decide,by decide,by decide,uBDF⟩
 change 29713757517504+((-13992940)*z.cr+(170765158*z.db+((-170677382)*z.dt+(100021944*z.du+((-1322608)*z.mix+((-648522)*z.sr+((-27346407)*z.x10+((-16050400)*z.x14+((-14365002)*z.x15+((-45329130)*z.x17+(24303496*z.x18+((-40902622)*z.x19+((-224092)*z.x20+((-175037884)*z.x4+((-47525910)*z.x5+(200000000*z.x6+((-924842)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F508 z:=by
 exact (le_refl (0:ℚ))
theorem uCJI (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F509 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 change 29716882705920+((-16995284)*z.cr+(163200866*z.db+((-163169106)*z.dt+(100007940*z.du+((-955766)*z.sr+((-22886218)*z.x10+((-17420490)*z.x14+(45764496*z.x15+((-54235504)*z.x17+(28339581*z.x18+((-174104077)*z.x19+((-3970)*z.x20+((-200000000)*z.x4+((-130987684)*z.x5+(200000000*z.x6+((-75584)*z.xr))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F510 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 change 29716882705920+((-16995284)*z.cr+(163200866*z.db+((-163169106)*z.dt+(100007940*z.du+((-955766)*z.sr+((-22886218)*z.x10+((-17420490)*z.x14+(45764496*z.x15+((-54235504)*z.x17+(28339581*z.x18+((-174104077)*z.x19+(3970*z.x27+((-200000000)*z.x4+((-130987684)*z.x5+(200000000*z.x6+((-3970)*z.x8+((-75584)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75dk381k2:JRulesB72 .d .psi 64 ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ 54141254 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.limit,ut,ya,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pos,un,ut,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,un,ut,av,yn,ya,ez,z0x0,z0x1,z0x2,z0x3,Z13,Z21,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
   ·rcases step53 k (-1) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.b0,h.so,h.pay.pos,re,un,ut,uk,ez,z0x0,z0x1,z0x2,z0x3,Z14,Z20]
    ·rcases h.noGPay with Z30|⟨Z30,Z31⟩|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z14]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.limit,un,ue,ya,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z14,Z30]
     ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z14,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z14]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40,Z41,Z42]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40,Z41,Z42,Z43]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z40,Z41,Z42,Z43]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.pay.floor,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ut,erz,z0x0,z0x1,Z11,Z30,Z32,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,un,ut,ezr,erz,z0x0,z0x1,Z11,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,re,un,ut,ue,erz,z0x0,z0x1,Z11,Z32,Z33]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.neg hz with Z50|⟨Z50,Z51⟩
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,Z31,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,un,ut,ue,erz,hz.hw,z0x0,z0x1,Z11,Z33,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,un,ut,ue,erz,hz.hw,z0x0,z0x1,Z11,Z60]
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,Z31,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,un,ut,ue,yn,ya,z0x0,z0x1,Z11,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,un,ut,ue,z0x0,z0x1,Z11,Z40,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,Z20,Z33,Z40,Z41]
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,Z31,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,un,ut,ue,erz,hz.hw,z0x0,z0x1,Z11,Z33,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x1,Z10,Z11,Z32,Z33,Z50,Z51]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases h.zero67 with Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[le_max_right (T-2) 0,Z30,Z60]
        ·linarith only[le_max_right (T-2) 0,Z31,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z61]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,un,ut,ue,yn,ya,z0x0,z0x1,Z11,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,re,ut,z0x0,z0x1,Z11,Z30,Z40,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.limit,un,ut,ue,z0x0,z0x1,Z11,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z11,Z33,Z40,Z50,Z51]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.pay.floor,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z12,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.pay.pole.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.pay.floor,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,un,ut,ue,ezr,erz,z0x0,z0x1,Z11,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,um,ut,rb,ezr,erz,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,Z12]
   ·rcases ubS h.q.hp (by decide) (15) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,Z10,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubV hb0 (by decide) (-3) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,un,uk,kwz,z0x1,Z11,Z30,Z40]
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,uk,z0x1,Z11,Z20,Z30,Z40,Z50]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,ut,ay,z0x1,Z11,Z20,Z30,Z40,Z50,Z51,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,z0x1,Z11,Z20,Z30,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.floor,ut,ez,z0x1,Z10,Z11,Z30,Z50,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,z0x1,Z10,Z11,Z30,Z50,Z51,Z52,Z53]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.floor,ut,ez,z0x1,Z10,Z11,Z30,Z50,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,z0x1,Z10,Z11,Z30,Z50,Z51,Z52,Z53]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,ut,z0x1,Z10,Z11,Z30,Z50,Z51,Z52,Z53]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,ez,kz,kwz,z0x1,Z11,Z20,Z30,Z35]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x1,Z10,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (35) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,z0x0,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20,Z30,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,cm,ie,z0x0,z0x1,Z12,Z20,Z30,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,cm,ie,z0x0,z0x1,Z12,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,z0x2,Z11,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,ie,her,z0x0,z0x2,Z11,Z12,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,hL,hX,wx0,wx1,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,hL,hX,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,wx0,wx1,wx2,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hk,wx0,wx1,wx2,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,wx0,wx1,wx2,wx3,wx7,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS h.q.hp (by decide) (15) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.b0,h.so,h.pay.pos,um,ut,hg,ie,hk,wx0,wx1,wx2,wx3,wx7,Z20,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,hk,g0x0,wx1,wx2,wx3,wx7,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20,Z35]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,yn,ya,ie,hs,lmu,xmu,g0x0,wx2,wx5,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hs,g0x0,wx0,wx1,wx2,wx5]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases uca nuq with Z50|⟨Z50,Z51⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.b0,h.so,h.pay.pos,um,ut,ie,hk,g0x0,wx0,wx1,wx2,wx5,Z20,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.limit,ut,uk,ya,hk,g0x0,wx0,wx1,wx2,wx5,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,ya,Z30,Z41]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,hX,lmu,g0x0,y71,w71,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,ut,uk,cm,hk,rv,lmu,xmu,g0x0,y71,w71,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (31) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,Z30]
   ·have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (28) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,ineq,Z30]
    ·rcases step53 k (35) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,ineq,Z30,Z40]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.pos,ut,av,yn,ya,hg,high.eq,wax0,wax1,ineq,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,ineq,Z30,Z50,Z51,Z55]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (25) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z23,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z40]
     ·rcases ubS h.q.hp (by decide) (22) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z22,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z40,Z60]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.pay.pos,ut,av,ay,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,wax2,Z22,Z30,Z60]
    ·rcases ubS h.q.hp (by decide) (22) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,high.eq,wax0,Z31,Z33,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z35,Z40]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z31]
    ·rcases ubS h.q.hp (by decide) (20) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z40]
     ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,ut,yn,ya,hg,high.eq,wax0,wax1,wax2,Z22,Z30,Z32,Z33,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.2,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33,Z40,Z60]
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·rcases h.ueM high with ⟨Z70,Z71⟩|Z70|⟨Z70,Z71,Z72,Z73⟩|⟨Z70,Z71,Z72,Z73⟩
        ·linarith only[le_max_right (T-2) 0,Z30,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z50,Z60,Z71,Z73]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z50,Z60,Z72,Z73]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z33,Z50,Z60,Z61,Z65]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
       ·rcases step53 i (0) with Z70|Z70
        ·rcases step53 e (0) with Z80|Z80
         ·linarith only[le_max_right (T-2) 0,h.q.hi,hg,high.w2,lm,Z31,Z32,Z60,Z80]
         ·rcases step53 k (53) with Z90|Z90
          ·linarith only[le_max_right (T-2) 0,high.eq,lm,g0x0,wax0,Z70,Z80,Z90]
          ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.ha,h.b0,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40,Z80,Z90]
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,Z31,Z40,Z70]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,g0x0,Z31,Z32,Z40,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z40,Z51,Z52,Z53]
      ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,lm,Z31,Z40,Z51,Z60]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,ut,ay,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z40,Z53,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z40,Z53,Z70]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,high.eq,la,g0x0,g0x1,y,y2,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,high.eq,la,g0x0,g0x1,y,y2,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,y2,Z10,Z21]
    ·rcases ubS h.q.hp (by decide) (42) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hv.1,ut,yn,ya,high.eq,high.w2,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,ut,ie,high.eq,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z22,Z23,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS h.q.hp (by decide) (42) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,lm,g0x0,Z21,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,ut,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.eq,la,g0x0,y,y2,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,high.w2,lm,g0x0,y,y2,Z10,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,y2,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,la,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5072j (z:Site74) (J:ℚ) (b:J+128≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5072 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,jet75dk381k2⟩
 change (1687382022285824+((-97629806)*z.back+((-97629806)*z.boost+((-229227426)*z.cr+(8108917998*z.db+(10739279030*z.dt+(5369639454*z.du+((-8000000020)*z.joint+((-108282508)*z.mix+((-73455014)*z.sr+((-821562080)*z.x10+((-1096154384)*z.x14+(1643123882*z.x15+((-3726515294)*z.x17+(1609200947*z.x18+((-8621964005)*z.x19+((-6253952398)*z.x4+((-6253952398)*z.x5+(6612082276*z.x6+(-9442428)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5072 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5072 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,jet75dk381k2⟩
 change (1687382022285824+((-97629806)*z.back+((-97629806)*z.boost+((-229227426)*z.cr+(8108917998*z.db+(10739279030*z.dt+(5369639454*z.du+((-8000000020)*z.joint+((-108282508)*z.mix+((-73455014)*z.sr+((-821562080)*z.x10+((-1096154384)*z.x14+(1643123882*z.x15+((-3726515294)*z.x17+(1609200947*z.x18+((-8621964005)*z.x19+((-6253952398)*z.x4+((-6253952398)*z.x5+(6612082276*z.x6+(-9442428)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75dk213k14:JRulesB72 .d .psi 128 ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ 566241 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases ubS h.modT (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,uk,ezr,erz,z0x1,z0x2,z0x3,Z13,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z30]
    ·rcases step53 i (0) with Z30|Z30
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hr,h.b0,h.bi,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.b0,h.bi,h.so,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z40]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·rcases step53 b (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.q.hr,h.pay.pos,h.pay.pole.1,ez,ezr,hz.hw,z0x0,z0x1,z0x2,z0x3,Z13,Z30,Z50]
       ·rcases step53 k (-1) with Z60|Z60
        ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,z0x0,Z50,Z60]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z13,Z30,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z30,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z13,Z20,Z21,Z22,Z23]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z14]
     ·rcases step53 k (-1) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x2,z0x3,Z14,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z14,Z30,Z40]
    ·rcases ubS h.modT (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,uk,ezr,erz,z0x1,z0x2,z0x3,Z14,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z14,Z30]
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z14]
     ·rcases step53 k (-1) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x2,z0x3,Z14,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z14,Z30,Z40]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,re,ut,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,rb,ez,ezr,az,hz.hw,z0x0,z0x1,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,re,ut,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,rb,ez,ezr,az,hz.hw,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z12]
   ·rcases ubS h.q.hp (by decide) (31) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z11,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,lf,z0x1,Z11,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (70) with Z40|Z40
     ·rcases step53 i (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,Z20,Z30,Z50]
     ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,z0x0,z0x1,Z12,Z20,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,z0x0,z0x1,Z12,Z20,Z30,Z50,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,z0x0,z0x1,Z12,Z20,Z30,Z50,Z51]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x2,Z11,Z12,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,gr,z0x2,Z10,Z11,Z12,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hs,hL,hX,wx0,wx1,wx3,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,hg,ie,hs,hL,hX,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,uv,hg,ie,hs,wx0,wx1,wx2,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,ur,ie,hs,lmu,xmu,g0x0,wx2,wx5,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hs,g0x0,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,hX,lmu,g0x0,y71,w71,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y71,w71,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,cm,ie,hs,xmu,g0x0,y71,w71,Z10,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (63) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,Z30]
   ·have ineq:=ex rfl rfl g0x0 wax0
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·rcases ubS h.q.hp (by decide) (57) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,yn,ya,hg,ie,high.eq,wax0,wax1,ineq,Z30,Z40]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax1,ineq,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,hg,ie,high.eq,wax0,wax1,ineq,Z30,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,Z52]
    ·rcases ubS h.q.hp (by decide) (57) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,av,yn,ya,hg,ie,high.eq,wax0,wax1,ineq,Z30,Z40]
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ie,g0x0,wax0,wax1,ineq,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,uv,hg,high.eq,wax0,wax1,ineq,Z30,Z52]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (51) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z23,Z30]
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax2,wax3,Z23,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z23,Z30,Z40]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (44) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax2,Z22,Z30]
    ·rcases step53 k (83) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (45) with Z50|Z50
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax1,wax2,Z22,Z30,Z60,Z61,Z63,Z65]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,um,ut,ie,g0x0,wax0,wax1,wax2,Z22,Z50]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.bi,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z31]
    ·rcases ubS h.q.hp (by decide) (42) with Z40|Z40
     ·rcases step53 p (862) with Z50|Z50
      ·rcases step53 p (373) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z31,Z33,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,ut,yn,ya,hg,high.w2,lm,wax0,wax1,wax2,Z22,Z30,Z40,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,ut,yn,ya,hg,high.w2,lm,wax0,wax1,wax2,Z22,Z30,Z40,Z50]
     ·rcases step53 p (399) with Z50|Z50
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,un,high.eq,g0x0,wax0,Z30,Z31,Z40,Z50,Z61]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hv.1,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z33,Z40,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (43) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z61,Z63,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z63,Z70]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z32,Z50,Z61,Z63,Z70]
        ·linarith only[le_max_right (T-2) 0,Z61,Z71]
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,Z33,Z40,Z60,Z61,Z65]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.hi,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z33]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,y2,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,y2,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,un,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,y2,Z10,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,ie,high.w2,high.w5,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,g0x0,y,y2,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,lm,g0x0,y,y2,Z11,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pole.1,h.pay.floor,av,yn,ya,cm,ie,high.eq,high.w2,lm,g0x0,y,y2,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5185j (z:Site74) (J:ℚ) (b:J+256≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5185 z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,jet75dk213k14⟩
 change (15012729908224+((-1197722)*z.back+((-1197722)*z.boost+((-1480776)*z.cr+(66127454*z.db+(106511818*z.dt+(47439594*z.du+((-75198604)*z.joint+((-1132482)*z.mix+((-707188)*z.sr+((-5583886)*z.x10+((-7520088)*z.x14+(6179852*z.x15+((-36271822)*z.x17+(14317015*z.x18+((-62948541)*z.x19+((-52549000)*z.x4+((-45834234)*z.x5+(61956296*z.x6+(-30822)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5185 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5185 z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,jet75dk213k14⟩
 change (15012729908224+((-1197722)*z.back+((-1197722)*z.boost+((-1480776)*z.cr+(66127454*z.db+(106511818*z.dt+(47439594*z.du+((-75198604)*z.joint+((-1132482)*z.mix+((-707188)*z.sr+((-5583886)*z.x10+((-7520088)*z.x14+(6179852*z.x15+((-36271822)*z.x17+(14317015*z.x18+((-62948541)*z.x19+((-52549000)*z.x4+((-45834234)*z.x5+(61956296*z.x6+(-30822)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75zm328k5:JRulesB72 .z .psi 32 ⟨28766067,26774082,-32773669,7149338,19398596,-26547794,1173336,0,9721826,19857151,645316,3470300,-17173908,3421297,2574416,0,191947⟩ 0 3999999999:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,ujE] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,re,un,ezr,erz,z0x0,z0x1,z0x3,yj,Z20]
    ·rcases h.noGPay with Z30|⟨Z30,Z31⟩|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj]
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,uv,ez,kz,z0x0,z0x1,z0x3,yj,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z21,Z22,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z21,Z22,Z23]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,un,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.limit,ut,ez,z0x0,z0x1,yj,Z20,Z30,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.bi,h.cz,h.limit,re,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z20,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,yj,Z30,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,yj,Z20,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,re,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,av,ez,ezr,erz,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,un,ut,ue,ez,ezr,z0x0,z0x1,yj,Z20,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,yj,Z30,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.bi,h.cz,h.limit,re,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z20,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.bi,h.cz,h.limit,re,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z20,Z33]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.pos,h.pay.pole.1,un,rb,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,z0x1,Z10,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:0≤yJ:=by norm_num[urn,ujE] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,uk,cm,hg,lf,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x1,Z10,yj]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x1,yj]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases step53 i (0) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.2,h.b0,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x0,z0x2,Z11,yj]
    ·linarith only[le_max_right (T-2) 0,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,cm,ie,hw,gr,her,z0x0,z0x2,Z11,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x2,Z10,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x2,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,ujE] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75z1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·have lh:=(logs rfl g0x0).1 hL
    rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,lh,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hk,wx0,wx1,lh,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,hk,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,hg,hk,wx0,wx1,wx3,yj,Z20]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,uv,av,hg,hk,wx0,wx1,wx3,yj,Z20,Z30,Z31]
   ·have lz:=(logs rfl g0x0).2 wx0
    rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,hg,hk,rv,lmu,wx2,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,g0x0,wx2,lz,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,ujE] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,yn,ya,cm,hs,lmu,g0x0,y71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,lmu,g0x0,y71,yj,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ur,ue,cm,hk,rv,g0x0,y71,yj,Z10,Z20,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   specialize jm g0x0
   simp only[Main,urn,ujE] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,la,wax0,wax2,lz,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax3,lz,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (11) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·rcases ubS h.q.hp (by decide) (10) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z40,Z50]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.ha,h.b0,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax2,yj,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.b0,h.so,ya,hg,high.eq,wax0,Z30,Z40,Z60]
     ·rcases ubS h.q.hp (by decide) (10) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,yj,Z40,Z50]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,ay,ie,high.eq,g0x0,wax0,wax2,yj,Z30,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,g0x0,wax0,wax2,yj,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,av,ie,high.eq,g0x0,wax0,wax2,yj,Z30,Z50]
     ·rcases ubS h.q.hp (by decide) (12) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ya,hg,high.eq,wax0,wax2,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,g0x0,wax0,wax2,yj,Z50]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax2,lz,yj,Z30,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax2,lz,yj,Z30,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,yj,Z30,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,yj,Z30,Z41,Z43]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,yj,Z30,Z31]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z31,yj,Z40,Z42,Z43]
     ·rcases ubS h.q.hp (by decide) (10) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,hg,high.eq,high.w2,lm,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,high.w2,high.w5,lm,g0x0,wax0,Z31,yj,Z40,Z43,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z30,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj,Z12]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ie,high.eq,lm,g0x0,g0x1,y,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,ie,high.eq,lm,g0x0,g0x1,y,yj,Z10,Z11]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,la,g0x0,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5058 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5058 z:=by
 have h:=pay ⟨28766067,26774082,-32773669,7149338,19398596,-26547794,1173336,0,9721826,19857151,645316,3470300,-17173908,3421297,2574416,0,191947⟩ (0) (3999999999) ⟨by decide,by decide,by decide,jet75zm328k5⟩
 change (16777980548096+((-7999999998)*z.JB+((-1290632)*z.back+((-1290632)*z.boost+((-19443652)*z.cr+(65047872*z.db+(133454400*z.dt+(53095868*z.du+((-39714302)*z.joint+((-383894)*z.sr+((-7149338)*z.x10+(2346672*z.x14+(14298396*z.x15+((-38797192)*z.x17+(12579275*z.x18+((-79973259)*z.x19+((-57532134)*z.x4+((-53548164)*z.x5+65547338*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75zj328k6:JRulesB72 .z .psi 32 ⟨16016738,16016738,-16851739,5130037,8794994,-13924891,-382913,0,4425774,9396881,105170,970995,-7811427,5357286,1171603,0,86881⟩ 0 3999999999:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,ujE] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,un,ut,ezr,erz,kz,z0x0,z0x1,z0x3,yj]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,un,ut,ezr,z0x0,z0x1,z0x3,yj,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z31,Z32]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z31,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,yj,Z20,Z31,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,az,z0x0,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,ue,ezr,erz,az,z0x0,z0x1,yj,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.pole.1,un,av,ue,ezr,erz,z0x0,z0x1,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.pay.pole.1,un,ue,rb,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.pay.pole.1,un,ur,ue,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.pay.pole.1,un,ur,ue,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z10,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:0≤yJ:=by norm_num[urn,ujE] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,lf,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,z0x1,Z10,yj]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,yj,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,z0x0,z0x2,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x2,Z10,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x0,z0x2,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x0,z0x1,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,ujE] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75z1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·have lh:=(logs rfl g0x0).1 hL
    rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,lh,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wx0,wx1,lh,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,hg,hk,wx0,wx1,wx3,yj,Z20]
   ·have lz:=(logs rfl g0x0).2 wx0
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hk,rv,g0x0,wx2,lz,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,ujE] at yj
   rcases nu with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (35) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hk,lmu,g0x0,y71,yj,Z10]
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hk,hL,lmu,g0x0,y71,yj,Z10,Z20]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hk,lmu,g0x0,y71,yj,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ur,ue,cm,hk,rv,g0x0,y71,yj,Z10,Z20,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   specialize jm g0x0
   simp only[Main,urn,ujE] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hw,high.eq,la,wax0,wax2,lz,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax3,lz,yj]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (10) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax2,yj,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,hg,high.eq,la,wax0,wax2,yj,Z30,Z50]
     ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax2,yj,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ie,high.eq,g0x0,wax0,wax2,yj,Z50]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    have lz:=(logs rfl g0x0).1 wax1
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,yj,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,un,ut,av,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,ut,av,high.eq,high.w2,lm,g0x0,wax0,wax2,lz,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,yj,Z30,Z31,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax2,lz,yj,Z30,Z31,Z32,Z33]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.floor,uv,high.eq,lm,g0x0,wax0,Z31,yj,Z41,Z50,Z52]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,un,ut,av,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,ut,av,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z40,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z42,Z43]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,av,yn,ya,high.eq,lm,g0x0,wax1,Z30,yj,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,wax1,Z30,yj,Z40,Z41,Z45]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,la,g0x0,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,ujE] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5057 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5057 z:=by
 have h:=pay ⟨16016738,16016738,-16851739,5130037,8794994,-13924891,-382913,0,4425774,9396881,105170,970995,-7811427,5357286,1171603,0,86881⟩ (0) (3999999999) ⟨by decide,by decide,by decide,jet75zj328k6⟩
 change (8592463242432+((-7999999998)*z.JB+((-210340)*z.back+((-210340)*z.boost+((-8851548)*z.cr+(38875962*z.db+(68640306*z.dt+(27850062*z.du+((-18793762)*z.joint+((-173762)*z.sr+((-5130037)*z.x10+((-765826)*z.x14+(10259794*z.x15+((-17589988)*z.x17+(2837054*z.x18+((-40946630)*z.x19+((-32033476)*z.x4+((-32033476)*z.x5+33703478*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp486k1:Rules53 .p 512 ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,re,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z40]
      ·linarith only[h.q.hc,h.q.hK,h.cz,h.pay.pos,re,un,ut,ue,erz,z0x0,z0x1,z0x2,z0x3,Z10]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40,Z41,Z42]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40,Z41,Z42]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40,Z41,Z42]
      ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ay,ez,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40,Z41,Z42,Z43]
      ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ay,ez,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40,Z41,Z42,Z43]
     ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.limit,re,ue,ya,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.limit,um,ut,ya,ez,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10]
  ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,un,ez,ezr,az,hz.hw,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,un,ez,ezr,az,hz.hw,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,un,ut,uv,ez,ezr,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z23]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,um,ut,rb,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ut,rb,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,z0x1,z0x2]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,hw,ef,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hg,ie,hw,gr,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,yn,ya,ie,hs,lmu,xmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hs,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,ie,hs,hL,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,lmu,xmu,g0x0,y,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (230) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (204) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z20]
    ·rcases step53 k (307) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,Z30]
   ·rcases ubS h.q.hp (by decide) (179) with Z20|Z20
    ·rcases step53 e (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z20,Z30]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,wax0,wax1,wax2,Z30]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z41,Z43]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·rcases step53 k (333) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,g0x0,wax0,wax1,wax2,Z20,Z40]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,wax2,Z30,Z40,Z50]
       ·linarith only[ya,Z30,Z51]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
     ·rcases ubS h.q.hp (by decide) (171) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z30,Z33,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·rcases ubS h.q.hp (by decide) (170) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,yn,ya,hg,ie,lm,wax0,wax1,Z30,Z31,Z33,Z40]
      ·rcases step53 p (4239) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,Z30,Z31,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,Z30,Z31,Z40,Z50]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33,Z40]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·rcases ubS h.q.hp (by decide) (171) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,Z30,Z33,Z40]
    ·rcases ubS h.q.hp (by decide) (170) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ut,av,yn,ya,ie,high.eq,high.w2,g0x0,wax1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.floor,ut,av,ie,high.eq,lm,g0x0,wax1,Z20,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,high.w2,lm,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5148 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5148 z:=by
 have h:=pay ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩ ⟨by decide,by decide,by decide,cast75xp486k1⟩
 change (28002641516032+((-1639437)*z.back+((-8041079)*z.cr+(141181460*z.db+(179643516*z.dt+(89821727*z.du+((-246341419)*z.joint+((-2995417)*z.sr+((-13849223)*z.x10+((-23661287)*z.x14+(27698306*z.x15+((-62123281)*z.x17+(26528474*z.x18+((-144048367)*z.x19+((-51360186)*z.x4+((-51360186)*z.x5+(110416810*z.x6+(-2295091)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs671k0:RulesSp73 .f 1024 ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ 3893361439:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.cz,un,ue,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.cz,re,un,ut,erz,z0x0,z0x1,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,z0x0,z0x1,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[Z14,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z11,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
    ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,un,ezr,erz,z0x0,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,un,ezr,erz,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,ue,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,ue,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,un,ut,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,ue,ezr,erz,z0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,ue,ezr,erz,z0x0]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,uk,ez,kz,kwz,tf,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,ez,kz,kwz,tf]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ez,tf,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ez,tf,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ez,tf,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ez,tf,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ez,tf,Z11,Z12]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,uv,cm,hg,ie,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,un,uv,cm,hg,ie,hw,ef,her,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,hg,ie,hk,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,hg,ie,hk,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pole.1,ur,ie,hk,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,av,cm,ie,hk,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,g0x0,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,hw,high.eq,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,hg,ie,high.eq,wax0,sB]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,av,hg,ie,high.eq,wax0,wax1,sB]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (358) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.b0,h.cz,h.pay.pole.1,ut,yn,ya,hg,ie,high.eq,la,wax0,sB,Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,ay,high.eq,g0x0,wax0,sB,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,ya,hg,high.eq,wax0,sB,Z20,Z40]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,sB,Z21,Z25]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hi,h.cz,uv,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,sn,Z20]
    ·rcases ubS h.q.hp (by decide) (341) with Z30|Z30
     ·linarith only[h.q.hc,h.cz,un,ut,av,hg,high.eq,high.w2,lm,wax0,wax1,sB,Z22,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ie,high.eq,g0x0,wax0,wax1,sB,Z22,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z21,Z30]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·rcases ubS h.q.hp (by decide) (341) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z22,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z21,Z22]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,ut,high.eq,high.w2,lm,g0x0,wax0,sn,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,sn,Z30,Z31,Z35]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,uv,av,ie,high.eq,high.w2,lm,g0x0,Z20,sn,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,un,ut,ie,high.eq,high.w2,g0x0,Z20,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,un,ut,ie,high.w2,high.w5,g0x0,Z20,sn,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,un,ut,ie,high.eq,lm,g0x0,Z20,sB,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,un,ut,ie,high.eq,lm,g0x0,Z20,sB,Z31,Z32]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,ie,high.eq,high.w2,g0x0,g0x1,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,yn,ya,cm,ie,high.eq,high.w2,g0x0,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,yn,ya,cm,ie,high.eq,high.w2,g0x1,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5178 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 1024 d E → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5178 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ (3893361439) (by decide) (by decide) (by decide) cast75xs671k0
 change (1442009838839808+((-8000000020)*z.cr+(6768466466*z.db+((-1169894546)*z.dt+(4000000230*z.du+((-8000000020)*z.joint+((-1000848424)*z.x10+((-766769388)*z.x14+(2001696568*z.x15+((-1998303382)*z.x17+((-2625276307)*z.x18+((-3376420211)*z.x19+((-7786722878)*z.x23+((-8000001000)*z.x4+((-8000001000)*z.x5+7999999960*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp628k7:EvenRules53 32 ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,yn,ay,ezr,erz,az,Z0,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,un,ut,yn,erz,Z0,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,Z0,Z10,Z21,Z30]
    ·rcases ubS h.q.hp (by decide) (1) with Z30|Z30
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·linarith only[h.q.he.2,Z0,Z21,Z22,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hi,un,ut,ay,az,Z0,Z10,Z21,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,Z0,Z10,Z40,Z50]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,az,Z0,Z10,Z30]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,Z0,Z21,Z22,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,az,Z0,Z10,Z30]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,Z0,Z21,Z22,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,az,Z0,Z10,Z30]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,Z0,Z21,Z22,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,un,ut,ay,az,Z0,Z10,Z21,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,erz,Z10,Z30,Z40]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.he.2,Z0,Z21,Z22,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,erz,az,Z10,Z30]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[Z14,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,un,yn,ezr,Z0,Z10,Z11,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,yn,ez,kz,Z0,Z10,Z11,Z15,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,yn,ez,ezr,kz,Z10,Z11,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,yn,ez,kz,Z0,Z10,Z11,Z15,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,yn,ez,kz,Z0,Z10,Z11,Z15,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,yn,ez,ezr,kz,Z10,Z11,Z22]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.pay.pole.1,ut,yn,ay,erz,az,Z0]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,uk,yn,ez,kz,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,yn,ez,kwz,Z0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,ez,Z0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,ez,Z0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,ez,Z0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,ez,Z0,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,ez,Z0,Z11,Z12]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with Z0|Z0
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.pay.pole.1,av,yn,ay,hg,Z0]
  ·rcases ubV hb0 (by decide) (0) with Z10|Z10
   ·rcases step53 k (1) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hr,h.b0,h.so,re,un,ut,ue,yn,hg,hw,Z30]
     ·linarith only[Z0,Z20,Z32,Z33]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,av,yn,ay,hg,ie,Z10,Z20,Z30]
     ·rcases step53 k (2) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,un,ut,yn,hg,ie,Z10,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,yn,ay,hg,Z10,Z40]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,yn,ay,hg,hw,Z10]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with Z0|⟨Z0,Z1,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,yn,cm,hg,high.eq,la,Z0,Z10]
    ·rcases ubS h.q.hp (by decide) (13) with Z30|Z30
     ·rcases step53 k (19) with Z40|Z40
      ·rcases ubV hb0 (by decide) (1) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,Z30,Z50]
       ·linarith only[h.q.hv.1,h.b0,h.so,un,ut,ay,cm,hg,ie,high.eq,Z20,Z40,Z50]
      ·linarith only[h.q.hi,un,ut,yn,ay,cm,hg,high.eq,Z0,Z10,Z20,Z40]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,cm,hg,high.eq,Z0,Z10,Z30]
   ·rcases ubS h.q.hp (by decide) (10) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.pay.pole.1,av,yn,cm,hg,high.w2,lm,Z10,Z20]
    ·rcases h.bucket hg with Z30|⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31⟩
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with Z40|Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,ut,ay,high.eq,Z0,Z10,Z20,Z30,Z50]
       ·rcases ubS h.q.hp (by decide) (11) with Z60|Z60
        ·rcases step53 i (0) with Z70|Z70
         ·rcases step53 e (0) with Z80|Z80
          ·linarith only[ya,hg,lm,Z50,Z60,Z70,Z80]
          ·linarith only[h.q.hc,h.b0,h.bi,un,ut,high.eq,lm,Z0,Z10,Z30,Z50,Z60,Z80]
         ·linarith only[h.q.hc,h.q.hv.2,un,ut,ay,ie,high.eq,lm,Z10,Z20,Z30,Z70]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,ut,ay,high.eq,Z0,Z10,Z30,Z60,Z70]
         ·linarith only[h.q.hc,h.q.he.1,ut,ay,ie,high.eq,high.w5,Z0,Z10,Z30,Z40,Z60]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,un,av,yn,high.eq,Z10,Z20,Z30,Z40]
      ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.2,un,ut,ay,high.w5,lm,Z0,Z10,Z30,Z40,Z50]
       ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with Z60|Z60|Z60
        ·linarith only[h.q.hc,h.q.he.1,ut,ay,ie,high.eq,high.w5,Z0,Z10,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,ut,ay,high.eq,Z0,Z10,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.he.1,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,Z0,Z10,Z30,Z60]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,high.eq,high.w2,lm,Z0,Z30,Z31]
     ·rcases ubV hb0 (by decide) (7) with Z40|Z40
      ·linarith only[h.q.hv.2,h.b0,h.so,h.pay.pole.1,un,av,yn,cm,high.eq,la,Z0,Z30,Z40]
      ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,high.eq,high.w2,lm,Z0,Z30]
     ·linarith only[h.q.he.1,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,high.eq,lm,Z0,Z31]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases ubV hb0 (by decide) (2) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,hg,high.eq,Z1,Z5,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,Z0,Z1,Z5,Z10,Z20]
   ·rcases ubV hb0 (by decide) (5) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,high.eq,Z1,Z5,Z10,Z11,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,yn,high.eq,high.w2,Z0,Z1,Z5,Z10,Z11,Z20]
   ·rcases ubV hb0 (by decide) (7) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,cm,high.eq,Z1,Z5,Z10,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.pay.pole.1,yn,cm,high.eq,high.w2,Z0,Z1,Z5,Z10,Z20]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,cm,high.eq,high.w2,Z0,Z1,Z5,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5167 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5167 z:=by
 have h:=pay ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp628k7⟩⟩
 change (34408890368000+((-16777610)*z.cr+(240808092*z.db+(213174676*z.dt+(114482612*z.du+((-110534734)*z.joint+((-30347745)*z.x10+((-65629990)*z.x14+(60695210*z.x15+((-53787122)*z.x17+(32814875*z.x18+((-207992417)*z.x19+(7895340*z.x27+((-126326388)*z.x4+((-126326388)*z.x5+(228964724*z.x6+(-7895340)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp613k0:EvenRules53 256 ⟨755611958,623917048,-626012872,351567787,258504746,-235017533,-348211197,-27916258,86186410,569952381,0,55832523,109168,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases ubS h.q.hp (by decide) (4) with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.so,h.pay.pole.1,re,un,erz,hz.hw,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.limit,un,ya,erz,Z0,Z20,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,az,Z0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z10]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.limit,un,ya,erz,hz.hw,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.limit,un,ut,ya,ez,Z0,Z11]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.limit,un,ut,ya,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.limit,un,ut,ya,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.limit,un,ut,ya,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.limit,un,ut,ya,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.limit,un,ut,ya,erz,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,uk,ya,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases step53 e (0) with Z10|Z10
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,hg,ie,hw]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,re,un,ya,hg,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,hg,ie,hw,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·rcases ubS h.q.hp (by decide) (101) with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,Z0,Z10]
   ·rcases step53 i (0) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,la,Z0,Z20]
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,Z0,Z10,Z20]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (86) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.w2,high.w5,lm,Z0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,Z0,Z10,Z20]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,ie,high.eq,lm,la,Z10,Z11]
   ·rcases ubV hb0 (by decide) (7) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,la,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z10]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5052 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5052 z:=by
 have h:=pay ⟨755611958,623917048,-626012872,351567787,258504746,-235017533,-348211197,-27916258,86186410,569952381,0,55832523,109168,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp613k0⟩⟩
 change (365011433160704+((-172372820)*z.cr+(2619703034*z.db+(1925882106*z.dt+(1164312550*z.du+((-1139904762)*z.joint+((-351567787)*z.x10+((-696422394)*z.x14+((-46974426)*z.x15+((-517009492)*z.x17+(348102029*z.x18+((-771162669)*z.x19+((-55832516)*z.x27+((-1511223916)*z.x4+((-1247834096)*z.x5+(1252025744*z.x6+55832516*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
