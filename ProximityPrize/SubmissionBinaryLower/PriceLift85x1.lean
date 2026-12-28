import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85PointA3263
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.Rates85PointP3263
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreBands69
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableF6463
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
theorem give55 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F401 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,uD0W⟩
 change 7339371696896+((-1498618)*z.cr+(44802728*z.db+((-19946518232)*z.dt+(24571124*z.du+((-18381216)*z.joint+((-554858)*z.sr+((-5890677)*z.x10+((-8450250)*z.x14+(11780154*z.x15+((-12789770)*z.x17+(6999343*z.x18+((-43349421)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6+((-580646)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give56 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F402 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=512) (by decide))⟩
 change 7339857080320+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give57 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F403 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=1024) (by decide))⟩
 change 7340182331392+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give58 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F404 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=2048) (by decide))⟩
 change 7340832833536+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give59 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F405 z:=by
 have h:=pay ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,uBYY⟩
 change 7386855253632+((-825902)*z.cr+(42085494*z.db+((-19943800990)*z.dt+(24571126*z.du+((-28157340)*z.joint+((-489234)*z.sr+((-5229199)*z.x10+((-7055970)*z.x14+(10457196*z.x15+((-14112728)*z.x17+(7044594*z.x18+((-42071714)*z.x19+((-17514866)*z.x4+((-31253772)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give60 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F406 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDdr (P:=1024) (by decide))⟩⟩
 change 7548181676032+((-3581460)*z.cr+(53947798*z.db+((-19953091070)*z.dt+(25214182*z.du+((-100)*z.joint+((-7168036)*z.x10+((-14397544)*z.x14+((-7248104)*z.x15+((-10878110)*z.x17+(7198507*z.x18+((-3580409)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give61 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F407 z:=by
 have h:=pay ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYc⟩⟩
 change 7548346302464+((-3556958)*z.cr+(54049780*z.db+((-19953092764)*z.dt+(25239254*z.du+((-21646298)*z.joint+((-7206393)*z.x10+((-14397740)*z.x14+(14411586*z.x15+((-10826468)*z.x17+(7198664*z.x18+((-46848304)*z.x19+(1785986*z.x27+((-44831560)*z.x4+((-12413828)*z.x5+(50476106*z.x6+((-1785986)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give62 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F408 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDdt⟩⟩
 change 7637796126720+((-3923418)*z.cr+(54136352*z.db+((-19953279624)*z.dt+(25214182*z.du+((-100)*z.joint+((-7176745)*z.x10+((-14568680)*z.x14+((-7111146)*z.x15+((-10860692)*z.x17+(7283970*z.x18+((-3922370)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give63 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F409 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩ ⟨by decide,by decide,by decide,uD0T⟩
 change 7939507179904+((-3572120)*z.cr+(41548692*z.db+((-19940691972)*z.dt+(25214180*z.du+((-55141938)*z.joint+((-198446)*z.sr+((-5805843)*z.x10+((-4722826)*z.x14+(11610488*z.x15+((-13602494)*z.x17+(7571650*z.x18+((-44395120)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give64 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F410 z:=by
 have h:=pay ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩ ⟨by decide,by decide,by decide,uC7W⟩
 change 8016918975040+((-488608)*z.back+((-1251404)*z.cr+(44008834*z.db+(54488846*z.dt+(26856454*z.du+((-100)*z.joint+((-1047358)*z.sr+((-4554853)*z.x10+((-8042674)*z.x14+(9108506*z.x15+((-17746748)*z.x17+(6944119*z.x18+((-42907879)*z.x19+((-38362946)*z.x4+((-34607530)*z.x5+(32500442*z.x6+((-202466)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give65 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F411 z:=by
 have h:=pay ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,uC7S⟩
 change 8098472758848+((-494658)*z.back+((-4946114)*z.cr+(39759824*z.db+(57417612*z.dt+(27189268*z.du+((-100)*z.joint+((-280036)*z.sr+((-4584629)*z.x10+((-3401298)*z.x14+(9168058*z.x15+((-18020010)*z.x17+(7723282*z.x18+((-44079408)*z.x19+((-37081080)*z.x4+((-35035046)*z.x5+(32904888*z.x6+((-189248)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give66 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F412 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ (250758) ⟨by decide,by decide,by decide,uCXd⟩
 change 8182146596352+((-501900)*z.back+((-287038)*z.cr+(42953742*z.db+(60922842*z.dt+(27587590*z.du+((-100)*z.joint+((-501516)*z.mix+((-333418)*z.sr+((-4527347)*z.x10+((-6311458)*z.x14+(9053494*z.x15+((-18532896)*z.x17+(7803058*z.x18+((-44442942)*z.x19+((-35546908)*z.x4+((-35546708)*z.x5+(33388940*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give67 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F413 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,uC7O⟩
 change 8190941231680+((-501900)*z.back+((-4812452)*z.cr+(43410526*z.db+(60922846*z.dt+(27587590*z.du+((-100)*z.joint+((-427830)*z.sr+((-6571981)*z.x10+((-2678974)*z.x14+(13142762*z.x15+((-14443628)*z.x17+(6527955*z.x18+((-47257107)*z.x19+((-35546908)*z.x4+((-35546708)*z.x5+(33388940*z.x6+((-1071042)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give68 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F414 z:=by
 have h:=pay ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ (0) ⟨by decide,by decide,by decide,uCXe⟩
 change 8226260123648+((-498874)*z.back+((-1573410)*z.cr+(43883558*z.db+(59457762*z.dt+(27421104*z.du+((-100)*z.joint+((-702052)*z.sr+((-3967370)*z.x10+((-8527714)*z.x14+(7933540*z.x15+((-19486364)*z.x17+(7845173*z.x18+((-43198617)*z.x19+((-36188146)*z.x4+((-35332848)*z.x5+(33186620*z.x6+((-281420)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give69 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F415 z:=by
 have h:=pay ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ (199265) ⟨by decide,by decide,by decide,uCXc⟩
 change 8345691962176+((-507870)*z.back+((-4004892)*z.cr+(43280710*z.db+(63811574*z.dt+(27915854*z.du+((-100)*z.joint+((-398530)*z.mix+((-220458)*z.sr+((-6359680)*z.x10+((-2645496)*z.x14+(12718162*z.x15+((-15196494)*z.x17+(6763439*z.x18+((-47396257)*z.x19+((-34282566)*z.x4+((-35968378)*z.x5+(33787856*z.x6+((-630892)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give70 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F416 z:=by
 have h:=pay ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,uBWm⟩
 change 8423669315072+((-493948)*z.back+((-9280142)*z.cr+(37122136*z.db+(57073272*z.dt+(27150138*z.du+((-100)*z.joint+((-756576)*z.sr+((-4985999)*z.x10+(9970798*z.x15+((-17178140)*z.x17+(5763484*z.x18+((-42883220)*z.x19+((-37231792)*z.x4+((-31412840)*z.x5+(32857336*z.x6+((-354336)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give71 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F417 z:=by
 have h:=pay ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,(uDdq (P:=2048) (by decide))⟩
 change 8637545181184+((-8915648)*z.cr+(46794026*z.db+((-19930229434)*z.dt+(29141148*z.du+((-100)*z.joint+((-713244)*z.sr+((-7402007)*z.x10+((-2848864)*z.x14+((-2549794)*z.x15+((-14337134)*z.x17+(6096225*z.x18+((-15333771)*z.x19+((-65406306)*z.x4+((-2703402)*z.x5+(58279898*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give72 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F418 z:=by
 have h:=pay ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,uC7T⟩
 change 8786457156096+((-502950)*z.back+((-5769364)*z.cr+(40732478*z.db+(61430890*z.dt+(27645322*z.du+((-42201790)*z.joint+((-320514)*z.sr+((-4841073)*z.x10+((-3405010)*z.x14+(9680946*z.x15+((-17963176)*z.x17+(8379390*z.x18+((-45704458)*z.x19+((-35324546)*z.x4+((-35620868)*z.x5+(33459098*z.x6))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give73 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F419 z:=by
 have h:=pay ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ (310753) ⟨by decide,by decide,by decide,uCXb⟩
 change 8942384844352+((-502910)*z.back+((-7344620)*z.cr+(40716632*z.db+(61411764*z.dt+(27643150*z.du+((-55284198)*z.joint+((-621506)*z.mix+((-141438)*z.sr+((-5583983)*z.x10+((-1905516)*z.x14+(11166766*z.x15+((-16475184)*z.x17+(6663547*z.x18+((-45472263)*z.x19+((-35332918)*z.x4+((-35618076)*z.x5+(33456456*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give74 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F420 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,uDdw⟩
 change 8993069296576+((-432056)*z.cr+(53595794*z.db+((-19931059754)*z.dt+(30634010*z.du+((-21124892)*z.joint+((-513782)*z.sr+((-7130991)*z.x10+((-8699802)*z.x14+(14260784*z.x15+((-16372028)*z.x17+(8576410*z.x18+((-53470006)*z.x19+((-70532546)*z.x4+((-5266522)*z.x5+(61265622*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give75 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F421 z:=by
 have h:=pay ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrM⟩⟩
 change 9106133876736+((-4223494)*z.cr+(65806704*z.db+((-19943686944)*z.dt+(30529940*z.du+((-100)*z.joint+((-8939157)*z.x10+((-17398450)*z.x14+((-8556734)*z.x15+((-12651626)*z.x17+(8684286*z.x18+((-4222444)*z.x19+(2373762*z.x27+((-35277264)*z.x4+((-5031532)*z.x5+(61057478*z.x6+((-2373762)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give76 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F422 z:=by
 have h:=pay ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDds (P:=1024) (by decide))⟩⟩
 change 9114897874944+((-4251156)*z.cr+(65359268*z.db+((-19943198476)*z.dt+(30540198*z.du+((-100)*z.joint+((-8709879)*z.x10+((-17399312)*z.x14+((-8781488)*z.x15+((-13120440)*z.x17+(8692644*z.x18+((-4250108)*z.x19+(2139786*z.x27+((-70114168)*z.x4+((-5054694)*z.x5+(61077996*z.x6+((-2139786)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give77 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F423 z:=by
 have h:=pay ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9B⟩⟩
 change 9337259950080+((-5166218)*z.cr+(67432930*z.db+((-19945616914)*z.dt+(30454004*z.du+((-60905908)*z.joint+((-9584708)*z.x10+((-17809510)*z.x14+(19168216*z.x15+((-11284588)*z.x17+(8904705*z.x18+((-58525725)*z.x19+(4105758*z.x27+((-69690484)*z.x4+((-4840426)*z.x5+(60905608*z.x6+((-4105758)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give78 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F424 z:=by
 have h:=pay ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,uBXB⟩
 change 11502259721536+((-1257436)*z.cr+(70585824*z.db+((-9914113948)*z.dt+(39117969*z.du+((-50)*z.joint+((-1019641)*z.sr+((-9652359)*z.x10+((-12163137)*z.x14+(19304117*z.x15+((-19813251)*z.x17+(10969374*z.x18+((-69390859)*z.x19+(2335810*z.x27+((-80652459)*z.x4+((-30323473)*z.x5+(47251074*z.x6+((-2335810)*z.x8+((-664315)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give79 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F425 z:=by
 have h:=pay ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYd⟩⟩
 change 14106981564416+((-6563435)*z.cr+(102462799*z.db+((-9916703549)*z.dt+(45628496*z.du+((-15565055)*z.joint+((-14152344)*z.x10+((-26906982)*z.x14+(2646507*z.x15+((-18946441)*z.x17+(13453466*z.x18+((-37692921)*z.x19+((-1622633)*z.x27+((-146106668)*z.x4+((-48041644)*z.x5+(94501058*z.x6+(1622633*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give80 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F426 z:=by
 have h:=pay ⟨100000000,52200683,-100000000,18657232,31483686,49080310,-16145741,-8012267,175667,-62345709,0,100000000,-11134042,138715,1947883,0,305251⟩ (310584) ⟨by decide,by decide,by decide,uDFH⟩
 change 14302525201760+((-175667)*z.cr+(84943891*z.db+((-84380219)*z.dt+(50140918*z.du+(62345709*z.joint+((-310584)*z.mix+((-305251)*z.sr+((-9328616)*z.x10+((-16145741)*z.x14+((-80563996)*z.x15+((-31483686)*z.x17+(13570534*z.x18+(116073772*z.x19+(8012267*z.x20+((-100000000)*z.x4+((-52200683)*z.x5+(100000000*z.x6)))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50140918:ℚ)*hz
theorem give81 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F427 z:=by
 have h:=pay ⟨50744401,16934062,-100000000,18795834,31261785,83067248,-16977271,-7428029,773739,-100000000,0,100000000,-10489671,55284,1211453,29044,342736⟩ (498445) ⟨by decide,by decide,by decide,uDDF⟩
 change 14400743153280+((-773739)*z.cr+(85830724*z.db+((-85600248)*z.dt+(50057619*z.du+(100000000*z.joint+((-498445)*z.mix+((-342736)*z.sr+((-9397917)*z.x10+((-16977271)*z.x14+((-114329033)*z.x15+((-31261785)*z.x17+(13705829*z.x18+(183690452*z.x19+(7428029*z.x20+((-50744401)*z.x4+((-16934062)*z.x5+(100000000*z.x6+((-29044)*z.xr))))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50057619:ℚ)*hz
theorem give82 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F428 z:=by
 have h:=pay ⟨100000000,65497052,-100000000,22357872,27648803,-50000000,-18120664,3337,3284598,0,0,100000000,-10215953,6225,0,1485197,646712⟩ (0) ⟨by decide,by decide,by decide,uBC4⟩
 change 14856548253696+((-3284598)*z.cr+(90485211*z.db+((-90458511)*z.dt+(50006675*z.du+((-646712)*z.sr+((-11178936)*z.x10+((-18120664)*z.x14+(22351197*z.x15+((-27648803)*z.x17+(14165196*z.x18+((-86516393)*z.x19+((-3337)*z.x20+((-100000000)*z.x4+((-65497052)*z.x5+(100000000*z.x6+((-1485197)*z.xr))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give83 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F429 z:=by
 have h:=pay ⟨100000000,65497052,-100000000,22357872,27648803,-50000000,-18120664,3337,3284598,0,0,100000000,-10215953,6225,0,1485197,646712⟩ (0) ⟨by decide,by decide,by decide,uBC4⟩
 change 14856548253696+((-3284598)*z.cr+(90485211*z.db+((-90458511)*z.dt+(50006675*z.du+((-646712)*z.sr+((-11178936)*z.x10+((-18120664)*z.x14+(22351197*z.x15+((-27648803)*z.x17+(14165196*z.x18+((-86516393)*z.x19+(3337*z.x27+((-100000000)*z.x4+((-65497052)*z.x5+(100000000*z.x6+((-3337)*z.x8+((-1485197)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give84 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F430 z:=by
 have h:=pay ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ ⟨by decide,by decide,by decide,uDDj⟩
 change 14856976584448+((-2242107)*z.cr+(90891784*z.db+((-90734408)*z.dt+(50039344*z.du+(3114286*z.joint+((-1274517)*z.sr+((-12351628)*z.x10+((-16149184)*z.x14+((-14715499)*z.x15+((-25336088)*z.x17+(12522192*z.x18+((-8427282)*z.x19+((-100000000)*z.x4+((-4547970)*z.x5+(100000000*z.x6+((-847497)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give85 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F431 z:=by
 have h:=pay ⟨100000000,65275436,-100000000,29191104,20973882,-50000000,-28554940,5768749,6917188,0,0,100000000,164986,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE5⟩⟩
 change 14884512202752+((-6917188)*z.cr+(107911030*z.db+((-107251086)*z.dt+(50164986*z.du+((-14595552)*z.x10+((-28554940)*z.x14+(29026118*z.x15+((-20973882)*z.x17+(14194977*z.x18+((-93221095)*z.x19+((-5768749)*z.x20+((-100000000)*z.x4+((-65275436)*z.x5+(100000000*z.x6))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give86 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F432 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 14944162545664+((-7051567)*z.cr+(107072946*z.db+((-107833762)*z.dt+(49607333*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+((-404926)*z.x27+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6+(404926*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give87 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F433 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 14944162545664+((-7051567)*z.cr+(107072946*z.db+((-107023910)*z.dt+(50012259*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+(404926*z.x20+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50012259:ℚ)*hz
theorem give88 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F434 z:=by
 have h:=pay ⟨33533650,66267,-100000000,23337800,29980605,-53252138,-10129583,2945647,5966549,-1,578614,-4118937,-18513609,0,1985512,163647,402287⟩ ⟨by decide,by decide,by decide,uDFF⟩
 change 15017345383680+((-578614)*z.back+((-5966549)*z.cr+(86785788*z.db+(134725706*z.dt+(53318405*z.du+(z.joint+((-402287)*z.sr+((-11668900)*z.x10+((-10129583)*z.x14+(23271533*z.x15+((-29980605)*z.x17+(14321596*z.x18+((-90845267)*z.x19+(2945647*z.x27+((-33533650)*z.x4+((-66267)*z.x5+(100000000*z.x6+((-2945647)*z.x8+((-163647)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give89 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F435 z:=by
 have h:=pay ⟨100000000,66159118,-100000000,25849386,24698515,-50528676,-6344745,0,11484478,0,0,100000000,-22431415,69528560,1355136,0,268212⟩ (992355) ⟨by decide,by decide,by decide,uDEU⟩
 change 15088383033344+((-11484478)*z.cr+(82742032*z.db+((-80550428)*z.dt+(50547901*z.du+((-992355)*z.mix+((-268212)*z.sr+((-12924693)*z.x10+((-6344745)*z.x14+(25830161*z.x15+((-24698515)*z.x17+((-20376200)*z.x18+((-55982637)*z.x19+((-100000000)*z.x4+((-66159118)*z.x5+(100000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give90 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F436 z:=by
 have h:=pay ⟨100000000,65218938,-100000000,27296770,22735991,-28876815,-10622020,0,509893,0,0,100000000,-18201522,0,2058656,0,1140195⟩ (0) (7135837) ⟨by decide,by decide,by decide,uDFI⟩
 change 15111903065088+((-509893)*z.cr+(87951551*z.db+((-87820507)*z.dt+(50032761*z.du+((-1140195)*z.sr+((-13648385)*z.x10+((-10622020)*z.x14+(6140824*z.x15+((-22735991)*z.x17+(14411771*z.x18+((-49429410)*z.x19+((-7135837)*z.x23+((-100000000)*z.x4+((-65218938)*z.x5+(100000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give91 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F437 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 15119130034176+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+((-14393139)*z.x20+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give92 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F438 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 15119130034176+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+(14393139*z.x27+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6+((-14393139)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give93 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F439 z:=by
 have h:=pay ⟨100000000,65944854,-100000000,26796862,23575818,-50359370,-7779527,0,9269054,55947613,0,100000000,-21142479,5051796,1334018,615701,192124⟩ (828656) ⟨by decide,by decide,by decide,uDFa⟩
 change 15163546058880+((-9269054)*z.cr+(84949069*z.db+((-83458349)*z.dt+(50372680*z.du+((-55947613)*z.joint+((-828656)*z.mix+((-192124)*z.sr+((-13398431)*z.x10+((-7779527)*z.x14+(26783552*z.x15+((-23575818)*z.x17+(11935105*z.x18+((-89078027)*z.x19+((-100000000)*z.x4+((-65944854)*z.x5+(100000000*z.x6+((-615701)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give94 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F440 z:=by
 have h:=pay ⟨100000000,7812228,-100000000,23507302,27175860,-50618864,-15521817,3255101,2227281,100000000,0,100000000,-13538107,0,1129448,14576,860433⟩ (229560) ⟨by decide,by decide,by decide,uBDW⟩
 change 15235841718784+((-2227281)*z.cr+(89712281*z.db+((-86979633)*z.dt+(50683162*z.du+((-100000000)*z.joint+((-229560)*z.mix+((-860433)*z.sr+((-11753651)*z.x10+((-15521817)*z.x14+(23443004*z.x15+((-27175860)*z.x17+(14529962*z.x18+((-88591830)*z.x19+((-3255101)*z.x20+((-100000000)*z.x4+((-7812228)*z.x5+(100000000*z.x6+((-14576)*z.xr))))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give95 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F441 z:=by
 have h:=pay ⟨100000000,7812228,-100000000,23507302,27175860,-50618864,-15521817,3255101,2227281,100000000,0,100000000,-13538107,0,1129448,14576,860433⟩ (229560) ⟨by decide,by decide,by decide,uBDW⟩
 change 15235841718784+((-2227281)*z.cr+(89712281*z.db+((-86979633)*z.dt+(50683162*z.du+((-100000000)*z.joint+((-229560)*z.mix+((-860433)*z.sr+((-11753651)*z.x10+((-15521817)*z.x14+(23443004*z.x15+((-27175860)*z.x17+(14529962*z.x18+((-88591830)*z.x19+(3255101*z.x27+((-100000000)*z.x4+((-7812228)*z.x5+(100000000*z.x6+((-3255101)*z.x8+((-14576)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give96 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 256 d C E -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F442 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,27197022,22855169,-50000000,-10828396,0,1918576,-100000000,0,100000000,-18815500,0,2553618,24410,837018⟩ (234068) (27442633) ⟨by decide,by decide,by decide,uDDe⟩
 change 15542592672256+((-1918576)*z.cr+(88077609*z.db+((-87868845)*z.dt+(50052191*z.du+(100000000*z.joint+((-234068)*z.mix+((-837018)*z.sr+((-13598511)*z.x10+((-10828396)*z.x14+(27144831*z.x15+((-22855169)*z.x17+(14821948*z.x18+((-91966779)*z.x19+((-27442633)*z.x23+((-100000000)*z.x4+((-100000000)*z.x5+(100000000*z.x6+((-24410)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give97 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F443 z:=by
 have h:=pay ⟨100000000,18720924,-100000000,1703842,48395614,49900543,1604386,0,12438380,-100000000,2125524,3180169,-31741436,0,2607003,152032,794701⟩ ⟨by decide,by decide,by decide,uDEL⟩
 change 15801828455936+((-2125524)*z.back+((-12438380)*z.cr+(50198912*z.db+(143838574*z.dt+(50099456*z.du+(100000000*z.joint+((-794701)*z.sr+((-851921)*z.x10+(1604386*z.x14+((-98296157)*z.x15+((-48395614)*z.x17+(15068525*z.x18+(133128175*z.x19+((-100000000)*z.x4+((-18720924)*z.x5+(100000000*z.x6+((-152032)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give98 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F444 z:=by
 have h:=pay ⟨100000000,152350,-100000000,25474260,28791544,-54113454,-20212707,0,3327377,-83084900,0,100000000,-10122303,100000000,146457,0,1178834⟩ (0) ⟨by decide,by decide,by decide,uDE2⟩
 change 15904581666816+((-3327377)*z.cr+(99952771*z.db+((-82889555)*z.dt+(54265804*z.du+(83084900*z.joint+((-1178834)*z.sr+((-12737130)*z.x10+((-20212707)*z.x14+(25321910*z.x15+((-28791544)*z.x17+((-34832495)*z.x18+((-44602869)*z.x19+((-100000000)*z.x4+((-152350)*z.x5+(100000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give99 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F445 z:=by
 have h:=pay ⟨100000000,65423974,-100000000,26324694,25284821,61789205,-14093618,5089845,2770987,0,0,100000000,-16509194,0,2284870,330115,1130291⟩ ⟨by decide,by decide,by decide,uBDS⟩
 change 16044760213696+((-2770987)*z.cr+(92027827*z.db+((-85589767)*z.dt+(51609515*z.du+((-1130291)*z.sr+((-13162347)*z.x10+((-14093618)*z.x14+((-87074026)*z.x15+((-25284821)*z.x17+(15301406*z.x18+(133561825*z.x19+((-5089845)*z.x20+((-100000000)*z.x4+((-65423974)*z.x5+(100000000*z.x6+((-330115)*z.xr))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIe (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F446 z:=by
 have h:=pay ⟨100000000,65423974,-100000000,26324694,25284821,61789205,-14093618,5089845,2770987,0,0,100000000,-16509194,0,2284870,330115,1130291⟩ ⟨by decide,by decide,by decide,uBDS⟩
 change 16044760213696+((-2770987)*z.cr+(92027827*z.db+((-85589767)*z.dt+(51609515*z.du+((-1130291)*z.sr+((-13162347)*z.x10+((-14093618)*z.x14+((-87074026)*z.x15+((-25284821)*z.x17+(15301406*z.x18+(133561825*z.x19+(5089845*z.x27+((-100000000)*z.x4+((-65423974)*z.x5+(100000000*z.x6+((-5089845)*z.x8+((-330115)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIf (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F447 z:=by
 have h:=pay ⟨70418025,62247152,-76116005,21051656,40608481,-61654006,0,0,16376656,100000000,1497423,3760750,-37065376,8390246,2505864,2052759,1395309⟩ ⟨by decide,by decide,by decide,uDDD⟩
 change 19433252602880+((-1497423)*z.back+((-16376656)*z.cr+(82711793*z.db+(156407255*z.dt+(61660137*z.du+((-100000000)*z.joint+((-1395309)*z.sr+((-10525828)*z.x10+(21045525*z.x15+((-40608481)*z.x17+(14337565*z.x18+((-97037096)*z.x19+((-70418025)*z.x4+((-62247152)*z.x5+(76116005*z.x6+((-2052759)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F448 z:=by
 have h:=pay ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9A⟩⟩
 change 20240098394112+((-9472589)*z.cr+(145669930*z.db+((-9880493874)*z.dt+(64850070*z.du+((-50)*z.joint+((-19663499)*z.x10+((-38604974)*z.x14+((-19120679)*z.x15+((-28410960)*z.x17+(19302462*z.x18+((-9472064)*z.x19+((-2887888)*z.x27+((-83707998)*z.x4+((-72780253)*z.x5+(135474716*z.x6+(2887888*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F449 z:=by
 have h:=pay ⟨100000000,14846702,-52359309,21578434,44271999,-65758310,919990,0,18835130,-42016512,1429216,8222217,-39628523,10132683,2740033,134581,479421⟩ (1642719) ⟨by decide,by decide,by decide,uDCy⟩
 change 20294770073728+((-1429216)*z.back+((-18835130)*z.cr+(86508877*z.db+(160448421*z.dt+(65850433*z.du+(42016512*z.joint+((-1642719)*z.mix+((-479421)*z.sr+((-10789217)*z.x10+(919990*z.x14+(21486311*z.x15+((-44271999)*z.x17+(14287925*z.x18+((-101532546)*z.x19+((-100000000)*z.x4+((-14846702)*z.x5+(52359309*z.x6+((-134581)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIg (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F450 z:=by
 have h:=pay ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnv⟩⟩
 change 20585873670144+((-10067052)*z.cr+(147228879*z.db+((-9876512453)*z.dt+(66895690*z.du+((-50)*z.joint+((-19750934)*z.x10+((-39264488)*z.x14+((-19263173)*z.x15+((-28960655)*z.x17+(19632219*z.x18+((-10066528)*z.x19+((-1566833)*z.x27+((-162612507)*z.x4+((-76298920)*z.x5+(84725426*z.x6+(1566833*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIh (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.trial):F451 z:=by
 have h:=pay ⟨100000000,72234645,-80521203,22620080,42785814,-31707723,-22825550,1636243,25289704,0,1202544,4358162,-16500612,7929410,1580156,0,0⟩ (0) (3679435) ⟨by decide,by decide,by decide,uDCo⟩
 change 20618285387648+((-1202544)*z.back+((-25289704)*z.cr+(110851524*z.db+(142055728*z.dt+(65405894*z.du+((-3679435)*z.trial+((-11310040)*z.x10+((-22825550)*z.x14+((-11078091)*z.x15+((-42785814)*z.x17+(15698376*z.x18+((-36328008)*z.x19+(1636243*z.x27+((-100000000)*z.x4+((-72234645)*z.x5+(80521203*z.x6+((-1636243)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwR (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F452 z:=by
 have h:=pay ⟨100000000,66726676,-23580950,30186426,34838712,-64980582,-39718743,2473432,14434627,100000000,1679261,-2283100,44555,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDFl⟩⟩
 change 20800700678144+((-1679261)*z.back+((-14434627)*z.cr+(134930307*z.db+(129736445*z.dt+(65025138*z.du+((-100000000)*z.joint+((-15093213)*z.x10+((-39718743)*z.x14+(30141870*z.x15+((-34838712)*z.x17+(19837094*z.x18+((-114959546)*z.x19+(2473432*z.x27+((-100000000)*z.x4+((-66726676)*z.x5+(23580950*z.x6+((-2473432)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F453 z:=by
 have h:=pay ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,uBYb⟩
 change 21508159884736+((-11495864)*z.cr+(123435216*z.db+((-9835838076)*z.dt+(71899285*z.du+((-70042072)*z.joint+((-995798)*z.sr+((-19878101)*z.x10+((-11779729)*z.x14+(39755601*z.x15+((-32143083)*z.x17+(17524245*z.x18+((-129178530)*z.x19+((-51536180)*z.x4+((-94734527)*z.x5+(143797368*z.x6+((-1903317)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwS (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F454 z:=by
 have h:=pay ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,uDd3⟩
 change 22738324675264+((-12954346)*z.cr+(128447325*z.db+((-118128049)*z.dt+(77580069*z.du+((-50)*z.joint+((-719683)*z.sr+((-17763149)*z.x10+((-15340958)*z.x14+((-16756207)*z.x15+((-42053771)*z.x17+(21684858*z.x18+((-30226215)*z.x19+((-100000360)*z.x4+((-350)*z.x5+(93793538*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIj (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F455 z:=by
 have h:=pay ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnu⟩⟩
 change 22961654333440+((-11188665)*z.cr+(164407449*z.db+((-9862433133)*z.dt+(74583365*z.du+((-50)*z.joint+((-22103863)*z.x10+((-43795930)*z.x14+((-21452933)*z.x15+((-32196067)*z.x17+(21897940*z.x18+((-11188141)*z.x19+((-1820428)*z.x27+((-167421866)*z.x4+((-83703824)*z.x5+(82177633*z.x6+(1820428*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
