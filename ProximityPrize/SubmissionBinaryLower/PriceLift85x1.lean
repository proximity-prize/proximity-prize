import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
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
theorem give55 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F401 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,uD0W⟩
 change 7339371696896+((-1498618)*z.cr+(44802728*z.db+((-19946518232)*z.dt+(24571124*z.du+((-18381216)*z.joint+((-554858)*z.sr+((-5890677)*z.x10+((-8450250)*z.x14+(11780154*z.x15+((-12789770)*z.x17+(6999343*z.x18+((-43349421)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6+((-580646)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give56 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F402 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=512) (by decide))⟩
 change 7339857080320+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give57 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F403 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=1024) (by decide))⟩
 change 7340182331392+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give58 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F404 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(uAnI (P:=2048) (by decide))⟩
 change 7340832833536+((-7612590)*z.cr+(39179668*z.db+((-19940895172)*z.dt+(24571124*z.du+((-28934228)*z.joint+((-609000)*z.sr+((-6142706)*z.x10+((-2323132)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5172505*z.x18+((-42026641)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give59 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F405 z:=by
 have h:=pay ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,uBYY⟩
 change 7386855253632+((-825902)*z.cr+(42085494*z.db+((-19943800990)*z.dt+(24571126*z.du+((-28157340)*z.joint+((-489234)*z.sr+((-5229199)*z.x10+((-7055970)*z.x14+(10457196*z.x15+((-14112728)*z.x17+(7044594*z.x18+((-42071714)*z.x19+((-17514866)*z.x4+((-31253772)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give60 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F406 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDdr (P:=1024) (by decide))⟩⟩
 change 7548181676032+((-3581460)*z.cr+(53947798*z.db+((-19953091070)*z.dt+(25214182*z.du+((-100)*z.joint+((-7168036)*z.x10+((-14397544)*z.x14+((-7248104)*z.x15+((-10878110)*z.x17+(7198507*z.x18+((-3580409)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give61 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F407 z:=by
 have h:=pay ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYc⟩⟩
 change 7548346302464+((-3556958)*z.cr+(54049780*z.db+((-19953092764)*z.dt+(25239254*z.du+((-21646298)*z.joint+((-7206393)*z.x10+((-14397740)*z.x14+(14411586*z.x15+((-10826468)*z.x17+(7198664*z.x18+((-46848304)*z.x19+(1785986*z.x27+((-44831560)*z.x4+((-12413828)*z.x5+(50476106*z.x6+((-1785986)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give62 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F408 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDdt⟩⟩
 change 7637796126720+((-3923418)*z.cr+(54136352*z.db+((-19953279624)*z.dt+(25214182*z.du+((-100)*z.joint+((-7176745)*z.x10+((-14568680)*z.x14+((-7111146)*z.x15+((-10860692)*z.x17+(7283970*z.x18+((-3922370)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give63 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F409 z:=by
 have h:=pay ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩ ⟨by decide,by decide,by decide,uD0T⟩
 change 7939507179904+((-3572120)*z.cr+(41548692*z.db+((-19940691972)*z.dt+(25214180*z.du+((-55141938)*z.joint+((-198446)*z.sr+((-5805843)*z.x10+((-4722826)*z.x14+(11610488*z.x15+((-13602494)*z.x17+(7571650*z.x18+((-44395120)*z.x19+(2357838*z.x27+((-64805712)*z.x4+((-32400198)*z.x5+(50425964*z.x6+((-2357838)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give64 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F410 z:=by
 have h:=pay ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩ ⟨by decide,by decide,by decide,uC7W⟩
 change 8016918975040+((-488608)*z.back+((-1251404)*z.cr+(44008834*z.db+(54488846*z.dt+(26856454*z.du+((-100)*z.joint+((-1047358)*z.sr+((-4554853)*z.x10+((-8042674)*z.x14+(9108506*z.x15+((-17746748)*z.x17+(6944119*z.x18+((-42907879)*z.x19+((-38362946)*z.x4+((-34607530)*z.x5+(32500442*z.x6+((-202466)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give65 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F411 z:=by
 have h:=pay ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,uC7S⟩
 change 8098472758848+((-494658)*z.back+((-4946114)*z.cr+(39759824*z.db+(57417612*z.dt+(27189268*z.du+((-100)*z.joint+((-280036)*z.sr+((-4584629)*z.x10+((-3401298)*z.x14+(9168058*z.x15+((-18020010)*z.x17+(7723282*z.x18+((-44079408)*z.x19+((-37081080)*z.x4+((-35035046)*z.x5+(32904888*z.x6+((-189248)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give66 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F412 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ (250758) ⟨by decide,by decide,by decide,uCXd⟩
 change 8182146596352+((-501900)*z.back+((-287038)*z.cr+(42953742*z.db+(60922842*z.dt+(27587590*z.du+((-100)*z.joint+((-501516)*z.mix+((-333418)*z.sr+((-4527347)*z.x10+((-6311458)*z.x14+(9053494*z.x15+((-18532896)*z.x17+(7803058*z.x18+((-44442942)*z.x19+((-35546908)*z.x4+((-35546708)*z.x5+(33388940*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give67 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F413 z:=by
 have h:=pay ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,uC7O⟩
 change 8190941231680+((-501900)*z.back+((-4812452)*z.cr+(43410526*z.db+(60922846*z.dt+(27587590*z.du+((-100)*z.joint+((-427830)*z.sr+((-6571981)*z.x10+((-2678974)*z.x14+(13142762*z.x15+((-14443628)*z.x17+(6527955*z.x18+((-47257107)*z.x19+((-35546908)*z.x4+((-35546708)*z.x5+(33388940*z.x6+((-1071042)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give68 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F414 z:=by
 have h:=pay ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ (0) ⟨by decide,by decide,by decide,uCXe⟩
 change 8226260123648+((-498874)*z.back+((-1573410)*z.cr+(43883558*z.db+(59457762*z.dt+(27421104*z.du+((-100)*z.joint+((-702052)*z.sr+((-3967370)*z.x10+((-8527714)*z.x14+(7933540*z.x15+((-19486364)*z.x17+(7845173*z.x18+((-43198617)*z.x19+((-36188146)*z.x4+((-35332848)*z.x5+(33186620*z.x6+((-281420)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give69 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F415 z:=by
 have h:=pay ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ (199265) ⟨by decide,by decide,by decide,uCXc⟩
 change 8345691962176+((-507870)*z.back+((-4004892)*z.cr+(43280710*z.db+(63811574*z.dt+(27915854*z.du+((-100)*z.joint+((-398530)*z.mix+((-220458)*z.sr+((-6359680)*z.x10+((-2645496)*z.x14+(12718162*z.x15+((-15196494)*z.x17+(6763439*z.x18+((-47396257)*z.x19+((-34282566)*z.x4+((-35968378)*z.x5+(33787856*z.x6+((-630892)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give70 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F416 z:=by
 have h:=pay ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,uBWm⟩
 change 8423669315072+((-493948)*z.back+((-9280142)*z.cr+(37122136*z.db+(57073272*z.dt+(27150138*z.du+((-100)*z.joint+((-756576)*z.sr+((-4985999)*z.x10+(9970798*z.x15+((-17178140)*z.x17+(5763484*z.x18+((-42883220)*z.x19+((-37231792)*z.x4+((-31412840)*z.x5+(32857336*z.x6+((-354336)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give71 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F417 z:=by
 have h:=pay ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,(uDdq (P:=2048) (by decide))⟩
 change 8637545181184+((-8915648)*z.cr+(46794026*z.db+((-19930229434)*z.dt+(29141148*z.du+((-100)*z.joint+((-713244)*z.sr+((-7402007)*z.x10+((-2848864)*z.x14+((-2549794)*z.x15+((-14337134)*z.x17+(6096225*z.x18+((-15333771)*z.x19+((-65406306)*z.x4+((-2703402)*z.x5+(58279898*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give72 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F418 z:=by
 have h:=pay ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,uC7T⟩
 change 8786457156096+((-502950)*z.back+((-5769364)*z.cr+(40732478*z.db+(61430890*z.dt+(27645322*z.du+((-42201790)*z.joint+((-320514)*z.sr+((-4841073)*z.x10+((-3405010)*z.x14+(9680946*z.x15+((-17963176)*z.x17+(8379390*z.x18+((-45704458)*z.x19+((-35324546)*z.x4+((-35620868)*z.x5+(33459098*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give73 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F419 z:=by
 have h:=pay ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ (310753) ⟨by decide,by decide,by decide,uCXb⟩
 change 8942384844352+((-502910)*z.back+((-7344620)*z.cr+(40716632*z.db+(61411764*z.dt+(27643150*z.du+((-55284198)*z.joint+((-621506)*z.mix+((-141438)*z.sr+((-5583983)*z.x10+((-1905516)*z.x14+(11166766*z.x15+((-16475184)*z.x17+(6663547*z.x18+((-45472263)*z.x19+((-35332918)*z.x4+((-35618076)*z.x5+(33456456*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give74 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F420 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,uDdw⟩
 change 8993069296576+((-432056)*z.cr+(53595794*z.db+((-19931059754)*z.dt+(30634010*z.du+((-21124892)*z.joint+((-513782)*z.sr+((-7130991)*z.x10+((-8699802)*z.x14+(14260784*z.x15+((-16372028)*z.x17+(8576410*z.x18+((-53470006)*z.x19+((-70532546)*z.x4+((-5266522)*z.x5+(61265622*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give75 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F421 z:=by
 have h:=pay ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrM⟩⟩
 change 9106133876736+((-4223494)*z.cr+(65806704*z.db+((-19943686944)*z.dt+(30529940*z.du+((-100)*z.joint+((-8939157)*z.x10+((-17398450)*z.x14+((-8556734)*z.x15+((-12651626)*z.x17+(8684286*z.x18+((-4222444)*z.x19+(2373762*z.x27+((-35277264)*z.x4+((-5031532)*z.x5+(61057478*z.x6+((-2373762)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give76 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F422 z:=by
 have h:=pay ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uDds (P:=1024) (by decide))⟩⟩
 change 9114897874944+((-4251156)*z.cr+(65359268*z.db+((-19943198476)*z.dt+(30540198*z.du+((-100)*z.joint+((-8709879)*z.x10+((-17399312)*z.x14+((-8781488)*z.x15+((-13120440)*z.x17+(8692644*z.x18+((-4250108)*z.x19+(2139786*z.x27+((-70114168)*z.x4+((-5054694)*z.x5+(61077996*z.x6+((-2139786)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give77 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F423 z:=by
 have h:=pay ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9B⟩⟩
 change 9337259950080+((-5166218)*z.cr+(67432930*z.db+((-19945616914)*z.dt+(30454004*z.du+((-60905908)*z.joint+((-9584708)*z.x10+((-17809510)*z.x14+(19168216*z.x15+((-11284588)*z.x17+(8904705*z.x18+((-58525725)*z.x19+(4105758*z.x27+((-69690484)*z.x4+((-4840426)*z.x5+(60905608*z.x6+((-4105758)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give78 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F424 z:=by
 have h:=pay ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,uBXB⟩
 change 11502259721536+((-1257436)*z.cr+(70585824*z.db+((-9914113948)*z.dt+(39117969*z.du+((-50)*z.joint+((-1019641)*z.sr+((-9652359)*z.x10+((-12163137)*z.x14+(19304117*z.x15+((-19813251)*z.x17+(10969374*z.x18+((-69390859)*z.x19+(2335810*z.x27+((-80652459)*z.x4+((-30323473)*z.x5+(47251074*z.x6+((-2335810)*z.x8+((-664315)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give79 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F425 z:=by
 have h:=pay ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBYd⟩⟩
 change 14106981564416+((-6563435)*z.cr+(102462799*z.db+((-9916703549)*z.dt+(45628496*z.du+((-15565055)*z.joint+((-14152344)*z.x10+((-26906982)*z.x14+(2646507*z.x15+((-18946441)*z.x17+(13453466*z.x18+((-37692921)*z.x19+((-1622633)*z.x27+((-146106668)*z.x4+((-48041644)*z.x5+(94501058*z.x6+(1622633*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give80 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F426 z:=by
 exact (le_refl (0:ℚ))
theorem give81 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F427 z:=by
 have h:=pay ⟨50744401,16934062,-100000000,18795834,31261785,83067248,-16977271,-7428029,773739,-100000000,0,100000000,-10489671,55284,1211453,29044,342736⟩ (498445) ⟨by decide,by decide,by decide,uDDF⟩
 change 14400743153280+((-773739)*z.cr+(85830724*z.db+((-85600248)*z.dt+(50057619*z.du+(100000000*z.joint+((-498445)*z.mix+((-342736)*z.sr+((-9397917)*z.x10+((-16977271)*z.x14+((-114329033)*z.x15+((-31261785)*z.x17+(13705829*z.x18+(183690452*z.x19+(7428029*z.x20+((-50744401)*z.x4+((-16934062)*z.x5+(100000000*z.x6+((-29044)*z.xr))))))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50057619:ℚ)*hz
theorem give82 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F428 z:=by
 exact (le_refl (0:ℚ))
theorem give83 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F429 z:=by
 have h:=pay ⟨100000000,65497052,-100000000,22357872,27648803,-50000000,-18120664,3337,3284598,0,0,100000000,-10215953,6225,0,1485197,646712⟩ (0) ⟨by decide,by decide,by decide,uBC4⟩
 change 14856548253696+((-3284598)*z.cr+(90485211*z.db+((-90458511)*z.dt+(50006675*z.du+((-646712)*z.sr+((-11178936)*z.x10+((-18120664)*z.x14+(22351197*z.x15+((-27648803)*z.x17+(14165196*z.x18+((-86516393)*z.x19+(3337*z.x27+((-100000000)*z.x4+((-65497052)*z.x5+(100000000*z.x6+((-3337)*z.x8+((-1485197)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give84 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F430 z:=by
 have h:=pay ⟨100000000,4547970,-100000000,24703256,25336088,-10620589,-16149184,0,2242107,-3114286,0,100000000,-12188005,3292805,501711,847497,1274517⟩ ⟨by decide,by decide,by decide,uDDj⟩
 change 14856976584448+((-2242107)*z.cr+(90891784*z.db+((-90734408)*z.dt+(50039344*z.du+(3114286*z.joint+((-1274517)*z.sr+((-12351628)*z.x10+((-16149184)*z.x14+((-14715499)*z.x15+((-25336088)*z.x17+(12522192*z.x18+((-8427282)*z.x19+((-100000000)*z.x4+((-4547970)*z.x5+(100000000*z.x6+((-847497)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give85 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F431 z:=by
 have h:=pay ⟨100000000,65275436,-100000000,29191104,20973882,-50000000,-28554940,5768749,6917188,0,0,100000000,164986,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE5⟩⟩
 change 14884512202752+((-6917188)*z.cr+(107911030*z.db+((-107251086)*z.dt+(50164986*z.du+((-14595552)*z.x10+((-28554940)*z.x14+(29026118*z.x15+((-20973882)*z.x17+(14194977*z.x18+((-93221095)*z.x19+((-5768749)*z.x20+((-100000000)*z.x4+((-65275436)*z.x5+(100000000*z.x6))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give86 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F432 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 14944162545664+((-7051567)*z.cr+(107072946*z.db+((-107833762)*z.dt+(49607333*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+((-404926)*z.x27+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6+(404926*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give87 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F433 z:=by
 have h:=pay ⟨57895058,63722333,-100000000,28493256,21519003,-33412290,-28567431,-404926,7051567,-17,0,100000000,63703,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDD⟩⟩
 change 14944162545664+((-7051567)*z.cr+(107072946*z.db+((-107023910)*z.dt+(50012259*z.du+(17*z.joint+((-14246628)*z.x10+((-28567431)*z.x14+(11893287*z.x15+((-21519003)*z.x17+(14251864*z.x18+((-59557441)*z.x19+(404926*z.x20+((-57895058)*z.x4+((-63722333)*z.x5+(100000000*z.x6)))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h + (50012259:ℚ)*hz
theorem give88 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F434 z:=by
 exact (le_refl (0:ℚ))
theorem give89 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F435 z:=by
 exact (le_refl (0:ℚ))
theorem give90 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F436 z:=by
 exact (le_refl (0:ℚ))
theorem give91 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F437 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 15119130034176+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+((-14393139)*z.x20+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6)))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give92 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F438 z:=by
 have h:=pay ⟨100000000,206362,-100000000,28590342,21616020,6057440,-29043814,14393139,7984447,69014319,0,100000000,206362,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCz⟩⟩
 change 15119130034176+((-7984447)*z.cr+(107840518*z.db+((-107015070)*z.dt+(50206362*z.du+((-69014319)*z.joint+((-14295171)*z.x10+((-29043814)*z.x14+((-27673460)*z.x15+((-21616020)*z.x17+(14418726*z.x18+(19312174*z.x19+(14393139*z.x27+((-100000000)*z.x4+((-206362)*z.x5+(100000000*z.x6+((-14393139)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give93 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F439 z:=by
 exact (le_refl (0:ℚ))
theorem give94 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F440 z:=by
 exact (le_refl (0:ℚ))
theorem give95 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F441 z:=by
 have h:=pay ⟨100000000,7812228,-100000000,23507302,27175860,-50618864,-15521817,3255101,2227281,100000000,0,100000000,-13538107,0,1129448,14576,860433⟩ (229560) ⟨by decide,by decide,by decide,uBDW⟩
 change 15235841718784+((-2227281)*z.cr+(89712281*z.db+((-86979633)*z.dt+(50683162*z.du+((-100000000)*z.joint+((-229560)*z.mix+((-860433)*z.sr+((-11753651)*z.x10+((-15521817)*z.x14+(23443004*z.x15+((-27175860)*z.x17+(14529962*z.x18+((-88591830)*z.x19+(3255101*z.x27+((-100000000)*z.x4+((-7812228)*z.x5+(100000000*z.x6+((-3255101)*z.x8+((-14576)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give96 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F442 z:=by
 exact (le_refl (0:ℚ))
theorem give97 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F443 z:=by
 exact (le_refl (0:ℚ))
theorem give98 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F444 z:=by
 have h:=pay ⟨100000000,152350,-100000000,25474260,28791544,-54113454,-20212707,0,3327377,-83084900,0,100000000,-10122303,100000000,146457,0,1178834⟩ (0) ⟨by decide,by decide,by decide,uDE2⟩
 change 15904581666816+((-3327377)*z.cr+(99952771*z.db+((-82889555)*z.dt+(54265804*z.du+(83084900*z.joint+((-1178834)*z.sr+((-12737130)*z.x10+((-20212707)*z.x14+(25321910*z.x15+((-28791544)*z.x17+((-34832495)*z.x18+((-44602869)*z.x19+((-100000000)*z.x4+((-152350)*z.x5+(100000000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give99 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F445 z:=by
 have h:=pay ⟨100000000,65423974,-100000000,26324694,25284821,61789205,-14093618,5089845,2770987,0,0,100000000,-16509194,0,2284870,330115,1130291⟩ ⟨by decide,by decide,by decide,uBDS⟩
 change 16044760213696+((-2770987)*z.cr+(92027827*z.db+((-85589767)*z.dt+(51609515*z.du+((-1130291)*z.sr+((-13162347)*z.x10+((-14093618)*z.x14+((-87074026)*z.x15+((-25284821)*z.x17+(15301406*z.x18+(133561825*z.x19+((-5089845)*z.x20+((-100000000)*z.x4+((-65423974)*z.x5+(100000000*z.x6+((-330115)*z.xr))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIe (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F446 z:=by
 have h:=pay ⟨100000000,65423974,-100000000,26324694,25284821,61789205,-14093618,5089845,2770987,0,0,100000000,-16509194,0,2284870,330115,1130291⟩ ⟨by decide,by decide,by decide,uBDS⟩
 change 16044760213696+((-2770987)*z.cr+(92027827*z.db+((-85589767)*z.dt+(51609515*z.du+((-1130291)*z.sr+((-13162347)*z.x10+((-14093618)*z.x14+((-87074026)*z.x15+((-25284821)*z.x17+(15301406*z.x18+(133561825*z.x19+(5089845*z.x27+((-100000000)*z.x4+((-65423974)*z.x5+(100000000*z.x6+((-5089845)*z.x8+((-330115)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIf (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F447 z:=by
 exact (le_refl (0:ℚ))
theorem uAwQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F448 z:=by
 have h:=pay ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uC9A⟩⟩
 change 20240098394112+((-9472589)*z.cr+(145669930*z.db+((-9880493874)*z.dt+(64850070*z.du+((-50)*z.joint+((-19663499)*z.x10+((-38604974)*z.x14+((-19120679)*z.x15+((-28410960)*z.x17+(19302462*z.x18+((-9472064)*z.x19+((-2887888)*z.x27+((-83707998)*z.x4+((-72780253)*z.x5+(135474716*z.x6+(2887888*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAfd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F449 z:=by
 exact (le_refl (0:ℚ))
theorem uCIg (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F450 z:=by
 have h:=pay ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnv⟩⟩
 change 20585873670144+((-10067052)*z.cr+(147228879*z.db+((-9876512453)*z.dt+(66895690*z.du+((-50)*z.joint+((-19750934)*z.x10+((-39264488)*z.x14+((-19263173)*z.x15+((-28960655)*z.x17+(19632219*z.x18+((-10066528)*z.x19+((-1566833)*z.x27+((-162612507)*z.x4+((-76298920)*z.x5+(84725426*z.x6+(1566833*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIh (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.trial):F451 z:=by
 exact (le_refl (0:ℚ))
theorem uAwR (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F452 z:=by
 exact (le_refl (0:ℚ))
theorem uCIi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F453 z:=by
 have h:=pay ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,uBYb⟩
 change 21508159884736+((-11495864)*z.cr+(123435216*z.db+((-9835838076)*z.dt+(71899285*z.du+((-70042072)*z.joint+((-995798)*z.sr+((-19878101)*z.x10+((-11779729)*z.x14+(39755601*z.x15+((-32143083)*z.x17+(17524245*z.x18+((-129178530)*z.x19+((-51536180)*z.x4+((-94734527)*z.x5+(143797368*z.x6+((-1903317)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwS (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F454 z:=by
 have h:=pay ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,uDd3⟩
 change 22738324675264+((-12954346)*z.cr+(128447325*z.db+((-118128049)*z.dt+(77580069*z.du+((-50)*z.joint+((-719683)*z.sr+((-17763149)*z.x10+((-15340958)*z.x14+((-16756207)*z.x15+((-42053771)*z.x17+(21684858*z.x18+((-30226215)*z.x19+((-100000360)*z.x4+((-350)*z.x5+(93793538*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCIj (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F455 z:=by
 have h:=pay ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnu⟩⟩
 change 22961654333440+((-11188665)*z.cr+(164407449*z.db+((-9862433133)*z.dt+(74583365*z.du+((-50)*z.joint+((-22103863)*z.x10+((-43795930)*z.x14+((-21452933)*z.x15+((-32196067)*z.x17+(21897940*z.x18+((-11188141)*z.x19+((-1820428)*z.x27+((-167421866)*z.x4+((-83703824)*z.x5+(82177633*z.x6+(1820428*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ek215k6:JRulesB72 .e .psi 128 ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ 16225 384062:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,un,ezr,erz,z0x0,z0x1,z0x3,Z13,yj,Z20]
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hK,h.b0,h.bi,h.cz,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,z0x3,Z13,yj]
     ·rcases step53 k (-1) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,z0x1,z0x3,Z13,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30,Z40]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ya,ez,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z30]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z21,Z22,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ezr,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z22,Z23]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z21,Z22,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z13,yj,Z20,Z21,Z23,Z30]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,Z14,yj]
  ·have yj:-256≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,rb,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z21]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z22,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z22,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z30,Z40,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z22,Z23]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.noGPay with Z40|⟨Z40,Z41⟩|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,hz.hw,z0x0,Z22,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z20,Z50]
       ·linarith only[le_max_right (T-2) 0,Z21,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z50,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ay,ezr,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ay,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z30]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[le_max_right (T-2) 0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,Z21,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,hz.hw,z0x0,z0x1,Z11,yj,Z23,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,Z21,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z23,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z40]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,un,rb,ez,ezr,az,hz.hw,z0x0,z0x1,Z11,Z12,yj]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.cash67 with Z20|⟨Z20,Z21⟩
   ·rcases h.noGPay with Z30|⟨Z30,Z31⟩|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z30]
    ·linarith only[le_max_right (T-2) 0,Z20,Z30]
    ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·linarith only[le_max_right (T-2) 0,Z20,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z30,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z20,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z11,yj,Z20,Z42,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z30,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z30,Z43]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,ue,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z21]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·linarith only[le_max_right (T-2) 0,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z31]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z11,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z10,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·rcases ubV hb0 (by decide) (-49) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,uk,cm,hg,ie,lf,z0x1,Z11,yj,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (127) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uk,yn,ya,cm,hg,ie,z0x1,Z11,yj,Z20,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,Z11,yj,Z30,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (70) with Z40|Z40
     ·rcases step53 i (0) with Z50|Z50
      ·rcases step53 e (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,Z20,Z40,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (69) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,Z20,Z50,Z70]
        ·rcases h.vCases with Z80|⟨Z80,Z81,Z82,Z83,Z84,Z85⟩
         ·linarith only[le_max_right (T-2) 0,h.q.hL,h.b0,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,z0x1,Z12,yj,Z20,Z60,Z70,Z80]
         ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,z0x0,Z20,Z40,Z81,Z83]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20,Z50]
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,Z12,yj,Z40,Z50]
      ·rcases h.uCases with Z60|⟨Z60,Z61,Z62,Z63,Z64⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,cm,hg,ie,z0x0,z0x1,Z12,yj,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,cm,hg,z0x0,z0x1,Z12,yj,Z20,Z50,Z62]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x2,Z11,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,cm,hg,gr,z0x2,Z11,Z12,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x2,Z10,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x0,z0x2,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,hw,gr,her,z0x0,z0x1,Z11,yj]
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
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (66) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,hs,wx0,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hs,hL,wx0,wx1,wx3,yj,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,wx0,wx1,wx3,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,hs,hL,wx0,wx1,wx3,yj,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases step53 k (21) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,hg,ie,hk,wx0,wx1,wx3,wx7,yj,Z20,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,hs,rv,lmu,g0x0,wx2,wx5,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wx0,wx2,wx5,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hk,hs,hL,lmu,g0x0,y71,w71,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,g0x0,y71,w71,yj,Z10]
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
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,la,wax0,wax1,wax2,Z22,yj]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (57) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,Z21,yj,Z30]
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax1,Z21,yj,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,hg,ie,high.eq,wax0,wax1,Z21,yj,Z40,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,Z52]
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,Z21,yj,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax1,Z21,yj,Z40,Z52]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (51) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·rcases step53 e (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z30,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (50) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.b0,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax1,wax3,Z23,yj,Z50,Z60]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,high.eq,la,wax0,wax1,wax3,Z23,yj,Z40]
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax3,Z23,yj,Z30,Z40]
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax3,Z23,yj,Z30,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (52) with Z60|Z60
       ·rcases step53 i (0) with Z70|Z70
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax1,wax3,Z23,yj,Z40,Z52,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.so,h.cz,h.pay.pos,um,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z30,Z40,Z41,Z70]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z41,Z60]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (44) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,la,wax0,wax2,Z22,yj,Z30]
    ·rcases step53 e (0) with Z40|Z40
     ·rcases step53 k (83) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.b0,h.so,ie,wax0,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z50|Z50
      ·rcases h.cash67 with Z60|⟨Z60,Z61⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.so,h.cz,h.pay.pos,un,ut,uv,high.eq,la,g0x0,wax0,wax2,Z22,yj,Z30,Z40]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40,Z60,Z61]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,ya,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z50]
   ·have yj:-256≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·rcases step53 p (373) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z41,Z43,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,yn,ya,hg,high.w2,lm,wax0,wax1,wax2,Z22,yj,Z30,Z50,Z60]
      ·rcases step53 p (399) with Z60|Z60
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z43,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hv.2,high.eq,high.w2,g0x0,wax0,Z43,Z60,Z70,Z71]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z43,Z50,Z70,Z71,Z75]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·rcases ubS h.q.hp (by decide) (42) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,hg,lm,Z41,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.bi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z43,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z42,Z50,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z41,Z43]
    ·rcases ubS h.q.hp (by decide) (43) with Z40|Z40
     ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·rcases ubS h.q.hp (by decide) (42) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,h.cz,h.pay.floor,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z31,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z31,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z31,Z40,Z50,Z52]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,yj,Z31,Z40]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z51]
     ·rcases ubS h.q.hp (by decide) (42) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,yn,ya,ie,high.eq,high.w2,g0x0,wax0,Z21,Z31,yj,Z40,Z43,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z42,Z43,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,yj,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,la,g0x0,g0x1,y,y2,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,high.w2,la,g0x0,y,y2,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,la,g0x0,g0x1,y,y2,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5181j (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5181 z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,jet75ek215k6⟩
 change (16731342470912+((-1288062)*z.back+((-1288062)*z.boost+((-8000000020)*z.cr+(72944318*z.db+(132210490*z.dt+(52954514*z.du+((-87196542)*z.joint+((-32450)*z.mix+((-1233798)*z.sr+((-5591757)*z.x10+((-8806290)*z.x14+(9646986*z.x15+((-41771000)*z.x17+(8630221*z.x18+((-69695193)*z.x19+((-60679138)*z.x4+((-53366590)*z.x5+65375560*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1536248:ℚ)/2*b
theorem LF5222 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5222 z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,jet75ek215k6⟩
 change (16730949191424+((-768124)*z.JB+((-1288062)*z.back+((-1288062)*z.boost+((-8000000020)*z.cr+(72944318*z.db+(132210490*z.dt+(52954514*z.du+((-87196542)*z.joint+((-32450)*z.mix+((-1233798)*z.sr+((-5591757)*z.x10+((-8806290)*z.x14+(11183234*z.x15+((-41771000)*z.x17+(11702717*z.x18+((-75840185)*z.x19+((-60679138)*z.x4+((-53366590)*z.x5+65375560*z.x6)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj33k0:Rules53 .a 64 ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,ur,ue,kwz,z0x0,z0x1,z0x2,z0x3,Z10]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.b0,h.bi,h.cz,h.pay.pos,re,ut,hz.hw,z0x0,z0x1,z0x2,z0x3,Z10]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,re,ut,kwz,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12,Z13]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·rcases step53 k (2) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,un,ut,ue,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,ut,av,ue,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,ur,ue,kwz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,ur,ue,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases step53 p (372) with Z10|Z10
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,erz,az,z0x0,z0x1,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ur,ezr,erz,z0x0,z0x1,Z31]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,Z20,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,Z10,Z20,Z30,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z32,Z33,Z40]
      ·rcases ubS h.q.hp (by decide) (5) with Z50|Z50
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (10) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ay,ez,hz.hw,z0x0,z0x1,Z30,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,az,hz.hw,z0x0,z0x1,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,hz.hw,z0x0,z0x1,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,hz.hw,z0x0,z0x1,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.he.1,Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,Z30,Z40,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z30,Z32,Z33]
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z30,Z60]
        ·linarith only[h.q.he.1,Z31,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,z0x0,z0x1,Z30,Z60,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ue,z0x0,z0x1,Z30,Z40,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ue,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ue,z0x0,z0x1,Z30,Z40,Z50]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.he.1,Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,z0x0,z0x1,Z30,Z50,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,ur,ue,erz,z0x0,z0x1,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,um,ut,erz,az,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,yn,ya,ezr,erz,z0x0,z0x1,z0x2,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,ut,av,ezr,erz,az,z0x0,z0x1,z0x2,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,yn,ya,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,av,ezr,erz,az,z0x0,z0x1,Z10]
  ·rcases h.neg hz with Z10|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases step53 k (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,z0x0,z0x1,z0x2,Z20,Z30]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,Z10,Z30,Z40]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,kwz,z0x0,z0x1,z0x2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,uk,z0x0,z0x1,z0x2,Z20,Z31,Z40,Z42]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases ubS h.q.hp (by decide) (7) with Z30|Z30
     ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z30]
     ·rcases step53 k (2) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,Z10,Z20,Z30]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,z0x0,z0x1,z0x2,Z20,Z30,Z40]
    ·rcases ubS h.q.hp (by decide) (7) with Z30|Z30
     ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,av,kwz,z0x0,z0x1,z0x2,Z10,Z21,Z30]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,um,ut,uk,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,uk,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,z0x0,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,av,cm,hg,ef,gr,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,hw,gr,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·rcases step53 k (10) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,Z10,Z11,Z12,Z13,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,hg,hk,Z10,Z11,Z12,Z13,Z20,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,ur,yn,ya,hk,lmu,xmu,g0x0,Z12,Z20]
    ·rcases step53 k (1) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ut,uk,ur,hk,g0x0,Z10,Z11,Z12]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.limit,ut,uk,ur,ya,hk,g0x0,Z10,Z11,Z12,Z40]
     ·rcases step53 k (2) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ut,ur,hk,g0x0,Z10,Z11,Z12,Z30]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,yn,ya,rb,ie,hk,g0x0,Z10,Z11,Z12,Z40]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hk,lmu,xmu,g0x0,y,Z10,Z20]
    ·rcases step53 k (2) with Z30|Z30
     ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ut,uk,ur,cm,hk,xmu,g0x0,y,Z10,Z20]
     ·linarith only[h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ur,cm,rb,ie,hk,xmu,g0x0,y,Z10,Z20,Z21,Z30]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (28) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ay,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,av,ay,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z41]
     ·rcases step53 e (0) with Z40|Z40
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax2,Z20,Z50]
       ·rcases h.uCases with Z60|⟨Z60,Z61,Z62,Z63,Z64⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,Z20,Z50,Z60]
        ·rcases ubS h.q.hp (by decide) (23) with Z70|Z70
         ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,Z40,Z62,Z70]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,uv,ie,high.eq,g0x0,wax0,wax1,wax2,Z51,Z70]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,g0x0,wax0,wax1,wax2,Z20,Z40]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·rcases step53 p (194) with Z50|Z50
       ·rcases step53 i (0) with Z60|Z60
        ·linarith only[h.q.hv.1,h.q.ha,wax0,Z32,Z33,Z40,Z50,Z60]
        ·rcases ubS h.q.hp (by decide) (20) with Z70|Z70
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z70]
         ·rcases step53 p (158) with Z80|Z80
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z31,Z33,Z40,Z80]
          ·rcases step53 k (53) with Z90|Z90
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z32,Z60,Z70,Z80]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax1,wax2,Z20,Z33,Z40,Z60,Z90]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,high.eq,lm,wax0,wax1,wax2,Z20,Z32,Z40,Z50]
      ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[Z20,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z32,Z40,Z53]
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[Z20,Z40]
      ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
       ·rcases step53 i (0) with Z60|Z60
        ·rcases step53 e (0) with Z70|Z70
         ·linarith only[h.q.hi,hg,high.w2,lm,Z31,Z32,Z50,Z70]
         ·rcases step53 k (53) with Z80|Z80
          ·linarith only[high.eq,lm,g0x0,wax0,Z60,Z70,Z80]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.bi,h.cz,ut,av,high.eq,g0x0,wax0,wax1,wax2,Z20,Z33,Z50,Z80]
        ·linarith only[h.q.he.2,h.q.hv.2,Z31,Z60]
       ·linarith only[h.q.hi,high.eq,high.w2,g0x0,Z31,Z32,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z41,Z42,Z43]
      ·rcases ubS h.q.hp (by decide) (25) with Z50|Z50
       ·rcases ubS h.q.hp (by decide) (21) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.2,hg,lm,Z31,Z41,Z60]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z43,Z60,Z70]
         ·rcases ubS h.q.hp (by decide) (22) with Z80|Z80
          ·rcases step53 i (0) with Z90|Z90
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ya,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,Z20,Z43,Z70,Z80,Z90]
           ·linarith only[h.q.he.2,h.q.hv.2,Z31,Z90]
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z20,Z31,Z43,Z80]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z43,Z50,Z60]
        ·rcases step53 e (0) with Z70|Z70
         ·linarith only[h.q.hi,ie,Z31,Z70]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z20,Z31,Z50,Z70]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31,Z33]
    ·rcases h.uCases with Z30|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.floor,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z21,Z32]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,y,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5261 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5261 z:=by
 have h:=pay ⟨1040305,773689,239975,74765,445253,-519878,74718,0,298039,1039815,26663,49949,-408642,99345,25205,19864,16556⟩ ⟨by decide,by decide,by decide,cast75xj33k0⟩
 change (350147918464+((-53326)*z.back+((-596078)*z.cr+(1040130*z.db+(2920218*z.dt+(1040036*z.du+((-2079630)*z.joint+((-33112)*z.sr+((-74765)*z.x10+(149436*z.x14+(149250*z.x15+((-890506)*z.x17+(234579*z.x18+((-1423585)*z.x19+((-2080610)*z.x4+((-1547378)*z.x5+((-479950)*z.x6+(-39728)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt468k0:Rules53 .p 256 ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩:=by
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
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,re,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
    ·rcases h.neg hz with Z30|⟨Z30,Z31⟩
     ·rcases step53 i (0) with Z40|Z40
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hK,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30,Z40]
       ·linarith only[h.q.hc,h.b0,h.bi,h.cz,h.pay.pos,h.limit,re,ut,ya,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z50]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,Z20,Z40]
     ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,re,un,ut,ue,kwz,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z21,Z22,Z23]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10]
   ·rcases step53 i (0) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hK,h.b0,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,z0x4,Z11,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,z0x4,Z10,Z11,Z12,Z13]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,Z10,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,z0x0,z0x1,Z10,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,re,ut,ue,ez,erz,z0x0,z0x1,Z20,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z30,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z20,Z21,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z20,Z21,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z20,Z21,Z33]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x1,z0x2]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,z0x2,Z10]
   ·rcases ubS h.q.hp (by decide) (128) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.bucket hg with Z40|⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ef,her,z0x0,z0x1,z0x2,Z10,Z30,Z40]
      ·linarith only[h.q.he.2,gr,Z20,Z40]
      ·linarith only[h.q.he.2,gr,Z20,Z40]
      ·linarith only[h.q.he.2,gr,Z20,Z40]
     ·linarith only[h.q.he.2,hg,z0x0,Z10,Z20,Z31,Z33]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,z0x0,z0x1,z0x2,Z10,Z20]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hg,hs,rv,lmu,xmu,Z12,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,Z10,Z11,Z12,Z20,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases ubS h.q.hp (by decide) (0) with Z50|Z50
       ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,ut,hs,g0x0,Z10,Z11,Z12,Z40,Z60]
        ·linarith only[h.q.he.2,rv,Z50,Z60]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,uv,hs,g0x0,Z10,Z11,Z12,Z50]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,un,av,ue,hk,hs,g0x0,Z10,Z11,Z12,Z40,Z41]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (101) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases ubS h.q.hp (by decide) (102) with Z40|Z40
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20,Z30,Z50]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,Z40,Z51,Z53]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,g0x0,wax0,wax1,wax2,wax3,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z40,Z51,Z55]
     ·rcases h.fix with Z40|⟨Z40,Z41,Z42⟩
      ·linarith only[Z30,Z40]
      ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,yn,ya,hg,high.eq,la,wax0,wax1,wax2,wax3,Z30,Z41,Z50]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,Z30,Z41,Z52]
   ·rcases ubS h.q.hp (by decide) (89) with Z20|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z30]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z35]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25,Z33]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,wax1,Z41]
      ·rcases ubS h.q.hp (by decide) (84) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,Z30,Z40,Z41,Z42,Z43,Z50]
      ·rcases ubS h.q.hp (by decide) (84) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,Z30,Z40,Z41,Z43,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z40,Z41,Z43]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z40,Z41,Z43]
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[Z34,Z40]
      ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,Z30,Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,Z31,Z35,Z43,Z50]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,Z10,Z20,Z21,Z25,Z33]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y,Z10]
   ·rcases ubS h.q.hp (by decide) (255) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,high.eq,high.w2,g0x0,y,Z10,Z11,Z12,Z20]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,cm,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5141 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5141 z:=by
 have h:=pay ⟨36220081,23975308,-30656909,6322966,18438805,-24761630,-5743249,0,1741468,10,624016,4163377,-9094903,84080,414212,808647,840610⟩ ⟨by decide,by decide,by decide,cast75xt468k0⟩
 change (7779571074048+((-624016)*z.back+((-1741468)*z.cr+(36827986*z.db+(53892344*z.dt+(24761771*z.du+((-10)*z.joint+((-840610)*z.sr+((-3161483)*z.x10+((-5743249)*z.x14+(6322825*z.x15+((-18438805)*z.x17+(7377036*z.x18+((-38461491)*z.x19+((-36220081)*z.x4+((-23975308)*z.x5+(30656909*z.x6+(-808647)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj18k3:Rules53 .a 256 ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z10]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases h.noGPay with Z30|⟨Z30,Z31⟩|Z30
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x3]
     ·linarith only[Z10,Z30]
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hK,h.bi,h.cz,h.pay.pos,un,ut,ezr,z0x0,z0x1,z0x3,Z40]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z40]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,uv,ez,kz,z0x0,z0x1,z0x3,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,ezr,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z11,Z12,Z13]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,z0x4]
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[Z10,Z20]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z10,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z20,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z10,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,Z10,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z10,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,hz.hw,z0x0,z0x1,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,Z10,Z32,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,Z10,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ezr,z0x0,z0x1,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ez,ezr,erz,z0x0,z0x1,Z10,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z10,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z10,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,Z10,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,Z10,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z10,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z10,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,Z10,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,Z10,Z40]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,yn,ya,erz,z0x0,z0x1,Z10,Z11]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,z0x2,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,z0x0,z0x1,z0x2,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,z0x2,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,erz,z0x0,z0x1,z0x2,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,un,ut,ezr,z0x0,z0x1,z0x2,Z10,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,re,ut,ez,ezr,erz,z0x0,z0x1,z0x2,Z20,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,z0x2,Z10,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,z0x2,Z10,Z23]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,ut,av,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,hL,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,hL,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,uk,ur,ie,hs,rv,lmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,ut,ur,hk,rv,g0x0,Z10,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ur,yn,ya,cm,hs,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,hk,lmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,cm,hk,rv,g0x0,y,Z10,Z20]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (102) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (89) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax2,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,high.eq,wax0,wax2,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax2,Z30,Z42]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·rcases ubS h.modT (by decide) (0) with Z50|Z50
       ·linarith only[Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax2,Z20,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax2,Z30,Z42]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z31]
    ·rcases ubS h.q.hp (by decide) (85) with Z30|Z30
     ·rcases step53 p (834) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,ut,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z23,Z30]
      ·linarith only[h.q.hc,h.bi,h.cz,un,ut,av,hg,high.eq,high.w2,lm,wax0,wax1,wax2,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z22,Z23,Z30]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z33]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,high.w5,lm,g0x0,wax0,wax1,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,Z10]
   ·rcases ubV hb0 (by decide) (26) with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y,Z10]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,yn,ya,cm,high.eq,high.w2,y,Z10,Z13,Z20]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,Z11]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5254 (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5254 z:=by
 have h:=pay ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩ ⟨by decide,by decide,by decide,cast75xj18k3⟩
 change (7875863436288+((-625029)*z.back+((-15937363)*z.cr+(29190490*z.db+(53220032*z.dt+(24817453*z.du+((-31632131)*z.joint+((-885408)*z.sr+((-3218252)*z.x10+(2063467*z.x14+(6436364*z.x15+((-18380949)*z.x17+(4854550*z.x18+((-36108227)*z.x19+((-36005612)*z.x4+((-24046836)*z.x5+30724577*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh76k0:Rules53 .f 1024 ⟨500,500,-6817317,7715,3401068,-3408644,7668,0,4000000010,14540350,185815,681737,-2146614,4000000002,128705,129933,41403⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z10,Z30]
     ·rcases ubS h.q.hp (by decide) (0) with Z40|Z40
      ·rcases h.neg hz with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.cz,h.pay.pos,re,ut,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,re,ut,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z50,Z51]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z31,Z32]
     ·linarith only[h.q.hc,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z31,Z32,Z33]
     ·linarith only[h.q.hc,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z31,Z32,Z33]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,re,un,ezr,z0x0,z0x1,z0x2,z0x3,Z10]
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[Z10,Z20]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z10,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,re,ut,ez,z0x0,z0x1,Z10,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,erz,z0x0,z0x1,Z10,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,ut,ez,erz,hz.hw,z0x0,z0x1,Z10,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z10,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z10,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,hz.hw,z0x0,z0x1,Z10,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,ezr,hz.hw,z0x0,z0x1,Z10,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,hz.hw,z0x0,z0x1,Z10,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.cz,h.limit,re,ut,ezr,hz.hw,z0x0,z0x1,Z10,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,z0x0,z0x1,Z10,Z20,Z33]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.floor,av,yn,ya,ez,erz,az,hz.hw,z0x0,z0x1,Z11]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.neg hz with Z10|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,z0x1,tf,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pos,ut,uv,ez,z0x1,tf,Z10,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,ie,z0x1,Z10,Z20]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z20]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,yn,ya,cm,hg,ie,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hK,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,hk,lmu,xmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hK,h.cz,h.pay.pos,ut,ur,ie,hk,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hk,rv,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,rv,lmu,xmu,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,hw,high.eq,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (409) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (358) with Z20|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1,wax2,Z20,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,Z30,Z40]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·rcases h.uCases with Z40|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,uv,hg,ie,high.eq,wax0,wax1,wax2,Z30,Z42]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z41]
     ·rcases ubS h.q.hp (by decide) (341) with Z40|Z40
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,yn,ya,hg,high.eq,wax0,wax1,wax2,Z30,Z32,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,yn,ya,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z33,Z50]
      ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[Z30,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z51,Z53]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z40,Z52,Z53]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25,Z33]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,lm,g0x0,wax0,Z21,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,yn,ya,ie,high.eq,high.w2,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,av,yn,ya,ie,high.eq,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,ie,high.eq,lm,la,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,cm,ie,high.eq,lm,la,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,high.eq,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5274 (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5274 z:=by
 have h:=pay ⟨500,500,-6817317,7715,3401068,-3408644,7668,0,4000000010,14540350,185815,681737,-2146614,4000000002,128705,129933,41403⟩ ⟨by decide,by decide,by decide,cast75xh76k0⟩
 change (2243111028736+((-371630)*z.back+((-8000000020)*z.cr+(6817660*z.db+(17725656*z.dt+(6817566*z.du+((-29080700)*z.joint+((-82806)*z.sr+((-7715)*z.x10+(15336*z.x14+(15152*z.x15+((-6802136)*z.x17+((-3997861056)*z.x18+(3991028616*z.x19+((-1000)*z.x4+((-1000)*z.x5+(13634634*z.x6+(-259866)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs1142k0:RulesSp73 .g 32 ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ 10000010:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,yn,ay,ezr,erz,az,z0x0,z0x1,z0x2,z0x3,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,yn,erz,z0x0,z0x1,z0x2,z0x3,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z15]
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (19) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,ur,ue,yn,erz,z0x0,z0x1,Z10]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,ut,ya,z0x0,z0x1,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,yn,ezr,erz,z0x0,z0x1,Z10,Z15]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ur,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ur,yn,ezr,erz,z0x0,z0x1]
  ·rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uk,yn,z0x1,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,yn,ez,kz,z0x0,z0x1,Z10,Z20,Z25]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,uk,yn,ay,cm,ie,gr,her,z0x1,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,ut,av,yn,ay,cm,hg,ie,gr,her,z0x0,z0x1,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,ut,av,yn,ay,cm,hg,ie,gr,her,z0x0,z0x2,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,uv,yn,cm,ie,hw,gr,her,z0x0,z0x2,sB]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,uv,yn,cm,ie,hw,gr,her,z0x0,z0x1,sB]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,ie,hk,hL,hX,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,hg,ie,hk,hL,hX,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,ut,uv,yn,hg,ie,hk,Z10,Z11,Z12,Z13,sB,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pole.1,ur,yn,ie,hk,g0x0,Z10,Z11,Z12,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,av,yn,cm,ie,hs,lmu,xmu,g0x0,y,sn,sB,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,hk,rv,lmu,xmu,g0x0,y,sn,Z10]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,hg,ie,hw,high.eq,wax0,wax1,wax2,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,ie,high.eq,wax0,wax1,sB]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,ut,av,yn,hg,high.eq,wax0,wax1,wax2,wax3,sB,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,hg,ie,high.eq,wax0,wax1,wax2,wax3,sB,Z20,Z21,Z25]
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,ut,av,yn,hg,high.eq,la,wax0,wax1,wax2,sB,Z30,Z40]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,sB,Z20]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,av,yn,ay,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (10) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,ut,yn,hg,high.eq,high.w2,wax0,wax1,wax2,sB,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,yn,high.eq,g0x0,wax0,wax1,wax2,sB,Z20,Z30,Z31,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,ut,yn,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,sB,Z20,Z30,Z31]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,sn,Z20,Z21,Z25]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,sn]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,g0x0,g0x1,y,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,cm,ie,high.eq,g0x0,y,sB,Z10]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,cm,lm,g0x0,y,sn,Z10,Z11,Z12,Z20]
    ·linarith only[h.q.hi,h.bi,h.pay.pole.1,yn,cm,ie,high.eq,high.w2,g0x0,y,sn,Z10,Z11,Z12,Z20,Z21,Z25]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,lm,g0x0,y,sn,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,g0x1,y,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5217 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F5217 z:=by
 have h:=pay ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ (0) (10000010) ⟨by decide,by decide,by decide,gsp75 cast75xs1142k0⟩
 change (44038762187776+((-10366508)*z.cr+(238552894*z.db+(314939302*z.dt+(138072992*z.du+((-284819998)*z.joint+((-2065180)*z.sr+((-33702566)*z.x10+((-33074770)*z.x14+(67404850*z.x15+((-70667860)*z.x17+(41998399*z.x18+((-247475959)*z.x19+((-20000020)*z.x23+(29396600*z.x27+((-197784274)*z.x4+((-177859706)*z.x5+(276145482*z.x6+((-29396600)*z.x8+(-405304)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs1256k0:RulesSp73 .g 64 ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ 3511519431:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,ue,yn,ezr,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,re,un,ut,yn,erz,z0x0,z0x1,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ay,z0x0,z0x1,Z10,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ez,ezr,kz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,yn,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,yn,ezr,erz,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,yn,ezr,erz,z0x0]
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uk,yn,Z10,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,yn,ez,kz,kwz,z0x0,Z10,Z15]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,yn,cm,ie,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,un,uv,yn,cm,ie,hw,ef,gr,her,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,un,uv,yn,cm,ie,hw,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,un,uv,yn,cm,ie,hw,gr,her,z0x0,sB]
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
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,uv,yn,hg,ie,hs,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,uv,yn,hg,ie,hs,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,uv,av,yn,hg,ie,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,un,uv,yn,hg,ie,hs,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ue,yn,ie,hk,hs,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,av,yn,cm,ie,hk,hs,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,cm,ie,hk,hs,rv,lmu,g0x0,sn,Z10]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,av,yn,hg,ie,hw,high.eq,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,hg,ie,high.eq,wax0,sB]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,hg,ie,high.eq,wax0,wax1,sB]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.ha,h.b0,h.so,h.pay.pole.1,av,yn,hg,high.eq,la,wax0,sB,Z20,Z30]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z31,Z33]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,ut,av,ay,high.eq,g0x0,wax0,sB,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,ut,av,hg,high.eq,wax0,sB,Z20,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,sB,Z20,Z31,Z35]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,av,yn,high.eq,lm,g0x0,wax0,wax1,sn,sB,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·linarith only[h.q.hc,h.q.ha,h.bi,ut,yn,hg,high.eq,lm,wax0,wax1,sB,Z20,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,ay,high.eq,g0x0,wax0,wax1,sB,Z20,Z30,Z31,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,ut,yn,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,sn,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,ie,high.eq,high.w2,lm,g0x0,wax0,sn]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,ie,high.eq,high.w2,lm,g0x0,Z20,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,ut,uv,yn,ay,ie,high.eq,high.w2,la,g0x0,g0x1,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,un,uv,av,yn,cm,ie,high.eq,g0x0,sB,Z10]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,av,yn,cm,high.eq,lm,g0x0,sn,Z11,Z20]
    ·linarith only[h.q.hi,h.bi,h.pay.pole.1,yn,cm,ie,high.eq,high.w2,g0x0,sn,Z10,Z11,Z20,Z21,Z25]
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,cm,ie,high.eq,high.w2,lm,g0x0,sn,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,ut,yn,cm,high.eq,lm,g0x1,sn,Z10]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,ie,high.eq,high.w2,g0x1,sn,Z11,Z15]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5221 (z:Site74) {sel:FifthJet.Trial} (pay:∀ (d:Line53) (C E:ℤ),uiA sel 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F5221 z:=by
 have h:=pay ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ (0) (3511519431) ⟨by decide,by decide,by decide,gsp75 cast75xs1256k0⟩
 change (714097956438912+((-288237025)*z.cr+(3389851647*z.db+(2793555129*z.dt+(2000000115*z.du+((-2000000010)*z.joint+((-487894515)*z.x10+((-414062502)*z.x14+(975788890*z.x15+((-1024211085)*z.x17+(681002416*z.x18+((-3656791281)*z.x19+((-3511519431)*z.x23+(185643566*z.x27+((-4000000500)*z.x4+((-2453522089)*z.x5+(3999999980*z.x6+(-185643566)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp587k0:EvenRules53 1024 ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩:=by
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
    ·linarith only[h.q.hc,h.q.hi,uk,yn,ay,ezr,erz,az,Z0,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,ut,yn,erz,Z0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,ut,ay,Z0,Z10,Z20,Z21,Z30]
    ·linarith only[h.q.hc,h.q.hi,ut,ay,erz,az,Z0,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,ut,ay,erz,az,Z0,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,ut,ay,erz,az,Z0,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,ut,ay,erz,az,Z0,Z10,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,ut,ay,erz,az,Z0,Z10,Z20,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,yn,ez,kz,Z0,Z10,Z15]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ur,yn,ay,ezr,erz,az,Z0,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.limit,un,ut,uv,ay,ez,ezr,Z0,Z11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,yn,ay,erz,az,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,yn,ay,erz,az,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,yn,ay,erz,az,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,yn,ay,erz,az,Z0,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,yn,ay,erz,az,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,uk,yn,kz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with Z0|⟨Z0,Z1,Z2,Z3,Z4,Z5⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,uk,yn,hg,hw,Z0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,yn,hg,ie,hw,Z2,Z5]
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
  ·rcases ubS h.q.hp (by decide) (409) with Z10|Z10
   ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,cm,hg,ie,high.eq,la,Z0,Z10]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,ut,av,ay,cm,hg,ie,high.eq,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,ut,av,ya,cm,hg,ie,high.eq,Z0,Z20]
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS h.q.hp (by decide) (342) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hi,ut,av,yn,ay,cm,hg,high.eq,lm,Z0,Z10]
    ·linarith only[h.q.he.1,h.q.hi,ut,av,yn,ay,cm,high.eq,lm,Z0,Z10,Z20]
   ·linarith only[h.q.hi,h.pay.pole.1,yn,cm,hg,ie,high.eq,high.w2,Z0,Z10,Z11,Z15]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5164 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5164 z:=by
 have h:=pay ⟨65160155,65160155,-113925183,32605695,24357022,-56962577,-32554007,8197055,48904482,97570744,0,-12295577,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp587k0⟩⟩
 change (34135224614912+((-97808964)*z.cr+(244244838*z.db+(260639206*z.dt+(113925434*z.du+((-195141488)*z.joint+((-32605695)*z.x10+((-65108014)*z.x14+(65211110*z.x15+((-48714044)*z.x17+(32553887*z.x18+((-211690151)*z.x19+(16394110*z.x27+((-130320310)*z.x4+((-130320310)*z.x5+(227850366*z.x6+(-16394110)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp634k0:EvenRules53 512 ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·linarith only[h.q.hc,h.q.hr,h.bi,h.so,un,ezr,erz,Z0,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ez,kz,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,un,erz,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ez,kz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,un,ue,hg,ie,Z0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,hg,ie,hw,Z0]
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
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,un,yn,ya,cm,hg,ie,high.eq,Z0]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,un,cm,hg,ie,high.eq,high.w5,lm,Z0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5170 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5170 z:=by
 have h:=pay ⟨110847179,96375516,-193777204,55505170,41383557,-67945261,-55341556,0,83203174,220120938,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp634k0⟩⟩
 change (29014850797568+((-83203174)*z.cr+(207735453*z.db+(179819455*z.dt+(96888727*z.du+((-220120938)*z.joint+((-27752585)*z.x10+((-55341556)*z.x14+(26561704*z.x15+((-41383557)*z.x17+(27670718*z.x18+((-122177683)*z.x19+((-110847179)*z.x4+((-96375516)*z.x5+193777204*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
