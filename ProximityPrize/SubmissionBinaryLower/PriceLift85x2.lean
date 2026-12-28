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

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCIk (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤T0 16 z d+C*z.mix):F456 z:=by
 have h:=pay ⟨100000000,62094167,-100000000,45795518,39079658,-84761384,-16298649,0,6356848,-5498372,0,100000000,-28601835,5384580,1940443,1683161,638099⟩ (783638) ⟨by decide,by decide,by decide,uDDZ⟩
 dsimp only [F456,holds,coords,R456,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤T0 256 z d+C*z.mix):F457 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfe (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F458 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIl (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=by
 have h:=pay ⟨90249074,82105056,-95804925,19675076,58163586,-77835350,-14899985,0,3368318,100000000,1812613,-18481751,-31840321,0,2986327,0,666658⟩ (1672202) (972922) ⟨by decide,by decide,by decide,uDCi⟩
 dsimp only [F459,holds,coords,R459,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAwU (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F460 z:=by
 exact (le_refl (0:ℚ))
theorem uAwV (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F461 z:=by
 exact (le_refl (0:ℚ))
theorem uAff (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F462 z:=by
 exact (le_refl (0:ℚ))
theorem uAfg (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F463 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F464 z:=by
 exact (le_refl (0:ℚ))
theorem uATo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F465 z:=by
 have h:=pay ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ (157589) ⟨by decide,by decide,by decide,uB7u⟩
 dsimp only [F465,holds,coords,R465,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F466 z:=by
 exact (le_refl (0:ℚ))
theorem uAwX (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F467 z:=by
 exact (le_refl (0:ℚ))
theorem uCIn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F468 z:=by
 exact (le_refl (0:ℚ))
theorem uCIo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤T0 512 z d+C*z.mix):F469 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIp (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F470 z:=by
 exact (le_refl (0:ℚ))
theorem uCIq (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F471 z:=by
 exact (le_refl (0:ℚ))
theorem uAwY (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F472 z:=by
 exact (le_refl (0:ℚ))
theorem uAfh (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F473 z:=by
 have h:=pay ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩
 dsimp only [F473,holds,coords,R473,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwZ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F474 z:=by
 exact (le_refl (0:ℚ))
theorem uCIr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F475 z:=by
 have h:=pay ⟨100000000,57695968,-90911266,20084534,25428766,-45509455,-12367858,4488623,100000000,100000000,0,100000000,-13559669,3032,1346607,11546,908134⟩ (0) ⟨by decide,by decide,by decide,uDD8⟩
 change 27188361477120+((-200000000)*z.cr+(155931384*z.db+((-191824984)*z.dt+(91026600*z.du+((-200000000)*z.joint+((-1816268)*z.sr+((-20084534)*z.x10+((-24735716)*z.x14+(40161378*z.x15+((-50857532)*z.x17+(25924495*z.x18+((-157104783)*z.x19+((-8977246)*z.x20+((-200000000)*z.x4+((-115391936)*z.x5+(181822532*z.x6+((-23092)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCIs (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F476 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIt (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F477 z:=by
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
theorem uAfi (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F481 z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,uBDQ⟩
 dsimp only [F481,holds,coords,R481,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfj (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F482 z:=by
 exact (le_refl (0:ℚ))
theorem uCIx (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F483 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCIy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F484 z:=by
 exact (le_refl (0:ℚ))
theorem uCIz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F485 z:=by
 have h:=pay ⟨62978071,105541,-100000000,21792847,28312694,-16166069,-14669782,0,882466,0,382066,472129,-13065934,103892,1687570,0,807280⟩ (0) ⟨by decide,by decide,by decide,uDFO⟩
 dsimp only [F485,holds,coords,R485,qval,coord]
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
theorem uCI2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤T0 2048 z d+C*z.mix):F488 z:=by
 exact (le_refl (0:ℚ))
theorem uCI3 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F489 z:=by
 exact (le_refl (0:ℚ))
theorem uCI4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F490 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCI5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤T0 2048 z d+C*z.mix):F491 z:=by
 exact (le_refl (0:ℚ))
theorem uCI6 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F492 z:=by
 exact (le_refl (0:ℚ))
theorem uAwa (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F493 z:=by
 have h:=pay ⟨100000000,85231226,-100000000,14503278,79140419,-93609635,1790674,0,24585123,-28057121,2856521,22527988,-58045554,0,4185489,0,1401116⟩ ⟨by decide,by decide,by decide,uDDY⟩
 dsimp only [F493,holds,coords,R493,qval,coord]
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
theorem uAwb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤T0 1024 z d+C*z.mix):F496 z:=by
 exact (le_refl (0:ℚ))
theorem uCI9 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F497 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJA (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F498 z:=by
 exact (le_refl (0:ℚ))
theorem uAfk (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F499 z:=by
 exact (le_refl (0:ℚ))
theorem uAwc (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F500 z:=by
 have h:=pay ⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩ ⟨by decide,by decide,by decide,uDEM⟩
 dsimp only [F500,holds,coords,R500,qval,coord]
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
theorem uCJD (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F503 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAwd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤T0 256 z d+C*z.mix):F504 z:=by
 exact (le_refl (0:ℚ))
theorem uCJE (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F505 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJF (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F506 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F507 z:=by
 have h:=pay ⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩ (661304) ⟨by decide,by decide,by decide,uBDF⟩
 change 29713757517504+((-13992940)*z.cr+(170765158*z.db+((-170677382)*z.dt+(100021944*z.du+((-1322608)*z.mix+((-648522)*z.sr+((-27346407)*z.x10+((-16050400)*z.x14+((-14365002)*z.x15+((-45329130)*z.x17+(24303496*z.x18+((-40902622)*z.x19+((-224092)*z.x20+((-175037884)*z.x4+((-47525910)*z.x5+(200000000*z.x6+((-924842)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F508 z:=by
 exact (le_refl (0:ℚ))
theorem uCJI (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F509 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 change 29716882705920+((-16995284)*z.cr+(163200866*z.db+((-163169106)*z.dt+(100007940*z.du+((-955766)*z.sr+((-22886218)*z.x10+((-17420490)*z.x14+(45764496*z.x15+((-54235504)*z.x17+(28339581*z.x18+((-174104077)*z.x19+((-3970)*z.x20+((-200000000)*z.x4+((-130987684)*z.x5+(200000000*z.x6+((-75584)*z.xr))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F510 z:=by
 have h:=pay ⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩ ⟨by decide,by decide,by decide,uBC8⟩
 dsimp only [F510,holds,coords,R510,qval,coord]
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
  obtain ⟨re,d,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.hv.1
  have E:=h.q.hX
  have F:=h.q.hi
  have J:=h.pay.pos
  have K:=h.limit
  have M:=h.q.he.2
  have P:=h.q.hr
  have Q:=h.q.he.1
  have n:=h.pay.pole.1
  have YH:=h.so
  have YI:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,o,U,kz,YM,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,G,m,j⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩
  ·rcases uqn (mix) I (by decide) with ⟨YB,O,YL,YF⟩|⟨YB,O,YL,YF,YE⟩
   ·rcases h.ucJ with ⟨V,l⟩|⟨V,l⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩
    ·linarith only[A,B,F,D,h.q.hs,J,d,o,U,I,G,m,j,YF,V]
    ·rcases h.neg hz with R|⟨R,s⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,B,F,D,YI,YH,J,d,W,o,U,I,G,m,j,YF]
      ·linarith only[A,B,F,D,J,K,W,ya,U,I,G,m,j,YF,V,R,N]
     ·linarith only[A,B,Q,F,D,J,d,W,o,I,G,m,j,YF,R]
    ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YF,V,l,YK]
    ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YF,V,l,YK]
    ·rcases h.neg hz with R|⟨R,s⟩
     ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YF,V,l,YK]
     ·linarith only[A,B,F,J,d,W,av,yn,ya,ez,I,G,m,j,YF,l,R]
    ·linarith only[A,B,M,F,D,W,U,I,G,m,j,YF,V,l,YK,YP]
    ·linarith only[A,B,F,D,W,ez,U,I,G,m,j,YF,V,l,YK,YP]
   ·rcases step53 k (-1) with V|V
    ·linarith only[A,B,YI,YH,J,re,d,W,uk,ez,I,G,m,j,YE,V]
    ·rcases h.noGPay with R|⟨R,s⟩|R
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,B,F,J,n,d,ue,o,U,YM,I,G,m,j,YE]
      ·linarith only[A,B,F,J,n,K,d,ue,ya,o,U,I,G,m,j,YE,N]
     ·linarith only[A,B,F,J,d,ue,o,U,YM,I,G,m,j,YE,R]
     ·rcases h.ucJ with ⟨N,g⟩|⟨N,g⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩
      ·linarith only[A,B,F,J,d,ue,o,U,YM,I,G,m,j,YE,N]
      ·linarith only[A,B,F,D,YI,YH,J,d,W,o,U,I,G,m,j,YE]
      ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YE,N,g,YG]
      ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YE,N,g,YG]
      ·linarith only[A,B,M,F,J,W,ez,U,I,G,m,j,YE,N,g,YG]
      ·linarith only[A,B,M,F,D,W,U,I,G,m,j,YE,N,g,YG,YO]
      ·linarith only[A,B,F,D,W,ez,U,I,G,m,j,YE,N,g,YG,YO]
  ·rcases uhz (mix) I (by decide) with ⟨YB,O⟩|⟨YB,O,YL⟩
   ·rcases h.noGPay with V|⟨V,l⟩|V
    ·linarith only[A,B,C,E,Q,D,J,um,W,ez,az,hz.hw,I,G,O,V]
    ·linarith only[A,B,C,E,D,h.pay.floor,d,ez,o,U,az,hz.hw,I,G,O,l]
    ·rcases h.ucJ with ⟨R,s⟩|⟨R,s⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩
     ·linarith only[A,B,C,E,D,d,ez,o,U,az,hz.hw,I,G,O,V,s]
     ·linarith only[A,B,C,E,M,F,K,d,W,ez,o,I,G,O,V,s]
     ·rcases h.ucM with N|N|N|N|⟨N,g⟩|N|N|N
      ·linarith only[A,R,N]
      ·linarith only[A,s,N]
      ·linarith only[A,B,C,E,Q,F,D,P,W,U,I,G,O,R,x,N]
      ·linarith only[A,B,C,E,Q,D,P,K,d,W,ue,U,I,G,O,N]
      ·linarith only[A,B,C,E,F,D,P,K,d,W,o,U,I,G,O,g]
      ·linarith only[A,B,C,E,Q,F,D,P,W,U,I,G,O,R,YC,N]
      ·linarith only[A,B,C,E,F,D,P,K,d,W,o,U,I,G,O,N]
      ·linarith only[A,B,C,E,Q,F,D,P,K,W,U,I,G,O,R,N]
     ·rcases h.zero67 with N|N|N|⟨N,g⟩|N|N|N
      ·linarith only[A,R,N]
      ·linarith only[A,s,N]
      ·linarith only[A,B,C,E,Q,D,P,K,d,W,ue,U,I,G,O,N]
      ·linarith only[A,B,C,E,Q,F,D,K,d,W,o,U,I,G,O,g]
      ·linarith only[A,B,C,E,Q,F,D,d,W,o,U,I,G,O,x,N]
      ·linarith only[A,B,C,E,Q,F,D,K,d,W,o,U,I,G,O,N]
      ·linarith only[A,B,C,E,Q,F,D,P,K,W,U,I,G,O,R,N]
     ·linarith only[A,B,C,E,D,P,re,d,W,ue,U,I,G,O,YC,x]
     ·rcases h.vCases with N|⟨N,g,YG,YO,YU,YT⟩
      ·rcases h.neg hz with f|⟨f,YA⟩
       ·rcases h.zero67 with S|S|S|⟨S,YN⟩|S|S|S
        ·linarith only[A,R,S]
        ·linarith only[A,s,S]
        ·linarith only[A,B,C,E,Q,F,D,P,K,W,U,I,G,O,R,S]
        ·linarith only[A,B,C,E,D,P,K,re,d,W,ue,U,I,G,O,YN]
        ·linarith only[A,B,C,E,D,P,d,W,ue,U,hz.hw,I,G,O,x,S]
        ·linarith only[A,B,C,E,D,P,K,re,d,W,ue,U,I,G,O,S]
        ·linarith only[A,B,C,E,D,P,K,d,W,ue,U,hz.hw,I,G,O,S]
       ·rcases h.zero67 with S|S|S|⟨S,YN⟩|S|S|S
        ·linarith only[A,R,S]
        ·linarith only[A,s,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,YN]
        ·linarith only[A,B,C,E,F,P,d,W,ue,yn,ya,I,G,O,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,d,W,ue,I,G,O,N,f,S]
      ·linarith only[A,B,C,E,Q,F,n,d,o,I,G,O,V,x,N,g]
     ·rcases h.neg hz with N|⟨N,g⟩
      ·rcases h.vCases with f|⟨f,YA,YD,YJ,YR,YQ⟩
       ·rcases h.zero67 with S|S|S|⟨S,YN⟩|S|S|S
        ·linarith only[A,R,S]
        ·linarith only[A,s,S]
        ·linarith only[A,B,C,E,Q,F,D,P,K,W,U,I,G,O,R,S]
        ·linarith only[A,B,C,E,D,P,K,re,d,W,ue,U,I,G,O,YN]
        ·linarith only[A,B,C,E,D,P,d,W,ue,U,hz.hw,I,G,O,x,S]
        ·linarith only[A,B,C,E,D,P,K,re,d,W,ue,U,I,G,O,S]
        ·linarith only[A,B,C,E,Q,F,D,P,K,W,U,I,G,O,R,S]
       ·linarith only[A,B,C,E,Q,F,n,d,o,G,YB,O,YC,x,f,YA]
      ·rcases h.vCases with f|⟨f,YA,YD,YJ,YR,YQ⟩
       ·rcases h.zero67 with S|S|S|⟨S,YN⟩|S|S|S
        ·linarith only[A,R,S]
        ·linarith only[A,s,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,YN]
        ·linarith only[A,B,C,E,F,P,d,W,ue,yn,ya,I,G,O,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,re,W,I,G,O,R,N,f,S]
        ·linarith only[A,B,C,E,F,P,K,d,W,ue,I,G,O,N,f,S]
       ·linarith only[A,B,C,E,Q,F,n,d,o,I,G,O,x,N,f,YA]
   ·rcases h.noGPay with V|⟨V,l⟩|V
    ·linarith only[A,B,C,E,Q,D,J,um,W,ez,az,hz.hw,I,G,YL,V]
    ·linarith only[A,B,C,E,D,h.pay.floor,d,ez,o,U,az,hz.hw,I,G,YL,l]
    ·linarith only[A,B,C,E,D,n,d,ez,o,U,az,hz.hw,I,G,YL,V]
  ·obtain ⟨YB,O⟩:=ugc (mix) I (by decide)
   rcases h.noGPay with V|⟨V,l⟩|V
   ·linarith only[A,Q,D,h.q.hv.2,YI,YH,az,hz.hw,I,V]
   ·linarith only[A,B,C,E,D,h.pay.floor,d,ez,o,U,az,hz.hw,I,G,O,l]
   ·rcases h.ucJ with ⟨R,s⟩|⟨R,s⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩
    ·linarith only[A,B,C,E,D,d,ez,o,U,az,hz.hw,I,G,O,V,s]
    ·linarith only[A,B,C,E,M,F,K,d,W,ez,o,I,G,O,V,s]
    ·linarith only[A,B,C,E,Q,F,D,K,d,W,o,U,I,G,O,x]
    ·linarith only[A,B,C,E,M,F,D,K,d,W,o,U,I,G,O,x]
    ·linarith only[A,B,C,E,D,P,d,W,ue,o,U,I,G,O,YC,x]
    ·linarith only[A,B,C,E,M,F,K,d,W,ez,o,I,G,O,V,x]
    ·linarith only[A,B,C,E,M,F,K,d,W,ez,o,U,I,G,O,x]
  ·obtain ⟨YB,O⟩:=ugT (mix) I (by decide)
   linarith only[A,B,C,E,Q,D,h.q.hv.2,um,W,rb,o,U,I,G,O]
  ·rcases uqo (mix) I (by decide) with ⟨YB,O,YL⟩|⟨YB,O,YL⟩|⟨YB,O⟩
   ·linarith only[A,B,C,M,F,J,W,uk,ez,kz,YM,I,G,O,YL]
   ·linarith only[A,B,C,E,M,F,J,W,uk,ez,kz,YM,I,G,YL]
   ·rcases ubS h.q.hp (by decide) (15) with V|V
    ·linarith only[A,D,ez,YM,YB,V]
    ·rcases h.vCases with R|⟨R,s,YC,x,YV,YS⟩
     ·rcases ubV hb0 (by decide) (-3) with N|N
      ·linarith only[A,B,C,E,M,F,J,n,d,uk,YM,G,O,R,N]
      ·rcases h.ucJ with ⟨f,YA⟩|⟨f,YA⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩
       ·linarith only[A,B,C,E,M,F,YI,YH,J,uk,G,O,V,R,N,f]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
        ·linarith only[A,B,C,E,F,YI,YH,J,W,ay,G,O,V,R,N,f,YA,S]
        ·linarith only[A,B,C,E,M,F,YI,YH,J,W,G,O,V,R,N,f]
       ·linarith only[A,B,C,E,M,YI,YH,h.pay.floor,W,ez,G,YB,O,R,f,YA,YD]
       ·linarith only[A,B,C,E,M,F,YI,YH,W,G,YB,O,R,f,YA,YD,YJ]
       ·linarith only[A,B,C,E,M,YI,YH,h.pay.floor,W,ez,G,YB,O,R,f,YA,YD]
       ·linarith only[A,B,C,E,M,F,YI,YH,W,G,YB,O,R,f,YA,YD,YJ]
       ·linarith only[A,B,C,E,M,F,YI,YH,W,G,YB,O,R,f,YA,YD,YJ]
     ·linarith only[A,B,C,E,F,J,n,ez,kz,YM,G,O,V,R,YS]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,l,f,uk,ur,ue,d,g,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.hL
  have Q:=h.q.he.1
  have R:=h.so
  have S:=h.b0
  have n:=h.q.hv.2
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨O,M⟩|⟨O,M,N⟩
   ·rcases hf with I|I
    ·linarith only[A,K,J,E,n,D,B,h.pay.floor,un,f,uk,U,W,V,F,M,I]
    ·linarith only[A,K,J,Q,E,o,S,R,D,B,f,d,g,U,W,C,F,M,I]
   ·rcases hf with I|I
    ·linarith only[A,K,J,E,S,R,D,B,m,l,U,W,V,F,O,N,I]
    ·linarith only[A,K,J,Q,E,o,S,R,D,B,f,d,g,U,W,C,F,N,I]
  ·obtain ⟨O,M,N⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with I|I
   ·linarith only[A,K,J,E,S,R,D,B,m,l,U,W,V,C,F,N,I]
   ·rcases h.far1 W more C with j|j
    ·rcases ubS h.q.hp (by decide) (35) with x|x
     ·rcases step53 e (0) with s|s
      ·linarith only[A,o,h.q.ha,S,R,W,V,C,I,x,s]
      ·linarith only[A,K,E,o,S,R,D,B,f,d,g,U,W,C,F,N,I,j,s]
     ·linarith only[A,K,Q,E,S,R,D,m,f,d,g,U,V,C,F,N,I,j,x]
    ·linarith only[A,K,J,Q,E,S,R,D,m,f,d,g,U,V,C,F,N,I,j]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨O,M,N⟩|⟨O,M⟩
   ·rcases hf with I|I
    ·linarith only[A,J,E,S,R,D,B,m,l,U,W,V,C,P,M,N,I]
    ·linarith only[A,J,Q,E,S,R,D,B,un,f,U,V,her,C,P,M,N,I]
   ·linarith only[A,K,J,E,n,B,h.pay.floor,m,f,U,V,hw,gr,her,P,O,M]
  ·obtain ⟨O,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,K,J,E,n,B,h.pay.floor,m,f,U,V,hw,gr,her,C,P,M]
  ·obtain ⟨O,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,K,J,E,n,B,h.pay.floor,m,f,U,V,hw,gr,her,C,F,M]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,n,Q,x,m,l,d,ue,f,V,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.b0
  have N:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·linarith only[A,E,C,D,K,J,B,Q,m,f,V,U,S,hk,hL,hX,wx0,wx1,wx3,F]
    ·linarith only[A,E,h.q.he.2,D,K,J,B,Q,x,U,S,hk,hL,hX,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,E,C,D,K,J,B,Q,m,f,V,U,S,hk,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,E,h.q.he.2,D,K,J,B,Q,x,U,S,hk,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,E,C,D,K,J,B,Q,m,f,V,U,S,hk,wx0,wx1,wx2,wx3,wx7,F]
    ·rcases h.vCases with P|⟨P,YI,YH,YG,YF,s⟩
     ·rcases ubS h.q.hp (by decide) (15) with O|O
      ·linarith only[A,E,K,J,B,n,Q,U,S,hk,wx0,wx1,wx2,wx3,wx7,F,P,O]
      ·linarith only[A,E,C,D,K,J,B,n,Q,hk,I,wx1,wx2,wx3,wx7,P,O]
     ·linarith only[A,E,D,h.q.hv.2,K,J,B,N,U,S,hs,wx0,wx1,wx2,wx3,wx7,F,s]
   ·rcases nu with F|F
    ·linarith only[A,E,C,D,K,J,B,N,g,d,f,V,S,hs,lmu,xmu,I,wx2,wx5,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,E,D,K,J,B,N,g,d,ue,S,hs,I,wx0,wx1,wx2,wx5]
     ·rcases h.vCases with O|⟨O,o,YE,YD,YC,YB⟩
      ·rcases uca nuq with j|⟨j,YA⟩
       ·linarith only[A,E,C,K,J,B,n,Q,S,hk,I,wx0,wx1,wx2,wx5,F,O,j]
       ·linarith only[A,E,C,D,K,J,B,h.limit,Q,l,V,hk,I,wx0,wx1,wx2,wx5,P,O]
      ·linarith only[A,V,P,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with W|W
   ·linarith only[A,C,D,h.q.hv.1,K,J,B,N,m,f,V,cm,hs,hL,hX,lmu,I,y71,w71,W]
   ·linarith only[A,C,D,h.q.hs,K,J,B,Q,l,cm,hk,rv,lmu,xmu,I,y71,w71,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hX
  have D:=h.q.hv.1
  have I:=h.q.he.1
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.q.hL
  have O:=h.pay.pos
  have Q:=h.pay.pole.1
  have U:=high.w2
  have n:=h.q.he.2
  have s:=h.b0
  have YA:=h.so
  have YB:=h.q.hv.2
  have YH:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨E,N,S,YK⟩|⟨E,N,S⟩|⟨E,N,S⟩|⟨E,N⟩|⟨E,N,S,YK⟩|⟨E,N,S⟩|⟨E,N,S,_⟩|⟨E,N⟩
   ·obtain ⟨x,f,W,YE⟩:=compatibleMain67x0 (extra) E (by decide)
    linarith only[A,D,YB,YH,s,YA,hg,hw,B,E]
   ·obtain ⟨x,f,W⟩:=compatibleMain67x1 (extra) E (by decide)
    linarith only[A,D,YB,YH,s,YA,hg,hw,B,E]
   ·obtain ⟨x,f,W⟩:=uqj (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (31) with P|P
    ·linarith only[A,n,D,YB,YH,s,YA,hg,B,E,P]
    ·linarith only[A,D,YB,s,YA,ie,hw,E,P]
   ·have ineq:=ex rfl rfl F E
    obtain ⟨x,f⟩:=uqk (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (28) with P|P
    ·linarith only[A,J,M,C,D,s,YA,O,Q,un,av,hg,ie,B,E,N,ineq,P]
    ·rcases step53 k (35) with R|R
     ·linarith only[A,J,M,C,D,s,YA,O,ut,av,ie,B,F,E,N,ineq,P,R]
     ·rcases h.vCases with o|⟨o,YI,YQ,YJ,Yx,Yf⟩
      ·linarith only[A,J,M,C,I,K,O,ut,av,yn,ya,hg,B,E,N,ineq,R,o]
      ·linarith only[A,J,M,C,K,O,Q,ie,B,F,E,N,ineq,P,o,YI,Yf]
   ·obtain ⟨x,f,W,YE⟩:=uql (extra) E (by decide)
    rcases ubS h.q.hp (by decide) (25) with P|P
    ·linarith only[A,J,D,s,YA,O,Q,un,av,hg,ie,B,E,N,S,YK,YE,P]
    ·linarith only[A,J,I,K,s,YA,O,ut,av,ie,B,F,E,N,S,YK,YE,P]
   ·obtain ⟨x,f,W⟩:=uqm (extra) E (by decide)
    rcases h.vCases with P|⟨P,V,YF,YD,YR,YU⟩
    ·rcases ubS h.q.hp (by decide) (21) with R|R
     ·linarith only[A,n,D,YB,YH,s,YA,hg,B,E,R]
     ·rcases ubS h.q.hp (by decide) (22) with o|o
      ·rcases step53 i (0) with j|j
       ·linarith only[A,J,M,D,s,O,ut,av,yn,ya,hg,B,la,E,N,S,W,o,j]
       ·linarith only[A,J,M,D,s,YA,O,ut,av,ie,B,F,E,N,S,W,R,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
       ·linarith only[A,J,M,I,K,O,ut,av,ay,B,F,E,N,S,W,P,o,j]
       ·linarith only[A,J,M,I,K,s,YA,O,ut,av,ya,hg,B,E,N,S,W,P,j]
    ·rcases ubS h.q.hp (by decide) (22) with R|R
     ·linarith only[A,n,hg,B,E,V,YD,R]
     ·linarith only[A,J,M,K,O,Q,ie,B,F,E,N,S,W,P,V,YU,R]
   ·obtain ⟨x,f,W,_⟩:=uiO (extra) E (by decide)
    rcases h.ubv high with ⟨P,V⟩|⟨P,V,YF,YD⟩|⟨P,V,YF,YD⟩|⟨P,V,YF,YD,YR⟩|⟨P,V,YF,YD,YR⟩
    ·linarith only[A,J,C,I,K,h.pay.floor,av,ie,B,U,lm,F,E,N,S,W,V]
    ·rcases ubS h.q.hp (by decide) (20) with R|R
     ·linarith only[A,n,D,YB,YH,hg,lm,R]
     ·rcases ubS h.q.hp (by decide) (21) with o|o
      ·rcases step53 i (0) with j|j
       ·linarith only[A,J,C,D,ut,yn,ya,hg,B,E,N,S,W,P,YF,YD,o,j]
       ·linarith only[A,J,C,YB,ut,ie,B,F,E,N,S,W,P,V,YD,R,j]
      ·rcases h.vCases with j|⟨j,YW,Ys,Yo,Yn,YV⟩
       ·rcases h.ueM high with ⟨YC,YP⟩|YC|⟨YC,YP,YT,YO⟩|⟨YC,YP,YT,YO⟩
        ·linarith only[A,P,YC]
        ·linarith only[A,J,C,I,K,ut,B,F,E,N,S,W,P,YD,o,j,YC]
        ·linarith only[A,J,C,K,ut,B,F,E,N,S,W,P,V,o,j,YP,YO]
        ·linarith only[A,J,C,K,ut,B,F,E,N,S,W,P,V,o,j,YT,YO]
       ·linarith only[A,J,C,K,Q,ie,B,F,E,N,S,W,YD,o,j,YW,YV]
    ·rcases h.vCases with R|⟨R,m,YG,g,YM,Yd⟩
     ·rcases h.ueM high with ⟨o,YI⟩|o|⟨o,YI,YQ,YJ⟩|⟨o,YI,YQ,YJ⟩
      ·linarith only[A,P,o]
      ·rcases ubS h.q.hp (by decide) (21) with j|j
       ·rcases step53 i (0) with YC|YC
        ·rcases step53 e (0) with YL|YL
         ·linarith only[A,K,hg,U,lm,V,YF,j,YL]
         ·rcases step53 k (53) with YN|YN
          ·linarith only[A,B,lm,F,E,YC,YL,YN]
          ·linarith only[A,J,C,YH,s,h.bi,ut,B,F,E,N,S,W,P,YD,R,YL,YN]
        ·linarith only[A,n,V,R,YC]
       ·linarith only[A,K,B,F,V,YF,R,o,j]
      ·linarith only[A,J,C,K,ut,B,F,E,N,S,W,P,V,R,YI,YQ,YJ]
      ·rcases ubS h.q.hp (by decide) (21) with j|j
       ·linarith only[A,n,hg,lm,V,R,YI,j]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YC|YC
        ·linarith only[A,J,C,K,ut,ay,B,F,E,N,S,W,P,V,R,YJ,j,YC]
        ·linarith only[A,J,C,K,ut,ya,B,high.w5,F,E,N,S,W,P,V,R,YJ,YC]
     ·linarith only[A,n,K,U,YF,R,m]
    ·linarith only[A,J,C,I,D,ut,ie,B,lm,F,E,N,S,W,P,V,YD]
    ·linarith only[A,J,C,I,D,ut,ie,B,lm,F,E,N,S,W,P,V,YD]
   ·obtain ⟨x,f⟩:=ued (extra) E (by decide)
    rcases se F E with ⟨P,V⟩|P
    ·simp only at V
     rcases h.ubv high with ⟨R,m⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g,YM⟩|⟨R,m,YG,g,YM⟩
     ·linarith only[A,J,M,C,I,K,h.pay.floor,av,ie,B,U,lm,F,E,f,V,m]
     ·linarith only[A,J,M,C,I,K,D,ut,B,U,F,E,f,V,R,m,g]
     ·linarith only[A,J,M,C,K,ut,ie,U,high.w5,lm,F,E,f,V,R,m,g]
     ·linarith only[A,J,M,C,I,D,ut,ie,B,lm,F,E,f,V,R,m,g]
     ·linarith only[A,J,M,C,I,D,ut,ie,B,lm,F,E,f,V,R,m,g]
    ·rcases h.ubv high with ⟨R,m⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g,YM⟩|⟨R,m,YG,g,YM⟩
     ·linarith only[A,J,M,C,I,K,h.pay.floor,av,ie,B,U,lm,F,N,f,P,m]
     ·linarith only[A,J,M,C,I,K,D,ut,B,U,F,N,f,P,R,m,g]
     ·linarith only[A,J,M,C,K,ut,ie,U,high.w5,lm,F,N,f,P,R,m,g]
     ·linarith only[A,J,M,C,I,D,ut,ie,B,lm,F,N,f,P,R,m,g]
     ·linarith only[A,J,M,C,I,D,ut,ie,B,lm,F,N,f,P,R,m,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with l|⟨l,YS⟩|l
   ·linarith only[A,M,C,I,K,D,s,YA,O,Q,av,B,la,F,d,y,y2,l]
   ·linarith only[A,C,I,K,D,s,YA,O,Q,av,B,la,F,d,y,y2,l,YS]
   ·rcases h.ubv high with ⟨x,f⟩|⟨x,f,W,YE⟩|⟨x,f,W,YE⟩|⟨x,f,W,YE,Yj⟩|⟨x,f,W,YE,Yj⟩
    ·linarith only[A,M,C,I,K,h.pay.floor,av,ie,B,U,lm,F,d,y,y2,l,f]
    ·rcases ubS h.q.hp (by decide) (42) with P|P
     ·linarith only[A,M,C,D,ut,yn,ya,B,U,F,d,y,y2,l,x,f,YE,P]
     ·linarith only[A,M,C,K,ut,ie,B,F,d,y,y2,l,x,f,W,YE,P]
    ·rcases h.vCases with P|⟨P,V,YF,YD,YR,YU⟩
     ·rcases ubS h.q.hp (by decide) (42) with R|R
      ·linarith only[A,n,YH,lm,F,f,P,R]
      ·linarith only[A,M,C,K,ut,B,lm,F,d,y,y2,l,x,f,YE,P,R]
     ·linarith only[A,n,K,U,W,P,V]
    ·linarith only[A,M,C,I,D,ut,ie,B,lm,F,d,y,y2,l,x,f,YE]
    ·linarith only[A,M,C,I,D,ut,ie,B,lm,F,d,y,y2,l,x,f,YE]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with l|⟨l,YS,Ym⟩|l
   ·linarith only[A,M,C,I,K,D,s,YA,O,Q,av,cm,B,la,F,y,y2,l]
   ·linarith only[A,I,K,s,YA,O,Q,un,av,cm,U,lm,F,y,y2,l,YS,Ym]
   ·linarith only[A,M,C,I,Q,h.pay.floor,ut,av,cm,ie,B,U,lm,F,y,y2,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,C,I,K,D,s,YA,O,Q,av,cm,B,U,la,d,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5072j (z:Site74) (J:ℚ) (b:J+128≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5072 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,jet75dk381k2⟩
 dsimp only [F5072,holds,coords,R5072,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5072 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5072 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,jet75dk381k2⟩
 dsimp only [F5072,holds,coords,R5072,qval,coord]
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
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hv.2
  have G:=h.pay.pos
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.q.hX
  have M:=h.q.hr
  have P:=h.q.he.1
  have Q:=h.limit
  have V:=h.pay.pole.1
  have m:=h.q.hi
  have YA:=h.so
  have YH:=h.b0
  have YI:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,j,U,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,F,f,W⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩
  ·rcases uqn (mix) E (by decide) with ⟨YC,S,YE,g⟩|⟨YC,S,YE,g,YD⟩
   ·rcases h.ucJ with ⟨R,s⟩|⟨R,s⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩
    ·rcases ubS h.modT (by decide) (0) with N|N
     ·linarith only[A,B,YI,m,C,J,G,uk,j,U,F,f,W,g,R,N]
     ·linarith only[A,B,m,J,YA,G,un,ue,j,U,E,F,f,W,g,N]
    ·rcases step53 i (0) with N|N
     ·rcases ubS h.q.hp (by decide) (0) with O|O
      ·linarith only[A,B,M,YH,J,G,re,un,x,j,U,E,F,f,W,g]
      ·linarith only[A,B,D,YH,J,YA,G,x,d,E,F,f,W,g,R,O]
     ·rcases ubS h.q.hp (by decide) (0) with O|O
      ·rcases step53 b (0) with YK|YK
       ·linarith only[A,B,D,M,G,V,d,j,hz.hw,E,F,f,W,g,N,YK]
       ·rcases step53 k (-1) with YJ|YJ
        ·linarith only[A,C,D,M,YA,E,YK,YJ]
        ·linarith only[A,B,D,M,J,G,V,d,j,E,F,f,W,g,N,YJ]
      ·linarith only[A,B,D,J,YA,G,x,d,E,F,f,W,g,R,N,O]
    ·linarith only[A,B,m,J,G,x,d,j,U,E,F,f,W,g,R,s,YB]
    ·linarith only[A,B,m,J,G,x,d,j,U,E,F,f,W,g,R,s,YB]
    ·linarith only[A,B,m,J,G,x,d,j,U,E,F,f,W,g,R,s,YB]
    ·linarith only[A,B,C,J,G,x,d,U,E,F,f,W,g,R,s,YB,YF]
    ·linarith only[A,B,C,J,YA,x,d,U,E,F,f,W,g,R,s,YB,YF]
   ·rcases h.noGPay with R|⟨R,s⟩|R
    ·rcases step53 i (0) with N|N
     ·linarith only[A,B,C,YH,J,YA,G,V,un,j,U,E,F,f,W,YD]
     ·rcases step53 k (-1) with O|O
      ·linarith only[A,B,C,M,YH,YA,G,V,uk,d,F,f,W,YD,N,O]
      ·linarith only[A,B,C,J,G,V,un,d,j,E,F,f,W,YD,N,O]
    ·rcases ubS h.modT (by decide) (0) with N|N
     ·linarith only[A,B,YI,m,C,J,G,uk,j,U,F,f,W,YD,R,N]
     ·linarith only[A,B,m,J,YA,G,un,ue,j,U,E,F,f,W,YD,N]
    ·rcases step53 i (0) with N|N
     ·linarith only[A,B,C,YH,J,YA,G,V,un,j,U,E,F,f,W,YD]
     ·rcases step53 k (-1) with O|O
      ·linarith only[A,B,C,M,YH,YA,G,V,uk,d,F,f,W,YD,N,O]
      ·linarith only[A,B,C,J,G,V,un,d,j,E,F,f,W,YD,N,O]
  ·rcases uhz (mix) E (by decide) with ⟨YC,S⟩|⟨YC,S,YE⟩
   ·rcases h.noGPay with R|⟨R,s⟩|R
    ·linarith only[A,P,C,D,YH,YA,az,hz.hw,E,R]
    ·linarith only[A,B,I,K,D,M,J,h.pay.floor,av,d,j,U,hz.hw,E,F,S,s]
    ·rcases h.ucJ with ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩
     ·linarith only[A,B,I,K,D,M,J,av,d,j,U,hz.hw,E,F,S,R,o]
     ·linarith only[A,B,I,K,D,J,Q,un,x,uv,d,j,E,F,S,R,o]
     ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,n]
     ·linarith only[A,B,I,K,YI,C,J,Q,un,x,d,j,U,E,F,S,n]
     ·linarith only[A,B,I,K,C,D,M,J,re,x,U,E,F,S,N,l,n]
     ·rcases h.zero67 with O|O|O|⟨O,YL⟩|O|O|O
      ·linarith only[A,N,O]
      ·linarith only[A,o,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,O]
      ·linarith only[A,B,I,K,P,D,M,J,Q,x,U,E,F,S,N,O,YL]
      ·linarith only[A,B,I,K,P,C,D,M,J,x,U,E,F,S,N,n,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,O]
     ·rcases h.zero67 with O|O|O|⟨O,YL⟩|O|O|O
      ·linarith only[A,N,O]
      ·linarith only[A,o,O]
      ·linarith only[A,B,I,K,P,C,M,J,Q,x,d,U,E,F,S,N,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,YL]
      ·linarith only[A,B,I,K,P,C,D,M,J,x,U,E,F,S,N,n,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,O]
      ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,O]
   ·linarith only[A,B,I,K,C,D,J,h.pay.floor,um,rb,d,j,az,hz.hw,E,F,YE]
  ·obtain ⟨YC,S⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with R|⟨R,s⟩|R
   ·linarith only[A,P,C,D,YH,YA,az,hz.hw,E,R]
   ·linarith only[A,B,I,K,D,M,J,h.pay.floor,av,d,j,U,hz.hw,E,F,S,s]
   ·rcases h.ucJ with ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩
    ·linarith only[A,B,I,K,D,M,J,av,d,j,U,hz.hw,E,F,S,R,o]
    ·linarith only[A,B,I,K,D,J,Q,un,x,uv,d,j,E,F,S,R,o]
    ·linarith only[A,B,I,K,P,C,D,M,J,Q,x,U,E,F,S,N,n]
    ·linarith only[A,B,I,K,YI,C,J,Q,un,x,d,j,U,E,F,S,n]
    ·linarith only[A,B,I,K,C,D,M,J,re,x,U,E,F,S,N,l,n]
    ·linarith only[A,B,I,K,m,J,Q,un,x,uv,d,j,E,F,S,R,n]
    ·linarith only[A,B,I,K,m,J,Q,un,x,uv,d,j,E,F,S,R,n]
  ·obtain ⟨YC,S⟩:=ugT (mix) E (by decide)
   linarith only[A,B,I,K,C,D,J,h.pay.floor,um,rb,d,j,az,hz.hw,E,F,S]
  ·rcases uqo (mix) E (by decide) with ⟨YC,S,YE⟩|⟨YC,S,YE⟩|⟨YC,S⟩
   ·linarith only[A,B,I,m,J,G,x,uv,uk,d,kz,YG,E,F,S,YE]
   ·linarith only[A,B,I,K,m,J,G,x,uv,uk,d,kz,YG,E,F,YE]
   ·rcases ubS h.q.hp (by decide) (31) with R|R
    ·linarith only[A,C,d,YG,YC,R]
    ·linarith only[A,B,I,K,m,J,G,x,uv,uk,d,kz,YG,F,S,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m n hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,l,f,uk,ur,ue,s,x,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.1
  have M:=h.q.hX
  have N:=h.q.hv.1
  have Q:=h.so
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨D,J⟩|⟨D,J⟩|⟨D,J,V⟩|⟨D,J,V⟩|⟨D,J⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨S,P⟩|⟨S,P,O⟩
   ·rcases hf with K|K
    ·linarith only[A,F,M,h.q.he.2,E,h.q.hK,h.bi,B,h.pay.floor,f,uk,W,m,n,lf,J,P,K]
    ·linarith only[A,F,M,I,E,N,j,Q,C,B,f,s,x,W,m,D,J,P,K]
   ·rcases hf with K|K
    ·linarith only[A,F,M,I,E,h.bi,Q,C,d,l,W,m,n,J,S,O,K]
    ·linarith only[A,F,M,I,E,N,j,Q,C,B,f,s,x,W,m,D,J,O,K]
  ·obtain ⟨S,P,O⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with K|K
   ·linarith only[A,F,M,I,E,h.bi,Q,C,d,l,W,m,n,D,J,O,K]
   ·rcases h.far1 m more D with U|U
    ·rcases ubS h.q.hp (by decide) (70) with g|g
     ·rcases step53 i (0) with R|R
      ·linarith only[A,F,N,j,Q,C,B,f,s,x,W,m,D,J,O,K,U,g,R]
      ·linarith only[A,F,N,j,Q,C,d,f,s,x,W,m,n,D,J,O,K,U,R]
     ·rcases h.bucket m with R|⟨R,o⟩|⟨R,o⟩|⟨R,o⟩
      ·linarith only[A,h.q.hc,F,I,E,j,Q,C,d,f,n,D,J,O,K,U,g,R]
      ·linarith only[A,F,I,E,N,j,Q,C,B,f,s,x,D,J,O,K,U,R,o]
      ·linarith only[A,F,I,E,N,j,Q,C,B,f,s,x,W,D,J,O,K,U,R]
      ·linarith only[A,F,I,E,N,j,Q,C,B,f,s,x,D,J,O,K,U,R,o]
    ·linarith only[A,F,M,I,E,N,j,Q,C,B,f,s,x,W,D,J,O,K,U]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨S,P,O⟩|⟨S,P⟩
   ·rcases hf with K|K
    ·linarith only[A,M,I,E,h.bi,Q,C,d,l,W,m,n,D,V,P,O,K]
    ·linarith only[A,M,I,E,j,Q,C,B,un,f,W,m,gr,V,S,P,O,K]
   ·linarith only[A,F,M,E,h.q.hv.2,h.bi,h.pay.floor,d,l,f,W,n,hw,gr,her,V,S,P]
  ·obtain ⟨S,P⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[A,F,M,E,h.bi,B,h.pay.floor,d,l,f,W,n,hw,gr,her,D,V,P]
  ·obtain ⟨S,P⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,F,M,E,h.bi,B,h.pay.floor,d,l,f,W,n,hw,gr,her,D,J,P]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S O hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,m,n,Q,f,U,d,j,s,V,W,ay,o,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.he.1
  have J:=h.pay.pole.1
  have K:=h.so
  have N:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[A,F,I,D,N,K,B,Q,U,V,W,S,O,hs,hL,hX,wx0,wx1,wx3,C]
    ·linarith only[A,F,D,N,K,B,n,Q,f,S,O,hs,hL,hX,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[A,F,I,D,N,K,B,Q,U,V,W,S,O,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·linarith only[A,F,D,N,K,B,n,Q,f,S,O,hs,wx0,wx1,wx2,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[A,F,I,D,N,K,B,Q,U,V,W,S,O,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·linarith only[A,F,D,N,K,B,n,Q,f,S,O,hs,wx0,wx1,wx2,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[A,F,I,D,N,K,B,J,m,U,j,O,hs,lmu,xmu,E,wx2,wx5,C]
    ·linarith only[A,F,D,N,K,B,J,m,j,s,O,hs,E,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[A,I,D,h.q.hv.1,N,K,B,J,U,V,W,o,hs,hL,hX,lmu,E,y71,w71,P]
   ·rcases uca nuq with C|⟨C,x⟩
    ·linarith only[A,I,D,N,K,B,Q,f,o,O,hk,lmu,xmu,E,y71,w71,P,C]
    ·linarith only[A,D,N,K,B,J,m,j,s,o,O,hs,xmu,E,y71,w71,P,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hv.1
  have E:=h.q.hX
  have I:=h.q.hc
  have K:=h.q.hL
  have M:=h.pay.pos
  have O:=h.pay.pole.1
  have R:=h.bi
  have S:=h.q.hi
  have V:=high.w2
  have j:=h.so
  have l:=h.b0
  have YC:=h.q.he.2
  have YE:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YA⟩|⟨J,YA⟩|⟨J,YA⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨F,N,U,YK⟩|⟨F,N,U⟩|⟨F,N,U⟩|⟨F,N⟩|⟨F,N,U,YK⟩|⟨F,N,U⟩|⟨F,N,U,_⟩|⟨F,N⟩
   ·obtain ⟨g,W,f,YD⟩:=compatibleMain67x0 (extra) F (by decide)
    linarith only[A,D,YE,h.q.ha,l,j,hg,hw,B,F]
   ·obtain ⟨g,W,f⟩:=compatibleMain67x1 (extra) F (by decide)
    linarith only[A,D,YE,h.q.ha,l,j,hg,hw,B,F]
   ·obtain ⟨g,W,f⟩:=uqj (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (63) with Q|Q
    ·linarith only[A,YC,D,YE,h.q.ha,l,j,hg,B,F,Q]
    ·linarith only[A,D,YE,l,j,s,hw,F,Q]
   ·have ineq:=ex rfl rfl J F
    obtain ⟨g,W⟩:=uqk (extra) F (by decide)
    rcases h.cash67 with Q|⟨Q,n⟩
    ·rcases ubS h.q.hp (by decide) (57) with P|P
     ·linarith only[A,I,K,E,D,l,j,M,ut,yn,ya,hg,s,B,F,N,ineq,Q,P]
     ·rcases h.ueM high with ⟨o,YN⟩|o|⟨o,YN,YM,YS⟩|⟨o,YN,YM,YS⟩
      ·linarith only[A,Q,o]
      ·linarith only[A,I,K,E,C,S,R,M,ut,s,B,J,F,N,ineq,Q,P,o]
      ·linarith only[A,I,K,E,C,S,l,j,M,ut,hg,s,B,F,N,ineq,Q,YN]
      ·linarith only[A,YC,D,YE,l,j,hg,hw,B,F,YM]
    ·rcases ubS h.q.hp (by decide) (57) with P|P
     ·linarith only[A,I,K,E,D,l,j,M,av,yn,ya,hg,s,B,F,N,ineq,Q,P]
     ·rcases h.uCases with o|⟨o,YN,YM,YS,Ys⟩
      ·linarith only[A,I,K,E,C,S,R,j,M,s,J,F,N,ineq,Q,P,o]
      ·linarith only[A,I,K,E,C,S,D,l,j,M,uv,hg,B,F,N,ineq,Q,YM]
   ·obtain ⟨g,W,f,YD⟩:=uql (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (51) with Q|Q
    ·linarith only[A,I,D,l,j,M,O,av,yn,ya,hg,s,B,F,N,U,YK,YD,Q]
    ·rcases h.cash67 with P|⟨P,m⟩
     ·linarith only[A,I,C,S,R,j,M,ut,s,J,F,N,U,YK,YD,Q,P]
     ·linarith only[A,I,C,S,l,j,M,av,s,B,J,F,N,U,YK,YD,Q,P]
   ·obtain ⟨g,W,f⟩:=uqm (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (44) with Q|Q
    ·linarith only[A,I,K,D,l,j,M,O,av,yn,ya,hg,s,B,F,N,U,f,Q]
    ·rcases step53 k (83) with P|P
     ·linarith only[A,I,K,D,l,j,M,ut,av,s,B,J,F,N,U,f,Q,P]
     ·rcases ubS h.q.hp (by decide) (45) with o|o
      ·rcases h.vCases with x|⟨x,YF,YQ,YI,YU,YP⟩
       ·linarith only[A,I,K,C,S,R,M,O,av,B,J,F,N,U,f,Q,P,x]
       ·linarith only[A,I,K,S,R,M,O,s,B,J,N,U,f,Q,x,YF,YI,YP]
      ·linarith only[A,I,K,C,S,R,j,M,um,ut,s,J,F,N,U,f,o]
   ·obtain ⟨g,W,f,_⟩:=uiO (extra) F (by decide)
    rcases h.ubv high with ⟨Q,n⟩|⟨Q,n,YJ,YG⟩|⟨Q,n,YJ,YG⟩|⟨Q,n,YJ,YG,YV⟩|⟨Q,n,YJ,YG,YV⟩
    ·linarith only[A,I,E,C,R,h.pay.floor,av,yn,ya,s,B,V,lm,J,F,N,U,f,n]
    ·rcases ubS h.q.hp (by decide) (42) with P|P
     ·rcases step53 p (862) with o|o
      ·rcases step53 p (373) with x|x
       ·linarith only[A,YC,D,YE,B,J,F,n,YG,P,x]
       ·linarith only[A,I,E,YC,D,R,ut,yn,ya,hg,V,lm,F,N,U,f,Q,P,x]
      ·linarith only[A,I,E,YC,D,R,ut,yn,ya,hg,V,lm,F,N,U,f,Q,P,o]
     ·rcases step53 p (399) with o|o
      ·rcases h.ueM high with ⟨x,YF⟩|x|⟨x,YF,YQ,YI⟩|⟨x,YF,YQ,YI⟩
       ·linarith only[A,YC,un,B,J,F,Q,n,P,o,YF]
       ·linarith only[A,I,E,D,R,ut,s,B,J,F,N,U,f,Q,YG,P,o,x]
       ·rcases ubS h.q.hp (by decide) (43) with YL|YL
        ·linarith only[A,I,E,R,ut,s,B,J,F,N,U,f,Q,n,YJ,YF,YI,YL]
        ·linarith only[A,I,E,S,R,ut,s,B,J,F,N,U,f,Q,n,YJ,YI,YL]
       ·rcases h.vCases with YL|⟨YL,YT,Yo,Yn,Ym,Yj⟩
        ·linarith only[A,I,E,R,ut,B,J,F,N,U,f,Q,n,YJ,o,YF,YI,YL]
        ·linarith only[A,YF,YT]
      ·rcases h.vCases with x|⟨x,YF,YQ,YI,YU,YP⟩
       ·linarith only[A,I,E,C,S,R,ut,B,J,F,N,U,f,Q,n,P,o,x]
       ·linarith only[A,I,E,S,R,O,s,B,J,F,N,U,f,YG,P,x,YF,YP]
    ·rcases h.vCases with P|⟨P,m,YH,d,YO,Yx⟩
     ·linarith only[A,I,E,S,R,ut,yn,ya,B,lm,J,F,N,U,f,Q,n,YG,P]
     ·linarith only[A,YC,S,V,YJ,P,m]
    ·linarith only[A,I,E,C,D,R,ut,s,B,lm,J,F,N,U,f,Q,n,YG]
    ·linarith only[A,I,E,C,D,R,ut,s,B,lm,J,F,N,U,f,Q,n,YG]
   ·obtain ⟨g,W⟩:=ued (extra) F (by decide)
    rcases se J F with ⟨Q,n⟩|Q
    ·simp only at n
     rcases h.ubv high with ⟨P,m⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d,YO⟩|⟨P,m,YH,d,YO⟩
     ·linarith only[A,I,K,E,C,R,h.pay.floor,av,yn,ya,s,B,V,lm,J,F,W,n,m]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,V,J,F,W,n,P,m,d]
     ·linarith only[A,I,K,E,S,R,ut,s,V,high.w5,lm,J,F,W,n,P,m,d]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,lm,J,F,W,n,P,m,d]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,lm,J,F,W,n,P,m,d]
    ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d,YO⟩|⟨P,m,YH,d,YO⟩
     ·linarith only[A,I,K,E,C,R,h.pay.floor,av,yn,ya,s,B,V,lm,J,N,W,Q,m]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,V,J,N,W,Q,P,m,d]
     ·linarith only[A,I,K,E,S,R,ut,s,V,high.w5,lm,J,N,W,Q,P,m,d]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,lm,J,N,W,Q,P,m,d]
     ·linarith only[A,I,K,E,C,D,R,ut,s,B,lm,J,N,W,Q,P,m,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 J with YB|⟨YB,YR⟩|YB
   ·linarith only[A,K,E,C,S,D,l,j,M,O,av,yn,ya,B,J,YA,y,y2,YB]
   ·linarith only[A,E,C,S,D,l,j,M,O,av,yn,ya,B,J,YA,y,y2,YB,YR]
   ·rcases h.ubv high with ⟨g,W⟩|⟨g,W,f,YD⟩|⟨g,W,f,YD⟩|⟨g,W,f,YD,YW⟩|⟨g,W,f,YD,YW⟩
    ·linarith only[A,K,E,C,R,h.pay.floor,un,av,s,B,V,lm,J,YA,y,y2,YB,W]
    ·linarith only[A,K,E,C,D,R,ut,s,B,V,J,YA,y,y2,YB,g,W,YD]
    ·linarith only[A,K,E,S,R,ut,s,V,high.w5,lm,J,YA,y,y2,YB,g,W,YD]
    ·linarith only[A,K,E,C,D,R,ut,s,B,lm,J,YA,y,y2,YB,g,W,YD]
    ·linarith only[A,K,E,C,D,R,ut,s,B,lm,J,YA,y,y2,YB,g,W,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 J with YB|⟨YB,YR,Yf⟩|YB
   ·linarith only[A,K,E,C,S,D,l,j,M,O,av,yn,ya,cm,B,J,y,y2,YB]
   ·linarith only[A,C,S,R,j,M,O,av,yn,ya,cm,B,V,lm,J,y,y2,YR,Yf]
   ·linarith only[A,K,E,C,R,O,h.pay.floor,av,yn,ya,cm,s,B,V,lm,J,y,y2,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,K,E,C,S,R,j,M,O,av,yn,ya,B,V,lm,J,YA,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5185j (z:Site74) (J:ℚ) (b:J+256≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5185 z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,jet75dk213k14⟩
 dsimp only [F5185,holds,coords,R5185,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5185 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5185 z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,jet75dk213k14⟩
 dsimp only [F5185,holds,coords,R5185,qval,coord]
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
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.cz
  have J:=h.bi
  have N:=h.q.hi
  have P:=h.limit
  have W:=h.q.hr
  have f:=h.q.hv.2
  have o:=h.q.he.1
  have l:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,Q,O,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,ujE] at jet
  rcases cost with ⟨B,D,YF,V⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqn (mix) B (by decide) with ⟨g,s,YB,YE⟩|⟨g,s,YB,YE,YG⟩
   ·rcases h.ucJ with ⟨M,j⟩|⟨M,j⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩
    ·linarith only[A,C,N,h.q.hs,J,I,E,re,un,Q,O,B,D,V,U,M]
    ·rcases h.noGPay with K|⟨K,S⟩|K
     ·linarith only[A,C,N,G,h.q.hs,J,I,E,un,m,Q,O,B,D,V,U]
     ·linarith only[A,M,K]
     ·rcases ubS h.q.hp (by decide) (0) with YD|YD
      ·linarith only[A,C,N,h.q.hs,J,I,E,re,un,m,Q,O,B,D,V,U]
      ·linarith only[A,C,N,J,I,E,un,m,uv,x,kz,B,D,V,U,YD]
    ·linarith only[A,C,N,J,I,E,m,x,Q,O,B,D,V,U,M,j,d]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·linarith only[A,l,B,j,d,K]
     ·linarith only[A,C,o,N,J,I,E,un,m,Q,O,B,D,V,U,K]
    ·linarith only[A,C,N,J,I,E,m,x,Q,O,B,D,V,U,M,j,d]
    ·linarith only[A,C,l,N,J,I,m,x,O,B,D,V,U,M,j,d,YA]
    ·linarith only[A,C,l,G,J,I,m,x,O,B,D,V,U,M,j,d,YA]
   ·linarith only[A,C,N,h.q.hs,J,E,h.pay.pole.1,un,ue,Q,O,B,D,V,YE,U]
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uhz (mix) B (by decide) with ⟨g,s⟩|⟨g,s,YB⟩
   ·rcases h.noGPay with M|⟨M,j⟩|M
    ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩
     ·linarith only[A,C,F,G,J,I,E,un,Q,O,az,hz.hw,B,D,U,M,S]
     ·linarith only[A,C,F,G,f,h.so,I,E,P,m,x,B,D,U,M,K,S]
     ·linarith only[A,C,F,o,G,f,W,J,I,P,m,O,B,D,U,K,R]
     ·linarith only[A,C,F,J,I,P,re,un,m,x,Q,O,B,D,U,M,R]
     ·linarith only[A,C,F,G,W,J,I,re,m,x,O,B,D,U,K,n,R]
     ·linarith only[A,C,F,G,f,W,J,I,P,m,x,B,D,U,M,K,R]
     ·linarith only[A,C,F,f,W,J,I,P,m,x,Q,B,D,U,M,K,R]
    ·linarith only[A,C,F,G,J,I,E,h.pay.floor,re,Q,O,az,hz.hw,B,D,U,j]
    ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩
     ·linarith only[A,C,F,o,G,W,J,I,av,x,Q,O,B,D,U,M,S]
     ·linarith only[A,C,F,l,G,J,I,P,un,m,x,Q,B,D,U,M,S]
     ·linarith only[A,C,F,o,G,f,W,J,I,P,m,O,B,D,U,K,R]
     ·linarith only[A,C,F,N,J,I,P,un,m,ue,x,Q,B,D,U,M,R]
     ·linarith only[A,C,F,G,W,J,I,re,m,x,O,B,D,U,K,n,R]
     ·linarith only[A,C,F,J,I,P,re,un,m,x,Q,O,B,D,U,M,R]
     ·linarith only[A,C,F,J,I,P,re,un,m,x,Q,O,B,D,U,M,R]
   ·linarith only[A,C,F,G,W,J,E,h.pay.pole.1,un,rb,Q,O,B,D,s,U]
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨g,s⟩:=ugc (mix) B (by decide)
   linarith only[A,C,F,o,G,f,W,J,I,h.pay.floor,av,rb,Q,O,B,D,U]
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨g,s⟩:=ugT (mix) B (by decide)
   linarith only[A,C,F,o,G,f,W,J,I,h.pay.floor,av,rb,Q,O,B,D,U]
  ·have U:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqo (mix) B (by decide) with ⟨g,s,YB⟩|⟨g,s,YB⟩|⟨g,s⟩
   ·linarith only[A,C,F,N,J,I,E,um,m,uv,uk,x,YC,B,D,U]
   ·linarith only[A,C,F,N,J,E,um,m,uv,uk,x,YC,B,D,s,U]
   ·linarith only[A,C,F,l,N,J,I,E,m,uv,uk,x,YC,D,g,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,o,R,S,V,s,x,g,m,n,ay,Q,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hv.2
  have E:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.hL
  have O:=h.cz
  have j:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have P:0≤yJ:=by norm_num[urn,ujE] at jet;exact jet
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨I,F⟩|⟨I,F,W⟩
   ·rcases hf with N|N
    ·linarith only[A,K,h.q.he.2,J,C,j,O,h.pay.floor,R,S,V,s,Q,f,lf,D,P,N]
    ·linarith only[A,K,h.q.he.2,J,h.q.hv.1,h.b0,h.so,O,E,h.pay.pole.1,V,m,n,Q,f,B,D,P,N]
   ·linarith only[A,K,J,C,h.b0,h.so,O,E,R,S,Q,U,gr,her,D,I,P]
  ·obtain ⟨I,F,W⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,K,J,C,h.b0,h.so,O,E,R,S,Q,U,gr,her,B,D,P]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨I,F,W⟩|⟨I,F⟩
   ·rcases step53 i (0) with N|N
    ·linarith only[A,C,h.b0,j,h.so,O,E,R,S,Q,U,gr,her,B,M,F,P]
    ·linarith only[A,C,j,O,E,o,R,Q,U,hw,gr,her,B,M,F,P,N]
   ·linarith only[A,K,J,C,j,O,h.pay.floor,R,S,V,Q,U,hw,gr,her,M,I,P]
  ·obtain ⟨I,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,K,J,C,j,O,h.pay.floor,R,S,V,Q,U,hw,gr,her,B,M,P]
  ·obtain ⟨I,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,K,J,C,j,O,h.pay.floor,R,S,V,Q,U,hw,gr,her,B,D,P]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,W,j,f,uk,ur,x,n,o,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have F:=h.q.hi
  have J:=h.pay.pole.1
  have K:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have Q:=h.b0
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,ujE] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75z1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with E|E
    ·linarith only[A,K,C,F,h.q.hv.1,Q,N,O,B,J,f,n,o,S,hs,wx0,wx1,lh,P,E]
    ·linarith only[A,K,C,F,V,Q,N,O,B,W,j,S,hk,wx0,wx1,lh,P,E]
   ·rcases nu with E|E
    ·linarith only[A,K,C,F,h.q.hv.1,Q,N,O,B,J,f,n,o,S,hs,wx0,wx1,wx3,P,E]
    ·linarith only[A,K,C,F,V,Q,N,O,B,W,j,S,hk,wx0,wx1,wx3,P,E]
   ·rcases nu with E|E
    ·linarith only[A,K,C,F,h.q.hv.1,Q,N,O,B,J,f,n,o,S,hs,wx0,wx1,wx3,P,E]
    ·rcases h.cash67 with m|⟨m,g⟩
     ·linarith only[A,K,C,F,Q,N,O,B,s,W,j,S,hk,wx0,wx1,wx3,P,E]
     ·linarith only[A,K,C,V,Q,N,O,B,j,f,S,hk,wx0,wx1,wx3,P,E,m,g]
   ·have lz:=(logs rfl I).2 wx0
    rcases nu with E|E
    ·linarith only[A,K,C,F,Q,N,O,B,J,re,s,f,S,hk,rv,lmu,wx2,P,E]
    ·linarith only[A,K,F,h.bi,N,O,B,W,uk,ur,x,hk,rv,I,wx2,lz,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   have P:=rest3 (by omega)
   norm_num[urn,ujE] at P
   rcases nu with U|U
   ·linarith only[A,C,F,Q,N,O,B,J,s,f,x,n,o,d,hs,lmu,I,y71,P,U]
   ·rcases uca nuq with E|⟨E,l⟩
    ·linarith only[A,C,F,V,Q,N,O,B,W,j,d,hk,lmu,I,y71,P,U,E]
    ·linarith only[A,F,Q,N,O,B,W,ur,x,d,hk,rv,I,y71,P,U,E,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.pay.pos
  have E:=h.q.he.2
  have I:=h.q.hv.1
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.cz
  have N:=high.w2
  have P:=h.pay.pole.1
  have Q:=h.q.hv.2
  have R:=h.b0
  have S:=h.q.hi
  have s:=h.bi
  have x:=h.so
  have YF:=h.q.ha
  have YJ:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,ujE] at jm
   rcases one with ⟨C,W,O,YK⟩|⟨C,W,O⟩|⟨C,W,O⟩|⟨C,W⟩|⟨C,W,O,YK⟩|⟨C,W,O⟩|⟨C,W,O,_⟩|⟨C,W⟩
   ·have V:0≤yJ:=by clear * - jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,YN⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,Q,YF,R,x,hg,hw,B,C]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YH⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,Q,YF,R,x,hg,hw,B,C]
   ·have V:0≤yJ:=by clear * - jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH⟩:=uqj (extra) C (by decide)
    linarith only[A,J,I,R,x,M,D,P,av,hg,ie,hw,B,la,C,O,lz,V]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB⟩:=uqk (extra) C (by decide)
    linarith only[A,J,K,E,S,I,R,M,D,P,av,yn,ya,hg,B,la,C,W,V]
   ·have V:0≤yJ:=by clear * - jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,YN⟩:=uql (extra) C (by decide)
    linarith only[A,J,E,S,I,R,M,D,P,av,yn,ya,hg,B,la,C,YK,lz,V]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB,YH⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (11) with j|j
    ·rcases step53 i (0) with U|U
     ·rcases ubS h.q.hp (by decide) (10) with f|f
      ·linarith only[A,E,I,YF,R,hg,B,la,C,U,f]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
       ·linarith only[A,J,K,YF,R,s,M,D,P,un,av,hg,B,la,C,O,V,f]
       ·linarith only[A,E,I,R,x,ya,hg,B,C,j,U,YG]
     ·rcases ubS h.q.hp (by decide) (10) with f|f
      ·linarith only[A,E,I,Q,YF,R,x,hg,B,C,f]
      ·linarith only[A,J,K,Q,R,x,M,D,g,av,ie,B,F,C,O,V,U,f]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with U|U
     ·rcases h.cash67 with f|⟨f,YP⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
       ·linarith only[A,J,K,S,s,M,D,h.pay.floor,g,ay,ie,B,F,C,O,V,j,f,YG]
       ·linarith only[A,J,K,S,R,x,M,D,g,uv,ie,F,C,O,V,j,f]
      ·linarith only[A,J,K,S,R,x,M,D,uv,av,ie,B,F,C,O,V,j,f]
     ·rcases ubS h.q.hp (by decide) (12) with f|f
      ·linarith only[A,J,K,S,I,R,x,M,D,g,uv,ya,hg,B,C,O,V,j,U]
      ·linarith only[A,J,K,YJ,S,R,x,M,D,g,uv,ie,F,C,O,V,f]
   ·have V:0≤yJ:=by clear * - jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,_⟩:=uiO (extra) C (by decide)
    rcases h.cash67 with j|⟨j,YA⟩
    ·rcases h.ubv high with ⟨U,n⟩|⟨U,n,d,m⟩|⟨U,n,d,m⟩|⟨U,n,d,m,YL⟩|⟨U,n,d,m,YL⟩
     ·linarith only[A,j,U]
     ·linarith only[A,J,E,I,Q,s,M,g,B,N,F,C,O,lz,V,j,d,m]
     ·linarith only[A,J,E,Q,s,M,g,B,N,high.w5,l,F,C,O,lz,V,j,m]
     ·linarith only[A,J,E,I,s,M,g,ie,B,l,F,C,O,lz,V,j,n,m]
     ·linarith only[A,J,E,I,s,M,g,ie,B,l,F,C,O,lz,V,j,n,m]
    ·linarith only[A,J,YJ,S,s,M,av,ie,B,N,l,F,C,O,lz,V,j,YA]
   ·have V:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YC,YB⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨j,YA⟩|j
    ·simp only at YA
     rcases h.ubv high with ⟨U,n⟩|⟨U,n,d,m⟩|⟨U,n,d,m⟩|⟨U,n,d,m,YL⟩|⟨U,n,d,m,YL⟩
     ·linarith only[A,J,K,Q,s,M,h.pay.floor,un,av,ie,B,N,l,F,C,YA,V,n]
     ·linarith only[A,J,K,E,I,Q,s,M,g,B,N,F,C,YA,V,U,d,m]
     ·rcases ubS h.q.hp (by decide) (10) with f|f
      ·linarith only[A,E,YF,hg,B,N,l,n,f]
      ·linarith only[A,J,K,E,Q,s,M,g,N,high.w5,l,F,C,YA,V,U,m,f]
     ·linarith only[A,J,K,E,I,s,M,g,ie,B,l,F,C,YA,V,U,n,m]
     ·linarith only[A,J,K,E,I,s,M,g,ie,B,l,F,C,YA,V,U,n,m]
    ·linarith only[A,J,K,Q,s,M,P,h.pay.floor,un,av,ie,B,N,l,F,W,j,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   rcases h.ubv high with ⟨YD,YE⟩|⟨YD,YE,YI,YM⟩|⟨YD,YE,YI,YM⟩|⟨YD,YE,YI,YM,YO⟩|⟨YD,YE,YI,YM,YO⟩
   ·linarith only[A,K,E,S,R,M,D,un,av,B,N,l,la,F,o,y,V,YD]
   ·linarith only[A,K,S,R,M,D,un,g,av,B,N,l,la,F,o,y,V,YI]
   ·linarith only[A,K,E,S,R,M,D,un,g,av,B,N,l,la,F,o,y,V]
   ·linarith only[A,K,YJ,I,R,x,M,D,g,ie,B,l,F,o,y,V,YD,YE]
   ·linarith only[A,K,YJ,I,R,x,M,D,g,ie,B,l,F,o,y,V,YD,YE]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   linarith only[A,K,E,S,R,M,D,P,un,av,cm,B,N,l,la,F,y,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   linarith only[A,K,E,S,R,M,D,P,un,av,B,N,l,la,F,o,y,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5058 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5058 z:=by
 have h:=pay ⟨28766067,26774082,-32773669,7149338,19398596,-26547794,1173336,0,9721826,19857151,645316,3470300,-17173908,3421297,2574416,0,191947⟩ (0) (3999999999) ⟨by decide,by decide,by decide,jet75zm328k5⟩
 dsimp only [F5058,holds,coords,R5058,qval,coord]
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
  obtain ⟨re,n,um,m,uv,av,uk,ur,x,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have E:=h.pay.pos
  have F:=h.cz
  have G:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hv.1
  have O:=h.q.hL
  have f:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,R,K,kz,d,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,ujE] at jet
  rcases cost with ⟨B,D,YB,M⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·have Q:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqn (mix) B (by decide) with ⟨V,S,o,YA⟩|⟨V,S,o,YA,YD⟩
   ·rcases h.cash67 with N|⟨N,l⟩
    ·rcases h.ucJ with ⟨W,P⟩|⟨W,P⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩
     ·linarith only[A,N,W]
     ·rcases h.neg hz with g|⟨g,YC⟩
      ·linarith only[A,C,G,J,F,E,n,m,R,K,kz,B,D,M,Q]
      ·linarith only[A,C,h.q.he.1,G,J,F,E,n,m,R,B,D,M,Q,g]
     ·linarith only[A,C,f,G,F,E,m,s,K,B,D,M,Q,N,P,U]
     ·linarith only[A,C,f,G,F,E,m,s,K,B,D,M,Q,N,P,U]
     ·linarith only[A,C,f,G,F,E,m,s,K,B,D,M,Q,N,P,U]
     ·linarith only[A,C,f,G,F,m,s,K,B,D,M,Q,N,P,U,j]
     ·linarith only[A,C,f,G,F,m,s,K,B,D,M,Q,N,P,U,j]
    ·linarith only[A,C,G,h.q.hs,F,E,n,x,R,K,B,D,M,Q,N]
   ·linarith only[A,C,G,h.q.hs,E,I,n,x,R,K,B,D,M,YA,Q]
  ·have Q:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uhz (mix) B (by decide) with ⟨V,S⟩|⟨V,S,o⟩
   ·rcases h.noGPay with N|⟨N,l⟩|N
    ·linarith only[A,C,O,J,h.q.hr,F,E,I,n,R,K,az,B,D,Q,N]
    ·linarith only[A,C,O,h.q.he.1,J,h.q.hr,F,h.pay.floor,x,R,K,az,B,D,Q,l]
    ·linarith only[A,C,O,J,h.q.hr,F,I,n,av,x,R,K,B,D,Q,N]
   ·linarith only[A,C,O,J,h.q.hr,I,n,x,rb,R,K,B,D,S,Q]
  ·have Q:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨V,S⟩:=ugc (mix) B (by decide)
   linarith only[A,C,O,J,F,I,n,ur,x,rb,R,K,B,D,Q]
  ·have Q:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   obtain ⟨V,S⟩:=ugT (mix) B (by decide)
   linarith only[A,C,O,J,F,I,n,ur,x,rb,R,K,B,D,Q]
  ·have Q:0≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases uqo (mix) B (by decide) with ⟨V,S,o⟩|⟨V,S,o⟩|⟨V,S⟩
   ·linarith only[A,C,O,G,F,E,m,uv,uk,s,kz,d,B,D,Q]
   ·linarith only[A,C,O,G,E,m,uv,uk,s,kz,d,B,D,S,Q]
   ·linarith only[A,C,O,G,F,E,m,uv,uk,s,kz,d,D,V,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,d,m,U,V,g,x,l,n,o,ay,R,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.pay.pos
  have N:=h.q.hv.2
  have P:=h.cz
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:0≤yJ:=by norm_num[urn,ujE] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨J,M⟩|⟨J,M,j⟩
   ·rcases hf with K|K
    ·linarith only[A,F,S,E,N,h.q.hK,P,B,h.pay.floor,U,V,R,f,lf,D,Q,K]
    ·linarith only[A,F,S,E,h.q.hv.1,h.b0,h.so,P,I,B,V,n,o,R,f,C,D,Q,K]
   ·linarith only[A,F,E,h.b0,h.so,P,I,B,m,U,R,W,gr,her,D,J,Q]
  ·obtain ⟨J,M,j⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,F,S,E,N,h.b0,h.so,P,I,B,U,R,f,C,D,Q,K]
   ·linarith only[A,F,S,E,h.q.hv.1,h.b0,h.so,P,I,B,s,V,R,f,C,D,Q,K]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨J,M,j⟩|⟨J,M⟩
   ·linarith only[A,E,h.b0,h.so,P,I,B,m,U,R,W,gr,her,C,O,M,Q]
   ·linarith only[A,F,E,N,P,B,h.pay.floor,U,V,R,W,hw,gr,her,O,J,Q]
  ·obtain ⟨J,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,F,E,N,P,B,h.pay.floor,U,V,R,W,hw,gr,her,C,O,Q]
  ·obtain ⟨J,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,E,N,P,B,h.pay.floor,U,V,R,W,hw,gr,her,C,D,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,d,f,W,uk,g,s,m,n,ay,j,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.he.2
  have I:=h.q.hi
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have P:=h.q.hc
  have U:=h.q.hv.1
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,ujE] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75z1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·have lh:=(logs rfl J).1 hL
    rcases nu with F|F
    ·linarith only[A,P,E,I,U,O,K,N,C,B,W,m,n,V,hs,wx0,wx1,lh,Q,F]
    ·linarith only[A,P,E,I,l,O,K,N,C,B,f,V,hk,wx0,wx1,lh,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,P,E,I,U,O,K,N,C,B,W,m,n,V,hs,wx0,wx1,wx3,Q,F]
    ·linarith only[A,P,E,I,l,O,K,N,C,B,f,V,hk,wx0,wx1,wx3,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,P,E,I,U,O,K,N,C,B,W,m,n,V,hs,wx0,wx1,wx3,Q,F]
    ·linarith only[A,P,E,I,l,O,K,N,C,B,f,V,hk,wx0,wx1,wx3,Q,F]
   ·have lz:=(logs rfl J).2 wx0
    linarith only[A,P,I,O,K,N,C,d,uk,g,s,hk,rv,J,wx2,lz,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,ujE] at Q
   rcases nu with S|S
   ·rcases ubS h.q.hp (by decide) (35) with F|F
    ·linarith only[A,E,I,U,O,K,N,C,B,o,W,s,j,hk,lmu,J,y71,Q,S]
    ·linarith only[A,E,I,O,K,N,C,B,o,W,j,hk,hL,lmu,J,y71,Q,S,F]
   ·rcases uca nuq with F|⟨F,x⟩
    ·linarith only[A,E,I,O,K,N,C,B,o,f,j,hk,lmu,J,y71,Q,S,F]
    ·linarith only[A,I,O,K,N,C,d,g,s,j,hk,rv,J,y71,Q,S,F,x]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=high.eq
  have D:=h.q.hi
  have F:=h.q.he.2
  have I:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.q.hL
  have M:=h.pay.pos
  have N:=h.cz
  have Q:=high.w2
  have W:=h.q.hv.1
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,YB⟩|⟨E,YB⟩|⟨E,YB⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,ujE] at jm
   rcases one with ⟨B,P,O,YE⟩|⟨B,P,O⟩|⟨B,P,O⟩|⟨B,P⟩|⟨B,P,O,YE⟩|⟨B,P,O⟩|⟨B,P,O,_⟩|⟨B,P⟩
   ·have R:0≤yJ:=by clear * - jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,YK⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[A,W,h.q.hv.2,h.q.ha,f,h.so,hg,hw,C,B]
   ·have R:0≤yJ:=by clear * - jm B;omega
    obtain ⟨YA,l,YD⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[A,W,h.q.hv.2,h.q.ha,f,h.so,hg,hw,C,B]
   ·have R:0≤yJ:=by clear * - jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD⟩:=uqj (extra) B (by decide)
    linarith only[A,I,F,W,f,N,M,J,n,o,hg,hw,C,la,B,O,lz,R]
   ·have R:0≤yJ:=by clear * - jm B;omega
    obtain ⟨YA,l⟩:=uqk (extra) B (by decide)
    linarith only[A,I,K,F,D,W,f,N,M,J,n,o,hg,C,la,B,P,R]
   ·have R:0≤yJ:=by clear * - jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,YK⟩:=uql (extra) B (by decide)
    linarith only[A,I,F,D,W,f,N,M,J,n,o,hg,C,la,B,YE,lz,R]
   ·have R:0≤yJ:=by clear * - jm B;omega
    obtain ⟨YA,l,YD⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (10) with S|S
    ·linarith only[A,F,W,h.q.hv.2,h.q.ha,f,h.so,hg,C,B,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·rcases h.cash67 with j|⟨j,YH⟩
      ·linarith only[A,I,K,D,h.q.ha,f,N,M,n,o,hg,C,la,B,O,R,S,j]
      ·linarith only[A,I,K,F,D,f,h.so,N,M,o,hg,C,la,B,O,R,S,j]
     ·rcases ubS h.q.hp (by decide) (11) with j|j
      ·linarith only[A,I,K,F,W,f,h.so,N,M,n,o,ya,hg,C,B,O,R,V,j]
      ·linarith only[A,I,K,D,f,h.so,N,M,n,uv,o,ie,C,E,B,O,R,j]
   ·have R:0≤yJ:=by clear * - jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨S,U⟩|⟨S,U,YC,g⟩|⟨S,U,YC,g⟩|⟨S,U,YC,g,YJ⟩|⟨S,U,YC,g,YJ⟩
    ·linarith only[A,I,F,D,N,h.pay.floor,uv,o,C,Q,x,E,B,O,lz,R,U]
    ·linarith only[A,I,D,N,un,n,o,C,Q,x,E,B,O,lz,R,YC,g]
    ·linarith only[A,I,F,D,N,n,o,C,Q,x,E,B,O,lz,R,S,g]
    ·linarith only[A,I,D,N,n,ie,C,x,E,B,O,lz,R,S,U,YC,g]
    ·linarith only[A,I,D,N,n,ie,C,x,E,B,O,lz,R,S,U,YC,g]
   ·have R:0≤yJ:=by clear * - jm B;omega
    obtain ⟨YA,l⟩:=ued (extra) B (by decide)
    rcases se E B with ⟨S,U⟩|S
    ·simp only at U
     rcases h.ubv high with ⟨V,m⟩|⟨V,m,d,s⟩|⟨V,m,d,s⟩|⟨V,m,d,s,YF⟩|⟨V,m,d,s,YF⟩
     ·rcases h.uCases with j|⟨j,YH,YG,YM,YL⟩
      ·linarith only[A,I,K,F,D,N,h.pay.floor,o,C,Q,x,E,B,U,R,m,j]
      ·linarith only[A,I,K,h.q.he.1,D,N,h.pay.floor,uv,C,x,E,B,U,R,m,j,YG]
     ·linarith only[A,I,K,D,N,un,n,o,C,Q,x,E,B,U,R,d,s]
     ·linarith only[A,I,K,F,D,N,n,o,C,Q,x,E,B,U,R,V,s]
     ·linarith only[A,I,K,D,N,n,ie,C,x,E,B,U,R,V,m,d,s]
     ·linarith only[A,I,K,D,N,n,ie,C,x,E,B,U,R,V,m,d,s]
    ·rcases h.vCases with V|⟨V,m,d,s,YF,YI⟩
     ·linarith only[A,I,K,F,D,N,J,h.pay.floor,o,yn,ya,C,x,E,P,S,R,V]
     ·linarith only[A,I,K,F,D,N,J,h.pay.floor,C,Q,E,P,S,R,V,m,YI]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   linarith only[A,K,F,D,f,N,M,J,n,o,C,Q,x,la,E,YB,y,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   linarith only[A,K,F,D,f,N,M,J,n,o,cm,C,Q,x,la,E,y,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   linarith only[A,K,F,D,f,N,M,J,n,o,C,Q,x,la,E,YB,y,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5057 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5057 z:=by
 have h:=pay ⟨16016738,16016738,-16851739,5130037,8794994,-13924891,-382913,0,4425774,9396881,105170,970995,-7811427,5357286,1171603,0,86881⟩ (0) (3999999999) ⟨by decide,by decide,by decide,jet75zj328k6⟩
 dsimp only [F5057,holds,coords,R5057,qval,coord]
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
  obtain ⟨re,g,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have G:=h.cz
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.q.hX
  have O:=h.q.he.2
  have U:=h.limit
  have n:=h.q.hi
  have l:=h.pay.pole.1
  have YA:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,P,R,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,F,M⟩|⟨B,C,F,M,YD⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩
  ·rcases h.vCases with N|⟨N,YC,YH,YG,YF,YE⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with V|V
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
     ·rcases h.ucJ with ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩
      ·linarith only[A,E,h.q.hr,G,D,re,ue,P,R,B,C,F,M,Q]
      ·linarith only[A,h.q.hK,G,D,re,g,j,ue,R,B,C,F,M,N]
      ·linarith only[A,O,n,G,D,j,ay,B,C,F,M,N,o,Q,S,W]
      ·linarith only[A,O,n,G,D,j,ay,B,C,F,M,N,o,Q,S,W]
      ·linarith only[A,O,n,G,D,j,ay,B,C,F,M,N,o,Q,S,W]
      ·linarith only[A,n,G,j,ay,s,B,C,F,M,N,o,Q,S,W,x]
      ·linarith only[A,n,G,j,ay,s,B,C,F,M,N,o,Q,S,W,x]
     ·linarith only[A,E,G,D,l,U,re,ue,ya,P,R,B,C,F,M,o]
    ·linarith only[A,O,h.b0,h.so,G,D,U,um,j,ya,s,B,C,F,M,N,V]
   ·linarith only[A,n,G,D,l,g,s,P,kz,B,C,F,M,N]
  ·linarith only[A,E,h.b0,h.so,D,l,g,ue,P,R,B,C,F,M,YD]
  ·rcases h.noGPay with N|⟨N,YC⟩|N
   ·linarith only[YA,E,J,h.b0,h.so,az,hz.hw,B,N]
   ·linarith only[A,I,K,E,J,G,h.pay.floor,g,s,P,az,hz.hw,B,C,YC]
   ·rcases h.ucJ with ⟨V,m⟩|⟨V,m⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩
    ·linarith only[A,I,K,E,J,G,g,s,P,az,hz.hw,B,C,N,m]
    ·linarith only[A,I,K,E,J,G,U,g,j,s,P,B,C,N,m]
    ·linarith only[A,I,K,YA,E,J,G,U,g,j,P,R,B,C,f]
    ·linarith only[A,I,K,E,G,U,g,j,s,P,R,hz.hw,B,C,f]
    ·linarith only[A,I,K,E,J,h.q.hr,G,j,s,R,B,C,V,d,f]
    ·linarith only[A,I,K,n,G,U,g,j,uv,s,P,R,B,C,f]
    ·linarith only[A,I,K,E,J,G,U,g,j,s,P,R,B,C,f]
  ·linarith only[A,I,K,YA,E,J,um,j,rb,P,R,B,C,F]
  ·linarith only[A,I,K,YA,E,J,G,um,j,rb,P,R,B,C]
  ·linarith only[A,I,O,h.q.hK,h.b0,h.so,G,D,j,uk,s,YB,B,C,F]
  ·linarith only[A,I,K,O,h.q.hK,h.b0,h.so,D,j,uk,s,YB,B,C,F]
  ·linarith only[A,I,K,O,h.q.hK,h.b0,h.so,G,D,j,uk,s,YB,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,W,S,O,j,P,f,m,n,U,V,x,N,s⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hX
  have Q:=h.cz
  have R:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[R,J,C,h.q.hi,h.b0,h.so,Q,E,D,O,f,N,K,M,A,F]
   ·linarith only[R,J,C,h.q.hv.1,h.b0,h.so,Q,E,D,P,U,V,N,K,M,B,A,F]
  ·linarith only[R,J,C,h.q.hi,h.b0,h.so,Q,E,S,O,N,K,M,gr,A,I]
  ·rcases hf with F|F
   ·linarith only[J,C,h.q.hv.1,h.b0,h.so,Q,E,S,O,N,K,M,B,A,I,F]
   ·linarith only[J,C,h.b0,Q,E,D,W,P,N,K,M,hw,ef,B,A,I,F]
  ·linarith only[R,J,C,h.q.hi,Q,D,h.pay.floor,O,P,N,K,M,hw,gr,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,g,V,m,j,x,n,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=h.pay.pole.1
  have O:=h.cz
  have P:=h.so
  have Q:=h.b0
  have o:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,N,R⟩|⟨D,I,N,R⟩|⟨D,I,N⟩
   ·rcases nu with C|C
    ·linarith only[F,B,E,Q,P,O,A,V,j,W,f,U,S,hs,hL,hX,D,I,C]
    ·linarith only[F,B,E,Q,P,O,A,V,m,U,S,hs,hL,hX,D,I,C]
   ·rcases nu with C|C
    ·linarith only[F,B,E,Q,P,O,A,V,j,W,f,U,S,hs,D,I,N,R,C]
    ·linarith only[F,B,E,Q,P,O,A,V,m,U,S,hs,D,I,N,R,C]
   ·rcases nu with C|C
    ·linarith only[F,B,E,Q,P,O,A,V,j,W,f,U,S,hs,D,I,N,R,C]
    ·linarith only[F,B,E,Q,P,O,A,V,m,U,S,hs,D,I,N,R,C]
   ·rcases nu with C|C
    ·linarith only[F,B,o,Q,P,O,A,K,x,n,W,f,S,hs,lmu,xmu,J,N,C]
    ·linarith only[F,B,h.q.hi,o,Q,P,O,A,K,n,S,hs,J,D,I,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[B,E,Q,P,O,A,K,j,W,f,s,S,hs,hL,lmu,xmu,J,y,D]
   ·linarith only[B,h.q.hi,o,h.q.hs,O,A,K,n,s,S,hs,lmu,xmu,J,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have F:=h.q.hX
  have I:=h.q.he.1
  have K:=h.pay.pos
  have N:=h.q.hL
  have O:=h.cz
  have P:=h.pay.pole.1
  have W:=high.w2
  have f:=h.q.hi
  have m:=h.so
  have n:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,E,Q,d⟩|⟨D,E,Q⟩|⟨D,E,Q⟩|⟨D,E⟩|⟨D,E,Q,d⟩|⟨D,E,Q⟩|⟨D,E,Q,_⟩|⟨D,E⟩
   ·linarith only[B,h.q.hv.2,h.q.ha,n,m,hg,hw,A,D]
   ·linarith only[B,h.q.hv.2,h.q.ha,n,m,hg,hw,A,D]
   ·linarith only[C,F,B,n,m,O,K,P,un,x,hg,j,hw,A,D,E,Q]
   ·rcases ubS h.q.hp (by decide) (230) with U|U
    ·linarith only[C,N,F,B,n,m,O,K,P,un,x,hg,j,A,D,E,U]
    ·linarith only[C,N,F,I,f,n,m,O,K,o,x,j,A,J,D,E,U]
   ·rcases ubS h.q.hp (by decide) (204) with U|U
    ·linarith only[C,B,n,m,O,K,P,un,x,hg,j,A,D,E,Q,d,U]
    ·rcases step53 k (307) with M|M
     ·linarith only[C,B,n,m,O,K,o,x,j,A,J,D,E,Q,d,U,M]
     ·linarith only[C,I,f,O,K,P,un,x,hg,j,A,D,E,Q,d,M]
   ·rcases ubS h.q.hp (by decide) (179) with U|U
    ·rcases step53 e (0) with M|M
     ·linarith only[B,h.q.ha,n,m,hg,j,A,D,U,M]
     ·rcases h.vCases with R|⟨R,YA,YH,YD,YG,YF⟩
      ·linarith only[C,N,B,h.q.hv.2,n,m,O,K,o,x,yn,ya,hg,A,D,E,Q,M]
      ·linarith only[h.q.he.2,hg,A,D,U,YA,YD]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[C,N,I,f,O,K,o,x,ay,j,A,J,D,E,Q,U,M]
     ·rcases step53 k (333) with R|R
      ·linarith only[C,N,B,n,m,O,K,um,o,j,J,D,E,Q,U,R]
      ·rcases h.vCases with l|⟨l,YE,YM,YL,YK,YJ⟩
       ·linarith only[C,N,I,f,O,K,o,x,ya,hg,A,D,E,Q,M,R,l]
       ·linarith only[ya,M,YE]
   ·rcases h.vCases with U|⟨U,YC,YP,YO,YN,YI⟩
    ·rcases h.ubv high with ⟨M,S⟩|⟨M,S,s,V⟩|⟨M,S,s,V⟩|⟨M,S,s,V,YB⟩|⟨M,S,s,V,YB⟩
     ·linarith only[C,F,I,B,O,h.pay.floor,x,j,A,W,lm,J,D,E,Q,S]
     ·linarith only[C,F,I,B,O,o,j,A,W,J,D,E,Q,M,S,V]
     ·linarith only[C,F,f,O,o,yn,ya,A,lm,J,D,E,Q,U,M,S,V]
     ·rcases ubS h.q.hp (by decide) (171) with R|R
      ·linarith only[C,F,B,O,o,j,A,lm,J,D,E,Q,M,S,V,R]
      ·linarith only[C,F,I,B,O,o,j,A,high.w5,J,D,E,Q,M,V,R]
     ·linarith only[C,F,I,B,O,o,j,A,lm,J,D,E,Q,M,S,V]
    ·linarith only[C,F,f,O,P,h.pay.floor,j,A,W,J,D,E,Q,U,YC,YI]
   ·rcases se J D with ⟨U,YC⟩|U
    ·simp only at YC
     rcases h.ubv high with ⟨M,S⟩|⟨M,S,s,V⟩|⟨M,S,s,V⟩|⟨M,S,s,V,YB⟩|⟨M,S,s,V,YB⟩
     ·linarith only[C,N,F,I,B,O,h.pay.floor,x,j,A,W,lm,J,D,E,S]
     ·rcases ubS h.q.hp (by decide) (170) with R|R
      ·linarith only[C,N,F,h.q.he.2,O,o,yn,ya,hg,j,lm,D,E,M,S,V,R]
      ·rcases step53 p (4239) with l|l
       ·linarith only[C,N,F,B,O,o,j,A,J,D,E,M,S,V,R,l]
       ·linarith only[C,N,F,I,f,O,o,j,A,J,D,E,M,S,R,l]
     ·rcases h.vCases with R|⟨R,YA,YH,YD,YG,YF⟩
      ·linarith only[C,N,F,f,O,o,yn,ya,A,lm,J,D,E,M,S,V,R]
      ·linarith only[h.q.he.2,f,W,s,R,YA]
     ·linarith only[C,N,F,I,B,O,o,j,A,lm,J,D,E,M,S,V]
     ·rcases ubS h.q.hp (by decide) (171) with R|R
      ·linarith only[C,N,F,B,O,o,j,A,lm,J,D,E,M,S,V,R]
      ·linarith only[C,N,F,I,B,O,o,j,A,high.w5,J,D,E,M,V,R]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[C,N,F,B,O,h.pay.floor,o,x,yn,ya,j,A,W,J,E,U,M]
     ·linarith only[C,N,F,I,f,O,h.pay.floor,o,x,j,A,lm,J,E,U,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,I,B,n,m,O,K,P,un,x,j,A,W,J,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,I,B,n,m,O,K,P,un,x,cm,j,A,W,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,I,B,n,m,O,K,P,un,x,cm,j,W,lm,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5148 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F5148 z:=by
 have h:=pay ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩ ⟨by decide,by decide,by decide,cast75xp486k1⟩
 dsimp only [F5148,holds,coords,R5148,qval,coord]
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
  obtain ⟨re,S,um,W,o,av,uk,ur,x,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have D:=h.cz
  have F:=h.q.hL
  have K:=h.q.he.1
  have M:=h.pay.pole.1
  have U:=h.q.he.2
  have m:=h.so
  have n:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,O,P,s,d,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨C,I,YB,YA⟩|⟨C,I⟩|⟨tn71,I⟩
  ·rcases h.vCases with E|⟨E,R,V,j,l,YC⟩
   ·rcases h.ucJ with ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩
    ·linarith only[B,A,h.q.hs,D,S,x,P,C,I,E,J]
    ·rcases ubS h.q.hp (by decide) (0) with g|g
     ·linarith only[B,A,h.q.hK,D,re,S,W,P,C,I,E]
     ·linarith only[B,U,A,n,m,D,S,W,C,I,E,g]
    ·linarith only[B,U,A,D,S,W,P,C,I,E,G,N]
    ·linarith only[B,U,A,D,S,W,P,C,I,E,G,N]
    ·linarith only[B,U,A,D,S,W,P,C,I,E,G,N]
    ·linarith only[B,U,A,D,S,W,P,C,I,E,G,N]
    ·linarith only[B,U,A,D,S,W,P,C,I,E,G,N]
   ·rcases h.ucJ with ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩
    ·linarith only[l,J]
    ·linarith only[B,K,A,D,M,S,O,C,I,E,R,G]
    ·linarith only[B,A,D,M,S,f,O,s,C,I,E]
    ·linarith only[B,A,D,M,S,f,O,s,C,I,E]
    ·linarith only[B,A,D,M,S,f,O,s,C,I,E]
    ·linarith only[B,A,D,M,S,f,O,s,C,I,E]
    ·linarith only[B,A,D,M,S,f,O,s,C,I,E]
  ·rcases h.noGPay with E|⟨E,R⟩|E
   ·linarith only[K,h.q.hv.1,h.q.hv.2,n,m,az,hz.hw,C,E]
   ·linarith only[B,F,K,A,h.q.hr,D,S,O,P,C,E]
   ·rcases h.ucJ with ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩
    ·linarith only[B,F,K,A,h.q.hr,D,S,O,P,C,J]
    ·linarith only[B,F,A,D,h.limit,S,W,o,f,O,C,G]
    ·linarith only[B,F,K,A,D,S,W,x,O,P,C]
    ·linarith only[B,F,K,A,D,S,W,x,O,P,C]
    ·linarith only[B,F,K,A,h.q.hr,D,S,W,O,P,C]
    ·linarith only[B,F,K,A,D,S,W,x,O,P,C]
    ·linarith only[B,F,K,A,D,S,W,x,O,P,C]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.ucJ with ⟨E,R⟩|⟨E,R⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩
   ·linarith only[B,F,A,D,o,uk,f,s,d,tf,E]
   ·linarith only[B,F,A,n,m,D,S,W,f,s,d,tf]
   ·linarith only[B,F,A,n,m,D,S,W,o,f,tf,R,V]
   ·linarith only[B,F,A,n,m,D,S,W,o,f,tf,R,V]
   ·linarith only[B,F,A,n,m,D,S,W,o,f,tf,R,V]
   ·linarith only[B,F,A,n,m,D,S,W,o,f,tf,R,V]
   ·linarith only[B,F,A,n,m,D,S,W,o,f,tf,R,V]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 C E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,J,O,I,D,V,P,N,Q,K,M,U,F,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,I,D,F,C,E,her,A,sB]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,J,D,F,C,E,hw,ef,her,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev Q P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,S,s,V,o,U,x,f,d,m,n,ay,j,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.2
  have F:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,J⟩|⟨B,J,R,W⟩|⟨B,J,R,W⟩|⟨B,J,R⟩
   ·rcases nu with D|D
    ·linarith only[F,E,C,O,K,N,A,S,U,Q,P,hk,hL,B,sB,D]
    ·linarith only[F,E,C,O,K,N,A,V,Q,P,hk,hL,B,sB,D]
   ·rcases nu with D|D
    ·linarith only[F,E,C,O,K,N,A,S,U,Q,P,hk,B,J,sB,D]
    ·linarith only[F,E,C,O,K,N,A,V,Q,P,hk,B,J,sB,D]
   ·rcases nu with D|D
    ·linarith only[F,E,C,O,K,N,A,S,U,Q,P,hk,B,J,sB,D]
    ·linarith only[F,E,C,O,K,N,A,V,Q,P,hk,B,J,sB,D]
   ·linarith only[F,C,h.q.hr,O,K,N,A,f,P,hk,rv,I,B,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[h.q.he.1,C,O,K,N,A,S,U,j,P,hk,lmu,I,sn,sB,B]
   ·linarith only[C,h.q.hr,O,K,N,A,f,j,P,hk,rv,lmu,I,sn,B]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have N:=high.w2
  have P:=h.q.he.1
  have V:=h.b0
  have m:=h.so
  have l:=h.q.hv.2
  have YA:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have S:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,M,W,YF⟩|⟨E,M,W⟩|⟨E,M,W⟩|⟨E,M⟩|⟨E,M,W,YF⟩|⟨E,M,W⟩|⟨E,M,W,_⟩|⟨E,M⟩
   ·linarith only[YA,l,h.q.ha,V,m,s,hw,A,E]
   ·linarith only[YA,l,h.q.ha,V,m,s,hw,A,E]
   ·linarith only[D,YA,V,m,J,B,f,yn,ya,s,S,hw,A,E,M,sB]
   ·linarith only[D,I,C,V,m,J,B,o,uv,av,s,S,A,E,sB]
   ·linarith only[D,C,V,m,J,B,o,uv,av,s,S,A,E,M,sB]
   ·rcases h.vCases with O|⟨O,R,U,g,YE,YG⟩
    ·rcases ubS h.q.hp (by decide) (358) with K|K
     ·linarith only[D,I,V,J,B,f,yn,ya,s,S,A,la,E,sB,O,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YB|YB
      ·linarith only[D,I,P,C,J,B,f,ay,A,F,E,sB,O,K,YB]
      ·linarith only[D,I,P,C,V,m,J,B,f,ya,s,A,E,sB,O,YB]
    ·linarith only[D,I,C,l,V,m,J,B,s,S,A,E,sB,R,YG]
   ·rcases h.ubv high with ⟨O,R⟩|⟨O,R,U,g⟩|⟨O,R,U,g⟩|⟨O,R,U,g,YE⟩|⟨O,R,U,g,YE⟩
    ·linarith only[D,C,J,uv,av,S,A,N,d,F,E,M,sn,O]
    ·rcases ubS h.q.hp (by decide) (341) with K|K
     ·linarith only[D,J,o,f,av,s,A,N,d,E,M,sB,U,K]
     ·linarith only[D,C,J,o,f,uv,S,A,F,E,M,sB,U,K]
    ·rcases h.vCases with K|⟨K,Q,j,x,YC,YD⟩
     ·linarith only[D,C,J,o,f,yn,ya,A,d,F,E,M,sB,R,K]
     ·linarith only[h.q.he.2,C,N,U,K,Q]
    ·rcases ubS h.q.hp (by decide) (341) with K|K
     ·linarith only[YA,l,s,S,A,d,R,K]
     ·linarith only[D,C,J,o,f,S,A,d,F,E,M,sB,U,K]
    ·linarith only[D,C,J,o,f,S,A,d,F,E,M,sB,R,U]
   ·rcases se F E with ⟨O,R⟩|O
    ·simp only at R
     rcases h.vCases with K|⟨K,Q,j,x,YC,YD⟩
     ·linarith only[D,I,P,C,J,B,f,A,N,d,F,E,sn,K]
     ·linarith only[D,I,C,J,B,S,A,N,F,E,sn,K,Q,YD]
    ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,j,x⟩|⟨K,Q,j,x⟩|⟨K,Q,j,x,YC⟩|⟨K,Q,j,x,YC⟩
     ·linarith only[D,I,C,J,uv,av,S,A,N,d,F,O,sn,K]
     ·linarith only[D,I,P,C,J,o,f,S,A,N,F,O,sn,Q]
     ·linarith only[D,I,C,J,o,f,S,N,high.w5,F,O,sn,Q]
     ·linarith only[D,I,C,J,o,f,S,A,d,F,O,sB,Q,j]
     ·linarith only[D,I,C,J,o,f,S,A,d,F,O,sB,Q,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,P,C,V,m,J,B,f,yn,ya,S,A,N,F,n,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,P,C,V,m,J,B,av,yn,ya,cm,S,A,N,F,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,P,C,V,m,J,B,f,yn,ya,cm,S,A,N,n,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5178 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 1024 d E → 0≤T0 1024 z d+E*z.x23):F5178 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ (3893361439) (by decide) (by decide) (by decide) cast75xs671k0
 dsimp only [F5178,holds,coords,R5178,qval,coord]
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
  obtain ⟨re,P,um,R,uv,av,uk,ur,ue,W,ya,U,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have L:=h.so
  have M:=h.b0
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,m,f,x,d,n,ar⟩:=h.noG hz
  rcases cost with N|N|N
  ·rcases h.vCases with E|⟨E,J,O,j,g,s⟩
   ·rcases h.ucJ with ⟨K,G⟩|⟨K,G⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩
    ·linarith only[C,B,l,M,L,W,U,m,f,n,N,K]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[C,B,l,h.q.hs,P,R,W,f,N,F]
     ·linarith only[C,A,B,M,L,P,R,U,N,E,G,F]
    ·rcases ubS h.q.hp (by decide) (1) with F|F
     ·rcases ubS h.q.hp (by decide) (0) with S|S
      ·linarith only[A,N,G,I,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
       ·linarith only[C,B,P,R,U,n,N,E,G,S,o]
       ·linarith only[C,A,B,M,L,P,R,N,E,S,o]
     ·linarith only[C,A,B,M,L,P,R,U,n,N,E,F]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,N,G,I,F]
     ·linarith only[C,A,B,M,L,P,R,U,n,N,E,F]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,N,G,I,F]
     ·linarith only[C,A,B,M,L,P,R,U,n,N,E,F]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,N,G,I,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
      ·linarith only[C,B,P,R,U,n,N,E,G,F,S]
      ·linarith only[C,A,B,M,L,P,R,f,E,F,S]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,N,G,I,F]
     ·linarith only[C,A,B,M,L,P,R,U,f,n,E,F]
   ·rcases h.ucJ with ⟨K,G⟩|⟨K,G⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩
    ·linarith only[g,K]
    ·linarith only[C,h.q.he.1,B,D,P,W,m,N,E,J,G]
    ·linarith only[C,B,D,W,V,x,N,E,J,s,I]
    ·linarith only[C,B,D,P,W,V,m,x,E,J,I]
    ·linarith only[C,B,D,W,V,x,N,E,J,s,I]
    ·linarith only[C,B,D,W,V,x,N,E,J,s,I]
    ·linarith only[C,B,D,P,W,V,m,x,E,J,I]
  ·linarith only[C,h.q.he.1,B,l,D,R,W,U,f,n,N]
  ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩
   ·linarith only[C,A,B,M,L,uk,W,V,x,N,E]
   ·linarith only[C,A,B,M,L,P,R,W,V,d,N]
   ·linarith only[C,A,B,M,L,P,R,U,V,N,J,O]
   ·linarith only[C,A,B,M,L,P,R,U,V,N,J,O]
   ·linarith only[C,A,B,M,L,P,R,U,V,N,J,O]
   ·linarith only[C,A,B,M,L,P,R,U,V,N,J,O]
   ·linarith only[C,A,B,M,L,P,R,U,V,N,J,O]
 ·intro k r e w a H G c b v i p T u h lev hb0 L U hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,d,R,s,N,g,x,W,K,o,M,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hc
  have E:=h.q.he.2
  have F:=h.q.hi
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with O|O
  ·linarith only[C,E,F,V,h.q.hK,h.b0,h.so,A,N,K,M,L,O]
  ·rcases ubV hb0 (by decide) (0) with D|D
   ·rcases step53 k (1) with J|J
    ·rcases h.vCases with B|⟨B,n,Q,P,m,j⟩
     ·linarith only[C,h.q.hr,h.b0,h.so,f,S,R,W,K,L,hw,B]
     ·linarith only[O,J,Q,P]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[C,E,F,A,N,K,M,L,U,D,J,B]
     ·rcases step53 k (2) with I|I
      ·linarith only[C,F,h.b0,h.so,S,R,K,L,U,D,B,I]
      ·linarith only[C,E,F,V,h.b0,h.so,A,N,K,M,L,D,I]
   ·linarith only[C,E,F,V,h.b0,h.so,A,N,K,M,L,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,V,uv,av,uk,ur,ue,U,ya,j,f,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.q.he.2
  have K:=h.q.hc
  have O:=h.b0
  have Q:=high.w2
  have S:=h.so
  have YA:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with R|⟨R,g,Z2,Z3,Z4,d⟩
  ·rcases ubV hb0 (by decide) (2) with E|E
   ·rcases ubS h.q.hp (by decide) (12) with F|F
    ·linarith only[I,O,S,A,s,av,U,f,n,B,la,R,E]
    ·rcases ubS h.q.hp (by decide) (13) with L|L
     ·rcases step53 k (19) with N|N
      ·rcases ubV hb0 (by decide) (1) with M|M
       ·linarith only[J,h.q.hv.1,I,h.q.ha,O,S,n,B,L,M]
       ·linarith only[h.q.hv.1,O,S,s,V,j,f,n,ie,B,F,N,M]
      ·linarith only[D,s,V,U,j,f,n,B,R,E,F,N]
     ·linarith only[C,D,O,S,A,V,j,f,n,B,R,E,L]
   ·rcases ubS h.q.hp (by decide) (10) with F|F
    ·linarith only[J,h.q.hv.1,I,A,av,U,f,n,Q,x,E,F]
    ·rcases h.bucket n with L|⟨L,o⟩|⟨L,o⟩|⟨L,o⟩
     ·rcases high.step66 (0) D C A with N|N|N
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
       ·linarith only[K,C,D,A,V,j,B,R,E,F,L,M]
       ·rcases ubS h.q.hp (by decide) (11) with P|P
        ·rcases step53 i (0) with W|W
         ·rcases step53 e (0) with l|l
          ·linarith only[ya,n,x,M,P,W,l]
          ·linarith only[K,O,h.bi,s,V,B,x,R,E,L,M,P,l]
         ·linarith only[K,I,s,V,j,ie,B,x,E,F,L,W]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with W|W
         ·linarith only[K,C,D,A,V,j,B,R,E,L,P,W]
         ·linarith only[K,C,V,j,ie,B,YA,R,E,L,N,P]
      ·linarith only[K,C,D,A,s,av,U,B,E,F,L,N]
      ·rcases ubS h.q.hp (by decide) (11) with M|M
       ·linarith only[K,I,s,V,j,YA,x,R,E,L,N,M]
       ·rcases high.step66 (1) D C A with P|P|P
        ·linarith only[K,C,V,j,ie,B,YA,R,E,L,M,P]
        ·linarith only[K,C,D,A,V,j,B,R,E,L,M,P]
        ·linarith only[K,C,A,V,j,ie,B,YA,R,E,L,P]
     ·linarith only[C,D,O,S,A,V,U,B,Q,x,R,L,o]
     ·rcases ubV hb0 (by decide) (7) with N|N
      ·linarith only[I,O,S,A,s,av,U,f,B,la,R,L,N]
      ·linarith only[C,D,O,S,A,V,U,f,B,Q,x,R,L]
     ·linarith only[C,h.q.ha,O,S,A,V,U,f,ie,B,x,R,o]
  ·rcases h.bucket n with E|⟨E,m⟩|⟨E,m⟩|⟨E,m⟩
   ·rcases ubV hb0 (by decide) (2) with F|F
    ·linarith only[K,J,D,I,O,S,A,U,n,B,g,d,F]
    ·linarith only[K,J,D,A,U,B,Q,R,g,d,E,F]
   ·rcases ubV hb0 (by decide) (5) with F|F
    ·linarith only[J,D,I,O,S,A,U,B,g,d,E,m,F]
    ·linarith only[J,D,A,U,B,Q,R,g,d,E,m,F]
   ·rcases ubV hb0 (by decide) (7) with F|F
    ·linarith only[J,D,I,O,S,A,U,f,B,g,d,E,F]
    ·linarith only[J,D,A,U,f,B,Q,R,g,d,E,F]
   ·linarith only[J,D,O,S,A,U,f,B,Q,R,g,d,m]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5167 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F5167 z:=by
 have h:=pay ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp628k7⟩⟩
 dsimp only [F5167,holds,coords,R5167,qval,coord]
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
  obtain ⟨f,M,g,U,x,av,W,d,l,s,O,n,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.limit
  have D:=h.pay.pole.1
  have E:=h.so
  have F:=h.q.hi
  have I:=h.b0
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,o,J,kz,V,m,ar⟩:=h.noG hz
  rcases cost with L|L|L
  ·rcases ubS h.q.hp (by decide) (4) with G|G
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[B,F,A,h.q.hK,E,D,f,M,J,hz.hw,N]
     ·linarith only[B,A,h.bi,E,D,C,M,O,J,L,P,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
     ·linarith only[B,F,A,I,E,D,M,n,m,L,P,N]
     ·linarith only[B,S,F,A,I,E,D,C,M,O,L,P]
   ·linarith only[B,S,F,A,I,E,D,C,M,O,L,G]
  ·rcases h.ucJ with ⟨G,K⟩|⟨G,K⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩
   ·linarith only[B,F,A,I,E,C,M,O,J,hz.hw,L,G]
   ·linarith only[B,S,I,h.bi,E,C,M,U,O,j,L,K]
   ·linarith only[B,F,A,I,E,C,M,U,O,J,hz.hw,L]
   ·linarith only[B,F,A,I,E,C,M,U,O,J,hz.hw,L]
   ·linarith only[B,A,I,h.bi,E,C,M,U,O,J,hz.hw,L]
   ·linarith only[B,A,I,h.bi,E,C,M,U,O,J,hz.hw,L]
   ·linarith only[B,A,I,h.bi,E,C,M,U,O,J,hz.hw,L]
  ·linarith only[B,S,F,I,E,D,C,M,W,O,V,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,Q,K,C,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with F|F
  ·rcases step53 e (0) with B|B
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.b0,h.so,A,h.limit,D,C,E,I,hw]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,A,h.limit,J,D,C,E,F,B]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,A,h.limit,D,C,E,I,hw,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,K,f,V,U,x,j,W,m,S,J,s,P,o⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have N:=h.so
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have R:=high.hi
  have L:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨Q,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with M|M
  ·rcases ubS h.q.hp (by decide) (101) with D|D
   ·linarith only[h.q.he.2,C,h.q.hv.2,h.q.ha,O,N,R,B,M,D]
   ·rcases step53 i (0) with F|F
    ·linarith only[E,C,O,N,A,K,J,P,R,B,la,M,F]
    ·linarith only[C,O,N,A,K,J,P,R,L,B,M,D,F]
  ·rcases h.bucket R with D|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩
   ·rcases ubS h.q.hp (by decide) (86) with F|F
    ·linarith only[h.q.hc,h.q.hi,h.bi,A,K,J,L,high.w2,high.w5,Q,M,D,F]
    ·linarith only[h.q.hc,E,h.q.hi,h.bi,A,K,J,L,B,high.w5,M,D,F]
   ·linarith only[E,C,O,N,A,K,J,L,B,Q,la,D,I]
   ·rcases ubV hb0 (by decide) (7) with F|F
    ·linarith only[E,C,O,N,A,K,J,P,L,B,la,D,F]
    ·linarith only[E,C,O,N,A,K,J,P,L,B,Q,la,D]
   ·linarith only[E,C,O,N,A,K,J,P,L,B,Q,la,I]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5052 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F5052 z:=by
 have h:=pay ⟨755611958,623917048,-626012872,351567787,258504746,-235017533,-348211197,-27916258,86186410,569952381,0,55832523,109168,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp613k0⟩⟩
 dsimp only [F5052,holds,coords,R5052,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t1063k2:uAos .skip 256 ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ 0 4518288:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,f,uv,av,uk,ur,o,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.cz
  have E:=h.q.he.1
  have F:=h.bi
  have K:=h.q.hL
  have R:=h.q.he.2
  have S:=h.pay.pole.1
  have W:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,Q,M,x,j,d,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,G,l,g⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩
  ·have P:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with J|⟨J,s,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨N,I⟩|⟨N,I⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩
    ·linarith only[C,B,F,D,ur,o,M,j,A,G,P,J,N]
    ·rcases ubS h.q.hp (by decide) (0) with m|m
     ·linarith only[C,B,h.q.hs,F,D,re,V,f,M,A,G,P,J]
     ·linarith only[C,R,B,h.b0,h.so,D,V,f,M,G,P,J,m]
    ·linarith only[C,R,B,F,D,V,f,M,A,G,P,J,I,O]
    ·linarith only[C,R,B,F,D,V,f,M,A,G,P,J,I,O]
    ·linarith only[C,R,B,F,D,V,f,M,d,G,P,J,I,O]
    ·linarith only[C,R,B,F,D,V,f,M,A,G,P,J,I,O]
    ·linarith only[C,R,B,F,D,V,f,M,A,G,P,J,I,O]
   ·linarith only[C,B,F,D,S,V,n,Q,x,A,G,P,J]
  ·have P:-512≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with J|⟨J,s⟩|J
   ·linarith only[E,h.q.hv.1,h.q.hv.2,h.b0,h.so,d,hz.hw,A,J]
   ·linarith only[C,K,E,B,W,F,D,V,Q,M,A,P,J]
   ·rcases h.ucJ with ⟨N,I⟩|⟨N,I⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩
    ·linarith only[C,K,E,B,W,F,D,V,Q,M,A,P,N]
    ·linarith only[C,K,B,F,D,h.limit,V,f,uv,n,Q,A,P,I]
    ·linarith only[C,K,E,B,W,F,D,V,f,Q,M,A,P]
    ·linarith only[C,K,E,B,W,F,D,V,f,Q,M,A,P]
    ·linarith only[C,K,E,B,W,F,D,V,f,Q,M,A,P]
    ·linarith only[C,K,E,B,F,D,V,f,o,Q,M,A,P]
    ·linarith only[C,K,E,B,F,D,V,f,o,Q,M,A,P]
  ·have P:-512≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,K,E,B,W,F,D,S,V,Q,M,A,P]
  ·have P:-512≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,K,E,B,W,F,D,S,V,Q,M,A,P]
  ·have P:-512≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (31) with J|J
   ·linarith only[h.q.hv.1,n,j,A,J]
   ·linarith only[C,K,B,F,h.so,D,S,f,n,x,A,P,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 F K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,J,Q,n,V,R,W,O,P,m,M,j⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  have I:-512≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·linarith only[E,D,h.b0,h.so,h.cz,A,J,M,F,K,gr,her,B,I]
  ·linarith only[E,D,h.b0,h.so,h.cz,A,J,M,F,K,gr,her,B,I]
  ·linarith only[E,D,h.b0,h.so,h.cz,A,J,M,F,K,ef,her,B,I]
  ·linarith only[E,D,h.q.hv.2,h.bi,h.cz,A,J,M,F,K,hw,her,B,I]
  ·linarith only[E,D,h.q.hv.2,h.bi,h.cz,A,J,M,F,K,hw,her,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S R hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,g,x,j,f,d,o,l,V,W,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have I:=h.q.hc
  have K:=h.q.he.1
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 F
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨B,J⟩,N⟩|⟨⟨B,J,U,n⟩,N⟩|⟨⟨B,J,U,n⟩,N⟩|⟨⟨B,J,U⟩,N⟩
   ·rcases nu with E|E
    ·linarith only[I,K,C,Q,O,P,A,f,V,W,S,R,hs,hL,B,N,E]
    ·linarith only[I,C,Q,O,P,A,m,j,S,R,hs,hL,B,N,E]
   ·rcases nu with E|E
    ·linarith only[I,K,C,Q,O,P,A,f,V,W,S,R,hs,B,J,N,E]
    ·linarith only[I,C,Q,O,P,A,m,j,S,R,hs,B,J,N,E]
   ·rcases nu with E|E
    ·linarith only[I,K,C,Q,O,P,A,f,V,W,S,R,hs,B,J,N,E]
    ·linarith only[I,C,Q,O,P,A,m,j,S,R,hs,B,J,N,E]
   ·linarith only[I,K,C,Q,O,P,A,x,d,hs,rv,F,B,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=rest3 (by omega)
   norm_num[urn,urj] at N
   rcases nu with B|B
   ·linarith only[C,Q,O,P,A,f,o,V,W,s,R,hs,rv,lmu,F,N,B]
   ·linarith only[K,C,Q,O,P,A,o,s,R,hs,rv,lmu,F,N,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,o,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have I:=h.q.he.1
  have J:=h.q.hL
  have K:=h.cz
  have P:=high.w2
  have U:=h.so
  have V:=h.bi
  have W:=h.b0
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,M,j,YC⟩|⟨B,M,j⟩|⟨B,M,j⟩|⟨B,M⟩|⟨B,M,j,YC⟩|⟨B,M,j⟩|⟨B,M,j,_⟩|⟨B,M⟩
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    linarith only[l,h.q.hv.2,h.q.ha,W,U,x,hw,A,B]
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    linarith only[l,h.q.hv.2,h.q.ha,W,U,x,hw,A,B]
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    linarith only[E,l,W,U,K,C,s,d,x,m,hw,A,B,M,Q]
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    linarith only[E,J,I,D,W,U,K,C,d,x,m,A,la,B,Q]
   ·have Q:-256≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (102) with N|N
    ·linarith only[E,W,U,K,C,s,d,yn,ya,x,A,la,B,M,Q,N]
    ·linarith only[E,I,D,W,U,K,C,o,m,F,B,M,Q,N]
   ·have Q:256≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (89) with N|N
    ·linarith only[E,J,W,U,K,C,s,d,yn,ya,x,A,la,B,Q,N]
    ·rcases h.ueM high with ⟨R,O⟩|R|⟨R,O,S,f⟩|⟨R,O,S,f⟩
     ·linarith only[E,J,I,D,W,U,K,d,m,A,F,B,Q,N,R]
     ·linarith only[E,J,I,D,V,K,C,o,m,A,F,B,Q,N,R]
     ·linarith only[E,J,I,D,W,U,K,s,o,x,m,A,B,Q,O]
     ·linarith only[E,J,h.q.he.2,D,l,W,U,K,s,o,x,A,B,Q,S]
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    rcases h.vCases with N|⟨N,YB,YG,YF,YE,YD⟩
    ·rcases h.ubv high with ⟨R,O⟩|⟨R,O,S,f⟩|⟨R,O,S,f⟩|⟨R,O,S,f,YA⟩|⟨R,O,S,f,YA⟩
     ·linarith only[E,I,D,V,K,d,A,P,g,F,B,M,Q,N,R]
     ·linarith only[E,I,D,V,K,s,o,A,P,F,B,M,Q,N,O]
     ·linarith only[E,D,V,K,s,o,yn,ya,A,g,F,B,M,Q,N,O]
     ·linarith only[E,I,D,V,K,s,o,A,g,F,B,M,Q,N,O]
     ·linarith only[E,I,D,V,K,s,o,A,g,F,B,M,Q,N,O]
    ·linarith only[E,D,V,K,C,m,A,P,F,B,M,Q,N,YB,YD]
   ·have Q:-512≤yJ:=by clear * - jm B;omega
    rcases se F B with ⟨N,YB⟩|N
    ·simp only at YB
     linarith only[E,J,D,V,K,C,o,m,A,P,high.w5,g,F,B,Q]
    ·rcases h.ubv high with ⟨R,O⟩|⟨R,O,S,f⟩|⟨R,O,S,f⟩|⟨R,O,S,f,YA⟩|⟨R,O,S,f,YA⟩
     ·linarith only[E,J,D,V,K,uv,m,A,P,high.w5,g,F,N,Q,R]
     ·linarith only[E,J,I,D,V,K,s,o,m,A,P,F,N,Q,O]
     ·linarith only[E,J,D,V,K,s,o,m,P,high.w5,F,N,Q,O]
     ·linarith only[E,J,D,V,K,s,o,m,A,g,F,N,Q,O,S]
     ·linarith only[E,J,D,V,K,s,o,m,A,g,F,N,Q,O,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[J,I,D,W,U,K,C,d,m,A,P,la,F,n,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[J,I,D,W,U,K,C,d,cm,m,A,P,la,F,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[J,I,D,W,U,K,C,d,cm,m,A,P,la,n,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6019 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 256 d C E → 0≤T0 256 z d+C*z.mix+E*J):F6019 z:=by
 have h:=pay ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ (0) (4518288) ⟨by decide,by decide,by decide,jet76t1063k2⟩
 dsimp only [F6019,holds,coords,R6019,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (4518288:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb30k4:Rules53 .a 64 ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,d,l,g,V,ya,o,cm,rb⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.pay.pole.1
  have G:=h.q.hi
  have J:=h.bi
  have M:=h.q.he.2
  have N:=h.cz
  have U:=h.q.hL
  have m:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,R,O,kz,W,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,E,I⟩|⟨A,B,E,I,x⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩
  ·rcases h.vCases with S|⟨S,YE,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨K,P⟩|⟨K,P⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩
    ·linarith only[D,G,C,J,N,d,g,V,R,O,A,B,E,I,K]
    ·rcases step53 i (0) with s|s
     ·linarith only[D,C,h.q.hK,h.b0,J,N,re,j,V,O,A,B,E,I,K]
     ·linarith only[D,C,h.q.hr,J,h.so,N,j,V,n,A,B,E,I,K,s]
    ·linarith only[D,M,G,C,J,N,j,o,O,A,B,E,I,K,P,Q]
    ·linarith only[D,M,G,C,J,N,j,o,O,A,B,E,I,K,P,Q]
    ·linarith only[D,M,G,C,J,N,j,o,O,A,B,E,I,K,P,Q]
    ·linarith only[D,M,G,C,J,N,j,o,O,A,B,E,I,K,P,Q]
    ·linarith only[D,M,G,C,J,N,j,o,O,A,B,E,I,K,P,Q]
   ·linarith only[D,G,J,N,F,un,V,n,R,kz,A,B,E,I,S]
  ·linarith only[D,G,C,J,F,un,V,R,O,W,A,B,E,I,x]
  ·linarith only[D,U,m,G,C,J,N,F,l,g,V,R,O,A,B]
  ·linarith only[D,U,m,G,C,J,F,l,g,V,R,O,A,B,E]
  ·linarith only[D,U,m,G,C,J,N,F,l,g,V,R,O,A,B]
  ·rcases ubS h.q.hp (by decide) (7) with S|S
   ·linarith only[C,n,W,A,S]
   ·linarith only[D,U,G,J,h.so,N,j,av,d,o,n,az,A,B,E,S]
  ·linarith only[D,U,m,M,G,J,h.so,F,d,V,n,W,A,B,E]
  ·linarith only[D,U,m,M,G,J,h.so,N,F,d,V,n,W,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,j,U,K,Q,O,V,f,m,N,W,R,J,o⟩:=h.basics
  have D:=h.q.hi
  have E:=h.q.hX
  have P:=h.q.hL
  have S:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[P,E,D,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,K,V,N,J,I,M,A,F]
   ·linarith only[P,E,S,D,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pole.1,O,N,J,I,B,A,F]
  ·linarith only[P,E,S,D,h.bi,h.so,h.cz,U,K,O,R,J,I,M,gr,B,C]
  ·linarith only[E,S,D,h.bi,h.cz,K,Q,O,R,J,I,M,ef,gr,B,A,C]
  ·linarith only[P,E,D,h.q.hv.2,h.bi,h.cz,K,Q,N,J,M,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,V,W,S,x,o,ue,U,d,j,s,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have Q:=h.q.hv.1
  have m:=h.bi
  have n:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,F⟩|⟨C,F,K,P⟩|⟨C,F,K,P⟩|⟨C,F,K⟩
   ·rcases nu with E|E
    ·linarith only[I,A,D,Q,n,h.b0,N,O,B,S,U,R,hk,hL,hX,C,F,E]
    ·linarith only[I,A,D,m,N,O,V,W,S,j,R,f,hk,hL,hX,C,F,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,Q,n,h.b0,N,O,B,S,U,R,hk,C,F,K,P,E]
    ·linarith only[I,A,D,m,N,O,V,W,S,j,R,f,hk,C,F,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,A,D,Q,n,h.b0,N,O,B,S,U,R,hk,C,F,K,P,E]
    ·linarith only[I,A,D,m,N,O,V,W,S,j,R,f,hk,C,F,K,P,E]
   ·linarith only[I,A,D,h.q.hs,m,N,O,B,o,U,hk,rv,J,C,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,D,Q,n,m,N,O,B,S,o,U,s,hs,lmu,xmu,J,y,C]
   ·linarith only[A,D,m,N,O,B,V,x,U,s,hk,rv,lmu,xmu,J,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,n,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hi
  have I:=h.q.hc
  have M:=h.pay.pole.1
  have N:=h.cz
  have O:=h.q.hX
  have Q:=h.q.hL
  have S:=h.q.ha
  have U:=high.w2
  have V:=h.so
  have W:=h.bi
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,C,K,s⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K,s⟩|⟨B,C,K⟩|⟨B,C,K,_⟩|⟨B,C⟩
   ·linarith only[D,h.q.hv.2,S,o,V,hg,hw,A,B]
   ·linarith only[D,h.q.hv.2,S,o,V,hg,hw,A,B]
   ·linarith only[I,O,D,S,o,V,N,M,n,j,hg,l,hw,A,B,C,K]
   ·linarith only[I,Q,O,E,F,D,S,o,V,N,M,n,j,hg,A,B,C]
   ·rcases h.vCases with P|⟨P,YA,YJ,YI,YH,YE⟩
    ·rcases ubS h.q.hp (by decide) (25) with R|R
     ·linarith only[I,D,S,o,V,N,g,n,j,hg,A,la,B,C,K,s,R]
     ·linarith only[I,E,F,W,V,N,g,n,ay,A,J,B,C,K,s,P,R]
    ·linarith only[I,F,o,V,N,M,j,hg,l,A,B,C,K,s,P,YA,YE]
   ·rcases h.cash67 with P|⟨P,YA⟩
    ·rcases ubS h.q.hp (by decide) (22) with R|R
     ·rcases step53 i (0) with m|m
      ·linarith only[I,Q,D,S,o,N,g,j,hg,A,la,B,C,K,P,R,m]
      ·linarith only[I,Q,D,S,o,V,N,g,j,hg,l,A,B,C,K,P,m]
     ·linarith only[I,Q,E,F,W,V,N,g,ay,l,A,J,B,C,K,P,R]
    ·rcases ubS h.q.hp (by decide) (22) with R|R
     ·linarith only[I,Q,D,S,o,V,N,n,j,hg,A,la,B,C,K,P,R]
     ·linarith only[I,Q,E,F,W,V,N,n,ay,l,A,J,B,C,K,P,R]
   ·rcases h.cash67 with P|⟨P,YA⟩
    ·rcases h.ubv high with ⟨R,f⟩|⟨R,f,d,YC⟩|⟨R,f,d,YC⟩|⟨R,f,d,YC,YD⟩|⟨R,f,d,YC,YD⟩
     ·linarith only[P,R]
     ·linarith only[I,O,E,F,D,W,N,g,j,A,U,J,B,C,K,P,f]
     ·linarith only[I,O,F,W,N,g,j,ay,A,U,lm,J,B,C,K,P,f]
     ·linarith only[I,O,F,W,N,g,ay,l,A,lm,J,B,C,K,P,f,d]
     ·rcases ubS h.q.hp (by decide) (21) with m|m
      ·linarith only[D,h.q.hv.2,hg,l,A,lm,f,m]
      ·linarith only[I,O,F,W,N,g,ay,l,A,lm,J,B,C,K,P,d,m]
    ·rcases h.fix with R|⟨R,f,d⟩
     ·linarith only[P,R]
     ·linarith only[I,O,E,F,W,N,n,j,A,U,lm,J,B,C,K,P,f]
   ·rcases se J B with ⟨P,YA⟩|P
    ·simp only at YA
     linarith only[I,Q,O,E,F,W,N,g,n,j,l,A,U,lm,J,B,C]
    ·linarith only[I,Q,O,E,F,W,N,g,n,j,l,A,U,lm,J,C,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,O,E,F,D,S,W,V,N,M,n,j,A,U,J,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with YB|⟨YB,YG,YF⟩|YB
   ·linarith only[Q,O,E,F,D,S,o,V,N,M,n,j,cm,A,J,y,YB]
   ·linarith only[E,F,W,V,N,M,un,n,j,cm,U,lm,J,y,YB,YG,YF]
   ·linarith only[Q,O,E,F,W,N,g,n,j,cm,l,A,U,lm,J,y,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,O,E,F,D,S,W,V,N,M,n,j,A,U,J,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6032 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6032 z:=by
 have h:=pay ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩ ⟨by decide,by decide,by decide,cast76xb30k4⟩
 dsimp only [F6032,holds,coords,R6032,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb719k65:Rules53 .f 256 ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,V,um,W,x,av,uk,ur,d,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have E:=h.bi
  have F:=h.q.hL
  have M:=h.q.he.1
  have P:=h.pay.pole.1
  have R:=h.q.he.2
  have S:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,U,N,s,n,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨C,B,l,O⟩|⟨C,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with I|⟨I,m,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨J,G⟩|⟨J,G⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩
    ·linarith only[A,D,h.q.hs,E,V,d,N,C,B,O,I,J]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·rcases step53 i (0) with o|o
      ·linarith only[A,S,h.b0,E,g,V,W,N,C,B,O,I]
      ·linarith only[A,h.q.hv.1,S,E,h.so,P,j,U,C,B,O,o]
     ·linarith only[A,R,D,E,h.so,V,W,C,B,O,I,K]
    ·linarith only[A,R,D,E,V,W,N,C,B,O,I,G,Q]
    ·linarith only[A,R,D,E,V,W,N,C,B,O,I,G,Q]
    ·linarith only[A,R,D,E,V,W,N,C,B,O,I,G,Q]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·linarith only[R,C,G,Q,K]
     ·linarith only[A,D,E,h.so,V,W,N,C,B,O,I,K]
    ·linarith only[A,R,D,E,V,W,N,C,B,O,I,G,Q]
   ·linarith only[A,D,E,P,V,j,U,s,C,B,O,I]
  ·rcases h.noGPay with I|⟨I,m⟩|I
   ·linarith only[M,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,I]
   ·linarith only[A,F,M,D,S,E,V,U,N,C,B,I]
   ·rcases h.ucJ with ⟨J,G⟩|⟨J,G⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩
    ·linarith only[A,F,M,D,S,E,V,U,N,C,B,J]
    ·rcases step53 p (2123) with K|K
     ·linarith only[A,F,D,E,h.limit,V,W,x,j,U,C,B,G]
     ·linarith only[A,F,D,E,h.limit,V,W,x,j,U,C,B,G]
    ·rcases step53 i (0) with K|K
     ·linarith only[A,F,M,S,h.b0,E,V,W,U,N,C,B]
     ·linarith only[A,F,h.q.hv.2,S,E,V,W,j,N,C,B,K]
    ·linarith only[A,F,M,D,S,E,V,W,U,N,C,B]
    ·linarith only[A,F,M,D,S,E,V,W,U,N,C,B]
    ·linarith only[A,F,M,D,E,V,W,d,U,N,C,B]
    ·rcases step53 i (0) with K|K
     ·linarith only[A,F,M,h.b0,E,g,V,W,U,N,C,B]
     ·linarith only[A,F,h.q.hv.2,S,E,V,W,j,N,C,B,K]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.neg hz with I|⟨I,m⟩
   ·rcases ubS h.q.hp (by decide) (31) with J|J
    ·linarith only[h.q.hv.1,j,n,tf,J]
    ·rcases ubV hb0 (by decide) (-2) with K|K
     ·linarith only[A,F,R,D,E,P,W,uk,s,B,I,K]
     ·linarith only[A,F,D,E,P,W,j,s,B,I,J,K]
   ·linarith only[A,F,D,E,P,W,j,n,B,tf,I,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,O,W,N,R,P,f,V,j,S,U,o,K,n⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  have Q:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[F,E,Q,h.b0,h.so,A,O,P,K,J,I,B,M,D]
    ·linarith only[F,E,Q,h.bi,h.so,A,N,K,J,I,C,B,D]
   ·rcases more (by omega) with D|D
    ·linarith only[F,h.q.he.1,E,h.b0,h.so,A,O,P,K,J,I,C,B,D]
    ·linarith only[F,E,Q,h.bi,h.so,A,N,K,J,I,C,B,D]
  ·linarith only[F,E,h.bi,h.so,A,N,R,K,I,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q N hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,P,x,j,U,S,o,n,d,V,W,ay,f,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have J:=h.so
  have R:=h.bi
  have m:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,O,K⟩|⟨D,I,O,K⟩|⟨D,I,O⟩
   ·rcases nu with B|B
    ·linarith only[F,C,h.b0,J,A,P,S,V,W,Q,N,hk,hL,D,I,B]
    ·linarith only[F,C,R,J,A,P,U,Q,N,hk,hL,D,I,B]
   ·rcases nu with B|B
    ·linarith only[F,C,h.b0,J,A,P,S,V,W,Q,N,hk,D,I,K,B]
    ·linarith only[F,C,R,J,A,P,U,Q,N,hk,D,I,K,B]
   ·rcases nu with B|B
    ·linarith only[F,C,h.b0,J,A,P,S,V,W,Q,N,hk,D,I,K,B]
    ·linarith only[F,C,R,J,A,P,U,Q,N,hk,D,I,K,B]
   ·rcases nu with B|B
    ·linarith only[F,C,h.q.hr,h.b0,J,A,S,n,N,hk,rv,lmu,E,O,B]
    ·linarith only[F,m,C,R,J,A,j,o,hk,rv,E,D,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[m,C,R,J,A,P,S,f,N,hs,rv,lmu,E,y,D]
   ·rcases uca nuq with B|⟨B,s⟩
    ·linarith only[C,h.q.hv.2,R,J,A,U,f,N,hk,lmu,E,y,D,B]
    ·linarith only[m,C,R,J,A,j,f,N,hk,rv,E,y,D,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,f,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.he.1
  have O:=h.bi
  have P:=h.q.hv.1
  have R:=h.so
  have U:=high.w2
  have m:=h.b0
  have YB:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have V:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with F|⟨F,W⟩|⟨F,W⟩|⟨F,W⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,J,I,g⟩|⟨C,J,I⟩|⟨C,J,I⟩|⟨C,J⟩|⟨C,J,I,g⟩|⟨C,J,I⟩|⟨C,J,I,_⟩|⟨C,J⟩
   ·linarith only[P,YB,h.q.ha,m,R,x,hw,A,C]
   ·linarith only[P,YB,h.q.ha,m,R,x,hw,A,C]
   ·linarith only[D,P,m,R,B,l,yn,ya,x,V,hw,A,C,J,I]
   ·rcases ubS h.q.hp (by decide) (115) with N|N
    ·linarith only[D,K,P,m,B,j,l,x,V,A,la,C,J,N]
    ·linarith only[D,K,E,O,R,B,f,uv,V,F,C,J,N]
   ·rcases ubS h.q.hp (by decide) (102) with N|N
    ·linarith only[D,P,m,B,j,l,x,V,A,la,C,J,g,N]
    ·linarith only[D,E,O,R,B,f,uv,V,F,C,J,g,N]
   ·rcases ubS h.q.hp (by decide) (89) with N|N
    ·linarith only[D,K,m,R,B,j,l,yn,ya,x,A,la,C,I,N]
    ·rcases h.ueM high with ⟨Q,YA⟩|Q|⟨Q,YA,YE,YG⟩|⟨Q,YA,YE,YG⟩
     ·linarith only[D,K,M,E,m,R,l,V,A,F,C,I,N,Q]
     ·linarith only[D,K,M,E,O,B,f,V,A,F,C,I,N,Q]
     ·rcases ubS h.q.hp (by decide) (90) with n|n
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
       ·linarith only[ay,YA,s]
       ·linarith only[D,K,h.q.he.2,E,m,R,j,f,ya,x,A,C,I,n,s]
      ·rcases h.vCases with s|⟨s,YF,YM,YL,YK,YJ⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YD|YD
        ·linarith only[D,K,M,E,O,j,f,ay,A,F,C,I,n,s,YD]
        ·linarith only[D,K,M,E,O,R,j,f,F,C,I,n,s]
       ·linarith only[YA,YF]
     ·linarith only[D,K,h.q.he.2,E,P,m,R,j,f,x,A,C,I,YE]
   ·rcases h.ubv high with ⟨N,S⟩|⟨N,S,o,YC⟩|⟨N,S,o,YC⟩|⟨N,S,o,YC,YH⟩|⟨N,S,o,YC,YH⟩
    ·linarith only[D,E,O,uv,l,V,A,U,lm,F,C,J,I,N]
    ·rcases ubS h.q.hp (by decide) (85) with Q|Q
     ·rcases step53 i (0) with n|n
      ·linarith only[D,P,O,j,f,yn,ya,x,A,C,J,I,o,Q,n]
      ·linarith only[D,h.q.he.2,YB,O,j,f,yn,ya,A,F,C,J,I,S,n]
     ·linarith only[D,E,O,j,f,V,A,F,C,J,I,S,o,Q]
    ·linarith only[D,E,O,j,f,V,U,high.w5,F,C,J,I,S]
    ·rcases ubS h.q.hp (by decide) (85) with Q|Q
     ·linarith only[P,YB,x,V,A,lm,S,Q]
     ·linarith only[D,E,O,j,f,V,A,lm,F,C,J,I,o,Q]
    ·rcases ubS h.q.hp (by decide) (86) with Q|Q
     ·linarith only[D,E,O,j,f,V,A,lm,F,C,J,I,S,o]
     ·linarith only[D,E,O,j,f,V,high.w5,F,C,J,I,o,Q]
   ·rcases se F C with ⟨N,S⟩|N
    ·simp only at S
     linarith only[D,K,M,E,O,B,f,V,A,U,lm,F,C,S]
    ·linarith only[D,K,M,E,O,B,f,V,A,U,lm,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with d|⟨d,YI⟩|d
   ·linarith only[K,M,E,m,R,B,j,l,V,A,F,W,y,d]
   ·linarith only[E,m,R,B,j,l,yn,ya,V,A,F,W,y,d,YI]
   ·linarith only[K,M,E,O,B,f,V,A,U,lm,F,W,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,M,E,O,R,B,j,l,cm,V,A,U,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,M,E,O,R,B,l,yn,ya,V,A,U,F,W,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6042 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6042 z:=by
 have h:=pay ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩ ⟨by decide,by decide,by decide,cast76xb719k65⟩
 dsimp only [F6042,holds,coords,R6042,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb1340k0:Rules53 .p 256 ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,n,uv,av,l,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.bi
  have G:=h.q.hv.1
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.q.hL
  have N:=h.q.hX
  have U:=h.q.hr
  have W:=h.so
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,V,P,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,E,M⟩|⟨B,C,E,M,x⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩
  ·rcases h.vCases with Q|⟨Q,YA,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩
    ·linarith only[A,G,F,W,I,m,f,V,P,B,C,E,M,R]
    ·rcases step53 i (0) with s|s
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·linarith only[A,h.q.hK,F,I,re,m,n,P,B,C,E,M,Q,s]
      ·linarith only[A,F,I,h.limit,re,m,n,ya,P,B,C,E,M,Q,s,o]
     ·rcases step53 k (-1) with o|o
      ·linarith only[A,G,J,U,W,I,D,l,f,B,C,E,M,o]
      ·linarith only[A,J,U,F,I,m,n,f,B,C,E,M,s,o]
    ·linarith only[A,F,W,I,m,n,f,P,B,C,E,M,Q,O,S]
    ·linarith only[A,F,W,I,m,n,f,P,B,C,E,M,Q,O,S]
    ·linarith only[A,F,W,I,m,n,f,P,B,C,E,M,Q,O,S]
    ·linarith only[A,F,W,I,m,n,f,P,B,C,E,M,Q,O,S]
    ·linarith only[A,F,W,I,m,n,f,P,B,C,E,M,Q,O,S]
   ·linarith only[A,d,F,I,D,m,f,V,kz,B,C,E,M,Q]
  ·rcases step53 i (0) with Q|Q
   ·linarith only[A,G,F,W,D,m,V,P,B,C,E,M,x,Q]
   ·linarith only[A,G,F,W,D,m,f,V,B,C,E,M,x,Q]
  ·rcases h.noGPay with Q|⟨Q,YA⟩|Q
   ·linarith only[h.q.he.1,G,J,h.b0,W,az,hz.hw,B,Q]
   ·linarith only[A,K,N,h.q.he.1,U,F,I,f,V,P,hz.hw,B,C,Q]
   ·rcases h.ucJ with ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩
    ·linarith only[A,K,N,h.q.he.1,U,F,I,f,V,P,hz.hw,B,C,R]
    ·linarith only[A,K,N,d,F,I,h.limit,m,n,uv,f,V,B,C,O]
    ·linarith only[A,K,N,G,J,F,I,m,n,V,P,hz.hw,B,C]
    ·linarith only[A,K,N,G,J,U,F,I,m,n,f,P,B,C]
    ·linarith only[A,K,N,G,J,U,F,I,m,n,f,P,B,C]
    ·linarith only[A,K,N,G,J,U,F,I,m,n,V,P,B,C]
    ·linarith only[A,K,N,G,J,F,I,m,n,V,P,hz.hw,B,C]
  ·linarith only[A,K,N,J,U,F,D,f,V,P,hz.hw,B,C,E]
  ·linarith only[A,K,N,G,J,U,F,I,D,f,V,P,B,C]
  ·linarith only[A,K,d,F,W,I,D,n,l,f,g,B,C,E]
  ·linarith only[A,K,N,d,F,W,D,n,l,f,g,B,C,E]
  ·linarith only[A,K,N,d,F,W,I,D,n,l,f,g,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,f,j,M,V,U,S,W,m,Q,R,s,K,o⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hX
  have N:=h.q.hi
  have O:=h.q.hL
  have P:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩
  ·rcases hf with F|F
   ·linarith only[O,E,N,h.q.hv.2,h.bi,h.so,h.cz,A,M,S,K,J,I,B,F]
   ·linarith only[O,E,P,h.q.hv.1,h.bi,h.so,h.cz,A,U,Q,R,K,J,I,C,B,F]
  ·linarith only[O,E,P,N,h.bi,h.so,h.cz,A,M,K,J,I,gr,B,D]
  ·linarith only[E,P,N,h.bi,h.cz,A,M,K,J,I,ef,gr,C,B,D]
  ·linarith only[O,E,N,h.q.hv.2,h.bi,h.cz,A,M,K,I,hw,ef,gr,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,x,f,o,W,d,m,n,U,V,ay,j,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hv.1
  have F:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩
   ·rcases nu with D|D
    ·linarith only[F,B,C,P,N,O,A,W,U,V,S,R,hk,hL,hX,E,I,D]
    ·linarith only[F,B,C,P,N,O,A,f,S,R,hk,hL,hX,E,I,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,P,N,O,A,W,U,V,S,R,hk,E,I,K,Q,D]
    ·linarith only[F,B,C,P,N,O,A,f,S,R,hk,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,P,N,O,A,W,U,V,S,R,hk,E,I,K,Q,D]
    ·linarith only[F,B,C,P,N,O,A,f,S,R,hk,E,I,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.hr,P,N,O,A,W,U,V,R,hs,lmu,xmu,J,K,D]
    ·linarith only[F,B,h.q.hi,h.q.hr,P,N,O,A,n,R,hk,J,E,I,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,C,P,N,O,A,W,U,V,j,R,hs,hX,lmu,xmu,J,y,E]
   ·linarith only[B,h.q.hs,P,N,O,A,m,j,R,hs,rv,lmu,xmu,J,y,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have E:=h.q.hX
  have F:=h.q.he.1
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.q.hv.1
  have O:=h.bi
  have Q:=h.q.hi
  have S:=high.w2
  have f:=h.so
  have YB:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,D,P,g⟩|⟨I,D,P⟩|⟨I,D,P⟩|⟨I,D⟩|⟨I,D,P,g⟩|⟨I,D,P⟩|⟨I,D,P,_⟩|⟨I,D⟩
   ·linarith only[N,h.q.hv.2,h.q.ha,h.b0,f,hg,hw,A,I]
   ·linarith only[N,h.q.hv.2,h.q.ha,h.b0,f,hg,hw,A,I]
   ·linarith only[C,E,N,h.b0,f,M,B,av,hg,j,hw,A,la,I,D,P]
   ·linarith only[C,K,E,F,N,O,f,M,B,av,hg,j,A,la,I,D]
   ·rcases ubS h.q.hp (by decide) (102) with V|V
    ·rcases step53 i (0) with R|R
     ·linarith only[C,N,h.b0,M,B,l,av,hg,A,la,I,D,P,g,V,R]
     ·linarith only[C,N,O,f,M,B,o,hg,j,A,la,I,D,P,g,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[C,F,Q,O,M,B,o,ay,j,A,J,I,D,P,g,V,R]
     ·linarith only[C,F,N,O,f,M,B,o,ya,hg,j,A,I,D,P,g,R]
   ·rcases ubS h.q.hp (by decide) (89) with V|V
    ·linarith only[C,K,N,f,M,B,av,yn,ya,hg,j,A,la,I,D,P,V]
    ·rcases h.ueM high with ⟨R,U⟩|R|⟨R,U,W,n⟩|⟨R,U,W,n⟩
     ·linarith only[C,K,F,Q,O,f,M,av,j,A,J,I,D,P,V,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
      ·linarith only[C,K,F,Q,O,M,B,o,j,A,J,I,D,P,V,R]
      ·linarith only[ya,R,s]
     ·rcases ubS h.q.hp (by decide) (90) with s|s
      ·linarith only[C,K,N,O,f,M,l,o,hg,j,A,I,D,P,U,s]
      ·linarith only[C,K,F,Q,O,f,M,l,o,j,J,I,D,P,s]
     ·linarith only[C,K,YB,N,h.b0,O,f,M,l,o,hg,A,I,D,P,W]
   ·rcases h.vCases with V|⟨V,YC,YN,YM,YL,YF⟩
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩
     ·linarith only[C,E,F,O,M,av,j,A,S,d,J,I,D,P,V,R]
     ·linarith only[C,E,F,O,M,l,o,j,A,S,J,I,D,P,V,U]
     ·linarith only[C,E,YB,O,M,l,o,yn,ya,A,d,J,I,D,P,V,U]
     ·linarith only[C,E,F,O,M,l,o,j,A,d,J,I,D,P,V,U]
     ·linarith only[C,E,F,O,M,l,o,j,A,d,J,I,D,P,V,U]
    ·linarith only[C,E,Q,O,M,B,j,A,S,J,I,D,P,V,YC,YF]
   ·rcases se J I with ⟨V,YC⟩|V
    ·simp only at YC
     rcases h.ubv high with ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩
     ·linarith only[C,K,E,Q,O,M,uv,av,j,A,S,d,J,I,D,R]
     ·linarith only[C,K,E,F,Q,O,M,l,o,j,A,S,J,I,D,U]
     ·rcases h.vCases with s|⟨s,YE,YK,YJ,YI,YH⟩
      ·linarith only[C,K,E,YB,O,M,l,o,yn,ya,A,d,J,I,D,U,s]
      ·linarith only[YB,Q,S,W,s,YE]
     ·linarith only[C,K,E,Q,O,M,l,o,j,A,d,J,I,D,U,W]
     ·linarith only[C,K,E,Q,O,M,l,o,j,A,d,J,I,D,U,W]
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩
     ·linarith only[C,K,E,Q,O,M,uv,av,j,A,S,d,J,D,V,R]
     ·linarith only[C,K,E,F,Q,O,M,l,o,j,A,S,J,D,V,U]
     ·linarith only[C,K,E,Q,O,M,l,o,j,A,S,high.w5,d,J,D,V]
     ·linarith only[C,K,E,Q,O,M,l,o,j,A,d,J,D,V,U,W]
     ·linarith only[C,K,E,Q,O,M,l,o,j,A,d,J,D,V,U,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 J with m|⟨m,YD⟩|m
   ·linarith only[K,E,F,N,O,f,M,B,av,j,A,la,J,x,y,m]
   ·linarith only[E,F,N,O,f,M,B,av,j,A,la,J,x,y,m,YD]
   ·linarith only[K,E,Q,O,M,B,o,j,A,S,high.w5,d,J,x,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with m|⟨m,YD,YG⟩|m
   ·linarith only[K,E,F,N,O,f,M,B,av,cm,j,A,la,J,y,m]
   ·linarith only[F,O,f,M,B,av,cm,j,S,d,la,J,y,m,YD,YG]
   ·linarith only[K,E,Q,O,M,B,o,cm,j,A,S,high.w5,d,J,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with m|m
   ·linarith only[K,E,F,N,O,f,M,B,av,j,S,d,la,x,y,m]
   ·linarith only[K,E,F,N,O,f,M,B,av,cm,j,S,d,la,y,m]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6047 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6047 z:=by
 have h:=pay ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩ ⟨by decide,by decide,by decide,cast76xb1340k0⟩
 dsimp only [F6047,holds,coords,R6047,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db269k2:JRulesB72 .d .psi 2048 ⟨4000000500,4000000500,-3999999980,1045672310,2191527478,-3237199648,-578293050,0,252081858,4000000010,56346989,883792460,-1334725270,4000000002,127249807,24381063,32482874⟩ 75080778 4876211:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.q.hi
  have G:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.pay.pos
  have N:=h.q.he.2
  have P:=h.pay.pole.1
  have R:=h.q.he.1
  have f:=h.limit
  have m:=h.q.hr
  have YD:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,O,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  rcases cost with ⟨B,E,W,V⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩
  ·have S:0≤yJ:=by clear * - lev jet B h;have:=h.cz;omega
   rcases uqn (mix) B (by omega) with ⟨YB,M,YC,d⟩|⟨YB,M,YC,d,YI⟩
   ·rcases h.ucJ with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩
    ·linarith only[lev,A,D,F,C,h.q.hs,I,K,g,U,O,B,E,W,V,d,S,Q]
    ·rcases h.noGPay with s|⟨s,x⟩|s
     ·linarith only[lev,A,D,F,C,m,I,K,g,o,U,O,B,E,W,V,d,S]
     ·linarith only[lev,A,Q,s]
     ·linarith only[lev,A,D,F,C,h.b0,h.so,I,K,g,o,U,O,B,E,W,V,d,S]
    ·linarith only[lev,A,D,N,F,I,K,g,o,ez,O,B,E,W,V,d,S,j,YA]
    ·linarith only[lev,A,D,N,F,I,K,g,o,ez,O,B,E,W,V,d,S,j,YA]
    ·linarith only[lev,A,D,N,F,I,K,g,o,ez,O,B,E,W,V,d,S,j,YA]
    ·linarith only[lev,A,D,N,F,C,I,g,o,O,B,E,W,V,d,S,j,YA,YE]
    ·linarith only[lev,A,D,F,C,I,g,o,ez,O,B,E,W,V,d,S,j,YA,YE]
   ·linarith only[lev,A,D,F,h.b0,h.so,K,P,g,ue,U,O,B,E,W,V,d,YI,lev,S]
  ·have S:-(2*H)≤yJ:=by clear * - lev jet B h;have:=h.cz;omega
   rcases uhz (mix) B (by omega) with ⟨YB,M⟩|⟨YB,M,YC⟩
   ·rcases h.noGPay with Q|⟨Q,j⟩|Q
    ·linarith only[lev,A,R,C,YD,h.b0,h.so,az,hz.hw,B,lev,Q]
    ·linarith only[lev,A,D,G,J,R,C,YD,m,I,h.pay.floor,av,U,O,B,E,M,lev,S,j]
    ·rcases h.ucJ with ⟨s,x⟩|⟨s,x⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩
     ·linarith only[lev,A,D,G,J,R,C,YD,m,I,av,U,O,B,E,M,lev,S,Q,x]
     ·linarith only[lev,A,D,G,J,N,F,I,f,g,o,ez,U,B,E,M,lev,S,Q,x]
     ·linarith only[lev,A,D,G,J,R,F,C,I,f,g,o,U,O,B,E,M,lev,S,l]
     ·linarith only[lev,A,D,G,J,N,F,C,I,f,g,o,U,O,B,E,M,lev,S,l]
     ·linarith only[lev,A,D,G,J,F,C,I,g,o,U,O,hz.hw,B,E,M,lev,S,YF,l]
     ·rcases h.zero67 with n|n|n|⟨n,YH⟩|n|n|n
      ·linarith only[lev,A,s,n]
      ·linarith only[lev,A,x,n]
      ·linarith only[lev,A,D,G,J,R,F,C,m,I,f,g,o,O,B,E,M,lev,S,n]
      ·linarith only[lev,A,D,G,J,F,C,m,I,f,g,o,ue,O,B,E,M,lev,S,YH]
      ·linarith only[lev,A,D,G,J,F,C,m,I,g,o,O,hz.hw,B,E,M,lev,S,l,n]
      ·linarith only[lev,A,D,G,J,F,C,m,I,f,g,o,ue,O,B,E,M,lev,S,n]
      ·linarith only[lev,A,D,G,J,R,F,C,m,I,f,g,o,O,B,E,M,lev,S,n]
     ·linarith only[lev,A,D,G,J,N,F,I,f,g,o,ez,U,O,B,E,M,lev,S,l]
   ·linarith only[lev,A,D,G,J,C,m,o,rb,ez,U,O,hz.hw,B,E,M,YC,lev,S]
  ·have S:-(2*H)≤yJ:=by clear * - lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M⟩:=ugc (mix) B (by omega)
   linarith only[lev,A,D,G,J,R,C,YD,I,P,o,rb,U,O,B,E,M,lev,S]
  ·have S:-(2*H)≤yJ:=by clear * - lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M⟩:=ugT (mix) B (by omega)
   linarith only[lev,A,D,G,J,R,C,YD,I,P,o,rb,U,O,B,E,M,lev,S]
  ·have S:-(2*H)≤yJ:=by clear * - lev jet B h;have:=h.cz;omega
   rcases uqo (mix) B (by omega) with ⟨YB,M,YC⟩|⟨YB,M,YC⟩|⟨YB,M⟩
   ·rcases ubS h.q.hp (by omega) (255) with Q|Q
    ·linarith only[lev,A,C,ez,YG,B,lev,Q]
    ·linarith only[lev,A,D,G,N,F,h.b0,h.so,I,K,P,o,ez,YG,B,E,M,YC,S,Q]
   ·linarith only[lev,A,D,G,J,N,F,h.b0,h.so,K,P,o,ez,YG,B,E,M,YC,lev,S]
   ·linarith only[lev,A,D,G,J,N,F,I,K,P,o,ez,kz,YG,E,YB,M,lev,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 f W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,l,um,V,g,j,uk,ur,ue,n,o,ay,m,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  have O:=h.q.hc
  have Q:=h.q.hv.2
  have R:=h.cz
  have s:=h.so
  have x:=h.b0
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-(2*H)≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D,S⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by omega) with ⟨N,K⟩|⟨N,K,P⟩
   ·rcases hf with M|M
    ·linarith only[lev,A,O,J,I,F,Q,R,E,B,h.pay.floor,l,j,uk,f,W,D,K,lev,U,M]
    ·linarith only[lev,A,O,J,I,d,F,h.q.hv.1,x,s,R,E,B,j,n,o,f,C,D,K,lev,U,M]
   ·rcases hf with M|M
    ·linarith only[lev,A,O,J,I,F,x,s,R,E,B,V,g,f,W,D,N,P,lev,U,M]
    ·linarith only[lev,A,O,J,I,d,F,h.q.hv.1,x,s,R,E,B,j,n,o,f,C,D,P,lev,U,M]
  ·obtain ⟨N,K,P⟩:=uet (ucN mix hp) C (by omega)
   rcases hf with M|M
   ·linarith only[lev,A,O,J,I,F,Q,x,s,R,E,B,V,f,W,C,D,P,lev,U,M]
   ·linarith only[lev,A,O,J,I,d,F,x,s,R,E,B,V,j,n,o,f,C,D,P,lev,U,M]
  ·rcases umh (ucN mix hp) C (by omega) with ⟨N,K,P⟩|⟨N,K⟩
   ·linarith only[lev,A,O,I,F,x,s,R,E,B,V,m,W,gr,her,C,S,K,P,lev,U]
   ·linarith only[lev,A,J,I,F,Q,R,B,h.pay.floor,V,j,m,W,hw,gr,her,S,N,K,lev,U]
  ·obtain ⟨N,K⟩:=uqh (ucN mix hp) C (by omega)
   linarith only[lev,A,J,I,F,Q,R,B,h.pay.floor,V,j,m,W,hw,gr,her,C,S,K,lev,U]
  ·obtain ⟨N,K⟩:=uqi (ucN mix hp) C (by omega)
   linarith only[lev,A,J,I,F,Q,R,B,h.pay.floor,V,j,m,W,hw,gr,her,C,D,K,lev,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U W hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨re,x,d,S,s,m,g,n,l,f,j,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have I:=h.q.he.1
  have K:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with F|F
    ·linarith only[lev,A,K,I,E,Q,O,P,C,B,S,f,j,U,W,hs,hX,lmu,wx0,wx1,wx3,lev,N,F]
    ·linarith only[lev,A,K,E,h.q.hv.2,Q,O,P,C,B,S,U,W,hs,hX,lmu,wx0,wx1,wx3,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,K,I,E,Q,O,P,C,B,S,f,j,U,W,hs,wx0,wx1,wx2,wx3,wx7,lev,N,F]
    ·linarith only[lev,A,K,E,h.q.hv.2,Q,O,P,C,B,S,U,W,hs,xmu,wx0,wx1,wx3,wx7,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,K,I,E,Q,O,P,C,B,S,m,f,j,U,hs,lmu,wx0,wx2,wx3,wx7,lev,N,F]
    ·linarith only[lev,A,K,E,Q,O,P,C,B,S,s,U,W,hs,lmu,wx0,wx2,wx3,wx7,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,K,I,E,h.q.hr,Q,O,P,C,B,x,m,W,hs,lmu,xmu,J,wx2,wx5,lev,N,F]
    ·linarith only[lev,A,K,I,E,h.q.hs,Q,O,P,C,B,n,hs,rv,J,wx0,wx1,wx2,wx5,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,dSpec] at N
   rcases nu with V|V
   ·linarith only[lev,A,I,E,h.q.hv.1,Q,O,P,C,B,m,f,j,o,hs,hL,hX,lmu,J,y71,w71,lev,N,V]
   ·linarith only[lev,A,I,E,Q,O,P,C,B,S,n,o,hs,rv,lmu,xmu,J,y71,w71,lev,N,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hX
  have J:=h.pay.pole.1
  have N:=h.q.hi
  have O:=h.q.hL
  have P:=h.pay.pos
  have Q:=h.cz
  have S:=high.w2
  have s:=h.b0
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,YC⟩|⟨M,YC⟩|⟨M,YC⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨C,K,R,YF⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YF⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩
   ·have U:(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m,YJ⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,s,YE,hg,hw,B,C,lev]
   ·have U:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,D,h.q.hv.2,h.q.ha,s,YE,hg,hw,B,C,lev]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,F,I,D,s,Q,P,J,d,av,hg,l,hw,B,la,C,K,R,m,lev,U]
   ·have U:(4*H)≤yJ:=by clear * - lev jm C;omega
    have ineq:=ex rfl rfl M C
    obtain ⟨YB,o⟩:=uqk (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (921) with f|f
    ·linarith only[lev,A,F,O,I,D,s,YE,Q,P,J,g,av,hg,B,la,C,K,lev,U,ineq,f]
    ·linarith only[lev,A,F,O,I,E,N,D,s,YE,Q,P,J,av,yn,ya,hg,B,C,K,U,ineq,f]
   ·have U:(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m,YJ⟩:=uql (extra) C (by omega)
    linarith only[lev,A,F,E,N,D,s,YE,Q,P,J,av,yn,ya,hg,B,C,K,R,YF,YJ,lev,U]
   ·have U:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m⟩:=uqm (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (144758) with f|f
    ·rcases step53 k (268836) with W|W
     ·rcases ubS h.q.hp (by omega) (144757) with YD|YD
      ·linarith only[lev,A,F,O,E,N,D,s,Q,P,J,d,av,hg,B,la,C,K,R,m,lev,U]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (1) with YI|YI
       ·linarith only[lev,A,F,O,E,D,s,YE,Q,P,g,d,l,M,C,K,R,m,U,W,YD]
       ·linarith only[lev,A,F,O,E,N,s,YE,Q,P,g,d,ya,hg,l,B,C,K,R,m,U,YD,YI]
     ·rcases step53 w (537670) with YD|YD
      ·linarith only[lev,A,F,O,N,Q,P,J,g,uv,av,hg,l,B,C,K,R,m,U,W,YD]
      ·linarith only[lev,A,F,O,N,s,Q,P,J,g,av,hg,l,B,la,C,K,R,m,U,f,W]
    ·linarith only[lev,A,F,O,E,N,D,s,Q,P,J,d,av,hg,B,la,C,K,R,m,U,f]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o,m,_⟩:=uiO (extra) C (by omega)
    rcases h.ubv high with ⟨f,n⟩|⟨f,n,YH,YA⟩|⟨f,n,YH,YA⟩|⟨f,n,YH,YA,YK⟩|⟨f,n,YH,YA,YK⟩
    ·linarith only[lev,A,F,I,E,N,Q,h.pay.floor,av,l,B,S,lm,M,C,K,R,m,lev,U,n]
    ·linarith only[lev,A,F,I,E,N,D,Q,g,d,B,S,M,C,K,R,m,lev,U,n,YA]
    ·rcases h.ueM high with ⟨W,V⟩|W|⟨W,V,x,j⟩|⟨W,V,x,j⟩
     ·linarith only[lev,A,f,W]
     ·linarith only[lev,A,F,I,N,Q,g,d,B,S,lm,M,C,K,R,m,lev,U,n,YA,W]
     ·linarith only[lev,A,F,I,N,Q,g,d,l,B,M,C,K,R,m,lev,U,n,V,x,j]
     ·linarith only[lev,A,F,I,N,Q,g,d,l,B,S,high.w5,lm,M,C,K,R,m,lev,U,j]
    ·linarith only[lev,A,F,I,E,D,Q,g,d,l,B,lm,M,C,K,R,m,lev,U,n,YA]
    ·linarith only[lev,A,F,I,E,D,Q,g,d,l,B,lm,M,C,K,R,m,lev,U,n,YA]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YB,o⟩:=ued (extra) C (by omega)
    rcases se M C with ⟨f,n⟩|f
    ·simp only at n
     rcases h.ubv high with ⟨W,V⟩|⟨W,V,x,j⟩|⟨W,V,x,j⟩|⟨W,V,x,j,YG⟩|⟨W,V,x,j,YG⟩
     ·linarith only[lev,A,F,O,I,E,N,Q,h.pay.floor,av,l,B,S,lm,M,C,o,n,lev,U,V]
     ·linarith only[lev,A,F,O,I,E,N,D,Q,g,d,B,S,M,C,o,n,lev,U,V,j]
     ·linarith only[lev,A,F,O,I,N,Q,g,d,l,B,S,high.w5,lm,M,C,o,n,lev,U,j]
     ·linarith only[lev,A,F,O,I,E,D,Q,g,d,l,B,lm,M,C,o,n,lev,U,V,j]
     ·linarith only[lev,A,F,O,I,E,D,Q,g,d,l,B,lm,M,C,o,n,lev,U,V,j]
    ·rcases h.ubv high with ⟨W,V⟩|⟨W,V,x,j⟩|⟨W,V,x,j⟩|⟨W,V,x,j,YG⟩|⟨W,V,x,j,YG⟩
     ·linarith only[lev,A,F,O,I,E,N,Q,h.pay.floor,av,l,B,S,lm,M,K,o,f,lev,U,V]
     ·linarith only[lev,A,F,O,I,E,N,D,Q,g,d,B,S,M,K,o,f,lev,U,V,j]
     ·linarith only[lev,A,F,O,I,N,Q,g,d,l,B,S,high.w5,lm,M,K,o,f,lev,U,j]
     ·linarith only[lev,A,F,O,I,E,D,Q,g,d,l,B,lm,M,K,o,f,lev,U,V,j]
     ·linarith only[lev,A,F,O,I,E,D,Q,g,d,l,B,lm,M,K,o,f,lev,U,V,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   linarith only[lev,A,O,I,E,N,D,s,Q,P,J,d,av,B,S,la,M,YC,y,y2,lev,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   linarith only[lev,A,O,I,E,N,D,s,YE,Q,P,J,av,cm,B,S,la,M,y,y2,lev,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   linarith only[lev,A,O,I,E,N,D,s,YE,Q,P,J,av,yn,ya,B,S,M,YC,y,y2,lev,U]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6056 (z:Site74) (J:ℚ) (b:J+4096≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6056 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1045672310,2191527478,-3237199648,-578293050,0,252081858,4000000010,56346989,883792460,-1334725270,4000000002,127249807,24381063,32482874⟩ (75080778) (4876211) ⟨by decide,by decide,by decide,jet76db269k2⟩
 dsimp only [F6056,holds,coords,R6056,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (19504844:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1231k0:JRulesB72 .z .psi 64 ⟨39303910,27287617,-120514387,24075133,42190332,-66265325,-3212032,0,29823117,140782156,0,19489119,-35935934,5865740,5971686,0,11771⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,f,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.pay.pole.1
  have G:=h.bi
  have I:=h.cz
  have J:=h.q.hL
  have S:=h.q.hr
  have U:=h.q.he.2
  have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,Q,P,s,d,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,YD,O⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨m,j,g,YB⟩|⟨m,j,g,YB,YH⟩
   ·rcases h.vCases with N|⟨N,l,YG,YF,YC,YE⟩
    ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
     ·linarith only[A,B,G,I,o,uk,ue,Q,P,C,D,O,N,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
      ·linarith only[A,B,G,I,o,f,n,ue,P,d,C,D,O,N]
      ·linarith only[A,B,G,I,h.limit,o,f,n,ue,ya,P,C,D,O,N,YA]
     ·linarith only[A,B,U,E,G,I,n,P,C,D,O,N,K,M,R]
     ·linarith only[A,B,U,E,G,I,n,P,C,D,O,N,K,M,R]
     ·linarith only[A,B,U,E,G,I,n,P,C,D,O,N,K,M,R]
     ·linarith only[A,B,U,E,G,I,n,P,C,D,O,N,K,M,R]
     ·linarith only[A,B,U,E,G,I,n,P,C,D,O,N,K,M,R]
    ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
     ·linarith only[A,YC,K]
     ·linarith only[A,B,h.q.he.1,E,G,I,F,f,Q,C,D,O,N,l,M]
     ·linarith only[A,B,E,G,I,F,f,x,Q,s,C,D,O,N]
     ·linarith only[A,B,E,G,I,F,f,x,Q,s,C,D,O,N]
     ·linarith only[A,B,E,G,I,F,f,x,Q,s,C,D,O,N]
     ·linarith only[A,B,E,G,I,F,f,x,Q,s,C,D,O,N]
     ·linarith only[A,B,E,G,I,F,f,x,Q,s,C,D,O,N]
   ·linarith only[A,B,E,G,F,o,f,Q,P,s,C,D,O,YB]
  ·rcases uhz (mix) C (by decide) with ⟨m,j⟩|⟨m,j,g⟩
   ·rcases h.noGPay with N|⟨N,l⟩|N
    ·linarith only[A,B,J,h.q.he.1,W,h.q.hv.2,G,I,um,n,P,az,C,D,N]
    ·linarith only[A,B,J,E,S,G,I,o,f,Q,P,C,D,N]
    ·linarith only[A,B,J,S,G,I,F,o,f,ue,Q,P,C,D]
   ·linarith only[A,B,J,E,S,G,F,o,f,Q,P,C,D,j]
  ·obtain ⟨m,j⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with N|⟨N,l⟩|N
   ·linarith only[A,h.q.he.1,W,h.q.hv.2,h.b0,h.so,az,hz.hw,C,N]
   ·linarith only[A,B,J,E,S,G,I,o,f,Q,P,C,D,N]
   ·rcases h.ucJ with ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩
    ·linarith only[A,B,J,S,G,I,o,f,ue,Q,P,C,D,K]
    ·linarith only[A,B,J,E,G,I,h.limit,f,n,uv,x,Q,C,D,M]
    ·linarith only[A,B,J,E,W,S,G,I,f,n,Q,P,C,D]
    ·linarith only[A,B,J,E,W,S,G,I,f,n,Q,P,C,D]
    ·linarith only[A,B,J,E,W,S,G,I,f,n,Q,P,C,D]
    ·linarith only[A,B,J,E,W,S,G,I,f,n,Q,P,C,D]
    ·linarith only[A,B,J,E,W,S,G,I,f,n,Q,P,C,D]
  ·obtain ⟨m,j⟩:=ugT (mix) C (by decide)
   linarith only[A,B,J,E,S,G,I,F,o,f,Q,P,C,D]
  ·rcases uqo (mix) C (by decide) with ⟨m,j,g⟩|⟨m,j,g⟩|⟨m,j⟩
   ·linarith only[A,B,J,U,E,G,I,n,uk,x,s,d,C,D]
   ·linarith only[A,B,J,U,E,G,n,uk,x,s,d,C,D,j]
   ·linarith only[A,B,J,U,E,G,I,n,uk,x,s,d,D,m]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,U,K,S,g,W,m,o,f,j,d,N,x⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have E:=h.q.hi
  have J:=h.q.hL
  have O:=h.cz
  have P:=h.bi
  have V:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨D,F⟩|⟨D,F,R⟩
   ·linarith only[A,J,E,P,h.so,O,h.pay.pole.1,K,W,N,Q,M,gr,her,C]
   ·linarith only[A,J,E,P,h.so,O,U,K,N,Q,M,gr,her,C,D]
  ·obtain ⟨D,F,R⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,J,E,P,h.so,O,U,K,N,Q,M,gr,her,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨D,F,R⟩|⟨D,F⟩
   ·linarith only[A,E,P,h.so,O,U,K,N,Q,M,gr,her,B,I,F]
   ·linarith only[A,J,V,E,P,O,K,S,N,M,hw,gr,her,I,D]
  ·obtain ⟨D,F⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,J,V,E,P,O,K,S,N,M,hw,gr,her,B,I]
  ·obtain ⟨D,F⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,J,V,E,P,O,K,S,N,M,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P N hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,x,d,U,W,V,s,o,m,Q,S,ay,f,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hi
  have C:=h.pay.pole.1
  have F:=h.q.he.1
  have I:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have j:=h.bi
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with D|D
    ·linarith only[A,I,F,B,h.b0,J,K,C,V,Q,S,P,N,hs,wx0,wx1,lh,D]
    ·linarith only[A,I,n,B,j,J,K,U,W,P,N,hk,wx0,wx1,lh,D]
   ·rcases nu with D|D
    ·linarith only[A,I,F,B,h.b0,J,K,C,V,Q,S,P,N,hs,wx0,wx1,wx3,D]
    ·linarith only[A,I,n,B,j,J,K,U,W,P,N,hk,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[A,I,F,B,h.b0,J,K,C,V,Q,S,P,N,hs,wx0,wx1,wx3,D]
    ·linarith only[A,I,n,B,j,J,K,U,W,P,N,hk,wx0,wx1,wx3,D]
   ·have lz:=(logs rfl E).2 wx0
    linarith only[A,I,F,B,h.q.hr,h.q.hK,j,J,K,C,m,N,E,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with O|O
   ·rcases ubS h.q.hp (by decide) (76) with D|D
    ·linarith only[A,F,B,h.q.hr,h.q.hs,J,K,U,o,Q,S,f,N,hk,lmu,E,y71,O]
    ·linarith only[A,F,B,j,J,K,U,V,Q,S,f,N,hk,hL,lmu,y71,O,D]
   ·linarith only[A,B,h.q.hK,j,J,K,C,s,m,f,N,hk,lmu,E,y71,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,U,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=high.eq
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have K:=h.q.hc
  have M:=h.q.hL
  have O:=h.cz
  have Q:=h.so
  have R:=h.b0
  have S:=h.q.hi
  have o:=high.w2
  have l:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,J,N,s⟩|⟨C,J,N⟩|⟨C,J,N⟩|⟨C,J⟩|⟨C,J,N,s⟩|⟨C,J,N⟩|⟨C,J,N,_⟩|⟨C,J⟩
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,m,YD⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,R,Q,d,hw,E,C]
   ·obtain ⟨W,V,m⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,h.q.hv.2,h.q.ha,R,Q,d,hw,E,C]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,m⟩:=uqj (extra) C (by decide)
    linarith only[A,K,I,R,Q,O,B,U,yn,ya,d,f,hw,E,C,N,lz]
   ·obtain ⟨W,V⟩:=uqk (extra) C (by decide)
    linarith only[A,K,M,F,S,R,Q,O,B,un,U,d,f,E,C,J]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,m,YD⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (25) with P|P
    ·linarith only[A,K,I,R,Q,O,B,U,yn,ya,d,f,E,C,s,lz,P]
    ·linarith only[A,K,F,S,l,Q,O,x,U,f,E,D,C,s,lz,P]
   ·obtain ⟨W,V,m⟩:=uqm (extra) C (by decide)
    rcases h.vCases with P|⟨P,g,YH,YG,YF,YC⟩
    ·rcases ubS h.q.hp (by decide) (22) with YB|YB
     ·rcases step53 i (0) with YA|YA
      ·linarith only[A,K,M,I,R,O,x,U,yn,ya,d,E,la,C,N,YB,YA]
      ·linarith only[A,K,M,I,R,Q,O,x,U,yn,ya,d,f,E,C,N,YA]
     ·linarith only[A,K,M,F,S,l,Q,O,x,U,E,D,C,N,P,YB]
    ·linarith only[A,K,M,S,R,Q,O,B,d,f,E,C,N,P,g,YC]
   ·have lz:=(logs rfl D).1 J
    obtain ⟨W,V,m,_⟩:=uiO (extra) C (by decide)
    linarith only[A,K,F,I,l,O,B,x,U,f,o,lm,D,C,N,lz]
   ·obtain ⟨W,V⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨P,g⟩|P
    ·simp only at g
     linarith only[A,K,M,F,I,l,O,B,x,U,f,o,lm,D,C,g]
    ·linarith only[A,K,M,F,l,O,B,x,U,f,E,o,lm,D,J,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,F,S,R,Q,O,B,un,U,f,E,lm,D,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 D with n|⟨n,YE,YI⟩|n
   ·linarith only[A,M,F,S,R,Q,O,B,un,U,cm,f,E,D,y,n]
   ·linarith only[A,F,S,l,Q,O,B,un,U,cm,f,lm,D,y,n,YE]
   ·linarith only[A,M,F,I,l,O,B,x,U,cm,f,o,lm,D,y,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,F,R,l,O,B,x,U,f,E,o,la,D,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6073 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6073 z:=by
 have h:=pay ⟨39303910,27287617,-120514387,24075133,42190332,-66265325,-3212032,0,29823117,140782156,0,19489119,-35935934,5865740,5971686,0,11771⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1231k0⟩
 dsimp only [F6073,holds,coords,R6073,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa295k1:MixRules62 .psi 256 ⟨34797222,34797222,-25495781,7415074,13015001,-20429935,-4893936,0,470727,19158777,144976,4060501,-6940322,21239,681892,0,468096⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.q.hL
  have G:=h.limit
  have J:=h.q.he.1
  have M:=h.cz
  have O:=h.pay.pos
  have P:=h.q.he.2
  have n:=h.q.hr
  have YB:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,N,K,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,F,YD,m⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩
  ·rcases uqn (mix) E (by decide) with ⟨d,Q,YA,YC⟩|⟨d,Q,YA,YC,YE⟩
   ·rcases h.ucJ with ⟨R,j⟩|⟨R,j⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩
    ·linarith only[C,B,A,M,O,re,N,K,l,E,F,m,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[C,B,A,M,O,f,V,N,K,kz,E,F,m]
     ·linarith only[C,B,A,M,O,G,f,V,ya,N,K,E,F,m,S]
    ·linarith only[C,P,B,M,O,V,ez,K,E,F,m,R,j,x]
    ·linarith only[C,P,B,M,O,V,ez,K,E,F,m,R,j,x]
    ·linarith only[C,P,B,M,O,V,ez,K,E,F,m,R,j,x]
    ·linarith only[C,P,B,A,M,V,K,E,F,m,R,j,x,g]
    ·linarith only[C,P,B,A,M,V,K,E,F,m,R,j,x,g]
   ·linarith only[C,B,A,O,YB,f,N,K,l,E,F,m,YC]
  ·rcases uhz (mix) E (by decide) with ⟨d,Q⟩|⟨d,Q,YA⟩
   ·rcases h.noGPay with R|⟨R,j⟩|R
    ·linarith only[J,A,h.q.hv.2,h.b0,h.so,az,hz.hw,E,R]
    ·linarith only[C,D,B,A,M,re,ur,K,az,hz.hw,E,F,R,j]
    ·rcases h.ucJ with ⟨S,U⟩|⟨S,U⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩
     ·linarith only[C,D,B,A,M,re,ur,K,az,hz.hw,E,F,S,U]
     ·linarith only[C,D,P,B,M,G,f,V,ez,N,E,F,R,U]
     ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,W]
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[S,I]
      ·linarith only[U,I]
      ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,s]
      ·linarith only[C,D,J,B,A,M,f,V,N,K,E,F,W,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,I]
     ·linarith only[C,D,B,A,M,f,V,N,K,az,E,F,o,W]
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[S,I]
      ·linarith only[U,I]
      ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,s]
      ·linarith only[C,D,J,B,A,M,f,V,N,K,E,F,W,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,I]
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[S,I]
      ·linarith only[U,I]
      ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,I]
      ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,s]
      ·linarith only[C,D,B,A,M,f,V,N,K,hz.hw,E,F,W,I]
      ·linarith only[C,D,J,B,A,M,G,f,V,N,K,E,F,I]
      ·linarith only[C,D,B,A,n,M,G,f,V,ue,K,E,F,I]
   ·rcases h.noGPay with R|⟨R,j⟩|R
    ·linarith only[J,A,h.q.hv.2,h.b0,h.so,az,hz.hw,E,R]
    ·linarith only[C,D,B,A,re,ur,K,az,hz.hw,E,F,Q,R,j]
    ·rcases h.ucJ with ⟨S,U⟩|⟨S,U⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩
     ·linarith only[C,D,B,A,re,ur,K,az,hz.hw,E,F,Q,S,U]
     ·linarith only[C,D,P,B,G,f,V,ez,N,E,F,Q,R,U]
     ·linarith only[C,D,B,A,n,G,f,V,ue,K,E,F,Q,W]
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[S,I]
      ·linarith only[U,I]
      ·linarith only[C,D,B,A,n,G,f,V,ue,K,E,F,Q,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,s]
      ·linarith only[C,D,J,B,A,f,V,N,K,E,F,Q,W,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,I]
     ·linarith only[C,D,B,A,f,V,N,K,az,E,F,Q,o,W]
     ·rcases h.zero67 with I|I|I|⟨I,s⟩|I|I|I
      ·linarith only[S,I]
      ·linarith only[U,I]
      ·linarith only[C,D,B,A,n,G,f,V,ue,K,E,F,Q,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,s]
      ·linarith only[C,D,J,B,A,f,V,N,K,E,F,Q,W,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,I]
      ·linarith only[C,D,J,B,A,G,f,V,N,K,E,F,Q,I]
     ·linarith only[C,D,P,B,A,G,f,V,N,K,E,F,Q,W]
  ·obtain ⟨d,Q⟩:=ugc (mix) E (by decide)
   linarith only[C,D,B,A,M,YB,re,ur,rb,N,K,E,F]
  ·obtain ⟨d,Q⟩:=ugT (mix) E (by decide)
   linarith only[C,D,B,A,M,YB,re,ur,rb,N,K,E,F]
  ·rcases uqo (mix) E (by decide) with ⟨d,Q,YA⟩|⟨d,Q,YA⟩|⟨d,Q⟩
   ·linarith only[C,D,P,B,h.b0,h.so,M,O,V,uk,ez,l,E,F]
   ·linarith only[C,D,P,B,h.b0,h.so,O,V,uk,ez,l,E,F,Q]
   ·linarith only[C,D,P,B,h.b0,h.so,M,O,V,uk,ez,l,F,d]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R g hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,S,f,U,d,l,ue,j,m,ay,Q,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.pay.pos
  have M:=h.cz
  have n:=h.so
  have o:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,P⟩|⟨B,D,P⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨N,O⟩|⟨N,O,W⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with V|V
     ·linarith only[I,C,E,F,h.q.hK,M,S,f,Q,R,lf,D,K,V]
     ·linarith only[I,C,E,F,M,A,h.pay.floor,x,U,d,Q,R,D,K,V]
    ·linarith only[I,C,E,s,o,n,M,J,A,U,j,m,Q,R,B,D,K]
   ·rcases hf with K|K
    ·linarith only[I,C,E,F,o,n,M,J,S,f,Q,R,D,N,K]
    ·linarith only[I,C,E,s,o,n,M,J,A,U,j,m,Q,R,B,D,K]
  ·obtain ⟨N,O,W⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with K|K
   ·linarith only[I,C,E,F,o,n,M,J,S,f,Q,R,B,D,K]
   ·linarith only[I,C,E,s,o,n,M,J,A,U,j,m,Q,R,B,D,K]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨N,O,W⟩|⟨N,O⟩
   ·linarith only[E,F,o,n,M,J,S,f,Q,g,gr,her,B,P,O]
   ·linarith only[I,C,E,F,M,A,h.pay.floor,S,U,Q,hw,gr,her,P,N]
  ·obtain ⟨N,O⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[I,C,E,F,M,A,h.pay.floor,S,U,Q,hw,gr,her,B,P]
  ·obtain ⟨N,O⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[I,C,E,F,M,A,h.pay.floor,S,U,Q,hw,gr,her,B,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,l,um,U,m,f,x,s,n,V,W,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.b0
  have O:=h.q.hv.2
  have P:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[F,D,C,P,N,J,K,A,B,f,V,W,Q,hs,hL,wx0,wx1,E]
    ·linarith only[F,D,C,O,N,J,K,A,U,m,Q,hs,hL,wx0,wx1,E]
   ·rcases nu with E|E
    ·linarith only[F,D,C,P,N,J,K,A,B,f,V,W,Q,hs,wx0,wx1,wx3,E]
    ·linarith only[F,D,C,O,N,J,K,A,U,m,Q,hs,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[F,D,C,P,N,J,K,A,B,f,V,W,Q,hs,wx0,wx1,wx3,E]
    ·linarith only[F,D,C,O,N,J,K,A,U,m,Q,hs,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[F,C,h.q.hs,N,J,K,A,B,d,f,V,W,hs,rv,lmu,I,wx2,E]
    ·rcases uca nuq with j|⟨j,g⟩
     ·linarith only[F,D,C,O,N,J,K,A,U,m,hs,I,wx0,wx2,E,j]
     ·linarith only[F,C,N,J,K,A,B,U,x,n,hs,rv,I,wx0,wx2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[D,C,P,N,J,K,A,B,f,V,W,o,hs,hL,lmu,I,y71,S]
   ·linarith only[C,N,J,K,A,B,U,s,n,o,hs,rv,lmu,I,y71,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.hL
  have J:=h.cz
  have K:=h.pay.pos
  have M:=h.q.hv.1
  have P:=high.w2
  have Q:=h.q.he.1
  have S:=h.q.he.2
  have V:=h.b0
  have f:=h.pay.pole.1
  have YB:=h.so
  have YF:=h.q.hv.2
  have YK:=h.q.ha
  have YO:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,s⟩|⟨D,s⟩|⟨D,s⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,N,R,YJ⟩|⟨C,N,R⟩|⟨C,N,R⟩|⟨C,N⟩|⟨C,N,R,YJ⟩|⟨C,N,R⟩|⟨C,N,R,_⟩|⟨C,N⟩
   ·obtain ⟨m,x,YA,YD⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[M,YF,YK,V,YB,hg,hw,A,C]
   ·obtain ⟨m,x,YA⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[M,YF,YK,V,YB,hg,hw,A,C]
   ·obtain ⟨m,x,YA⟩:=uqj (extra) C (by decide)
    linarith only[E,M,V,YB,J,K,j,av,hg,l,hw,A,la,C,N,R]
   ·obtain ⟨m,x⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (115) with O|O
    ·rcases step53 e (0) with I|I
     ·linarith only[M,YK,V,YB,hg,l,A,C,O,I]
     ·rcases ubS h.q.hp (by decide) (114) with U|U
      ·linarith only[S,M,YF,YK,V,YB,hg,A,C,U]
      ·linarith only[E,F,B,V,J,K,un,j,av,hg,A,la,C,N,I,U]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·linarith only[E,F,Q,B,J,K,j,av,ay,l,A,D,C,N,O,I]
     ·linarith only[E,F,Q,B,V,YB,J,K,j,av,l,A,D,C,N,O]
   ·obtain ⟨m,x,YA,YD⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (102) with O|O
    ·linarith only[E,B,M,V,J,K,f,av,yn,ya,hg,A,la,C,N,YJ,O]
    ·linarith only[E,Q,B,V,YB,J,K,j,av,l,A,D,C,N,YJ,O]
   ·obtain ⟨m,x,YA⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with O|O
    ·rcases step53 i (0) with I|I
     ·linarith only[S,M,YK,V,hg,A,la,C,O,I]
     ·linarith only[E,F,S,M,V,YB,J,K,j,av,yn,ya,hg,A,C,R,I]
    ·rcases h.ueM high with ⟨I,W⟩|I|⟨I,W,g,n⟩|⟨I,W,g,n⟩
     ·linarith only[E,F,Q,B,V,YB,J,K,av,l,A,D,C,R,O,I]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[E,F,Q,B,J,K,j,av,l,A,D,C,R,O,I]
      ·linarith only[ya,I,U]
     ·rcases ubS h.q.hp (by decide) (90) with U|U
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
       ·linarith only[ay,W,YG]
       ·linarith only[E,F,S,B,V,YB,J,K,j,ya,hg,A,C,R,O,I,YG]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YG|YG
       ·linarith only[E,F,Q,B,J,K,j,ay,l,A,D,C,R,I,U,YG]
       ·linarith only[E,F,B,M,V,YB,J,K,j,l,D,C,R,I,U]
     ·linarith only[E,F,S,B,M,V,YB,J,h.pay.floor,j,hg,A,C,R,I,g]
   ·obtain ⟨m,x,YA,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨O,o⟩|⟨O,o,YC,YE⟩|⟨O,o,YC,YE⟩|⟨O,o,YC,YE,YR⟩|⟨O,o,YC,YE,YR⟩
    ·linarith only[E,B,J,uv,av,l,A,P,lm,D,C,N,R,O,o]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[E,J,un,j,av,A,P,lm,D,C,N,R,YC,YE,I]
     ·rcases h.ueM high with ⟨U,YI⟩|U|⟨U,YI,YL,YH⟩|⟨U,YI,YL,YH⟩
      ·linarith only[O,U]
      ·linarith only[E,Q,B,J,j,l,A,D,C,N,R,O,YE,I,U]
      ·linarith only[E,B,J,j,l,A,D,C,N,R,O,o,YC,I,YH]
      ·linarith only[E,B,J,j,l,A,D,C,N,R,O,o,YC,I,YH]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·rcases h.vCases with U|⟨U,YI,YL,YH,YQ,YP⟩
      ·linarith only[E,B,J,j,yn,ya,A,lm,D,C,N,R,O,YE,I,U]
      ·linarith only[S,hg,A,P,YC,I,U]
     ·rcases h.vCases with U|⟨U,YI,YL,YH,YQ,YP⟩
      ·linarith only[E,B,J,j,A,YO,D,C,N,R,O,o,YE,I,U]
      ·linarith only[B,A,P,D,YC,I,U,YI]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[M,YF,hg,l,A,lm,o,I]
     ·linarith only[E,B,J,j,l,A,lm,D,C,N,R,O,YC,YE,I]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·linarith only[M,YF,hg,l,A,lm,o,I]
     ·linarith only[E,B,J,j,l,A,lm,D,C,N,R,O,YC,YE,I]
   ·obtain ⟨m,x⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨O,o⟩|O
    ·simp only at o
     rcases h.ubv high with ⟨I,W⟩|⟨I,W,g,n⟩|⟨I,W,g,n⟩|⟨I,W,g,n,YM⟩|⟨I,W,g,n,YM⟩
     ·linarith only[E,F,B,J,uv,av,l,A,P,lm,D,C,o,I,W]
     ·linarith only[E,F,B,M,J,j,A,P,lm,D,C,o,I,W,n]
     ·linarith only[E,F,S,B,J,j,A,P,YO,lm,D,C,o,I,n]
     ·linarith only[E,F,B,J,j,l,A,lm,D,C,o,I,W,g,n]
     ·linarith only[E,F,B,J,j,l,A,lm,D,C,o,I,W,g,n]
    ·rcases h.ubv high with ⟨I,W⟩|⟨I,W,g,n⟩|⟨I,W,g,n⟩|⟨I,W,g,n,YM⟩|⟨I,W,g,n,YM⟩
     ·linarith only[E,F,B,J,uv,av,l,A,P,lm,D,N,O,I,W]
     ·linarith only[E,F,B,M,J,j,A,P,lm,D,N,O,I,W,n]
     ·linarith only[E,F,S,B,J,j,A,P,YO,lm,D,N,O,I,n]
     ·linarith only[E,F,B,J,j,l,A,lm,D,N,O,I,W,g,n]
     ·linarith only[E,F,B,J,j,l,A,lm,D,N,O,I,W,g,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 D with d|⟨d,YN⟩|d
   ·linarith only[F,Q,B,M,V,J,K,f,j,av,A,la,D,s,y,d]
   ·linarith only[Q,B,M,V,J,K,f,j,av,A,la,D,s,y,d,YN]
   ·rcases h.ubv high with ⟨m,x⟩|⟨m,x,YA,YD⟩|⟨m,x,YA,YD⟩|⟨m,x,YA,YD,YS⟩|⟨m,x,YA,YD,YS⟩
    ·linarith only[F,B,J,uv,av,l,A,P,lm,D,s,y,d,m,x]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[F,S,M,J,j,yn,ya,A,P,D,s,y,d,m,YD,O]
     ·linarith only[F,B,J,j,l,A,D,s,y,d,m,x,YA,YD,O]
    ·linarith only[F,S,B,J,j,A,P,YO,lm,D,s,y,d,m,YD]
    ·linarith only[F,B,J,j,l,A,lm,D,s,y,d,m,x,YA,YD]
    ·linarith only[F,B,J,j,l,A,lm,D,s,y,d,m,x,YA,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 D with d|⟨d,YN,YT⟩|d
   ·linarith only[F,Q,B,M,V,J,K,f,j,av,cm,A,la,D,y,d]
   ·linarith only[Q,B,V,J,K,f,j,av,cm,P,lm,la,D,y,d,YN]
   ·linarith only[F,Q,B,J,f,h.pay.floor,j,av,cm,A,P,lm,D,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[F,Q,B,M,V,YB,J,K,j,av,A,P,la,D,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6087 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6087 z:=by
 have h:=pay ⟨34797222,34797222,-25495781,7415074,13015001,-20429935,-4893936,0,470727,19158777,144976,4060501,-6940322,21239,681892,0,468096⟩ (0) ⟨by decide,by decide,by decide,cast76xa295k1⟩
 dsimp only [F6087,holds,coords,R6087,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t223k135:uAos .skip 128 ⟨4000000500,4000000500,-3999999980,1180547984,2086118146,-1528660475,-855282028,0,1377899290,4000000010,59400244,615418028,-1117269263,303057087,165670940,0,0⟩ 0 151528542:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,Q,uv,av,uk,ur,ue,yn,s,ay,cm,g⟩:=h.basics
  have B:=h.pay.pos
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.cz
  have K:=h.q.hi
  have R:=h.so
  have S:=h.b0
  have V:=h.q.hv.1
  have W:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,U,I,m,o,j,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,F,YA,l⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩
  ·have N:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩
   ·linarith only[C,D,K,S,R,E,B,x,ue,I,A,F,N,G]
   ·rcases ubS h.q.hp (by decide) (0) with O|O
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[C,K,h.q.hr,S,R,E,B,re,x,Q,U,I,F,N]
     ·linarith only[C,K,V,E,B,h.limit,Q,s,I,A,F,N,G,O,f]
    ·linarith only[C,D,K,S,R,E,B,Q,I,A,F,N,G,O]
   ·linarith only[C,K,S,R,E,B,Q,I,m,A,F,N,G,J,M]
   ·rcases ubS h.q.hp (by decide) (0) with O|O
    ·linarith only[h.q.he.2,A,J,M,O]
    ·linarith only[C,D,K,S,R,E,B,Q,I,m,F,N,G,O]
   ·linarith only[C,D,K,S,R,E,B,Q,I,A,F,N,G,J,M]
   ·linarith only[C,S,R,E,B,Q,I,j,A,F,N,G,J,M,P]
   ·linarith only[C,S,R,E,B,Q,I,j,A,F,N,G,J,M,P]
  ·have N:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with G|⟨G,J⟩|G
   ·linarith only[D,V,h.q.hv.2,S,R,j,hz.hw,A,G]
   ·linarith only[C,W,D,h.q.hv.2,h.q.hr,E,h.pay.floor,U,I,j,hz.hw,A,N,J]
   ·linarith only[C,W,D,h.q.hr,E,Q,av,yn,s,n,I,hz.hw,A,N,G]
  ·have N:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,D,V,E,d,Q,g,n,U,I,A,N]
  ·have N:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,D,V,E,d,Q,g,n,U,I,A,N]
  ·have N:-256≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,W,h.q.he.2,K,E,B,h.pay.pole.1,Q,uk,m,o,A,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 I O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,f,j,M,Q,R,m,W,n,U,V,x,N,s⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hL
  have E:=h.pay.pos
  have F:=h.q.he.1
  have S:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  have K:-256≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩
  ·linarith only[D,F,C,h.b0,h.so,S,E,M,Q,N,I,O,gr,A,K]
  ·rcases hf with J|J
   ·linarith only[D,F,C,h.b0,h.so,S,E,M,Q,N,I,O,A,K,J]
   ·linarith only[D,F,C,h.q.hv.1,h.b0,h.so,S,E,M,R,U,V,N,I,A,K,J]
  ·linarith only[D,F,C,h.b0,S,E,M,Q,N,I,O,ef,gr,A,K]
  ·linarith only[D,C,h.q.hv.2,S,h.pay.pole.1,h.pay.floor,M,R,N,I,O,hw,her,A,K]
  ·linarith only[D,C,h.q.hv.2,S,h.pay.pole.1,h.pay.floor,M,R,N,I,O,hw,her,A,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,o,m,l,n,uk,x,ue,f,j,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have K:=h.q.hc
  have P:=h.so
  have Q:=h.cz
  have R:=h.b0
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 J
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨F,O⟩,N⟩|⟨⟨F,O,W,s⟩,N⟩|⟨⟨F,O,W,s⟩,N⟩|⟨⟨F,O,W⟩,N⟩
   ·rcases nu with I|I
    ·rcases ubS h.q.hp (by decide) (68) with V|V
     ·linarith only[K,B,E,g,R,P,Q,A,C,n,f,j,S,hs,hL,F,N,I]
     ·linarith only[K,B,E,R,P,Q,A,m,l,U,hs,hL,J,N,V]
    ·linarith only[K,B,E,R,P,Q,A,o,m,S,U,hs,hL,F,N,I]
   ·rcases nu with I|I
    ·linarith only[K,B,E,g,R,P,Q,A,C,n,f,j,S,hs,F,O,N,I]
    ·linarith only[K,B,E,R,P,Q,A,o,m,S,U,hs,F,O,N,I]
   ·rcases nu with I|I
    ·linarith only[K,B,E,g,R,P,Q,A,C,n,f,j,S,hs,F,O,N,I]
    ·linarith only[K,B,E,R,P,Q,A,o,m,S,U,hs,F,O,N,I]
   ·linarith only[K,B,E,R,P,Q,A,C,un,x,U,hs,J,F,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=rest3 (by omega)
   norm_num[urn,urj] at N
   rcases nu with F|F
   ·linarith only[B,E,h.q.hs,R,P,Q,A,C,n,f,j,d,hs,rv,lmu,J,N,F]
   ·linarith only[B,E,h.q.hr,R,P,Q,A,C,x,d,hs,rv,lmu,J,N,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.pay.pos
  have K:=h.cz
  have M:=h.q.hv.1
  have P:=h.q.hL
  have Q:=high.w2
  have W:=h.b0
  have YB:=h.so
  have YD:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   rcases one with ⟨C,N,l,YE⟩|⟨C,N,l⟩|⟨C,N,l⟩|⟨C,N⟩|⟨C,N,l,YE⟩|⟨C,N,l⟩|⟨C,N,l,_⟩|⟨C,N⟩
   ·have S:-256≤yJ:=by clear * - jm C;omega
    linarith only[M,h.q.hv.2,h.q.ha,W,YB,hg,hw,A,C]
   ·have S:-256≤yJ:=by clear * - jm C;omega
    linarith only[M,h.q.hv.2,h.q.ha,W,YB,hg,hw,A,C]
   ·have S:-256≤yJ:=by clear * - jm C;omega
    linarith only[D,M,W,YB,K,J,m,d,hg,n,hw,A,la,C,N,S]
   ·have S:-256≤yJ:=by clear * - jm C;omega
    linarith only[D,P,B,M,W,K,J,E,m,d,hg,n,A,la,C,S]
   ·have S:-128≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (51) with O|O
    ·linarith only[D,M,W,K,J,E,d,yn,ya,hg,n,A,la,C,N,S,O]
    ·linarith only[D,B,I,W,YB,K,J,m,d,n,A,F,C,N,S,O]
   ·have S:128≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (44) with O|O
    ·linarith only[D,P,M,W,K,J,E,un,d,hg,n,A,la,C,S,O]
    ·rcases step53 k (83) with R|R
     ·linarith only[D,P,M,W,YB,K,J,m,d,n,A,F,C,S,O,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with s|s
      ·linarith only[D,P,I,W,YB,K,J,m,d,n,A,F,C,S,O,R]
      ·linarith only[D,P,B,I,W,YB,K,J,m,uv,ya,hg,A,C,S,R,s]
   ·have S:-256≤yJ:=by clear * - jm C;omega
    rcases h.ubv high with ⟨O,V⟩|⟨O,V,YA,x⟩|⟨O,V,YA,x⟩|⟨O,V,YA,x,YG⟩|⟨O,V,YA,x,YG⟩
    ·linarith only[D,B,I,K,h.pay.floor,d,n,A,Q,lm,F,C,N,S,V]
    ·rcases h.ueM high with ⟨R,U⟩|R|⟨R,U,g,f⟩|⟨R,U,g,f⟩
     ·linarith only[O,R]
     ·linarith only[D,B,I,M,K,m,A,Q,F,C,N,S,O,V,x]
     ·linarith only[D,I,K,m,n,A,F,C,N,S,O,V,YA,U,f]
     ·linarith only[D,I,K,m,n,A,F,C,N,S,O,V,YA,U,f]
    ·rcases h.ueM high with ⟨R,U⟩|R|⟨R,U,g,f⟩|⟨R,U,g,f⟩
     ·linarith only[O,R]
     ·linarith only[D,I,K,m,A,Q,lm,F,C,N,S,O,V,x,R]
     ·linarith only[D,I,K,m,n,A,F,C,N,S,O,V,U,g,f]
     ·rcases ubS h.q.hp (by decide) (52) with s|s
      ·linarith only[D,I,K,m,n,Q,YD,lm,F,C,N,S,O,V,f]
      ·linarith only[D,I,K,h.pay.floor,m,n,A,YD,F,C,N,S,O,V,s]
    ·linarith only[D,B,I,K,m,n,A,lm,F,C,N,S,O,V,x]
    ·rcases ubS h.q.hp (by decide) (43) with R|R
     ·linarith only[D,M,K,m,n,A,lm,F,C,N,S,O,V,x,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with s|s
      ·linarith only[D,B,I,K,m,ay,n,A,F,C,N,S,O,x,R,s]
      ·linarith only[D,B,I,K,m,ya,n,A,YD,F,C,N,S,O,x,s]
   ·have S:-256≤yJ:=by clear * - jm C;omega
    rcases se F C with ⟨O,V⟩|O
    ·simp only at V
     linarith only[D,P,B,K,E,h.pay.floor,m,d,n,A,Q,lm,F,C,S]
    ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,g,f⟩|⟨R,U,g,f⟩|⟨R,U,g,f,YF⟩|⟨R,U,g,f,YF⟩
     ·linarith only[D,P,B,I,K,h.pay.floor,d,n,A,Q,lm,F,O,S,U]
     ·linarith only[D,P,B,I,M,K,m,A,Q,F,O,S,R,U,f]
     ·linarith only[D,P,I,K,m,n,Q,YD,lm,F,O,S,R,U,f]
     ·linarith only[D,P,B,I,K,m,n,A,lm,F,O,S,R,U,f]
     ·linarith only[D,P,B,I,K,m,n,A,lm,F,O,S,R,U,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   rcases hb2 F with j|⟨j,YC⟩|j
   ·linarith only[P,B,M,W,K,J,E,m,d,n,A,la,F,o,S,j]
   ·linarith only[B,M,W,K,J,E,m,d,n,A,la,F,o,S,j,YC]
   ·linarith only[P,B,K,E,h.pay.floor,m,d,n,A,Q,lm,F,o,S,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   rcases hb3 F with j|⟨j,YC,YH⟩|j
   ·linarith only[P,B,M,W,K,J,E,m,d,cm,n,A,la,F,S,j]
   ·linarith only[B,I,W,K,J,E,m,d,cm,Q,lm,la,F,S,j,YC]
   ·linarith only[P,B,K,E,h.pay.floor,m,d,cm,n,A,Q,lm,F,S,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   rcases ubV hb0 (by decide) (26) with j|j
   ·linarith only[P,B,I,W,K,J,E,m,d,A,Q,lm,la,o,S,j]
   ·linarith only[P,B,I,W,YB,K,J,E,m,d,cm,A,Q,lm,S,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6101 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E → 0≤T0 128 z d+C*z.mix+E*J):F6101 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1180547984,2086118146,-1528660475,-855282028,0,1377899290,4000000010,59400244,615418028,-1117269263,303057087,165670940,0,0⟩ (0) (151528542) ⟨by decide,by decide,by decide,jet76t223k135⟩
 dsimp only [F6101,holds,coords,R6101,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (151528542:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76e354k2:JRulesB72 .e .psi 512 ⟨100000500,97895237,-98699711,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ 0 990211:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.cz
  have J:=h.bi
  have K:=h.limit
  have M:=h.pay.pos
  have O:=h.q.he.1
  have P:=h.q.he.2
  have n:=h.q.hr
  have s:=h.pay.pole.1
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,R,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨C,E,YI,j⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·have U:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨YB,YA,YE,YG⟩|⟨YB,YA,YE,YG,YP⟩
   ·rcases h.vCases with S|⟨S,YD,YO,YN,YM,YL⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·rcases h.ucJ with ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩
      ·linarith only[A,B,D,G,h.q.hs,J,I,M,re,V,R,C,E,j,U,N]
      ·linarith only[A,B,D,h.q.hs,J,I,M,re,m,R,C,E,j,U,S,N]
      ·linarith only[A,B,P,D,J,I,M,m,ay,C,E,j,U,S,Q,N,o,l]
      ·linarith only[A,B,P,D,J,I,M,m,ay,C,E,j,U,S,Q,N,o,l]
      ·linarith only[A,B,P,D,J,I,M,m,ay,C,E,j,U,S,Q,N,o,l]
      ·linarith only[A,B,D,J,I,m,ay,ez,C,E,j,U,S,Q,N,o,l,YC]
      ·linarith only[A,B,P,D,J,I,m,ay,C,E,j,U,S,Q,N,o,l,YC]
     ·rcases step53 e (0) with N|N
      ·linarith only[A,B,D,h.b0,h.so,I,M,K,m,uk,ya,C,E,j,U,S,Q,N]
      ·linarith only[A,B,D,J,I,M,s,ue,ez,R,C,E,j,U,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[A,B,D,J,I,M,s,un,ez,V,kz,C,E,j,U,S]
     ·linarith only[A,ya,YD,Q]
   ·linarith only[A,B,D,G,J,h.so,M,s,un,V,R,C,E,j,YG,U]
  ·have U:-1024≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨YB,YA⟩|⟨YB,YA,YE⟩
   ·rcases h.noGPay with S|⟨S,YD⟩|S
    ·linarith only[A,O,G,x,h.b0,h.so,az,hz.hw,C,S]
    ·linarith only[A,B,F,x,J,I,h.pay.floor,re,ez,V,R,az,hz.hw,C,E,U,YD]
    ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩
     ·linarith only[A,B,F,x,J,I,re,ez,V,R,az,hz.hw,C,E,U,S,f]
     ·linarith only[A,B,F,P,D,J,I,K,un,m,ez,V,C,E,U,S,f]
     ·linarith only[A,B,F,O,D,G,n,J,I,K,m,R,C,E,U,Q,W]
     ·linarith only[A,B,F,P,D,G,J,I,K,un,m,V,R,C,E,U,W]
     ·linarith only[A,B,F,O,D,G,J,I,un,m,V,R,C,E,U,g,W]
     ·rcases h.vCases with N|⟨N,o,l,YC,YK,YJ⟩
      ·rcases h.zero67 with d|d|d|⟨d,YH⟩|d|d|d
       ·linarith only[A,Q,d]
       ·linarith only[A,f,d]
       ·linarith only[A,B,F,O,G,n,J,I,K,un,m,ue,R,C,E,U,d]
       ·linarith only[A,B,F,D,n,J,I,K,un,m,ue,R,C,E,U,N,YH]
       ·linarith only[A,B,F,O,D,G,n,J,I,m,R,C,E,U,Q,W,d]
       ·linarith only[A,B,F,D,n,J,I,K,un,m,ue,R,C,E,U,N,d]
       ·linarith only[A,B,F,D,G,n,J,I,K,re,m,R,C,E,U,Q,d]
      ·linarith only[A,B,F,O,D,J,I,s,un,V,C,E,U,S,W,N,o]
     ·rcases h.zero67 with N|N|N|⟨N,o⟩|N|N|N
      ·linarith only[A,Q,N]
      ·linarith only[A,f,N]
      ·linarith only[A,B,F,O,D,G,J,I,K,un,m,V,R,C,E,U,N]
      ·linarith only[A,B,F,D,G,n,J,I,K,un,m,V,R,C,E,U,o]
      ·linarith only[A,B,F,O,D,G,n,J,I,m,R,C,E,U,Q,W,N]
      ·linarith only[A,B,F,D,G,n,J,I,K,un,m,V,R,C,E,U,N]
      ·linarith only[A,B,F,O,D,G,J,I,K,un,m,V,R,C,E,U,N]
   ·linarith only[A,B,F,G,J,re,m,rb,ez,V,R,hz.hw,C,E,YA,U]
  ·have U:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,YA⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with S|⟨S,YD⟩|S
   ·linarith only[A,O,G,x,h.b0,h.so,az,hz.hw,C,S]
   ·linarith only[A,B,F,x,J,I,h.pay.floor,re,ez,V,R,az,hz.hw,C,E,U,YD]
   ·rcases h.ucJ with ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩
    ·linarith only[A,B,F,x,J,I,re,ez,V,R,az,hz.hw,C,E,U,S,f]
    ·linarith only[A,B,F,P,D,J,I,K,un,m,ez,V,C,E,U,S,f]
    ·linarith only[A,B,F,O,D,G,n,J,I,K,m,R,C,E,U,Q,W]
    ·linarith only[A,B,F,P,D,G,J,I,K,un,m,V,R,C,E,U,W]
    ·linarith only[A,B,F,O,D,G,J,I,un,m,V,R,C,E,U,g,W]
    ·linarith only[A,B,F,P,D,J,I,K,un,m,ez,V,C,E,U,S,W]
    ·linarith only[A,B,F,P,D,J,I,K,un,m,ez,V,R,C,E,U,W]
  ·have U:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,YA⟩:=ugT (mix) C (by decide)
   linarith only[A,B,F,O,G,x,J,I,s,m,rb,V,R,C,E,U]
  ·have U:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨YB,YA,YE⟩|⟨YB,YA,YE⟩|⟨YB,YA⟩
   ·rcases ubS h.q.hp (by decide) (63) with S|S
    ·linarith only[A,G,ez,YF,C,S]
    ·linarith only[A,B,F,D,J,h.so,I,M,m,uv,ez,kz,E,YB,U,S]
   ·linarith only[A,B,F,P,D,h.b0,h.so,M,m,uk,ez,YF,C,E,YA,U]
   ·linarith only[A,B,F,P,D,h.b0,h.so,I,M,m,uk,ez,YF,E,YB,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,g,V,uk,ur,ue,o,s,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hL
  have M:=h.cz
  have W:=h.b0
  have f:=h.q.hv.1
  have n:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,O⟩|⟨N,O,d⟩
   ·rcases hf with K|K
    ·linarith only[A,J,I,h.bi,M,B,h.pay.floor,l,V,uk,o,s,S,Q,U,lf,F,R,K]
    ·linarith only[A,J,D,I,f,W,n,M,E,B,V,o,s,S,Q,C,F,R,K]
   ·rcases hf with K|K
    ·linarith only[A,J,D,I,W,n,M,E,j,g,S,Q,U,F,N,R,K]
    ·linarith only[A,J,D,I,f,W,n,M,E,B,V,o,s,S,Q,C,F,R,K]
  ·obtain ⟨N,O,d⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,J,D,I,W,n,M,E,j,g,S,Q,U,C,F,R,K]
   ·rcases h.far1 Q more C with x|x
    ·rcases ubS h.q.hp (by decide) (281) with m|m
     ·linarith only[A,J,f,W,n,M,E,B,V,o,s,S,Q,U,C,F,R,K,m]
     ·linarith only[A,J,D,I,W,n,M,E,j,V,S,Q,U,C,F,R,K,m]
    ·linarith only[A,J,D,I,f,W,n,M,E,B,V,o,s,S,C,F,R,K,x]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,O,d⟩|⟨N,O⟩
   ·linarith only[A,D,I,W,M,E,j,g,S,Q,U,ef,gr,C,P,O,R]
   ·linarith only[A,J,D,I,h.bi,M,B,h.pay.floor,j,V,S,Q,U,hw,gr,P,N,R]
  ·obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,J,D,I,h.bi,M,B,h.pay.floor,j,V,S,Q,U,hw,gr,C,P,R]
  ·obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,J,D,I,h.bi,M,B,h.pay.floor,j,V,S,Q,U,hw,gr,C,F,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,x,n,uv,j,g,s,ue,o,m,ay,l,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have Q:=h.b0
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩
   ·rcases nu with K|K
    ·rcases ubS h.q.hp (by decide) (268) with S|S
     ·linarith only[A,J,V,Q,N,O,B,E,j,o,m,W,U,hs,hL,wx0,wx1,P,K,S]
     ·linarith only[A,J,C,F,Q,N,O,B,n,j,U,hs,hL,I,wx0,wx1,P,K,S]
    ·linarith only[A,J,C,F,Q,N,O,B,x,n,W,U,hs,hL,wx0,wx1,P,K]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,V,Q,N,O,B,E,j,o,m,W,hs,wx0,wx1,wx3,P,K]
    ·linarith only[A,J,C,F,Q,N,O,B,x,n,W,U,hs,wx0,wx1,wx3,P,K]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,V,Q,N,O,B,E,j,o,m,W,hs,wx0,wx1,wx3,P,K]
    ·linarith only[A,J,C,F,Q,N,O,B,x,n,W,U,hs,wx0,wx1,wx3,P,K]
   ·rcases nu with K|K
    ·linarith only[A,J,C,F,h.q.hs,N,O,B,E,j,g,s,hs,rv,lmu,I,wx2,P,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[A,J,C,F,Q,N,O,B,E,d,s,U,hs,I,wx0,wx2,P]
     ·linarith only[A,J,C,F,Q,N,O,B,h.limit,n,g,m,U,hs,I,wx0,wx2,P,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have P:=rest3 (by omega)
   norm_num[urn,eSpec] at P
   rcases nu with f|f
   ·linarith only[A,C,F,V,Q,N,O,B,E,j,o,m,l,hs,hL,lmu,I,y71,P,f]
   ·linarith only[A,C,F,Q,N,O,B,E,d,s,l,U,hs,lmu,I,y71,P,f]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have K:=h.cz
  have M:=h.q.hL
  have N:=h.pay.pos
  have P:=h.q.hi
  have Q:=high.w2
  have U:=h.pay.pole.1
  have V:=h.bi
  have s:=h.b0
  have g:=h.so
  have YE:=h.q.hv.2
  have YK:=h.q.he.2
  have YL:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YG⟩|⟨F,YG⟩|⟨F,YG⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,O,W,YF⟩|⟨C,O,W⟩|⟨C,O,W⟩|⟨C,O⟩|⟨C,O,W,YF⟩|⟨C,O,W⟩|⟨C,O,W,_⟩|⟨C,O⟩
   ·have j:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,YP⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,YE,YL,s,g,hg,hw,B,C]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,YE,YL,s,g,hg,hw,B,C]
   ·have j:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqj (extra) C (by decide)
    linarith only[A,D,I,s,g,K,N,U,av,yn,ya,hg,o,hw,B,C,O,W,j]
   ·have j:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (230) with S|S
    ·linarith only[A,D,M,I,s,g,K,N,U,av,yn,ya,hg,o,B,C,O,j,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[A,D,M,E,P,V,K,N,ut,av,ay,o,B,F,C,O,j,S,J]
     ·linarith only[A,D,M,E,P,s,g,K,N,ut,av,ya,hg,o,B,C,O,j,J]
   ·have j:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,YP⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (204) with S|S
    ·linarith only[A,D,I,s,g,K,N,U,av,yn,ya,hg,o,B,C,O,YF,j,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·rcases step53 k (307) with R|R
      ·linarith only[A,I,s,g,ay,o,B,F,C,S,J,R]
      ·linarith only[A,D,E,P,V,K,N,U,un,av,hg,o,B,C,O,YF,j,R]
     ·linarith only[A,D,E,P,s,g,K,N,ut,av,ya,hg,o,B,C,O,YF,j,J]
   ·have j:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with J|J
     ·linarith only[A,I,YL,s,g,hg,o,B,C,S,J]
     ·rcases h.vCases with R|⟨R,n,YB,x,YJ,YQ⟩
      ·rcases ubS h.q.hp (by decide) (178) with YA|YA
       ·linarith only[A,YK,I,YE,YL,s,g,hg,B,C,YA]
       ·linarith only[A,D,M,P,s,K,N,ut,av,hg,B,la,C,W,j,J,R,YA]
      ·linarith only[A,YK,hg,B,C,S,n,x]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[A,D,M,E,P,V,K,N,ut,av,ay,o,B,F,C,W,j,S,J]
     ·rcases step53 k (333) with R|R
      ·linarith only[A,D,M,I,s,g,K,N,um,ut,o,F,C,W,j,S,R]
      ·linarith only[A,D,M,E,P,V,K,N,ut,av,o,B,F,C,W,j,S,R]
   ·have j:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC,YI,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with S|⟨S,d,YS,YR,YO,YN⟩
    ·rcases h.ubv high with ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩
     ·linarith only[A,D,E,V,K,h.pay.floor,av,o,B,Q,lm,F,C,O,W,j,S,f]
     ·rcases ubS h.q.hp (by decide) (170) with R|R
      ·linarith only[A,D,I,V,K,ut,yn,ya,o,Q,lm,F,C,O,W,j,J,m,R]
      ·rcases step53 p (1679) with YA|YA
       ·linarith only[A,D,V,K,ut,o,B,F,C,O,W,j,S,J,f,m,R,YA]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YM|YM
        ·linarith only[A,D,E,P,V,K,ut,ay,B,F,C,O,W,j,S,J,R,YA,YM]
        ·linarith only[A,D,E,P,V,K,ut,ya,B,F,C,O,W,j,S,J,f,YA,YM]
     ·linarith only[A,D,P,V,K,ut,yn,ya,B,lm,F,C,O,W,j,S,J,f,m]
     ·linarith only[A,D,E,I,V,K,ut,o,B,lm,F,C,O,W,j,J,f,m]
     ·rcases ubS h.q.hp (by decide) (171) with R|R
      ·linarith only[A,D,I,V,K,ut,o,B,lm,F,C,O,W,j,J,f,m,R]
      ·linarith only[A,D,E,V,K,ut,o,B,high.w5,F,C,O,W,j,S,J,m,R]
    ·rcases h.ubv high with ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩
     ·linarith only[A,YO,J]
     ·linarith only[A,D,P,V,K,U,o,B,Q,F,C,O,W,j,S,d,YN,m]
     ·linarith only[A,YK,P,Q,S,d,l]
     ·linarith only[A,o,Q,S,d,f]
     ·linarith only[A,o,Q,S,d,f]
   ·have j:-2048≤yJ:=by clear * - jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨S,d⟩|S
    ·simp only at d
     rcases ubS h.q.hp (by decide) (170) with J|J
     ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x,YJ⟩|⟨R,n,YB,x,YJ⟩
      ·linarith only[A,D,M,V,K,h.pay.floor,av,yn,ya,o,B,Q,lm,F,C,d,j,J,n]
      ·linarith only[A,D,M,I,V,K,ut,yn,ya,o,Q,lm,F,C,d,j,J,R,x]
      ·linarith only[A,YK,YL,hg,B,Q,lm,J,n]
      ·linarith only[A,I,YE,hg,o,B,lm,J,n]
      ·linarith only[A,I,YE,hg,o,B,lm,J,n]
     ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x,YJ⟩|⟨R,n,YB,x,YJ⟩
      ·linarith only[A,D,M,E,P,V,K,h.pay.floor,av,o,B,lm,F,C,d,j,J,n]
      ·linarith only[A,D,M,E,P,V,K,ut,o,B,F,C,d,j,J,R,n,x]
      ·linarith only[A,D,M,P,V,K,ut,o,Q,high.w5,lm,F,C,d,j,R,n,x]
      ·linarith only[A,D,M,E,I,V,K,ut,o,B,lm,F,C,d,j,R,n,x]
      ·linarith only[A,D,M,E,I,V,K,ut,o,B,lm,F,C,d,j,R,n,x]
    ·rcases h.ubv high with ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩
     ·linarith only[A,D,M,E,P,V,K,h.pay.floor,av,o,B,Q,lm,F,O,S,j,f]
     ·linarith only[A,D,M,E,P,V,K,ut,yn,ya,B,Q,F,O,S,j,J,f,m]
     ·linarith only[A,D,M,P,V,K,ut,o,Q,high.w5,lm,F,O,S,j,J,f,m]
     ·linarith only[A,D,M,E,I,V,K,ut,o,B,lm,F,O,S,j,J,f,m]
     ·linarith only[A,D,M,E,I,V,K,ut,o,B,lm,F,O,S,j,J,f,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,M,E,P,s,g,K,N,U,un,av,B,Q,lm,F,YG,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,M,E,P,s,g,K,N,U,un,av,cm,B,Q,lm,F,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,M,E,P,s,g,K,N,U,un,av,o,Q,lm,F,YG,y,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6109 (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6109 z:=by
 have h:=pay ⟨100000500,97895237,-98699711,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ (0) (990211) ⟨by decide,by decide,by decide,jet76e354k2⟩
 dsimp only [F6109,holds,coords,R6109,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3960844:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z1180k5:JRulesB72 .z .skip 512 ⟨318750500,159375500,-249999980,58005069,66995046,-124999975,-6808569,0,46070762,443600177,0,30093208,-66449510,4000000002,9554580,1338578,567380⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,m,um,W,uv,av,g,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hc
  have F:=h.pay.pole.1
  have M:=h.cz
  have N:=h.bi
  have R:=h.q.he.2
  have S:=h.q.he.1
  have f:=h.q.hX
  have j:=h.q.hL
  have s:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,U,O,x,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,K,J⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases h.vCases with G|⟨G,o,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨I,P⟩|⟨I,P⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩
    ·linarith only[A,E,D,h.q.hs,N,M,m,U,O,B,C,K,J,G,I]
    ·linarith only[A,E,D,h.q.hs,N,M,l,W,O,B,C,K,J,G,I]
    ·linarith only[A,E,R,D,N,M,W,O,B,C,K,J,G,I,P,Q]
    ·linarith only[A,E,R,D,N,M,W,O,B,C,K,J,G,I,P,Q]
    ·linarith only[A,E,R,D,N,M,W,O,B,C,K,J,G,I,P,Q]
    ·linarith only[A,E,R,D,N,M,W,O,B,C,K,J,G,I,P,Q]
    ·linarith only[A,E,R,D,N,M,W,O,B,C,K,J,G,I,P,Q]
   ·linarith only[A,E,D,N,M,F,m,d,U,x,B,C,K,J,G]
  ·rcases h.noGPay with G|⟨G,o⟩|G
   ·linarith only[A,S,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,B,G]
   ·linarith only[A,E,j,f,S,D,s,N,M,m,U,O,B,C,G]
   ·linarith only[A,E,j,f,S,D,s,N,M,F,m,U,O,B,C]
  ·linarith only[A,E,j,f,S,D,s,N,M,F,m,U,O,B,C]
  ·linarith only[A,E,j,f,S,D,s,N,M,F,m,U,O,B,C]
  ·linarith only[A,E,j,f,D,N,M,F,W,g,d,x,n,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 K N hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,V,Q,P,U,f,W,n,o,j,m,d,O,x⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hL
  have R:=h.cz
  have S:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases hf with M|M
   ·linarith only[A,I,F,D,E,h.q.hK,S,h.so,R,P,W,O,K,N,C,M]
   ·linarith only[A,I,F,D,E,S,h.so,R,h.pay.pole.1,V,f,O,K,N,B,C,M]
  ·linarith only[A,I,F,D,E,S,h.so,R,Q,P,O,K,N,gr,B,C]
  ·linarith only[A,I,F,D,E,S,R,P,U,O,K,N,ef,gr,B,J]
  ·linarith only[A,I,F,D,E,S,R,Q,P,O,K,N,hw,gr,B,J]
  ·linarith only[A,I,F,D,E,S,R,Q,P,O,K,N,hw,gr,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,m,f,x,j,s,n,g,V,W,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have K:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,N,R⟩|⟨D,J,N,R⟩|⟨D,J,N⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[A,K,B,E,Q,O,P,C,j,V,W,U,S,hs,hX,D,J,lh,F]
    ·linarith only[A,K,B,E,Q,O,P,m,f,U,S,hk,hX,D,J,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,K,B,E,Q,O,P,C,j,V,W,U,S,hs,D,J,N,R,F]
    ·linarith only[A,K,B,E,Q,O,P,m,f,U,S,hk,D,J,N,R,F]
   ·rcases nu with F|F
    ·linarith only[A,K,B,E,Q,O,P,C,j,V,W,U,S,hs,D,J,N,R,F]
    ·linarith only[A,K,B,E,Q,O,P,m,f,U,S,hk,D,J,N,R,F]
   ·have lz:=(logs rfl I).2 D
    linarith only[A,K,B,E,Q,O,P,C,s,n,S,rv,I,J,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,B,E,Q,O,P,C,j,V,W,o,S,hs,hX,lmu,xmu,I,y,D]
   ·linarith only[A,B,E,Q,O,P,f,n,o,S,hk,rv,lmu,xmu,I,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.hL
  have K:=h.pay.pole.1
  have M:=h.q.hi
  have O:=h.cz
  have R:=h.bi
  have U:=h.q.hv.1
  have W:=high.w2
  have m:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,N,S,g⟩|⟨F,N,S⟩|⟨F,N,S⟩|⟨F,N⟩|⟨F,N,S,g⟩|⟨F,N,S⟩|⟨F,N,S,_⟩|⟨F,N⟩
   ·have lz:=(logs rfl E).1 N
    linarith only[A,U,h.q.hv.2,h.q.ha,h.b0,m,hg,hw,B,F]
   ·linarith only[A,U,h.q.hv.2,h.q.ha,h.b0,m,hg,hw,B,F]
   ·have lz:=(logs rfl E).1 N
    linarith only[A,C,I,U,h.b0,m,O,K,un,s,hg,f,hw,B,F,S,lz]
   ·rcases ubS h.q.hp (by decide) (230) with Q|Q
    ·linarith only[A,C,J,I,U,m,O,K,un,s,hg,f,B,la,F,N,Q]
    ·linarith only[A,C,J,I,D,M,R,m,O,o,s,f,B,E,F,N,Q]
   ·have lz:=(logs rfl E).1 N
    rcases ubS h.q.hp (by decide) (204) with Q|Q
    ·linarith only[A,C,U,m,O,K,un,s,hg,f,B,la,F,S,g,lz,Q]
    ·rcases step53 k (307) with P|P
     ·linarith only[A,C,U,h.b0,m,O,o,s,f,B,E,F,S,g,lz,Q,P]
     ·linarith only[A,C,D,M,R,O,K,s,f,B,E,F,S,g,lz,Q,P]
   ·rcases ubS h.q.hp (by decide) (179) with Q|Q
    ·linarith only[A,C,J,U,m,O,K,un,s,hg,f,B,la,F,N,S,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,C,J,D,M,R,O,o,s,ay,f,B,E,F,N,S,Q,P]
     ·linarith only[A,C,J,D,M,R,m,O,o,s,f,B,E,F,N,S,Q]
   ·have lz:=(logs rfl E).1 N
    rcases h.vCases with Q|⟨Q,j,YJ,YI,YH,YC⟩
    ·linarith only[A,C,I,D,M,R,O,o,s,B,W,lm,E,F,S,lz,Q]
    ·linarith only[A,C,I,M,R,O,K,f,B,W,E,F,S,lz,Q,j,YC]
   ·rcases se E F with ⟨Q,j⟩|Q
    ·simp only at j
     rcases h.ubv high with ⟨P,V⟩|⟨P,V,n,d⟩|⟨P,V,n,d⟩|⟨P,V,n,d,YA⟩|⟨P,V,n,d,YA⟩
     ·linarith only[A,C,J,I,D,M,R,O,s,f,B,W,lm,E,F,j,P]
     ·linarith only[A,C,J,I,D,M,R,O,o,f,B,W,E,F,j,P,V]
     ·rcases h.vCases with x|⟨x,YB,YG,YF,YE,YD⟩
      ·linarith only[A,C,J,I,M,R,O,o,yn,ya,B,lm,E,F,j,P,V,x]
      ·linarith only[A,h.q.he.2,M,W,n,x,YB]
     ·linarith only[A,C,J,I,D,M,R,O,o,f,B,lm,E,F,j,P,V]
     ·rcases ubS h.q.hp (by decide) (171) with x|x
      ·linarith only[A,C,J,I,U,R,O,o,hg,f,B,lm,F,j,P,V,x]
      ·linarith only[A,C,J,I,D,M,R,O,o,f,high.w5,E,F,j,P,x]
    ·rcases h.ubv high with ⟨P,V⟩|⟨P,V,n,d⟩|⟨P,V,n,d⟩|⟨P,V,n,d,YA⟩|⟨P,V,n,d,YA⟩
     ·linarith only[A,C,J,I,D,M,R,O,s,f,B,W,lm,E,N,Q,P]
     ·linarith only[A,C,J,I,D,M,R,O,o,f,B,W,E,N,Q,P,V]
     ·linarith only[A,C,J,I,h.b0,R,O,o,f,W,high.w5,E,N,Q,P,V]
     ·linarith only[A,C,J,I,D,M,R,O,o,f,B,lm,E,N,Q,P,V]
     ·linarith only[A,C,J,I,D,M,R,O,o,f,B,lm,E,N,Q,P,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,J,I,D,M,R,m,O,K,un,s,f,B,lm,E,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,J,I,D,M,R,m,O,K,un,s,cm,f,B,lm,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,J,I,D,h.b0,R,O,K,o,s,f,B,W,la,E,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6123 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6123 z:=by
 have h:=pay ⟨318750500,159375500,-249999980,58005069,66995046,-124999975,-6808569,0,46070762,443600177,0,30093208,-66449510,4000000002,9554580,1338578,567380⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z1180k5⟩
 dsimp only [F6123,holds,coords,R6123,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt576k0:Rules53 .a 64 ⟨127099424,84733116,-128939682,33758719,30711247,-64469826,-8607636,0,23609732,86573404,0,28857801,-28637531,7869909,1669316,761875,1311650⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have E:=h.q.hL
  have F:=h.bi
  have G:=h.q.he.1
  have J:=h.cz
  have K:=h.pay.pole.1
  have M:=h.q.hX
  have O:=h.q.he.2
  have U:=h.q.hr
  have d:=h.limit
  have l:=h.so
  have YC:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,W,Q,kz,YE,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,C,I,S⟩|⟨D,C,I,S,o⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C,I⟩|⟨D,C⟩
  ·rcases h.vCases with f|⟨f,YH,YS,YR,YQ,YP⟩
   ·rcases h.ucJ with ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩
    ·linarith only[A,B,h.q.hs,F,J,j,ue,Q,D,C,I,S,f,R]
    ·rcases ubS h.q.hp (by decide) (0) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·rcases step53 i (0) with g|g
       ·linarith only[A,U,h.b0,F,J,re,j,n,Q,D,C,I,S,f]
       ·linarith only[A,YC,U,F,l,J,K,ez,W,D,C,I,S,g]
      ·rcases step53 e (0) with g|g
       ·linarith only[A,F,l,J,j,n,ya,ar,D,C,I,S,f,N,V,g]
       ·linarith only[A,B,F,J,re,j,n,ez,Q,D,C,I,S,g]
     ·linarith only[A,O,B,F,l,J,j,n,D,C,I,S,f,N]
    ·linarith only[A,O,B,F,J,j,n,Q,D,C,I,S,f,P,m]
    ·linarith only[A,O,B,F,J,j,n,Q,D,C,I,S,f,P,m]
    ·linarith only[A,O,B,F,J,j,n,Q,D,C,I,S,f,P,m]
    ·linarith only[A,O,B,F,J,j,n,Q,D,C,I,S,f,P,m]
    ·linarith only[A,O,B,F,J,j,n,Q,D,C,I,S,f,P,m]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
    ·linarith only[A,B,F,J,K,j,ez,W,kz,D,C,I,S,f]
    ·linarith only[ya,YH,R]
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
   ·rcases h.ucJ with ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩
    ·linarith only[A,B,F,j,ue,W,Q,kz,D,C,I,S,o,R]
    ·rcases step53 i (0) with N|N
     ·rcases h.vCases with V|⟨V,s,YA,YD,YM,YL⟩
      ·linarith only[A,h.q.hK,h.b0,F,re,j,n,Q,D,C,I,S,o,V]
      ·linarith only[A,G,h.b0,F,K,j,W,D,C,I,S,o,P,V,s]
     ·linarith only[A,h.q.hv.2,U,F,l,j,n,ez,D,C,I,S,o,N]
    ·linarith only[A,h.b0,F,l,j,n,ez,W,Q,C,I,S,o,P,m]
    ·linarith only[A,B,F,j,n,uv,av,ez,Q,C,I,S,o,P,m]
    ·linarith only[A,B,F,j,n,W,Q,kz,D,C,I,S,o,P,m]
    ·linarith only[A,G,B,F,j,n,av,ez,Q,C,I,S,o,P,m]
    ·linarith only[A,B,F,j,n,uv,av,ez,Q,C,I,S,o,P,m]
   ·rcases h.vCases with R|⟨R,P,m,x,YO,YN⟩
    ·rcases step53 i (0) with N|N
     ·linarith only[A,h.b0,F,K,d,j,ya,W,Q,D,C,I,S,o,f,R]
     ·linarith only[A,YC,F,l,K,j,ez,W,D,C,I,S,o,N]
    ·linarith only[ya,f,P]
  ·rcases h.noGPay with f|⟨f,YH⟩|f
   ·linarith only[A,E,M,G,YC,F,J,K,n,ez,Q,az,D,C,f]
   ·linarith only[A,E,M,G,B,U,F,J,j,W,Q,D,C,f]
   ·rcases h.ucJ with ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩
    ·linarith only[A,E,M,G,B,U,F,J,j,W,Q,D,C,R]
    ·linarith only[A,E,M,B,F,J,d,j,n,uv,ez,W,D,C,P]
    ·rcases h.zero67 with N|N|N|⟨N,YG⟩|N|N|N
     ·linarith only[R,N]
     ·linarith only[P,N]
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·rcases h.ucM with V|V|V|V|⟨V,s⟩|V|V|V
      ·linarith only[R,V]
      ·linarith only[P,V]
      ·linarith only[ya,N,V]
      ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
      ·rcases step53 e (0) with g|g
       ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
       ·linarith only[A,E,M,B,F,J,re,j,n,ez,Q,D,C,g]
      ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
      ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
      ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
     ·linarith only[A,E,M,G,B,F,J,d,j,n,ya,W,Q,D,C,N]
    ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
    ·linarith only[A,E,M,G,B,U,F,J,j,n,W,Q,D,C]
  ·linarith only[A,E,M,G,B,U,F,K,j,W,Q,D,C,I]
  ·linarith only[A,E,M,G,B,U,F,J,K,j,W,Q,D,C]
  ·rcases ubS h.q.hp (by decide) (7) with f|f
   ·linarith only[YC,ez,YE,D,f]
   ·rcases h.neg hz with R|⟨R,P⟩
    ·rcases h.vCases with N|⟨N,YG,YK,YJ,YI,YF⟩
     ·rcases h.ucJ with ⟨V,s⟩|⟨V,s⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩
      ·linarith only[A,E,O,B,F,l,J,uk,D,C,I,f,N,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
       ·rcases step53 e (0) with YB|YB
        ·linarith only[A,E,B,h.q.hK,F,J,j,n,D,C,I,f,N,YB]
        ·linarith only[A,E,B,F,J,j,n,ay,ez,D,C,I,f,s,g,YB]
       ·rcases step53 k (0) with YB|YB
        ·linarith only[A,E,B,YC,F,l,J,j,n,D,C,I,f,YB]
        ·linarith only[A,E,O,B,F,J,j,n,D,C,I,R,N,YB]
      ·linarith only[A,E,O,B,F,l,J,j,n,D,C,I,N,s,YA]
      ·linarith only[A,E,O,B,F,l,J,j,n,D,C,I,N,s,YA]
      ·linarith only[A,E,O,B,F,l,J,j,n,D,C,I,N,s,YA]
      ·linarith only[A,E,O,B,F,l,J,j,n,D,C,I,N,s,YA]
      ·linarith only[A,E,O,B,F,l,J,j,n,D,C,I,N,s,YA]
     ·linarith only[A,E,B,F,J,K,ez,kz,D,C,I,R,N,YF]
    ·rcases h.vCases with N|⟨N,YG,YK,YJ,YI,YF⟩
     ·linarith only[A,E,B,F,J,K,n,YE,D,C,I,f,R,N]
     ·rcases ubS h.q.hp (by decide) (8) with V|V
      ·linarith only[B,ez,D,P,N,V]
      ·linarith only[A,E,G,B,h.q.hv.2,F,J,K,D,C,I,R,YF,V]
  ·linarith only[A,E,M,O,B,F,K,n,ez,kz,YE,D,C,I]
  ·linarith only[A,E,M,O,B,F,J,K,n,ez,kz,YE,D,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,V,n,P,j,W,f,m,o,S,U,d,N,x⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hv.2
  have K:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩
  ·rcases hf with D|D
   ·linarith only[K,I,F,J,R,h.so,Q,A,P,f,N,O,M,B,D]
   ·linarith only[K,I,F,R,h.so,Q,A,V,W,S,U,N,O,M,C,B,D]
  ·rcases hf with D|D
   ·linarith only[K,I,F,J,R,h.so,Q,A,P,N,O,M,C,E,D]
   ·linarith only[K,I,F,R,h.so,Q,A,V,W,S,U,N,O,M,B,E,D]
  ·linarith only[I,F,J,R,h.so,Q,A,P,N,M,gr,her,C,B,E]
  ·linarith only[K,I,F,J,R,Q,A,P,N,M,hw,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,g,U,d,f,l,x,ue,s,n,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have P:=h.q.he.1
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,N⟩|⟨D,N,O,S⟩|⟨D,N,O,S⟩|⟨D,N,O⟩
   ·rcases nu with C|C
    ·linarith only[F,P,B,K,I,J,A,j,f,W,Q,hk,hL,hX,D,N,C]
    ·linarith only[F,B,V,K,I,J,A,U,W,Q,hk,hL,hX,D,N,C]
   ·rcases nu with C|C
    ·linarith only[F,P,B,K,I,J,A,j,f,W,Q,hk,D,N,O,S,C]
    ·linarith only[F,B,V,K,I,J,A,U,W,Q,hk,D,N,O,S,C]
   ·rcases nu with C|C
    ·linarith only[F,P,B,K,I,J,A,j,f,W,Q,hk,D,N,O,S,C]
    ·linarith only[F,B,V,K,I,J,A,U,W,Q,hk,D,N,O,S,C]
   ·rcases nu with C|C
    ·linarith only[F,B,h.q.hr,K,I,J,A,f,s,n,Q,hk,rv,lmu,xmu,E,O,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[F,P,B,K,I,J,A,U,x,hk,rv,E,D,N,O]
     ·linarith only[F,B,K,I,J,A,h.limit,U,n,Q,hk,rv,E,D,N,O,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[B,h.q.hr,K,I,J,A,j,f,m,Q,hk,rv,lmu,xmu,E,y,D]
   ·rcases uca nuq with C|⟨C,o⟩
    ·linarith only[B,V,K,I,J,A,U,m,Q,hk,lmu,xmu,E,y,D,C]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[P,B,K,I,J,A,U,m,Q,hk,rv,xmu,E,y,D,C]
     ·linarith only[B,K,I,J,A,h.limit,U,n,m,Q,hk,rv,xmu,E,y,C,o,R]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have F:=h.q.hX
  have K:=h.cz
  have N:=h.q.hv.1
  have O:=h.bi
  have Q:=h.q.he.1
  have S:=high.w2
  have V:=h.q.hL
  have j:=h.q.hv.2
  have m:=h.q.he.2
  have o:=h.so
  have g:=high.w5
  have YG:=h.b0
  have YI:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have x:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,J,M,YD⟩|⟨C,J,M⟩|⟨C,J,M⟩|⟨C,J⟩|⟨C,J,M,YD⟩|⟨C,J,M⟩|⟨C,J,M,_⟩|⟨C,J⟩
   ·linarith only[N,j,YI,YG,o,l,hw,A,C]
   ·linarith only[N,j,YI,YG,o,l,hw,A,C]
   ·linarith only[E,F,N,YG,o,K,B,un,av,l,x,hw,A,C,J,M]
   ·linarith only[E,V,F,Q,D,O,o,K,B,un,av,l,x,A,C,J]
   ·rcases ubS h.q.hp (by decide) (25) with R|R
    ·linarith only[E,N,YG,o,K,B,un,av,l,A,la,C,J,M,YD,R]
    ·linarith only[E,D,O,o,K,B,ut,uv,x,I,C,J,M,YD,R]
   ·rcases ubS h.q.hp (by decide) (22) with R|R
    ·rcases step53 i (0) with f|f
     ·linarith only[E,V,N,YG,K,B,un,av,l,A,la,C,J,M,R,f]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·linarith only[m,N,j,YI,YG,o,l,A,C,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·linarith only[E,V,N,O,K,un,ut,ay,x,A,I,C,J,M,f,P,U]
       ·linarith only[m,N,j,YG,o,ya,l,A,C,R,U]
    ·rcases h.vCases with f|⟨f,W,d,YB,YF,YP⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·linarith only[E,V,Q,D,O,K,B,ut,ay,A,I,C,J,M,R,f,P]
      ·linarith only[E,V,Q,D,O,o,K,B,ut,ya,l,A,C,J,M,f,P]
     ·linarith only[E,V,D,O,K,B,x,A,I,C,J,M,R,f,W,YP]
   ·rcases h.vCases with R|⟨R,YC,YU,YT,YR,YQ⟩
    ·rcases h.ubv high with ⟨f,W⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB,YF⟩|⟨f,W,d,YB,YF⟩
     ·linarith only[E,F,Q,D,O,K,av,A,S,lm,I,C,J,M,R,f]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·rcases step53 i (0) with U|U
       ·linarith only[E,F,N,O,K,un,ut,yn,ya,l,A,C,J,M,d,P,U]
       ·rcases ubS h.q.hp (by decide) (20) with n|n
        ·linarith only[m,N,j,YI,l,lm,n]
        ·linarith only[E,F,j,O,K,un,ut,x,A,I,C,J,M,W,U,n]
      ·rcases h.ueM high with ⟨U,YK⟩|U|⟨U,YK,YN,YO⟩|⟨U,YK,YN,YO⟩
       ·linarith only[f,U]
       ·linarith only[E,F,Q,D,O,K,un,ut,A,I,C,J,M,R,P,U]
       ·linarith only[E,F,D,O,K,un,ut,A,I,C,J,M,R,W,P,YK]
       ·linarith only[E,F,D,O,K,un,ut,A,I,C,J,M,R,W,P,YN]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·rcases step53 i (0) with U|U
       ·rcases step53 e (0) with n|n
        ·linarith only[D,l,S,lm,W,d,P,n]
        ·rcases ubS h.q.hp (by decide) (20) with YJ|YJ
         ·linarith only[m,YI,l,lm,U,YJ]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YM|YM
          ·rcases step53 k (53) with YE|YE
           ·linarith only[A,lm,I,C,U,n,YE]
           ·rcases step53 p (194) with YH|YH
            ·linarith only[m,l,A,C,R,YB,P,U,YE,YH]
            ·linarith only[E,F,YG,O,K,un,ut,I,C,J,M,R,n,YJ,YE]
          ·linarith only[m,ya,l,lm,P,U,YM]
       ·linarith only[m,R,W,U]
      ·linarith only[E,F,D,O,K,un,ut,g,I,C,J,M,R,W,P]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·linarith only[N,j,l,x,A,lm,W,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·linarith only[Q,ay,A,I,W,P,U]
       ·rcases step53 k (53) with n|n
        ·linarith only[E,F,N,O,K,un,ut,x,g,I,C,J,M,P,n]
        ·linarith only[E,F,Q,D,O,K,un,ut,l,A,C,J,M,R,W,n]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·linarith only[N,j,l,x,A,lm,W,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·linarith only[Q,ay,A,I,W,P,U]
       ·rcases step53 k (53) with n|n
        ·linarith only[E,F,N,O,K,un,ut,x,g,I,C,J,M,P,n]
        ·linarith only[E,F,Q,D,O,K,un,ut,l,A,C,J,M,R,W,n]
    ·rcases h.ubv high with ⟨f,W⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB,YF⟩|⟨f,W,d,YB,YF⟩
     ·linarith only[YR,f]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·linarith only[m,j,l,A,S,R,YC,P]
      ·linarith only[E,F,D,O,K,B,x,A,I,C,J,M,R,YC,YQ,P]
     ·linarith only[m,D,S,R,YC,d]
     ·linarith only[x,S,R,YC,W]
     ·linarith only[x,S,R,YC,W]
   ·rcases se I C with ⟨R,YC⟩|R
    ·simp only at YC
     linarith only[E,V,F,D,O,K,B,ut,x,A,S,g,lm,I,C,J]
    ·linarith only[E,V,F,D,O,K,B,ut,x,A,S,g,lm,I,J,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with s|⟨s,YL⟩|s
   ·linarith only[V,F,D,O,o,K,B,un,av,yn,ya,x,A,I,YA,y,s]
   ·linarith only[F,Q,D,O,o,K,B,un,av,x,A,I,YA,y,s,YL]
   ·linarith only[V,F,D,O,K,B,ut,x,A,S,g,lm,I,YA,y,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with s|⟨s,YL,YS⟩|s
   ·linarith only[V,F,D,O,o,K,B,un,av,yn,ya,cm,x,A,I,y,s]
   ·linarith only[Q,D,O,o,K,B,av,cm,x,A,S,I,y,s,YL,YS]
   ·linarith only[V,F,D,O,K,B,ut,cm,x,A,S,g,lm,I,y,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with s|s
   ·linarith only[V,F,D,O,o,K,B,un,av,yn,ya,x,A,S,I,YA,y]
   ·linarith only[V,F,Q,D,O,o,K,B,ut,av,cm,x,A,S,y,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6140 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6140 z:=by
 have h:=pay ⟨127099424,84733116,-128939682,33758719,30711247,-64469826,-8607636,0,23609732,86573404,0,28857801,-28637531,7869909,1669316,761875,1311650⟩ ⟨by decide,by decide,by decide,cast76xt576k0⟩
 dsimp only [F6140,holds,coords,R6140,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb208k138:JRulesB72 .e .psi 128 ⟨97895237,97895237,-95070155,20623872,56569226,-77192957,-14787556,0,2573275,95070185,1409826,20890804,-31149172,0,2982674,0,1721012⟩ 93376 792305:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.limit
  have J:=h.q.he.1
  have K:=h.q.hr
  have O:=h.q.he.2
  have R:=h.pay.pos
  have YE:=h.q.hv.2
  have YG:=h.so
  have YH:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,n,N,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨E,G,YJ,o⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have U:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YB,Q,s,YA⟩|⟨YB,Q,s,YA,YD⟩
   ·rcases h.ucJ with ⟨S,j⟩|⟨S,j⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩
    ·linarith only[A,C,D,YH,YG,R,l,ue,n,N,E,G,o,YA,U,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[A,C,D,B,K,R,l,f,n,N,E,G,o,YA,U]
     ·linarith only[A,C,D,B,R,I,l,f,ya,n,N,E,G,o,YA,U,P]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YA,U,S,j,x]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YA,U,S,j,x]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YA,U,S,j,x]
    ·linarith only[A,C,O,D,B,f,N,E,G,o,YA,U,S,j,x,g]
    ·linarith only[A,C,O,D,B,f,N,E,G,o,YA,U,S,j,x,g]
   ·rcases h.ucJ with ⟨S,j⟩|⟨S,j⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩
    ·linarith only[A,C,D,YH,YG,R,l,ue,n,N,E,G,o,YD,U,S]
    ·linarith only[A,C,D,B,R,l,f,n,N,YF,E,G,o,YD,U]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YD,U,S,j,x]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YD,U,S,j,x]
    ·linarith only[A,C,O,D,R,f,ez,N,E,G,o,YD,U,S,j,x]
    ·linarith only[A,C,O,D,B,f,N,E,G,o,YD,U,S,j,x,g]
    ·linarith only[A,C,O,D,B,f,N,E,G,o,YD,U,S,j,x,g]
  ·have U:-256≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YB,Q⟩|⟨YB,Q,s⟩
   ·rcases h.noGPay with S|⟨S,j⟩|S
    ·linarith only[A,J,B,YE,YH,YG,az,hz.hw,E,S]
    ·linarith only[A,C,F,B,K,h.pay.floor,av,ez,n,N,hz.hw,E,G,Q,U,j]
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩
     ·linarith only[A,C,F,B,re,ez,n,N,az,hz.hw,E,G,Q,U,S,W]
     ·linarith only[A,C,F,O,D,I,l,f,ez,n,E,G,Q,U,S,W]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·linarith only[A,C,F,J,D,B,K,f,ay,N,E,G,Q,U,P,V,M]
      ·linarith only[A,C,F,J,D,B,I,f,ya,N,E,G,Q,U,P,V,M]
     ·rcases h.zero67 with M|M|M|⟨M,YC⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,Q,U,P,M]
      ·linarith only[A,C,F,J,D,B,I,l,f,n,N,E,G,Q,U,YC]
      ·linarith only[A,C,F,J,D,B,l,f,n,N,E,G,Q,U,V,M]
      ·linarith only[A,C,F,J,D,B,I,l,f,n,N,E,G,Q,U,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,Q,U,P,M]
     ·linarith only[A,C,F,D,B,re,f,yn,ya,N,E,G,Q,U,P,d,V]
     ·rcases h.zero67 with M|M|M|⟨M,YC⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·rcases step53 a (0) with m|m
       ·linarith only[A,C,F,D,K,re,l,f,av,E,G,Q,U,V,M,m]
       ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,Q,U,P,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,Q,U,YC]
      ·linarith only[A,C,F,D,B,K,f,N,hz.hw,E,G,Q,U,P,V,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,Q,U,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,Q,U,P,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·rcases h.zero67 with m|m|m|⟨m,YI⟩|m|m|m
       ·linarith only[A,P,m]
       ·linarith only[A,W,m]
       ·linarith only[A,C,F,J,D,B,K,f,ay,N,E,G,Q,U,P,M,m]
       ·linarith only[A,C,F,D,B,K,l,f,ue,ay,N,E,G,Q,U,M,YI]
       ·linarith only[A,C,F,J,D,B,K,f,N,E,G,Q,U,P,V,m]
       ·linarith only[A,C,F,D,B,K,l,f,ue,ay,N,E,G,Q,U,M,m]
       ·linarith only[A,C,F,J,D,B,K,f,ay,N,E,G,Q,U,P,M,m]
      ·rcases h.zero67 with m|m|m|⟨m,YI⟩|m|m|m
       ·linarith only[A,P,m]
       ·linarith only[A,W,m]
       ·linarith only[A,C,F,J,D,B,I,f,ya,N,E,G,Q,U,P,M,m]
       ·linarith only[A,C,F,B,I,re,l,f,ue,ya,N,E,G,Q,U,M,YI]
       ·linarith only[A,C,F,J,B,YE,f,ya,N,E,G,Q,U,P,V,M,m]
       ·linarith only[A,C,F,B,K,I,re,f,ya,N,E,G,Q,U,P,M,m]
       ·linarith only[A,C,F,J,B,K,I,f,ya,N,E,G,Q,U,P,M,m]
   ·rcases h.noGPay with S|⟨S,j⟩|S
    ·linarith only[A,J,B,YE,YH,YG,az,hz.hw,E,S]
    ·linarith only[A,C,F,B,K,h.pay.floor,av,ez,n,N,hz.hw,E,G,s,U,j]
    ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩
     ·linarith only[A,C,F,B,re,ez,n,N,az,hz.hw,E,G,s,U,S,W]
     ·linarith only[A,C,F,O,D,I,l,f,ez,n,E,G,s,U,S,W]
     ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,s,U,P,V]
     ·linarith only[A,C,F,O,D,B,I,l,f,n,N,E,G,s,U,V]
     ·linarith only[A,C,F,D,B,re,f,yn,ya,N,E,G,s,U,P,d,V]
     ·rcases h.zero67 with M|M|M|⟨M,YC⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,s,U,P,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,s,U,YC]
      ·linarith only[A,C,F,D,B,K,f,N,hz.hw,E,G,s,U,P,V,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,s,U,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,s,U,P,M]
     ·rcases h.zero67 with M|M|M|⟨M,YC⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,W,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,s,U,P,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,s,U,YC]
      ·linarith only[A,C,F,J,D,B,K,f,N,E,G,s,U,P,V,M]
      ·linarith only[A,C,F,D,B,K,I,l,f,ue,N,E,G,s,U,M]
      ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,s,U,P,M]
  ·have U:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with S|⟨S,j⟩|S
   ·linarith only[A,J,B,YE,YH,YG,az,hz.hw,E,S]
   ·linarith only[A,C,F,B,K,h.pay.floor,av,ez,n,N,hz.hw,E,G,Q,U,j]
   ·rcases h.ucJ with ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩
    ·linarith only[A,C,F,B,re,ez,n,N,az,hz.hw,E,G,Q,U,S,W]
    ·linarith only[A,C,F,O,D,I,l,f,ez,n,E,G,Q,U,S,W]
    ·linarith only[A,C,F,J,D,B,K,I,f,N,E,G,Q,U,P,V]
    ·linarith only[A,C,F,O,D,B,I,l,f,n,N,E,G,Q,U,V]
    ·linarith only[A,C,F,B,l,f,ue,yn,ya,n,N,E,G,Q,U,d,V]
    ·linarith only[A,C,F,O,D,I,l,f,ez,n,E,G,Q,U,S,V]
    ·linarith only[A,C,F,O,D,I,l,f,ez,n,N,E,G,Q,U,V]
  ·have U:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugT (mix) E (by decide)
   linarith only[A,C,F,J,B,YE,um,f,rb,n,N,E,G,Q,U]
  ·have U:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YB,Q,s⟩|⟨YB,Q,s⟩|⟨YB,Q⟩
   ·linarith only[A,C,F,O,D,YH,YG,R,f,uk,ez,YF,E,G,s,U]
   ·linarith only[A,C,F,O,D,YH,YG,R,f,uk,ez,YF,E,G,s,U]
   ·linarith only[A,C,F,O,D,YH,YG,R,f,uk,ez,YF,G,YB,Q,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 n x hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,o,uk,ur,ue,yn,ya,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have K:=h.q.hv.1
  have M:=h.q.he.1
  have P:=h.b0
  have R:=h.so
  have j:=h.q.hv.2
  have m:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside n hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-512≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨D,I⟩|⟨D,I⟩|⟨D,I,W⟩|⟨D,I,W⟩|⟨D,I⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨V,O⟩|⟨V,O,N⟩
   ·rcases hf with J|J
    ·linarith only[A,F,j,h.q.hK,B,h.pay.floor,un,uv,o,s,n,x,lf,I,O,S,J]
    ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,s,n,D,I,O,S,J]
   ·rcases hf with J|J
    ·linarith only[A,F,E,P,R,C,B,ut,uv,s,n,x,I,V,N,S,J]
    ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,s,n,D,I,N,S,J]
  ·obtain ⟨V,O,N⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with J|J
   ·linarith only[A,F,E,P,R,C,B,ut,uv,s,n,x,D,I,N,S,J]
   ·rcases h.far1 n more D with YC|YC
    ·rcases ubS h.q.hp (by decide) (70) with f|f
     ·rcases step53 e (0) with Q|Q
      ·linarith only[A,K,h.q.ha,P,R,n,x,D,J,f,Q]
      ·rcases ubS h.q.hp (by decide) (69) with d|d
       ·linarith only[A,m,K,j,h.q.ha,P,R,n,D,J,d]
       ·rcases h.vCases with YB|⟨YB,YE,YH,YD,YG,YF⟩
        ·rcases h.bucket n with U|⟨U,YA⟩|⟨U,YA⟩|⟨U,YA⟩
         ·rcases step53 k (57) with l|l
          ·linarith only[A,h.q.hc,F,K,P,R,C,ut,o,D,I,N,S,J,Q,d,U,l]
          ·linarith only[A,h.q.hc,F,E,C,B,o,I,O,N,S,J,Q,d,YB,U,l]
         ·linarith only[A,m,gr,f,U]
         ·linarith only[A,m,gr,f,U]
         ·linarith only[A,m,gr,f,U]
        ·linarith only[A,m,n,D,J,f,YE,YD]
     ·rcases h.bucket n with Q|⟨Q,g⟩|⟨Q,g⟩|⟨Q,g⟩
      ·linarith only[A,h.q.hc,F,M,E,P,R,C,ut,o,x,D,I,N,S,J,f,Q]
      ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,D,I,N,S,J,Q,g]
      ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,s,D,I,N,S,J,Q]
      ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,D,I,N,S,J,Q,g]
    ·linarith only[A,F,M,E,K,P,R,C,B,o,yn,ya,s,D,I,N,S,J,YC]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨V,O,N⟩|⟨V,O⟩
   ·rcases hf with J|J
    ·linarith only[A,E,P,R,C,B,ut,uv,s,n,x,D,W,O,N,S,J]
    ·linarith only[A,M,E,P,C,B,un,o,s,n,x,ef,D,W,O,N,S,J]
   ·linarith only[A,F,E,j,B,h.pay.floor,ut,o,s,x,hw,gr,her,W,V,O,S]
  ·obtain ⟨V,O⟩:=uqh (ucN mix hp) D (by decide)
   linarith only[A,F,E,j,B,h.pay.floor,uv,o,s,x,hw,gr,her,D,W,O,S]
  ·obtain ⟨V,O⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,F,E,j,B,h.pay.floor,uv,o,s,x,hw,gr,her,D,I,O,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev j V hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,S,f,d,uk,ur,ue,g,x,ay,m,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have P:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step j with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 E
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (67) with O|O
     ·linarith only[A,J,C,h.q.hv.1,N,K,B,S,d,g,x,j,hs,hL,wx0,wx1,wx3,Q,F,O]
     ·rcases step53 k (45) with U|U
      ·linarith only[A,J,h.q.hv.1,N,K,B,S,f,V,hk,hL,E,wx1,wx3,Q,O,U]
      ·linarith only[A,J,C,N,K,B,S,f,V,hs,hL,E,wx1,wx3,Q,O,U]
    ·linarith only[A,J,C,N,K,B,I,S,f,j,V,hs,hL,wx0,wx1,wx3,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,J,P,C,N,K,B,S,d,g,x,j,V,hs,wx0,wx1,wx3,wx7,Q,F]
    ·linarith only[A,J,C,N,K,B,I,S,f,j,V,hs,wx0,wx1,wx3,wx7,Q,F]
   ·rcases nu with F|F
    ·linarith only[A,J,P,C,N,K,B,S,d,g,x,j,V,hs,wx0,wx1,wx3,wx7,Q,F]
    ·rcases ubS h.q.hp (by decide) (31) with O|O
     ·linarith only[A,J,h.q.he.2,N,K,B,S,f,j,V,hs,wx0,wx1,wx3,wx7,Q,F,O]
     ·linarith only[A,J,P,C,N,K,B,S,f,V,hs,E,wx1,wx3,wx7,Q,O]
   ·rcases nu with F|F
    ·linarith only[A,J,P,C,h.q.hr,N,K,B,I,d,ur,hs,rv,lmu,E,wx2,wx5,Q,F]
    ·linarith only[A,J,P,C,h.q.hr,h.q.hs,B,S,uk,hs,rv,E,wx0,wx2,wx5,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with W|W
   ·linarith only[A,P,C,h.q.hv.1,N,K,B,I,d,g,x,m,hs,hL,lmu,E,y71,w71,Q,W]
   ·rcases uca nuq with F|⟨F,s⟩
    ·rcases step53 k (21) with O|O
     ·linarith only[A,h.q.hv.2,N,K,B,S,f,m,V,hk,lmu,E,y71,w71,Q,W,F,O]
     ·linarith only[A,C,N,K,B,I,S,f,m,V,hs,lmu,E,y71,w71,Q,W,F]
    ·rcases step53 k (2) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[A,C,h.q.hr,N,K,B,S,ur,m,V,hk,rv,E,y71,w71,Q,W,F]
      ·rcases h.vCases with o|⟨o,l,YD,YC,YB,YA⟩
       ·rcases ubS h.q.hp (by decide) (0) with n|n
        ·linarith only[A,N,K,B,h.limit,un,S,ue,x,m,hk,E,y71,w71,Q,F,s,U,o,n]
        ·linarith only[A,P,C,N,K,B,S,uk,m,hk,E,y71,w71,Q,F,s,o,n]
       ·linarith only[A,x,U,l]
     ·linarith only[A,C,B,I,h.pay.floor,S,d,m,V,hk,rv,E,y71,w71,Q,F,s,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hc
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.pay.pos
  have O:=h.pay.pole.1
  have P:=high.w2
  have j:=h.b0
  have d:=h.q.he.2
  have YB:=h.so
  have YK:=h.q.hv.2
  have YN:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,Q,V,YL⟩|⟨D,Q,V⟩|⟨D,Q,V⟩|⟨D,Q⟩|⟨D,Q,V,YL⟩|⟨D,Q,V⟩|⟨D,Q,V,_⟩|⟨D,Q⟩
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f,YF⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,YK,YN,j,YB,hg,hw,B,D]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,YK,YN,j,YB,hg,hw,B,D]
   ·have W:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f⟩:=uqj (extra) D (by decide)
    linarith only[A,F,C,j,M,O,o,av,hg,l,hw,B,la,D,Q,V,f,W]
   ·have W:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (57) with S|S
    ·rcases step53 i (0) with N|N
     ·linarith only[A,d,C,YN,j,hg,B,la,D,S,N]
     ·rcases ubS h.q.hp (by decide) (56) with R|R
      ·linarith only[A,d,C,YK,YN,j,YB,hg,B,D,R]
      ·linarith only[A,F,K,C,j,YB,M,o,av,l,B,I,D,Q,U,W,N,R]
    ·rcases h.ueM high with ⟨N,m⟩|N|⟨N,m,YI,YE⟩|⟨N,m,YI,YE⟩
     ·linarith only[A,F,K,E,J,j,YB,M,av,l,B,I,D,Q,U,W,S,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·linarith only[A,F,K,E,J,M,o,av,l,B,I,D,Q,U,W,S,N]
      ·linarith only[A,ya,N,R]
     ·rcases h.vCases with R|⟨R,s,YH,YC,YQ,Yd⟩
      ·rcases ubS h.q.hp (by decide) (58) with YD|YD
       ·linarith only[A,F,K,J,C,j,YB,M,o,hg,B,D,Q,U,W,N,m,YD]
       ·linarith only[A,F,K,E,J,j,YB,M,o,I,D,Q,U,W,N,R,YD]
      ·linarith only[A,m,s]
     ·linarith only[A,d,C,YK,j,YB,hg,hw,B,D,YI]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f,YF⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (51) with S|S
    ·rcases step53 e (0) with N|N
     ·linarith only[A,C,YN,j,YB,hg,l,B,D,S,N]
     ·linarith only[A,F,J,C,j,M,O,o,av,hg,B,la,D,Q,YL,YF,W,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,F,E,J,M,o,av,ay,l,B,I,D,Q,YL,YF,W,S,N]
     ·linarith only[A,F,E,J,j,YB,M,o,av,l,B,I,D,Q,YL,YF,W,S]
   ·have W:0≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (44) with S|S
    ·linarith only[A,F,K,C,j,YB,M,O,un,av,hg,B,la,D,V,f,W,S]
    ·rcases step53 e (0) with N|N
     ·rcases step53 k (83) with R|R
      ·linarith only[A,C,j,YB,l,D,S,N,R]
      ·linarith only[A,F,K,J,M,o,av,l,B,I,D,V,f,W,S,N,R]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·linarith only[A,F,K,J,YK,j,M,o,av,ay,la,I,D,V,f,W,S,N,R]
      ·linarith only[A,F,K,J,j,YB,M,O,o,uv,ya,hg,B,D,V,f,W,N,R]
   ·have W:-256≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U,f,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,n⟩|⟨S,n,YM,YG⟩|⟨S,n,YM,YG⟩|⟨S,n,YM,YG,Yf⟩|⟨S,n,YM,YG,Yf⟩
    ·linarith only[A,F,E,J,h.pay.floor,av,l,B,P,lm,I,D,Q,V,f,W,n]
    ·rcases ubS h.q.hp (by decide) (42) with N|N
     ·linarith only[A,F,d,C,o,yn,ya,P,lm,I,D,Q,V,f,W,S,YG,N]
     ·rcases step53 p (399) with R|R
      ·rcases h.ueM high with ⟨YD,YJ⟩|YD|⟨YD,YJ,YU,YP⟩|⟨YD,YJ,YU,YP⟩
       ·linarith only[A,d,un,B,I,D,S,n,N,R,YJ]
       ·linarith only[A,F,C,o,l,B,I,D,Q,V,f,W,S,YG,N,R,YD]
       ·linarith only[A,F,o,l,B,I,D,Q,V,f,W,S,n,YM,R,YJ,YP]
       ·rcases h.vCases with YT|⟨YT,YV,Ys,Yo,Yn,Ym⟩
        ·linarith only[A,F,o,B,I,D,Q,V,f,W,S,n,YM,R,YJ,YP,YT]
        ·linarith only[A,YJ,YV]
      ·rcases h.vCases with YD|⟨YD,YJ,YU,YP,Yx,YW⟩
       ·linarith only[A,F,E,J,o,B,I,D,Q,V,f,W,S,n,N,R,YD]
       ·linarith only[A,F,J,O,l,B,I,D,Q,V,f,W,YG,N,YD,YJ,YW]
    ·rcases h.vCases with N|⟨N,m,YI,YE,YO,YR⟩
     ·rcases ubS h.q.hp (by decide) (42) with R|R
      ·linarith only[A,d,YN,hg,lm,n,N,R]
      ·linarith only[A,F,J,o,B,lm,I,D,Q,V,f,W,S,n,YG,N,R]
     ·linarith only[A,d,J,P,YM,N,m]
    ·rcases h.vCases with N|⟨N,m,YI,YE,YO,YR⟩
     ·linarith only[A,F,E,C,o,l,B,lm,I,D,Q,V,f,W,S,n,YG]
     ·linarith only[A,l,P,n,N,m]
    ·rcases ubS h.q.hp (by decide) (43) with N|N
     ·linarith only[A,F,C,o,l,B,lm,I,D,Q,V,f,W,S,n,YG,N]
     ·linarith only[A,F,E,J,o,l,B,high.w5,I,D,Q,V,f,W,S,YG,N]
   ·have W:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨g,U⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨S,n⟩|S
    ·simp only at n
     rcases h.vCases with N|⟨N,m,YI,YE,YO,YR⟩
     ·rcases h.ubv high with ⟨R,s⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC,YQ⟩|⟨R,s,YH,YC,YQ⟩
      ·linarith only[A,F,K,E,h.pay.floor,av,l,B,P,lm,I,D,U,n,W,N,s]
      ·linarith only[A,F,K,E,J,C,o,B,P,I,D,U,n,W,R,s,YC]
      ·linarith only[A,F,K,J,o,yn,ya,B,lm,I,D,U,n,W,N,R,s,YC]
      ·linarith only[A,F,K,E,C,o,l,B,lm,I,D,U,n,W,R,s,YC]
      ·linarith only[A,F,K,E,C,o,l,B,lm,I,D,U,n,W,R,s,YC]
     ·rcases h.ubv high with ⟨R,s⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC,YQ⟩|⟨R,s,YH,YC,YQ⟩
      ·linarith only[A,YO,R]
      ·linarith only[A,F,K,J,O,l,B,P,I,D,U,n,W,N,m,YR,YC]
      ·linarith only[A,d,J,P,N,m,YH]
      ·linarith only[A,l,P,N,m,s]
      ·linarith only[A,l,P,N,m,s]
    ·rcases h.ubv high with ⟨N,m⟩|⟨N,m,YI,YE⟩|⟨N,m,YI,YE⟩|⟨N,m,YI,YE,YO⟩|⟨N,m,YI,YE,YO⟩
     ·linarith only[A,F,K,E,J,h.pay.floor,av,l,B,P,lm,I,Q,U,S,W,m]
     ·linarith only[A,F,K,E,J,C,o,B,P,I,Q,U,S,W,N,m,YE]
     ·linarith only[A,F,K,J,o,l,P,high.w5,lm,I,Q,U,S,W,N,m,YE]
     ·linarith only[A,F,K,E,C,o,l,B,lm,I,Q,U,S,W,N,m,YE]
     ·linarith only[A,F,K,E,C,o,l,B,lm,I,Q,U,S,W,N,m,YE]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb2 I with x|⟨x,YS⟩|x
   ·linarith only[A,K,E,J,C,j,M,O,o,av,B,la,I,YA,y,y2,W,x]
   ·linarith only[A,E,J,C,j,M,O,o,av,B,la,I,YA,y,y2,W,x,YS]
   ·rcases h.ubv high with ⟨g,U⟩|⟨g,U,f,YF⟩|⟨g,U,f,YF⟩|⟨g,U,f,YF,Yj⟩|⟨g,U,f,YF,Yj⟩
    ·linarith only[A,K,E,J,h.pay.floor,av,l,B,P,lm,I,YA,y,y2,W,x,U]
    ·linarith only[A,K,E,J,C,o,B,P,I,YA,y,y2,W,x,g,U,YF]
    ·linarith only[A,K,J,o,l,P,high.w5,lm,I,YA,y,y2,W,x,g,U,YF]
    ·linarith only[A,K,E,C,o,l,B,lm,I,YA,y,y2,W,x,g,U,YF]
    ·linarith only[A,K,E,C,o,l,B,lm,I,YA,y,y2,W,x,g,U,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases hb3 I with x|⟨x,YS,Yg⟩|x
   ·linarith only[A,K,E,J,C,j,M,O,o,av,cm,B,la,I,y,y2,W,x]
   ·linarith only[A,E,J,M,O,o,av,cm,B,P,lm,I,y,y2,W,x,YS]
   ·linarith only[A,K,E,O,h.pay.floor,o,av,cm,l,B,P,lm,I,y,y2,W,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   rcases ubV hb0 (by decide) (26) with x|x
   ·linarith only[A,K,E,J,C,j,YB,M,O,av,B,P,la,I,YA,y,y2,W]
   ·linarith only[A,K,E,J,C,j,YB,M,O,av,cm,B,P,la,y,y2,W,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6172 (z:Site74) (J:ℚ) (b:J+512≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6172 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20623872,56569226,-77192957,-14787556,0,2573275,95070185,1409826,20890804,-31149172,0,2982674,0,1721012⟩ (93376) (792305) ⟨by decide,by decide,by decide,jet76eb208k138⟩
 dsimp only [F6172,holds,coords,R6172,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3169220:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt620k6:EvenRules53 256 ⟨98061787,74672918,-114468408,32559457,24674872,-57234189,-32782985,4054092,8043914,10,0,-6081132,192019,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,U,uv,av,l,ur,ue,V,ya,W,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hi
  have C:=h.pay.pole.1
  have D:=h.bi
  have E:=h.q.he.2
  have L:=h.q.hv.1
  have P:=h.q.he.1
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,m,R,g,YA,f,ar⟩:=h.noG hz
  rcases cost with M|M|M
  ·rcases h.vCases with I|⟨I,O,o,n,YB,d⟩
   ·rcases h.ucJ with ⟨N,G⟩|⟨N,G⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩
    ·linarith only[A,B,L,D,j,l,V,W,R,f,M,N]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·rcases step53 i (0) with J|J
      ·linarith only[A,L,h.q.hr,h.b0,D,Q,U,V,R,M,F]
      ·rcases step53 k (-1) with x|x
       ·linarith only[A,L,h.q.hr,j,C,l,W,s,M,G,J,x]
       ·linarith only[A,h.q.hv.2,D,C,V,s,m,M,F,J,x]
     ·linarith only[A,E,B,D,j,Q,U,W,M,I,G,F]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[E,M,G,K,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
      ·linarith only[A,B,D,Q,U,W,f,M,I,G,F,J]
      ·linarith only[A,E,B,D,j,Q,U,M,I,F,J]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[E,M,G,K,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
      ·linarith only[A,B,D,Q,U,W,f,M,I,G,F,J]
      ·linarith only[A,E,B,D,j,Q,U,R,I,F,J]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[E,M,G,K,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
      ·linarith only[A,B,D,Q,U,W,f,M,I,G,F,J]
      ·linarith only[A,E,B,D,j,Q,U,M,I,F,J]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[E,M,G,K,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
      ·linarith only[A,B,D,Q,U,W,f,M,I,G,F,J]
      ·linarith only[A,E,B,D,j,Q,U,M,I,F,J]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[E,M,G,K,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
      ·linarith only[A,B,D,Q,U,W,f,M,I,G,F,J]
      ·linarith only[A,E,B,D,j,Q,U,ya,R,I,G,J]
   ·rcases h.ucJ with ⟨N,G⟩|⟨N,G⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩
    ·linarith only[YB,N]
    ·linarith only[A,P,B,D,C,Q,V,m,M,I,O,G]
    ·linarith only[A,B,D,C,V,s,g,M,I,O,d,K]
    ·linarith only[A,B,D,C,Q,V,s,m,g,I,O,K]
    ·linarith only[A,B,D,C,V,s,g,M,I,O,d,K]
    ·linarith only[A,B,D,C,V,s,g,M,I,O,d,K]
    ·linarith only[A,B,D,C,Q,V,s,m,g,I,O,K]
  ·rcases h.ucJ with ⟨I,O⟩|⟨I,O⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩
   ·linarith only[A,P,B,D,ur,V,W,R,f,hz.hw,M,I]
   ·linarith only[A,B,D,h.limit,Q,U,uv,W,s,m,M,O]
   ·linarith only[A,P,B,L,D,Q,U,V,W,R,f,M]
   ·linarith only[A,P,B,L,D,Q,U,V,W,R,f,M]
   ·linarith only[A,P,B,L,D,Q,U,V,W,R,f,M]
   ·linarith only[A,P,B,L,D,Q,U,V,W,R,f,M]
   ·linarith only[A,P,B,L,D,Q,U,V,W,R,f,M]
  ·linarith only[A,E,B,D,j,C,l,V,s,YA,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 L U hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,s,x,R,n,W,S,o,d,K,m,V,l,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have E:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with M|M
  ·rcases h.vCases with N|⟨N,j,P,O,f,J⟩
   ·rcases step53 k (-1) with D|D
    ·linarith only[E,B,h.q.hv.1,F,h.b0,h.so,A,Q,S,K,L,D]
    ·linarith only[E,B,I,h.bi,h.so,A,Q,R,K,L,M,N]
   ·rcases step53 k (1) with D|D
    ·rcases ubV hb0 (by decide) (-1) with C|C
     ·linarith only[E,B,I,F,h.q.hK,h.bi,h.so,A,K,L,J,C]
     ·linarith only[P,O,D,C]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[E,B,I,F,h.bi,A,K,L,M,J,D,C]
     ·linarith only[E,B,I,F,h.bi,h.so,A,K,L,M,J,C]
  ·linarith only[E,B,I,h.bi,h.so,A,W,K,V,L,U,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,f,ya,x,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.2
  have D:=h.q.hv.2
  have E:=h.q.hi
  have L:=h.bi
  have N:=h.q.hc
  have P:=h.q.hv.1
  have S:=h.so
  have V:=h.b0
  have g:=h.q.ha
  have YB:=high.w5
  have YC:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with W|W
  ·rcases ubS h.q.hp (by decide) (102) with I|I
   ·rcases step53 i (0) with F|F
    ·linarith only[C,P,V,A,U,f,m,s,B,la,W,I,F]
    ·linarith only[C,D,V,S,A,U,f,m,s,B,la,W,F]
   ·rcases h.bucket s with F|⟨F,R⟩|⟨F,R⟩|⟨F,R⟩
    ·rcases h.vCases with J|⟨J,YD,YK,YI,YJ,YH⟩
     ·linarith only[N,C,E,L,S,A,U,x,B,W,I,F,J]
     ·rcases ubV hb0 (by decide) (1) with K|K
      ·linarith only[s,hw,B,YD,YI,K]
      ·linarith only[N,E,D,L,A,f,d,B,I,F,YD,YH,K]
    ·linarith only[C,P,V,S,A,U,f,hw,B,la,W,F,R]
    ·linarith only[P,D,g,V,S,hw,B,W,F]
    ·linarith only[P,D,g,V,S,hw,B,W,F]
  ·rcases h.bucket s with I|⟨I,o⟩|⟨I,o⟩|⟨I,o⟩
   ·rcases h.vCases with F|⟨F,R,YG,YF,YE,j⟩
    ·rcases ubS h.q.hp (by decide) (85) with J|J
     ·rcases ubS h.q.hp (by decide) (84) with K|K
      ·linarith only[C,P,D,g,s,n,K]
      ·rcases step53 i (0) with Q|Q
       ·rcases step53 k (213) with M|M
        ·linarith only[g,B,n,W,I,J,Q,M]
        ·rcases ubV hb0 (by decide) (3) with O|O
         ·linarith only[N,C,V,L,un,U,f,s,F,J,M,O]
         ·linarith only[N,C,V,L,A,U,f,B,n,I,F,J,O]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
        ·linarith only[N,D,L,un,U,x,d,B,W,I,K,Q,M]
        ·linarith only[C,P,D,ya,s,n,J,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
      ·linarith only[N,E,L,A,U,x,B,n,W,I,F,J,K]
      ·rcases step53 k (213) with Q|Q
       ·rcases step53 i (0) with M|M
        ·linarith only[h.q.he.1,ya,YB,n,W,I,K,Q,M]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with O|O
         ·linarith only[N,D,L,un,U,x,d,B,W,I,J,M,O]
         ·linarith only[N,C,D,L,un,U,ya,B,YB,W,I,M,O]
       ·rcases ubV hb0 (by decide) (3) with M|M
        ·rcases ubS h.q.hp (by decide) (86) with O|O
         ·linarith only[N,C,E,L,A,U,s,F,K,Q,M,O]
         ·linarith only[N,C,E,L,A,U,x,B,YB,W,I,F,O]
        ·linarith only[N,C,E,L,A,U,YB,I,F,J,K,M]
    ·rcases ubS h.q.hp (by decide) (85) with J|J
     ·linarith only[C,D,s,B,YC,F,R,J]
     ·linarith only[N,E,D,L,A,f,d,B,W,I,R,j,J]
   ·linarith only[C,E,L,S,A,U,x,B,YC,n,la,I,o]
   ·rcases h.vCases with F|⟨F,R,YG,YF,YE,j⟩
    ·rcases ubV hb0 (by decide) (8) with J|J
     ·rcases ubV hb0 (by decide) (7) with K|K
      ·linarith only[C,E,V,S,A,U,f,m,B,la,I,F,K]
      ·rcases ubS h.q.hp (by decide) (255) with Q|Q
       ·linarith only[C,P,D,g,n,I,Q]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
        ·rcases step53 e (0) with O|O
         ·linarith only[E,V,S,A,U,f,m,d,B,la,I,J,O]
         ·linarith only[E,L,A,U,x,m,B,I,F,K,Q,M,O]
        ·rcases ubS h.q.hp (by decide) (256) with O|O
         ·rcases step53 i (0) with YA|YA
          ·linarith only[C,ya,n,I,M,O,YA]
          ·rcases step53 k (511) with l|l
           ·linarith only[P,D,V,S,d,K,Q,l]
           ·linarith only[C,D,L,un,U,m,I,J,M,O,YA,l]
         ·linarith only[C,E,L,S,A,U,x,m,B,I,F,J,O]
     ·linarith only[C,E,L,A,U,f,x,m,B,n,I,F,J]
    ·rcases ubV hb0 (by decide) (7) with J|J
     ·linarith only[C,E,D,V,S,A,f,m,B,I,R,j,J]
     ·rcases ubS h.q.hp (by decide) (256) with K|K
      ·linarith only[C,D,B,YC,I,F,R,K]
      ·linarith only[E,D,L,A,f,m,d,B,I,R,j,J,K]
   ·rcases h.vCases with F|⟨F,R,YG,YF,YE,j⟩
    ·linarith only[C,E,L,S,A,U,f,m,B,n,la,o,F]
    ·linarith only[C,E,L,S,A,f,m,B,YC,o,F,R,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6210 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6210 z:=by
 have h:=pay ⟨98061787,74672918,-114468408,32559457,24674872,-57234189,-32782985,4054092,8043914,10,0,-6081132,192019,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt620k6⟩⟩
 dsimp only [F6210,holds,coords,R6210,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb201k2:MixRules62 .aux 128 ⟨12329923,12329923,-23930580,6184744,11945382,-18129986,-360798,0,7256338,30476106,334027,5792261,-10476531,2576347,654418,0,157568⟩ 429390:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.hv.2
  have G:=h.q.hL
  have I:=h.q.he.2
  have M:=h.cz
  have O:=h.q.hi
  have U:=h.limit
  have YA:=h.q.he.1
  have YC:=h.q.hr
  have YD:=h.b0
  have YG:=h.pay.pole.1
  have YH:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,R,P,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,D,YJ,Q⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·rcases uqn (mix) B (by decide) with ⟨d,K,l,W⟩|⟨d,K,l,W,g⟩
   ·rcases ubS h.q.hp (by decide) (0) with J|J
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·rcases h.ucJ with ⟨N,f⟩|⟨N,f⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩
      ·linarith only[A,O,C,h.q.hs,M,E,re,R,P,B,D,Q,W,N]
      ·linarith only[A,O,h.q.hs,M,E,re,un,j,R,P,B,D,Q,W]
      ·linarith only[I,B,J,f,n]
      ·linarith only[I,B,J,f,n]
      ·linarith only[I,B,J,f,n]
      ·linarith only[I,B,J,f,n]
      ·linarith only[I,B,J,f,n]
     ·rcases step53 i (0) with N|N
      ·linarith only[A,YD,h.bi,M,E,YG,U,re,ue,ya,R,P,B,D,Q,W,S]
      ·linarith only[A,F,YC,M,E,YG,m,R,hz.hw,B,D,Q,W,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
     ·linarith only[A,O,F,YD,YH,M,E,j,uv,m,B,D,Q,W,J]
     ·linarith only[A,O,YD,YH,M,E,YG,j,m,R,B,D,Q,W,J]
   ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩
    ·linarith only[A,O,C,YD,YH,E,re,R,P,B,D,Q,W,g,J]
    ·linarith only[A,O,C,YD,YH,E,un,j,R,P,B,D,Q,W,g]
    ·linarith only[A,I,O,E,j,m,P,B,D,Q,W,g,J,V,x]
    ·linarith only[A,I,O,E,j,m,P,B,D,Q,W,g,J,V,x]
    ·linarith only[A,I,O,E,j,m,P,B,D,Q,W,g,J,V,x]
    ·linarith only[A,I,C,j,m,P,B,D,Q,W,g,J,V,x,YB]
    ·linarith only[A,C,E,j,m,P,B,D,Q,W,g,J,V,x,YB]
  ·rcases uhz (mix) B (by decide) with ⟨d,K⟩|⟨d,K,l⟩
   ·rcases h.noGPay with J|⟨J,V⟩|J
    ·linarith only[YA,C,F,YD,YH,az,hz.hw,B,J]
    ·rcases ubS h.modT (by decide) (0) with S|S
     ·linarith only[A,G,YA,C,F,M,R,P,az,B,D,K,J,V,S]
     ·linarith only[A,G,F,M,h.pay.floor,re,m,R,P,az,hz.hw,B,D,K,V]
    ·rcases h.ucJ with ⟨S,s⟩|⟨S,s⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩
     ·linarith only[A,G,F,M,re,m,R,P,az,hz.hw,B,D,K,J,s]
     ·linarith only[A,G,C,F,M,U,un,j,m,R,B,D,K,J,s]
     ·linarith only[A,G,YA,C,YC,M,U,j,m,P,B,D,K,S,o]
     ·linarith only[A,G,C,F,M,U,un,j,m,R,P,B,D,K,o]
     ·linarith only[A,G,C,F,YC,M,j,m,P,B,D,K,S,YE,o]
     ·rcases h.zero67 with N|N|N|⟨N,f⟩|N|N|N
      ·linarith only[S,N]
      ·linarith only[s,N]
      ·linarith only[A,G,YA,C,M,U,un,j,m,R,P,B,D,K,N]
      ·linarith only[A,G,C,F,YC,M,U,re,j,P,B,D,K,S,f]
      ·linarith only[A,G,C,F,YC,M,un,j,R,P,B,D,K,o,N]
      ·linarith only[A,G,C,F,YC,M,U,re,j,P,B,D,K,S,N]
      ·linarith only[A,G,YA,C,F,M,U,un,j,R,P,B,D,K,N]
     ·linarith only[A,G,I,O,M,U,un,j,m,R,B,D,K,J,o]
   ·linarith only[A,G,C,F,re,j,rb,m,R,hz.hw,B,D,K,l]
  ·obtain ⟨d,K⟩:=ugc (mix) B (by decide)
   linarith only[A,G,C,F,M,re,j,rb,m,R,hz.hw,B,D,K]
  ·obtain ⟨d,K⟩:=ugT (mix) B (by decide)
   linarith only[A,G,C,F,M,re,j,rb,m,R,hz.hw,B,D,K]
  ·rcases uqo (mix) B (by decide) with ⟨d,K,l⟩|⟨d,K,l⟩|⟨d,K⟩
   ·linarith only[A,G,I,O,YD,YH,M,E,j,uk,m,YI,B,D,l]
   ·linarith only[A,G,I,O,YD,YH,E,j,uk,m,YI,B,D,K,l]
   ·linarith only[A,G,I,O,YD,YH,M,E,j,uk,m,YI,D,d,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 S P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,g,R,j,V,x,d,l,W,f,ay,Q,rb⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hL
  have F:=h.pay.pos
  have N:=h.cz
  have U:=h.q.hv.2
  have m:=h.so
  have n:=h.b0
  have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨K,I⟩|⟨K,I,M⟩
   ·rcases hf with J|J
    ·linarith only[E,h.q.he.2,D,N,C,h.pay.floor,s,V,x,Q,S,P,lf,B,I,J]
    ·linarith only[E,o,D,n,m,N,F,R,V,W,f,Q,S,P,A,B,I,J]
   ·rcases hf with J|J
    ·linarith only[E,h.q.he.2,D,n,m,N,F,R,j,Q,S,P,B,K,M,J]
    ·linarith only[E,o,D,n,m,N,F,R,V,W,f,Q,S,P,A,B,M,J]
  ·obtain ⟨K,I,M⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with J|J
   ·linarith only[E,D,U,n,m,N,F,R,j,Q,S,P,A,B,M,J]
   ·linarith only[E,o,h.q.hv.1,n,m,N,F,C,V,W,f,Q,S,P,A,B,M,J]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨K,I,M⟩|⟨K,I⟩
   ·linarith only[D,n,m,N,F,R,j,Q,S,P,gr,her,A,O,I,M]
   ·linarith only[E,D,U,N,C,h.pay.floor,R,V,Q,P,hw,gr,her,O,K,I]
  ·obtain ⟨K,I⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[E,D,U,N,C,h.pay.floor,R,V,Q,P,hw,gr,her,A,O,I]
  ·obtain ⟨K,I⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[E,D,U,N,C,h.pay.floor,R,V,Q,P,hw,gr,her,A,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P N hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,x,U,m,V,d,n,l,f,j,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  have Q:=h.q.hv.1
  have S:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[E,D,Q,K,I,J,A,B,V,f,j,P,N,hk,hL,wx0,wx1,wx3,C]
    ·linarith only[E,S,K,I,J,A,B,U,m,P,N,hk,hL,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[E,D,Q,K,I,J,A,B,V,f,j,P,N,hk,wx0,wx1,wx3,wx7,C]
    ·linarith only[E,S,K,I,J,A,B,U,m,P,N,hk,wx0,wx1,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[E,D,Q,K,I,J,A,B,V,f,j,P,N,hk,wx0,wx1,wx3,wx7,C]
    ·rcases step53 k (20) with W|W
     ·linarith only[E,Q,K,I,J,A,x,U,P,N,hk,wx0,wx1,wx3,wx7,C,W]
     ·linarith only[E,S,h.q.hv.2,K,I,J,A,U,m,P,N,hk,wx0,wx1,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[E,D,K,I,J,A,B,s,V,n,N,hk,rv,lmu,F,wx2,wx5,C]
    ·linarith only[E,D,h.q.hs,K,I,J,A,B,n,N,hk,rv,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with O|O
   ·linarith only[D,K,I,J,A,B,V,d,f,j,o,N,hs,rv,lmu,F,y71,w71,O]
   ·rcases uca nuq with C|⟨C,g⟩
    ·linarith only[S,h.q.hv.2,K,I,J,A,U,m,o,N,hk,lmu,F,y71,w71,O,C]
    ·linarith only[D,S,K,I,J,A,B,n,o,N,hk,rv,F,y71,w71,O,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have I:=h.q.hc
  have J:=h.q.he.1
  have O:=h.cz
  have P:=high.w2
  have U:=h.q.hL
  have V:=h.so
  have W:=h.b0
  have YD:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,K,M,s⟩|⟨B,K,M⟩|⟨B,K,M⟩|⟨B,K⟩|⟨B,K,M,s⟩|⟨B,K,M⟩|⟨B,K,M,_⟩|⟨B,K⟩
   ·obtain ⟨n,j,S,YC⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[E,h.q.hv.2,h.q.ha,W,V,l,hw,A,B]
   ·obtain ⟨n,j,S⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[E,h.q.hv.2,h.q.ha,W,V,l,hw,A,B]
   ·obtain ⟨n,j,S⟩:=uqj (extra) B (by decide)
    linarith only[I,E,W,V,O,D,C,un,o,l,f,hw,A,B,K,M,S]
   ·obtain ⟨n,j⟩:=uqk (extra) B (by decide)
    linarith only[I,U,J,E,W,V,O,D,C,un,o,l,f,A,B,K,j]
   ·obtain ⟨n,j,S,YC⟩:=uql (extra) B (by decide)
    rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
    ·linarith only[I,J,E,W,V,O,D,C,o,l,f,A,la,B,K,s,YC]
    ·rcases ubS h.q.hp (by decide) (51) with Q|Q
     ·linarith only[I,E,W,V,O,D,ut,o,ya,l,f,A,B,K,s,YC,N,Q]
     ·linarith only[I,J,YD,W,V,O,D,ut,o,f,A,F,B,K,s,YC,Q]
   ·obtain ⟨n,j,S⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (44) with N|N
    ·linarith only[I,U,E,W,V,O,D,C,un,o,l,f,A,B,M,S,N]
    ·rcases step53 k (83) with Q|Q
     ·rcases h.cash67 with m|⟨m,YA⟩
      ·linarith only[I,U,E,W,V,O,D,ut,f,F,B,M,S,N,Q,m]
      ·linarith only[I,U,E,W,V,O,D,o,f,A,F,B,M,S,N,Q,m]
     ·linarith only[I,U,YD,O,D,C,ut,o,f,A,F,B,M,S,N,Q]
   ·obtain ⟨n,j,S,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨N,R⟩|⟨N,R,YB,d⟩|⟨N,R,YB,d⟩|⟨N,R,YB,d,YH⟩|⟨N,R,YB,d,YH⟩
    ·rcases h.cash67 with Q|⟨Q,YG⟩
     ·linarith only[N,Q]
     ·linarith only[I,J,O,o,f,A,P,g,F,B,K,M,S,N,R,YG]
    ·linarith only[I,J,E,O,ut,f,A,P,F,B,K,M,S,N,R,d]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[h.q.he.2,h.q.ha,l,A,P,g,R,Q]
     ·rcases h.ueM high with ⟨m,YA⟩|m|⟨m,YA,YF,YE⟩|⟨m,YA,YF,YE⟩
      ·linarith only[N,m]
      ·linarith only[YD,A,P,F,R,YB,Q,m]
      ·linarith only[I,YD,O,ut,f,A,F,B,K,M,S,N,R,YA,YF,YE]
      ·linarith only[I,YD,O,ut,f,P,high.w5,g,F,B,K,M,S,N,R,YE]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[E,h.q.hv.2,l,f,A,g,R,Q]
     ·linarith only[I,J,E,O,ut,f,A,g,F,B,K,M,S,N,R,d]
    ·linarith only[I,J,E,O,ut,f,A,g,F,B,K,M,S,N,R,d]
   ·obtain ⟨n,j⟩:=ued (extra) B (by decide)
    rcases se F B with ⟨N,R⟩|N
    ·simp only at R
     linarith only[I,U,J,O,C,h.pay.floor,un,o,f,A,P,g,F,B,j,R]
    ·linarith only[I,U,J,O,C,h.pay.floor,un,o,f,A,P,g,F,K,j,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,J,W,V,O,D,C,un,o,f,A,P,g,F,x,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,J,W,V,O,D,C,un,o,cm,f,A,P,g,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,J,W,V,O,D,C,un,o,f,A,P,g,F,x,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6228 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F6228 z:=by
 have h:=pay ⟨12329923,12329923,-23930580,6184744,11945382,-18129986,-360798,0,7256338,30476106,334027,5792261,-10476531,2576347,654418,0,157568⟩ (429390) ⟨by decide,by decide,by decide,cast76xb201k2⟩
 dsimp only [F6228,holds,coords,R6228,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb201k15:MixRules62 .aux 128 ⟨22051446,21527669,-27733073,6498119,15337949,-21835927,385937,0,9734840,23658347,490533,6280129,-13539971,4000000002,835266,0,181449⟩ 571065:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.hv.1
  have F:=h.q.hL
  have G:=h.bi
  have I:=h.q.hv.2
  have J:=h.q.he.1
  have K:=h.cz
  have N:=h.pay.pos
  have Q:=h.limit
  have U:=h.q.hi
  have g:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,R,O,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,E,YG,f⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩
  ·rcases uqn (mix) D (by decide) with ⟨x,M,l,n⟩|⟨x,M,l,n,YF⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
    ·rcases h.ucJ with ⟨V,W⟩|⟨V,W⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩
     ·linarith only[B,U,G,K,N,un,ue,R,O,kz,D,E,f,n,V]
     ·linarith only[B,U,C,h.q.hs,G,K,N,un,ut,R,O,D,E,f,n]
     ·linarith only[B,U,G,K,N,ut,ay,d,O,D,E,f,n,S,V,W,s]
     ·linarith only[B,U,G,K,N,ut,ay,d,O,D,E,f,n,S,V,W,s]
     ·linarith only[B,U,G,K,N,ut,ay,d,O,D,E,f,n,S,V,W,s]
     ·linarith only[B,U,G,K,ut,ay,d,O,D,E,f,n,S,V,W,s,YA]
     ·linarith only[B,U,G,K,ut,ay,d,O,D,E,f,n,S,V,W,s,YA]
    ·linarith only[B,U,C,G,K,N,A,Q,un,ya,R,O,D,E,f,n,S]
   ·linarith only[B,U,C,h.q.hs,G,N,A,un,R,O,D,E,f,n,YF]
  ·rcases uhz (mix) D (by decide) with ⟨x,M⟩|⟨x,M,l⟩
   ·rcases h.uCases with S|⟨S,YC,YJ,YI,YH⟩
    ·rcases h.noGPay with V|⟨V,W⟩|V
     ·linarith only[J,C,I,h.b0,h.so,az,hz.hw,D,V]
     ·linarith only[B,F,J,C,G,K,h.pay.floor,un,d,R,az,hz.hw,D,E,M,W]
     ·rcases h.ucJ with ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩
      ·linarith only[B,F,J,C,I,g,G,K,yn,ya,O,D,E,M,S,V,j]
      ·linarith only[B,F,h.q.he.2,C,G,K,A,Q,un,d,R,D,E,M,V,j]
      ·linarith only[B,F,J,C,I,G,K,A,Q,R,O,D,E,M,S,o]
      ·linarith only[B,F,h.q.he.2,C,G,K,A,Q,un,ue,R,O,D,E,M,o]
      ·linarith only[B,F,C,G,K,A,d,R,O,hz.hw,D,E,M,S,YB,o]
      ·rcases h.zero67 with P|P|P|⟨P,YE⟩|P|P|P
       ·linarith only[m,P]
       ·linarith only[j,P]
       ·linarith only[B,F,J,I,G,K,A,Q,R,O,hz.hw,D,E,M,S,P]
       ·linarith only[B,F,C,g,G,K,A,Q,un,R,O,D,E,M,P,YE]
       ·linarith only[B,F,J,I,g,G,K,A,R,O,D,E,M,S,o,P]
       ·linarith only[B,F,I,g,G,K,A,Q,d,R,O,D,E,M,S,P]
       ·linarith only[B,F,C,I,g,G,K,A,Q,R,O,D,E,M,S,P]
      ·rcases h.zero67 with P|P|P|⟨P,YE⟩|P|P|P
       ·linarith only[m,P]
       ·linarith only[j,P]
       ·linarith only[B,F,J,C,G,K,A,Q,d,R,O,D,E,M,S,P]
       ·linarith only[B,F,C,g,G,K,A,Q,un,R,O,D,E,M,P,YE]
       ·linarith only[B,F,J,C,G,K,A,un,d,R,O,D,E,M,o,P]
       ·linarith only[B,F,J,C,I,G,K,A,Q,un,R,O,D,E,M,P]
       ·linarith only[B,F,C,I,g,G,K,A,Q,R,O,D,E,M,S,P]
    ·rcases h.noGPay with V|⟨V,W⟩|V
     ·linarith only[J,C,I,h.b0,h.so,az,hz.hw,D,V]
     ·linarith only[B,F,J,C,I,G,K,h.pay.floor,R,O,az,D,E,M,S,W]
     ·rcases h.cash67 with m|⟨m,j⟩
      ·linarith only[YC,m]
      ·linarith only[B,F,J,U,C,G,K,R,O,az,D,E,M,S,YC,j]
   ·linarith only[B,F,J,C,I,G,um,ut,rb,R,O,D,E,M,l]
  ·obtain ⟨x,M⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with S|⟨S,YC⟩|S
   ·linarith only[J,C,I,h.b0,h.so,az,hz.hw,D,S]
   ·linarith only[B,F,I,G,K,h.pay.floor,re,un,d,R,az,hz.hw,D,E,M,YC]
   ·linarith only[B,F,C,G,K,A,un,d,R,O,az,hz.hw,D,E,M,S]
  ·obtain ⟨x,M⟩:=ugT (mix) D (by decide)
   linarith only[B,F,C,I,G,K,um,ut,rb,d,R,hz.hw,D,E,M]
  ·rcases uqo (mix) D (by decide) with ⟨x,M,l⟩|⟨x,M,l⟩|⟨x,M⟩
   ·linarith only[B,F,U,G,K,N,ut,uv,uk,d,kz,YD,D,E,l]
   ·linarith only[B,F,U,G,N,ut,uv,uk,d,kz,YD,D,E,M,l]
   ·linarith only[B,F,U,G,K,N,ut,uv,uk,d,kz,YD,E,x,M]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U S hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,g,W,R,V,x,d,l,j,m,ay,Q,rb⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hL
  have E:=h.pay.pos
  have J:=h.q.hv.2
  have K:=h.pay.pole.1
  have O:=h.cz
  have n:=h.so
  have o:=h.b0
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨M,F⟩|⟨M,F,N⟩
   ·rcases hf with I|I
    ·linarith only[D,J,h.q.hK,h.bi,O,h.pay.floor,W,R,V,x,Q,U,S,lf,B,F,I]
    ·linarith only[D,s,C,o,n,O,E,K,f,V,j,m,Q,U,A,B,F,I]
   ·rcases hf with I|I
    ·linarith only[D,C,o,n,O,E,K,f,R,Q,U,S,B,M,N,I]
    ·linarith only[D,s,C,o,n,O,E,K,f,V,j,m,Q,U,A,B,N,I]
  ·obtain ⟨M,F,N⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with I|I
   ·linarith only[D,C,J,o,n,O,E,W,R,Q,U,S,A,B,N,I]
   ·linarith only[D,s,C,o,n,O,E,K,f,V,j,m,Q,U,A,B,N,I]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨M,F,N⟩|⟨M,F⟩
   ·linarith only[C,J,o,n,O,E,W,R,Q,S,gr,her,A,P,F,N]
   ·linarith only[D,C,J,h.bi,O,h.pay.floor,W,R,V,Q,S,hw,gr,her,P,M,F]
  ·obtain ⟨M,F⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[D,C,J,h.bi,O,h.pay.floor,W,R,V,Q,S,hw,gr,her,A,P,F]
  ·obtain ⟨M,F⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[D,C,J,h.bi,O,h.pay.floor,W,R,V,Q,S,hw,gr,her,A,B,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev S U hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,l,W,m,j,uk,g,ue,o,s,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.1
  have I:=h.q.hc
  have J:=h.cz
  have N:=h.so
  have O:=h.b0
  have P:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (66) with K|K
     ·linarith only[h.q.he.2,h.q.hv.1,P,h.q.ha,S,hs,wx0,E,K]
     ·linarith only[I,D,C,O,N,J,A,B,f,j,o,s,S,hk,hL,wx0,wx1,wx3,E]
    ·linarith only[I,C,P,O,N,J,A,W,m,S,U,hk,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[I,D,C,O,N,J,A,B,f,j,o,s,S,hk,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,C,P,O,N,J,A,W,m,S,U,hk,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,D,C,O,N,J,A,B,f,j,o,s,S,hk,wx0,wx1,wx3,wx7,E]
    ·rcases ubS h.q.hp (by decide) (31) with K|K
     ·linarith only[I,h.q.he.2,P,O,N,J,A,l,W,S,hk,wx0,wx1,wx3,wx7,E,K]
     ·rcases h.cash67 with V|⟨V,YA⟩
      ·linarith only[I,D,C,O,N,J,A,W,U,hk,F,wx1,wx3,wx7,K,V]
      ·linarith only[I,D,C,O,N,J,A,m,U,hk,F,wx1,wx3,wx7,K,V]
   ·rcases nu with E|E
    ·linarith only[I,D,C,h.bi,J,A,B,f,j,uk,U,hs,rv,lmu,F,wx2,wx5,E]
    ·linarith only[I,D,C,h.q.hs,h.bi,J,A,B,W,g,hk,rv,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[D,C,h.q.hs,O,N,J,A,B,f,j,n,hk,rv,lmu,F,y71,w71,Q]
   ·rcases uca nuq with E|⟨E,d⟩
    ·linarith only[C,P,O,N,J,A,B,m,n,U,hk,lmu,F,y71,w71,Q,E]
    ·rcases h.vCases with K|⟨K,YE,YD,YC,YB,x⟩
     ·linarith only[D,C,h.q.hr,h.q.hs,h.bi,J,A,B,g,n,hk,F,y71,w71,Q,E,K]
     ·linarith only[C,O,N,J,A,B,n,U,hk,rv,F,y71,w71,E,d,K,x]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pos
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have F:=h.q.he.1
  have J:=h.q.hi
  have M:=h.cz
  have N:=h.q.hv.1
  have Q:=h.q.hL
  have R:=high.w2
  have f:=h.b0
  have m:=h.bi
  have x:=h.so
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,P,K,YH⟩|⟨B,P,K⟩|⟨B,P,K⟩|⟨B,P⟩|⟨B,P,K,YH⟩|⟨B,P,K⟩|⟨B,P,K,_⟩|⟨B,P⟩
   ·obtain ⟨YB,o,V,YK⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[N,YC,h.q.ha,f,x,hg,hw,A,B]
   ·obtain ⟨YB,o,V⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[N,YC,h.q.ha,f,x,hg,hw,A,B]
   ·obtain ⟨YB,o,V⟩:=uqj (extra) B (by decide)
    linarith only[D,N,f,M,C,E,g,av,hg,l,hw,A,la,B,P,K,V]
   ·obtain ⟨YB,o⟩:=uqk (extra) B (by decide)
    linarith only[D,Q,F,J,f,M,C,E,g,av,hg,l,A,la,B,P,o]
   ·obtain ⟨YB,o,V,YK⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (51) with S|S
    ·linarith only[D,N,f,M,C,E,av,yn,ya,hg,l,A,la,B,P,YH,YK,S]
    ·linarith only[D,F,J,f,x,M,C,g,av,l,A,I,B,P,YH,YK,S]
   ·obtain ⟨YB,o,V⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (44) with S|S
    ·linarith only[D,Q,N,f,M,C,E,av,yn,ya,hg,l,A,la,B,K,V,S]
    ·rcases h.cash67 with O|⟨O,U⟩
     ·rcases h.vCases with W|⟨W,YI,YL,YP,YO,YN⟩
      ·rcases h.ueM high with ⟨n,YA⟩|n|⟨n,YA,YG,YF⟩|⟨n,YA,YG,YF⟩
       ·linarith only[O,n]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
        ·linarith only[D,Q,F,J,f,x,M,C,g,I,B,K,V,S,O,W]
        ·linarith only[ya,n,YE]
       ·rcases ubS h.q.hp (by decide) (45) with YE|YE
        ·linarith only[D,Q,J,f,x,M,C,g,hg,A,B,K,V,O,W,YA,YE]
        ·linarith only[D,Q,F,J,f,x,M,C,g,I,B,K,V,O,W,YE]
       ·linarith only[D,Q,h.q.he.2,N,f,x,M,C,h.pay.floor,g,hg,A,B,K,V,O,YG]
      ·linarith only[D,Q,J,m,M,C,E,l,A,I,B,K,V,S,W,YI,YN]
     ·rcases h.uCases with W|⟨W,YI,YL,YP,YO⟩
      ·linarith only[D,Q,F,J,f,x,M,C,l,I,B,K,V,S,O,W]
      ·linarith only[D,Q,F,J,N,f,x,M,C,uv,hg,A,B,K,V,O,YL]
   ·obtain ⟨YB,o,V,_⟩:=uiO (extra) B (by decide)
    rcases h.vCases with S|⟨S,d,YT,YS,YR,YQ⟩
    ·rcases h.ubv high with ⟨O,U⟩|⟨O,U,s,j⟩|⟨O,U,s,j⟩|⟨O,U,s,j,YJ⟩|⟨O,U,s,j,YJ⟩
     ·rcases h.cash67 with W|⟨W,YI⟩
      ·linarith only[O,W]
      ·linarith only[D,F,m,M,av,l,A,R,lm,I,B,P,K,V,S,U,YI]
     ·rcases step53 p (373) with W|W
      ·linarith only[D,N,YC,m,M,g,A,I,B,P,K,V,O,U,s,j,W]
      ·linarith only[D,F,m,M,g,yn,ya,A,lm,I,B,P,K,V,S,O,U,j]
     ·rcases ubS h.q.hp (by decide) (42) with W|W
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,S,U,W]
      ·rcases h.ueM high with ⟨n,YA⟩|n|⟨n,YA,YG,YF⟩|⟨n,YA,YG,YF⟩
       ·linarith only[O,n]
       ·linarith only[J,A,I,S,U,s,W,n]
       ·linarith only[D,J,m,M,g,A,I,B,P,K,V,S,O,U,YA,YG,YF]
       ·linarith only[D,J,m,M,g,A,lm,I,B,P,K,V,S,O,U,W,YF]
     ·linarith only[D,F,N,m,M,g,l,A,lm,I,B,P,K,V,O,U,j]
     ·linarith only[D,F,N,m,M,g,l,A,lm,I,B,P,K,V,O,U,j]
    ·rcases h.ubv high with ⟨O,U⟩|⟨O,U,s,j⟩|⟨O,U,s,j⟩|⟨O,U,s,j,YJ⟩|⟨O,U,s,j,YJ⟩
     ·linarith only[YR,O]
     ·linarith only[D,J,m,M,E,l,A,R,I,B,P,K,V,S,d,YQ,j]
     ·linarith only[h.q.he.2,J,R,S,d,s]
     ·linarith only[l,R,S,d,U]
     ·linarith only[l,R,S,d,U]
   ·obtain ⟨YB,o⟩:=ued (extra) B (by decide)
    rcases se I B with ⟨S,d⟩|S
    ·simp only at d
     rcases h.cash67 with O|⟨O,U⟩
     ·linarith only[D,Q,N,YC,m,M,h.pay.floor,g,yn,ya,l,R,lm,I,B,o,d,O]
     ·linarith only[D,Q,F,J,m,M,av,l,A,R,lm,I,B,o,d,O,U]
    ·linarith only[D,Q,YC,m,M,E,h.pay.floor,un,av,l,A,R,lm,I,P,o,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[Q,F,J,f,x,M,C,E,un,av,A,R,lm,I,YD,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[Q,F,J,f,x,M,C,E,un,av,cm,A,R,lm,I,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases ubV hb0 (by decide) (26) with YM|YM
   ·linarith only[Q,F,J,f,M,C,E,g,av,A,R,lm,la,I,YD,y,y2]
   ·linarith only[Q,F,J,N,m,M,C,E,h.pay.floor,g,av,cm,R,lm,y,y2,YM]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6246 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F6246 z:=by
 have h:=pay ⟨22051446,21527669,-27733073,6498119,15337949,-21835927,385937,0,9734840,23658347,490533,6280129,-13539971,4000000002,835266,0,181449⟩ (571065) ⟨by decide,by decide,by decide,cast76xb201k15⟩
 dsimp only [F6246,holds,coords,R6246,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
