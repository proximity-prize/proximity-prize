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
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lB {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0<=d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private theorem xx3 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.VLI hc ha h
private theorem qMO {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FMm hc ha h
private theorem xcJ {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.jI5 hc ha hz h
private theorem _lXa {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfXa hc ha h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCIk (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):F456 z:=
 let d:Line53:=⟨100000000,62094167,-100000000,45795518,39079658,-84761384,-16298649,0,6356848,-5498372,0,100000000,-28601835,5384580,1940443,1683161,638099⟩
 _lC 2 d 783638 (by decide +kernel) (pay d 783638 ⟨by decide,by decide,by decide,uDDZ⟩)
theorem uAwT (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=T0 256 z d+C*z.mix):F457 z:=le_refl (0:ℚ)
theorem uAfe (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F458 z:=le_refl (0:ℚ)
theorem uCIl (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=
 let d:Line53:=⟨90249074,82105056,-95804925,19675076,58163586,-77835350,-14899985,0,3368318,100000000,1812613,-18481751,-31840321,0,2986327,0,666658⟩
 _lB 2 d 1672202 972922 (by decide +kernel) (pay d 1672202 972922 ⟨by decide,by decide,by decide,uDCi⟩)
theorem uAwU (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F460 z:=le_refl (0:ℚ)
theorem uAwV (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F461 z:=le_refl (0:ℚ)
theorem uAff (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F462 z:=le_refl (0:ℚ)
theorem VxG (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):Fgz z:=le_refl (0:ℚ)
theorem uCIm (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F464 z:=le_refl (0:ℚ)
theorem VTZ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):FZb z:=
 let d:Line53:=⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩
 _lC 1 d 157589 (by decide +kernel) (pay d 157589 ⟨by decide,by decide,by decide,uB7u⟩)
theorem uAwW (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F466 z:=le_refl (0:ℚ)
theorem uAwX (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F467 z:=le_refl (0:ℚ)
theorem uCIn (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F468 z:=le_refl (0:ℚ)
theorem VKz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=T0 512 z d+C*z.mix):XiM z:=le_refl (0:ℚ)
theorem uCIp (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F470 z:=le_refl (0:ℚ)
theorem uCIq (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F471 z:=le_refl (0:ℚ)
theorem uAwY (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F472 z:=le_refl (0:ℚ)
theorem uAfh (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F473 z:=
 let d:Line53:=⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩)
theorem uAwZ (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F474 z:=le_refl (0:ℚ)
theorem uCIr (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F475 z:=
 let d:Line53:=⟨100000000,57695968,-90911266,20084534,25428766,-45509455,-12367858,4488623,100000000,100000000,0,100000000,-13559669,3032,1346607,11546,908134⟩
 xx3 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDD8⟩)
theorem uCIs (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F476 z:=le_refl (0:ℚ)
theorem uCIt (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F477 z:=le_refl (0:ℚ)
theorem uCIu (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F478 z:=
 let d:Line53:=⟨100000000,59180678,-92752444,23004024,23680485,-46647515,-15121788,4604130,100000000,100000000,0,100000000,-11495079,100000000,500669,961614,1103984⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDES⟩)
theorem uCIv (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F479 z:=le_refl (0:ℚ)
theorem uCIw (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F480 z:=
 let d:Line53:=⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDQ⟩)
theorem FyR (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F481 z:=
 let d:Line53:=⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDQ⟩)
theorem uAfj (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F482 z:=le_refl (0:ℚ)
theorem uCIx (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F483 z:=le_refl (0:ℚ)
theorem uCIy (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F484 z:=le_refl (0:ℚ)
theorem uCIz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):F485 z:=
 let d:Line53:=⟨62978071,105541,-100000000,21792847,28312694,-16166069,-14669782,0,882466,0,382066,472129,-13065934,103892,1687570,0,807280⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFO⟩)
theorem uCI0 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F486 z:=le_refl (0:ℚ)
theorem uCI1 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F487 z:=
 let d:Line53:=⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩
 xx3 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDJ⟩)
theorem uCI2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=T0 2048 z d+C*z.mix):F488 z:=le_refl (0:ℚ)
theorem uCI3 (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 32 d E -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F489 z:=le_refl (0:ℚ)
theorem uCI4 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F490 z:=le_refl (0:ℚ)
theorem uCI5 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=T0 2048 z d+C*z.mix):F491 z:=le_refl (0:ℚ)
theorem uCI6 (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F492 z:=le_refl (0:ℚ)
theorem VNb (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):jXU z:=
 let d:Line53:=⟨100000000,85231226,-100000000,14503278,79140419,-93609635,1790674,0,24585123,-28057121,2856521,22527988,-58045554,0,4185489,0,1401116⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDY⟩)
theorem uCI7 (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .a 32 d E -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F494 z:=
 let d:Line53:=⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩
 _lXa 1 d 48697136 (by decide +kernel) ha (pay d 48697136 (by decide) (by decide) (by decide) uDFV)
theorem uCI8 (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F495 z:=le_refl (0:ℚ)
theorem uAwb (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=T0 1024 z d+C*z.mix):F496 z:=le_refl (0:ℚ)
theorem uCI9 (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F497 z:=le_refl (0:ℚ)
theorem uCJA (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F498 z:=le_refl (0:ℚ)
theorem uAfk (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):F499 z:=le_refl (0:ℚ)
theorem uAwc (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F500 z:=
 let d:Line53:=⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEM⟩)
theorem uCJB (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F501 z:=le_refl (0:ℚ)
theorem uCJC (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F502 z:=
 let d:Line53:=⟨100000000,63746741,-100000000,22264995,27740021,-7025547,-14790704,-331,1415468,-13088291,0,100000000,-13485812,0,1141498,5999,221779⟩
 xcJ 1 d 1158492 662 (by decide +kernel) ha hz (pay d 1158492 ⟨by decide,by decide,by decide,uDDA⟩)
theorem uCJD (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F503 z:=le_refl (0:ℚ)
theorem uAwd (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=T0 256 z d+C*z.mix):F504 z:=le_refl (0:ℚ)
theorem uCJE (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F505 z:=le_refl (0:ℚ)
theorem Vin (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):Fm7 z:=le_refl (0:ℚ)
theorem uCJG (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F507 z:=
 let d:Line53:=⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩
 xx3 1 d 661304 (by decide +kernel) ha (pay d 661304 ⟨by decide,by decide,by decide,uBDF⟩)
theorem uCJH (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F508 z:=le_refl (0:ℚ)
theorem uCJI (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F509 z:=
 let d:Line53:=⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC8⟩)
theorem xfw (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):xfK z:=
 let d:Line53:=⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC8⟩)
end uga.Frame
section
namespace ube.ubf
theorem zD9:JRulesB72 .d .psi 64 ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ 54141254 0:=by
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
  obtain ⟨I,G,m,j⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩:=cost
  obtain ⟨YB,O,YL,YF⟩|⟨YB,O,YL,YF,YE⟩:=uqn (mix) I (by decide);obtain ⟨V,l⟩|⟨V,l⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩|⟨V,l,YK,YP⟩:=h.ucJ;exact Zmx 14 h.q.hs I U o m J j G YF B V A d F D;obtain R|⟨R,s⟩:=h.neg hz;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmx 7 YI YH I U o m J j YF B G W A F D d;exact ZfW 26 K V N ya W I U m J j YF B G F A D R;exact Zmx 9 Q I o m J j YF B G W A D R F d;exact ZfX 26 I V W l YK U m J j YF B G ez M A F
  exact ZfX 26 I V W l YK U m J j YF B G ez M A F;obtain R|⟨R,s⟩:=h.neg hz;exact ZfX 26 I V W l YK U m J j YF B G ez M A F;exact ZfW 22 m J j YF B G W ez av A d I l yn ya R F;exact ZeO 12 V YK W YP l I U m j YF B G F D M A;exact ZeO 14 V YK W YP l I U m j YF B G ez F A D;obtain V|V:=step53 k (-1);exact Zmx 3 I YH ez re m J j YE B G YI W A uk d V;obtain R|⟨R,s⟩|R:=h.noGPay;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmx 5 YM I U o ue m J j YE B G d F n A
  exact ZfW 25 K N ya I U o ue m J j YE B G d F n A;exact Zmx 6 YM I U o ue m J j YE B G d F R A;obtain ⟨N,g⟩|⟨N,g⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩|⟨N,g,YG,YO⟩:=h.ucJ;exact Zmx 6 YM I U o ue m J j YE B G d F N A;exact Zmx 8 YI YH I U o m J j YE B G W A F D d;exact ZfX 27 I N W g YG U m J j YE B G ez M A F;exact ZfX 27 I N W g YG U m J j YE B G ez M A F;exact ZfX 27 I N W g YG U m J j YE B G ez M A F;exact ZeO 13 N YG W YO g I U m j YE B G F D M A;exact ZeO 15 N YG W YO g I U m j YE B G ez F A D
  obtain ⟨YB,O⟩|⟨YB,O,YL⟩:=uhz (mix) I (by decide);obtain V|⟨V,l⟩|V:=h.noGPay;exact ZeO 10 um az W V I hz.hw E J G O B C A ez Q D;exact ZeP 2 U l h.pay.floor az I hz.hw o ez E G O B C D d A;obtain ⟨R,s⟩|⟨R,s⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩:=h.ucJ;exact ZeP 5 U s V az I hz.hw ez o E G O B C D A d;exact ZeP 0 I V s E G O B C K o ez M W A F d;obtain N|N|N|N|⟨N,g⟩|N|N|N:=h.ucM;exact yk 8 R N;exact gk 0 s N;exact ZeO 20 R W E x G O B C I U F N Q P A D
  exact ZeP 22 d ue W N K I U E G O B C P A Q D;exact ZeP 10 F g K I U E G O B C o W d D P A;exact ZeP 16 F R W N I YC U E G O B C P Q D A;exact ZeP 12 F N K I U E o W d G O B C D A P;exact ZeP 18 F R W N K I U E G O B C Q A D P;obtain N|N|N|⟨N,g⟩|N|N|N:=h.zero67;exact yk 8 R N;exact gk 0 s N;exact ZeP 24 d ue W N K I U E G O B C P A Q D;exact ZeP 11 F g K I U E G O B C o Q W A D d;exact ZeO 9 x N E G O B C I U F o Q W A d D;exact ZeP 13 F N K I U E G O B C W A o Q D d;exact ZeP 19 F R W N K I U E G O B C Q A D P
  exact ZeP 21 P d ue x I YC U re W E G O B C D A;obtain N|⟨N,g,YG,YO,YU,YT⟩:=h.vCases;obtain f|⟨f,YA⟩:=h.neg hz;obtain S|S|S|⟨S,YN⟩|S|S|S:=h.zero67;exact yk 8 R S;exact gk 0 s S;exact ZeP 17 F R W S K I U E G O B C P A Q D;exact ZeP 23 d ue W YN K I U E G O B C re D P A;exact ZeP 8 ue x S U hz.hw I E G D W d O B C P A;exact ZeP 25 d ue W S K I U E re G O B C D A P;exact ZeP 26 d ue W S K U hz.hw I E G O B C D A P;obtain S|S|S|⟨S,YN⟩|S|S|S:=h.zero67;exact yk 8 R S;exact gk 0 s S
  exact ZeO 17 R W E S G O B C K I A re P F N f;exact ZeO 16 R W E YN G O B C K I re P A F f N;exact ZfW 23 E S G O B C I ue F P W yn ya A d N f;exact ZeO 19 R W E S G O B C K I A re P F f N;exact ZeP 9 S E G K O B C ue F W I A P d f N;exact ZeO 7 V x I E G O B C n A o Q F g d N;obtain N|⟨N,g⟩:=h.neg hz;obtain f|⟨f,YA,YD,YJ,YR,YQ⟩:=h.vCases;obtain S|S|S|⟨S,YN⟩|S|S|S:=h.zero67;exact yk 8 R S;exact gk 0 s S;exact ZeP 17 F R W S K I U E G O B C P A Q D;exact ZeP 23 d ue W YN K I U E G O B C re D P A
  exact ZeP 27 d ue x S W U hz.hw I E G C O B D P A;exact ZeP 25 d ue W S K I U E re G O B C D A P;exact ZeP 19 F R W S K I U E G O B C Q A D P;exact ZeO 1 E x G O B C YB YC n A F YA o Q d f;obtain f|⟨f,YA,YD,YJ,YR,YQ⟩:=h.vCases;obtain S|S|S|⟨S,YN⟩|S|S|S:=h.zero67;exact yk 8 R S;exact gk 0 s S;exact ZeO 18 R W E S G O B C K I A re P F N f;exact ZeO 16 R W E YN G O B C K I re P A F N f;exact ZfW 24 E S G O B C I ue F P W yn ya A d N f;exact ZeO 19 R W E S G O B C K I A re P F N f
  exact ZeP 9 S E G K O B C ue F W I A P d N f;exact ZeO 2 E x G O B C I N n A o Q F YA d f;obtain V|⟨V,l⟩|V:=h.noGPay;exact ZeO 11 um az W V I hz.hw E J G YL B C A ez Q D;exact ZeP 3 U l h.pay.floor az I hz.hw o ez E G YL B C D d A;exact ZeP 7 U V az I hz.hw ez o E G YL B C d n A D
  obtain ⟨YB,O⟩:=ugc (mix) I (by decide);obtain V|⟨V,l⟩|V:=h.noGPay;exact Zae 12 Q I V az YH hz.hw YI h.q.hv.2 D;exact ZeP 4 U l h.pay.floor az I hz.hw o ez E G O B C D d A;obtain ⟨R,s⟩|⟨R,s⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩|⟨R,s,YC,x⟩:=h.ucJ;exact ZeP 6 U s V az I hz.hw ez o E G O B C D A d;exact ZeP 1 I V s E G O B C K o ez M W A F d;exact ZeP 15 F x K I U E G O B C o Q W d A D;exact ZeO 3 E x G O B C I K U o M F W A D d;exact ZeP 20 P ue x I YC U o E G O B C W d A D
  exact ZeO 8 V x I E G K o ez M O B C W A F d;exact ZeO 0 E x G O B C I U K o ez M F W A d
  obtain ⟨YB,O⟩:=ugT (mix) I (by decide);exact Zmx 10 Q rb I U o E G O B C W um A h.q.hv.2 D;obtain ⟨YB,O,YL⟩|⟨YB,O,YL⟩|⟨YB,O⟩:=uqo (mix) I (by decide);exact Zmx 15 uk W O J G YL B C I YM kz ez F A M;exact Zmx 16 uk W E J G YL B C I YM kz ez F A M;obtain V|V:=ubS h.q.hp (by decide) (15);exact Zai 7 D YB YM ez V;obtain R|⟨R,s,YC,x,YV,YS⟩:=h.vCases;obtain N|N:=ubV hb0 (by decide) (-3);exact Zmx 12 E J G O N YM uk d B C F n A M R
  obtain ⟨f,YA⟩|⟨f,YA⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩|⟨f,YA,YD,YJ⟩:=h.ucJ;exact Zmx 4 YH G O N uk E YI J B C f A V M F R;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfW 21 YH N f W G O YA V E J C B YI S ay A F R;exact Zmx 13 N f G O YH W E J B C YI V M A F R;exact ZeO 4 YB f G h.pay.floor O YD YA YH W E B C ez YI R A M;exact ZeO 6 YB f G YJ O YD YA YH W E B C F YI A R M;exact ZeO 4 YB f G h.pay.floor O YD YA YH W E B C ez YI R A M
  exact ZeO 5 YB f G YJ O YD YA YH W E B C F YI A R M;exact ZeP 14 F YB f YJ G O YH YD YA W E B C R YI A M;exact Zmx 11 E J G O B C YM n V ez kz R A YS F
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
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩:=cost
  obtain ⟨O,M⟩|⟨O,M,N⟩:=ulh (ucN mix hp) C (by decide);obtain I|I:=hf;exact Zmy 23 J F M h.pay.floor D f K U uk un B A V n I W E;exact Zpq 9 C F M R I J D K U f o E S B d g A Q W;obtain I|I:=hf;exact Zpr 13 O F R J D N K V l m B U S A I E W;exact Zpq 10 C F R I J D K N U f o E S B d g A Q W
  obtain ⟨O,M,N⟩:=uet (ucN mix hp) C (by decide);obtain I|I:=hf;exact Zpr 12 C R J D F N K V l m B U S A I E W;obtain j|j:=h.far1 W more C;obtain x|x:=ubS h.q.hp (by decide) (35);obtain s|s:=step53 e (0);exact Zam 12 o C R V S I h.q.ha W x s;exact Zpq 0 C R I j D F K N U f o E S B d g A W s;exact Zpq 4 f C m U R I j F D N K S d g A V x Q E;exact Zpq 3 f C m R I J D V F N K U E S d g A Q j;obtain ⟨O,M,N⟩|⟨O,M⟩:=umh (ucN mix hp) C (by decide);obtain I|I:=hf
  exact Zpr 14 C P R J D N V l m B U M S A I E W;exact Zmy 26 C P U R I J D N f un M S B V A her Q E;exact Zmy 22 J h.pay.floor f P M K m B U O gr hw her A V n E
  obtain ⟨O,M⟩:=uqh (ucN mix hp) C (by decide);exact Zmy 21 J h.pay.floor f P M K m B U C gr hw her A V n E
  obtain ⟨O,M⟩:=uqi (ucN mix hp) C (by decide);exact Zmy 20 J h.pay.floor f F M K m B U C gr hw her A V n E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;exact ZjT 14 m F hk J Q hX B S wx1 wx3 E hL wx0 D K f V U A C;exact Zmy 15 x hk J Q hX B wx1 wx3 E hL S h.q.he.2 K F wx0 A D U;obtain F|F:=nu;exact ZjT 15 m F hk J Q wx2 B S wx3 wx7 E wx1 wx0 D K f V U A C
  exact Zmy 16 x hk J Q wx2 B wx3 wx7 E wx1 S h.q.he.2 K F wx0 A D U;obtain F|F:=nu;exact ZjT 16 m F hk J Q wx2 B S wx3 wx7 E wx1 wx0 D K f V U A C;obtain P|⟨P,YI,YH,YG,YF,s⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (15);exact ZfY 3 n S hk J Q O F wx2 B wx3 wx7 E wx1 K P A wx0 U;exact Zpr 16 n hk J Q wx2 B wx3 wx7 E wx1 K I A D P O C;exact Zmy 19 wx2 B J hs wx3 wx7 E wx1 S h.q.hv.2 K N F wx0 A D s U;obtain F|F:=nu;exact ZjT 18 xmu B wx2 wx5 E lmu F J hs I S C K f V N d g A D
  obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpr 15 wx1 B J hs wx2 wx5 E wx0 S ue K N I A d D g;obtain O|⟨O,o,YE,YD,YC,YB⟩:=h.vCases;obtain j|⟨j,YA⟩:=uca nuq;exact ZfY 2 n hk J Q wx1 F S B wx2 wx5 E wx0 K j I A C O;exact Zpq 11 l hk J Q wx1 wx2 B wx5 E wx0 K A C h.limit D P V I O;exact Zac 3 V P o
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67;obtain W|W:=nu;exact ZjT 17 hs J W hX B y71 w71 lmu hL cm m h.q.hv.1 K D N f V A C I;exact ZfY 1 h.q.hs l hk J Q xmu y71 w71 lmu W rv B cm K I D A C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨E,N,S,YK⟩|⟨E,N,S⟩|⟨E,N,S⟩|⟨E,N⟩|⟨E,N,S,YK⟩|⟨E,N,S⟩|⟨E,N,S,_⟩|⟨E,N⟩:=one
  obtain ⟨x,f,W,YE⟩:=wcn (extra) E (by decide);exact Zaa 7 D YH E B YA YB hw s hg
  obtain ⟨x,f,W⟩:=wco (extra) E (by decide);exact Zaa 14 D YH E B YA YB hw s hg
  obtain ⟨x,f,W⟩:=uqj (extra) E (by decide);obtain P|P:=ubS h.q.hp (by decide) (31);exact Zah 7 n E YA s B P YB YH D hg;exact Zap 25 D ie E YA YB P hw s
  have ineq:=ex rfl rfl F E
  obtain ⟨x,f⟩:=uqk (extra) E (by decide);obtain P|P:=ubS h.q.hp (by decide) (28);exact Zmy 10 ie YA E B P C O N ineq J M s Q A av D un hg;obtain R|R:=step53 k (35);exact Zmy 12 av E B ut YA ie P C N O ineq J M A F s R D;obtain o|⟨o,YI,YQ,YJ,Yx,Yf⟩:=h.vCases;exact Zpq 5 av E ut B C N O ineq J M hg yn ya A I R K o;exact Zmy 24 C O N ineq J M E Q A B P ie o YI Yf F K
  obtain ⟨x,f,W,YE⟩:=uql (extra) E (by decide);obtain P|P:=ubS h.q.hp (by decide) (25);exact Zmy 11 ie YA E B P S O YK YE J N s Q A av D un hg;exact Zmy 13 av E B YA ut S O YK YE J N s A ie P I F K
  obtain ⟨x,f,W⟩:=uqm (extra) E (by decide);obtain P|⟨P,V,YF,YD,YR,YU⟩:=h.vCases;obtain R|R:=ubS h.q.hp (by decide) (21);exact Zah 23 n E YA s B R YB YH D hg;obtain o|o:=ubS h.q.hp (by decide) (22);obtain j|j:=step53 i (0);exact Zpq 7 av E ut la B o N S O W J M A yn ya D s j hg;exact Zmy 14 av E B YA ut N O S W J M s A R ie D F j;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpq 8 av ut N S O W J M E A B j ay o I K F P;exact Zpq 6 av E ut YA B N O S W P J M K s j ya hg A I
  obtain R|R:=ubS h.q.hp (by decide) (22);exact Zal 2 n E YD B R V hg;exact Zmy 18 N O S W J M E Q A B R ie P V YU F K
  obtain ⟨x,f,W,_⟩:=uiO (extra) E (by decide);obtain ⟨P,V⟩|⟨P,V,YF,YD⟩|⟨P,V,YF,YD⟩|⟨P,V,YF,YD,YR⟩|⟨P,V,YF,YD,YR⟩:=h.ubv high;exact ZfY 5 U V h.pay.floor av E B lm C S W J N A ie I K F;obtain R|R:=ubS h.q.hp (by decide) (20);exact Zaj 6 n lm R YB D YH hg;obtain o|o:=ubS h.q.hp (by decide) (21);obtain j|j:=step53 i (0);exact Zpq 2 B P ut YD E YF o C S W J N A D hg yn ya j;exact ZfY 9 P V ut YD E B C S W J N A R ie YB F j;obtain j|⟨j,YW,Ys,Yo,Yn,YV⟩:=h.vCases
  obtain ⟨YC,YP⟩|YC|⟨YC,YP,YT,YO⟩|⟨YC,YP,YT,YO⟩:=h.ueM high;exact yk 8 P YC;exact ZfY 12 P ut C YD S W J N E A K B YC j o I F;exact ZfY 11 P o ut YO E V B C S W J N YP A K F j;exact Zmy 5 B P YT ut YO E V o C S W J N A K F j;exact Zmy 25 C YD S W J N E Q A B YW YV o ie j K F;obtain R|⟨R,m,YG,g,YM,Yd⟩:=h.vCases;obtain ⟨o,YI⟩|o|⟨o,YI,YQ,YJ⟩|⟨o,YI,YQ,YJ⟩:=h.ueM high;exact yk 8 P o;obtain j|j:=ubS h.q.hp (by decide) (21);obtain YC|YC:=step53 i (0);obtain YL|YL:=step53 e (0)
  exact Zap 0 K lm YF U V hg j YL;obtain YN|YN:=step53 k (53);exact Zak 1 B E lm YL F YC YN;exact Zmy 6 B P YD E ut C S W J N YH F YL A h.bi s R YN;exact gk 8 n V R YC;exact ZaC 8 K V YF B j F R o;exact Zmy 2 B P ut YJ E YQ C S W J N A V K YI F R;obtain j|j:=ubS h.q.hp (by decide) (21);exact Zal 9 n lm V R j YI hg;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zpq 13 P ut C YJ S W J N E A B YC ay j V K F R;exact Zpq 1 B P ut YJ E high.w5 C S W J N YC ya V A K F R;exact Zag 9 n YF U K m R
  exact ZfY 14 P V ut YD E B lm C S W J N ie D A I F;exact ZfY 14 P V ut YD E B lm C S W J N ie D A I F
  obtain ⟨x,f⟩:=ued (extra) E (by decide);obtain ⟨P,V⟩|P:=se F E;simp only at V;obtain ⟨R,m⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g,YM⟩|⟨R,m,YG,g,YM⟩:=h.ubv high;exact ZfY 6 U m h.pay.floor av E B lm C V f J M A ie I K F;exact Zmy 3 B R ut g E m U C V f J M A I K D F;exact Zmy 27 high.w5 R m ut g lm E U ie C V f J M A K F;exact ZfY 15 R m ut g E B lm C V f J M ie D A I F;exact ZfY 15 R m ut g E B lm C V f J M ie D A I F;obtain ⟨R,m⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g⟩|⟨R,m,YG,g,YM⟩|⟨R,m,YG,g,YM⟩:=h.ubv high
  exact ZfY 7 U m h.pay.floor av P B lm C N f J M A ie I K F;exact Zmy 4 B R ut g P m U C N f J M A I K D F;exact ZfY 0 high.w5 R m ut g lm P U ie C N f J M A K F;exact ZfY 16 R m ut g P B lm C N f J M ie D A I F;exact ZfY 16 R m ut g P B lm C N f J M ie D A I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YS⟩|l:=hb2 F;exact Zmy 8 YA l la B av C O y M K y2 d D Q A s F I;exact Zmy 7 YA l la B av C O y K y2 YS d D Q A s F I;obtain ⟨x,f⟩|⟨x,f,W,YE⟩|⟨x,f,W,YE⟩|⟨x,f,W,YE,Yj⟩|⟨x,f,W,YE,Yj⟩:=h.ubv high;exact ZfY 8 U f h.pay.floor av l B lm C y y2 M d A ie I K F;obtain P|P:=ubS h.q.hp (by decide) (42);exact Zpq 12 x f ut YE l U B P C yn ya y y2 M d A F D;exact ZfY 10 x f W ut YE l B P ie C y y2 M d A F K;obtain P|⟨P,V,YF,YD,YR,YU⟩:=h.vCases
  obtain R|R:=ubS h.q.hp (by decide) (42);exact Zal 11 n lm f P R YH F;exact ZfY 13 x ut C YE y y2 M d l B lm R f A K F P;exact Zag 9 n W U K V P;exact ZfY 17 x f ut YE l B lm C y y2 M d ie D A I F;exact ZfY 17 x f ut YE l B lm C y y2 M d ie D A I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YS,Ym⟩|l:=hb3 F;exact Zmy 9 YA l la B av C O y M K y2 cm D Q A s F I;exact Zmy 1 l YA U lm av Ym cm F O y y2 YS s Q un A I K;exact ZfY 4 U h.pay.floor l B lm av ie C y y2 M cm ut Q A I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zmy 17 la YA av B U cm C y O y2 M d s Q A I K D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xew (z:wb9) (J:ℚ) (b:J+128<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):qr4 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,zD9⟩
 dsimp only [qr4,holds,coords,qv9,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem xSY (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):qr4 z:=by
 have h:=pay ⟨3126976199,3126976199,-3306041138,821562080,1863257647,-2684819588,-548077192,0,114613713,4000000010,48814903,657590197,-1061123755,0,97891284,4721214,36727507⟩ (54141254) (0) ⟨by decide,by decide,by decide,zD9⟩
 dsimp only [qr4,holds,coords,qv9,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zwL:JRulesB72 .d .psi 128 ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ 566241 0:=by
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
  obtain ⟨E,F,f,W⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩:=cost
  obtain ⟨YC,S,YE,g⟩|⟨YC,S,YE,g,YD⟩:=uqn (mix) E (by decide);obtain ⟨R,s⟩|⟨R,s⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩|⟨R,s,YB,YF⟩:=h.ucJ;obtain N|N:=ubS h.modT (by decide) (0);exact ZdO 12 f W B G F g U j YI J C uk A m N R;exact ZdO 3 YA E U j ue f W B G F g J m N A un;obtain N|N:=step53 i (0);obtain O|O:=ubS h.q.hp (by decide) (0);exact ZdO 9 f W B G F g E U j re M x un A J YH;exact ZdO 1 E YA f G W g B F O d x R A D J YH;obtain O|O:=ubS h.q.hp (by decide) (0)
  obtain YK|YK:=step53 b (0);exact ZdO 10 f W B G F g j d D YK E hz.hw M V A N;obtain YJ|YJ:=step53 k (-1);exact Zad 17 C YA D E M YK YJ;exact ZdO 11 f W B G F g j d D J E M V A YJ N;exact ZdO 2 E YA f J G W g B F O d x R A D N;exact ZfZ 5 YB s E U j d f W B G F g J x R A m;exact ZfZ 5 YB s E U j d f W B G F g J x R A m;exact ZfZ 5 YB s E U j d f W B G F g J x R A m;exact ZfZ 6 YB YF s E U J d G f W B g F x R C A;exact ZfZ 4 YA YB YF s E U J d f W B F g x R A C;obtain R|⟨R,s⟩|R:=h.noGPay
  obtain N|N:=step53 i (0);exact ZdO 5 YA E U j f W B G F YD V A C J YH un;obtain O|O:=step53 k (-1);exact ZdO 8 f YA YH W B G F YD d C V A uk O M N;exact ZdO 14 f W B G F YD J E j d C V A un O N;obtain N|N:=ubS h.modT (by decide) (0);exact ZdO 13 f W B G F YD U j YI J C uk A m N R;exact ZdO 4 YA E U j ue f W B G F YD J m N A un;obtain N|N:=step53 i (0);exact ZdO 5 YA E U j f W B G F YD V A C J YH un;obtain O|O:=step53 k (-1);exact ZdO 8 f YA YH W B G F YD d C V A uk O M N
  exact ZdO 14 f W B G F YD J E j d C V A un O N;obtain ⟨YC,S⟩|⟨YC,S,YE⟩:=uhz (mix) E (by decide);obtain R|⟨R,s⟩|R:=h.noGPay;exact Zae 8 P E R az YA hz.hw YH D C;exact ZfZ 7 U s h.pay.floor av j d D J E hz.hw K F S B I M A;obtain ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩:=h.ucJ;exact ZfZ 9 U o R av j J d D E hz.hw K F B M S I A;exact ZfZ 2 E R o K J Q j d D uv F S B I x A un;exact ZfZ 20 K F n B I S Q E U M J x N P D A C;exact ZfZ 27 YI n J E U Q d j K F B I S C x A un
  exact ZfZ 19 K F n B I S E l U re M J x N D A C;obtain O|O|O|⟨O,YL⟩|O|O|O:=h.zero67;exact yk 8 N O;exact gk 0 o O;exact ZfZ 18 K F O B I S Q E U M J x N D A P C;exact ZfZ 11 O YL J Q E U D K P F S B I x N M A;exact ZfZ 25 n O K F B S I x N J E U P D C M A;exact ZfZ 12 K O F S B I Q E U P J x N D C M A;exact ZfZ 13 K O F S B I Q J E x N U P D M A C;obtain O|O|O|⟨O,YL⟩|O|O|O:=h.zero67;exact yk 8 N O;exact gk 0 o O;exact ZfZ 17 K F O B I S Q E U M J x N d A P C;exact ZfZ 16 K F YL B I S E U P J Q x N D C M A
  exact ZfZ 26 n O K F B S I x N J E U P D M A C;exact ZfZ 12 K O F S B I Q E U P J x N D C M A;exact ZfZ 13 K O F S B I Q J E x N U P D M A C;exact ZfZ 22 K rb h.pay.floor az F B I YE J E hz.hw j d D C A um
  obtain ⟨YC,S⟩:=ugc (mix) E (by decide);obtain R|⟨R,s⟩|R:=h.noGPay;exact Zae 13 P E R az YA hz.hw YH D C;exact ZfZ 8 U s h.pay.floor av j d D J E hz.hw K F S B I M A;obtain ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩|⟨N,o,l,n⟩:=h.ucJ;exact ZfZ 10 U o R av j J d D E hz.hw K F B M S I A;exact ZfZ 3 E R o K J Q j d D uv F S B I x A un;exact ZfZ 15 K F n B I S Q E U M J x N P D A C;exact Zgd 0 YI n J E U Q d j K F B I S C x A un;exact ZfZ 14 K F n B I S E l U re M J x N D A C
  exact ZfZ 23 R n E K F S B I Q j d uv J m x A un;exact ZfZ 24 R n E K F S B I J Q j d m x uv A un
  obtain ⟨YC,S⟩:=ugT (mix) E (by decide);exact ZfZ 21 K rb h.pay.floor az F B I S J E hz.hw j d D C A um;obtain ⟨YC,S,YE⟩|⟨YC,S,YE⟩|⟨YC,S⟩:=uqo (mix) E (by decide);exact ZdO 6 uv F E x uk YG kz d S B I G YE J A m;exact ZdO 7 uv F E x uk YG kz d K B I G YE J A m;obtain R|R:=ubS h.q.hp (by decide) (31);exact Zai 8 C YC YG d R;exact ZdO 15 uk F S YG x uv kz d R K G B I J A m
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
  obtain ⟨D,J⟩|⟨D,J⟩|⟨D,J,V⟩|⟨D,J,V⟩|⟨D,J⟩:=cost
  obtain ⟨S,P⟩|⟨S,P,O⟩:=ulh (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zps 16 lf h.pay.floor J P M f F W uk h.q.hK h.bi B K n E A h.q.he.2 m;exact Zpt 3 D J P Q K M f N F C W j B E s x A I m;obtain K|K:=hf;exact Zgf 19 S J Q M h.bi C O F W d l n I A K E m;exact Zpt 4 D J Q K M f N F C W O j B E s x A I m
  obtain ⟨S,P,O⟩:=uet (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zgf 15 D Q M h.bi C J O F W d l n I A K E m;obtain U|U:=h.far1 m more D;obtain g|g:=ubS h.q.hp (by decide) (70);obtain R|R:=step53 i (0);exact Zpu 20 D Q g K U J F C W O B R j f A N s x m;exact Zpu 18 D Q K U J F C W O d f j s x A n N m R;obtain R|⟨R,o⟩|⟨R,o⟩|⟨R,o⟩:=h.bucket m;exact Zps 8 D Q K f d U j J h.q.hc C O F R n g A I E;exact Zpu 15 D Q K U f N J F C O o j B E s x A I R;exact Zpu 17 D Q K U f N J F C W O j B E s x A I R
  exact Zpu 16 D Q K U f N J F C O o j B E s x A I R;exact Zpu 19 D Q K M f N J F C W O j B E s x A I U;obtain ⟨S,P,O⟩|⟨S,P⟩:=umh (ucN mix hp) D (by decide);obtain K|K:=hf;exact Zgf 20 D V Q M h.bi C O W P d l n I A K E m;exact Zps 9 S V Q f K M C O W P j B gr E un A I m;exact Zgg 3 M V F h.pay.floor f W P h.bi d l S hw gr her n h.q.hv.2 A E
  obtain ⟨S,P⟩:=uqh (ucN mix hp) D (by decide);exact Zgg 1 M V F h.pay.floor f W D hw gr her n l d P h.bi B A E
  obtain ⟨S,P⟩:=uqi (ucN mix hp) D (by decide);exact Zps 27 M J F h.pay.floor f W D hw gr her n l d P h.bi B A E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step S
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Zpv 4 hs K C hX wx1 F N B hL wx3 Q U O wx0 D V W A I S;exact Zps 18 hX K hs N B wx1 wx3 F hL O f Q n C wx0 A D S;obtain C|C:=nu;exact Zpv 5 hs K C wx2 wx3 F N B wx1 wx7 Q U O wx0 D V W A I S
  exact Zps 23 wx2 K hs N B wx3 wx7 F wx1 O f Q n C wx0 A D S;obtain C|C:=nu;exact Zpv 6 hs K C wx2 wx3 F N B wx1 wx7 Q U O wx0 D V W A I S;exact Zps 26 wx2 K hs N B wx3 wx7 F wx1 O f Q n C wx0 A D S;obtain C|C:=nu;exact Zpt 7 xmu K N B wx2 wx5 F lmu C hs E J U O I j D A m;exact Zgf 21 wx1 K hs N B wx2 wx5 F wx0 O s J E A j D m
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain P|P:=nu;exact Zpv 3 hs K P hX U h.q.hv.1 y71 w71 lmu hL N B o J D V W A I E;obtain C|⟨C,x⟩:=uca nuq;exact Zps 14 hk K xmu N B y71 w71 o lmu Q f O I P C E A D;exact Zgg 13 xmu K hs N B y71 w71 o C O s P J E j m A D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YA⟩|⟨J,YA⟩|⟨J,YA⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨F,N,U,YK⟩|⟨F,N,U⟩|⟨F,N,U⟩|⟨F,N⟩|⟨F,N,U,YK⟩|⟨F,N,U⟩|⟨F,N,U,_⟩|⟨F,N⟩:=one
  obtain ⟨g,W,f,YD⟩:=wcn (extra) F (by decide);exact Zaa 8 D h.q.ha F B j YE hw l hg
  obtain ⟨g,W,f⟩:=wco (extra) F (by decide);exact Zaa 15 D h.q.ha F B j YE hw l hg
  obtain ⟨g,W,f⟩:=uqj (extra) F (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (63);exact Zah 8 YC F j l B Q YE h.q.ha D hg;exact Zap 26 D s F j YE Q hw l
  have ineq:=ex rfl rfl J F
  obtain ⟨g,W⟩:=uqk (extra) F (by decide);obtain Q|⟨Q,n⟩:=h.cash67;obtain P|P:=ubS h.q.hp (by decide) (57);exact Zpu 23 s j F P B E N I K M ineq ut Q l A D yn ya hg;obtain ⟨o,YN⟩|o|⟨o,YN,YM,YS⟩|⟨o,YN,YM,YS⟩:=h.ueM high;exact yk 8 Q o;exact Zgg 0 E N I K M ineq F R ut Q A B o s P C J S;exact Zps 11 F j B E N I M ineq K l ut Q s C S hg YN A;exact Zay 6 YC F j YM B hw YE l hg D;obtain P|P:=ubS h.q.hp (by decide) (57);exact Zpu 22 s j F B P E M N ineq I K av Q l A D yn ya hg
  obtain o|⟨o,YN,YM,YS,Ys⟩:=h.uCases;exact Zgf 16 F j E R M N ineq I K Q J A s P C o S;exact Zps 10 F j B E N I M ineq K l S Q uv D hg YM A C
  obtain ⟨g,W,f,YD⟩:=uql (extra) F (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (51);exact Zpu 24 s j F B Q U M YK YD I N O av l A D yn ya hg;obtain P|⟨P,m⟩:=h.cash67;exact Zgf 17 F j U R M YK YD I N ut P J A s Q C S;exact Zps 12 F j av B U YK I M YD l J N s P Q A C S
  obtain ⟨g,W,f⟩:=uqm (extra) F (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (44);exact Zpu 25 s j F B Q N M U f I K O av l A D yn ya hg;obtain P|P:=step53 k (83);exact Zps 13 F ut av B j Q s N M U f I K J A l P D;obtain o|o:=ubS h.q.hp (by decide) (45);obtain x|⟨x,YF,YQ,YI,YU,YP⟩:=h.vCases;exact Zps 24 N M U f I K av B J F R O Q A C P S x;exact Zps 25 N U I K M YI B f YF R O Q s x A J YP S;exact Zgf 18 F j N R M U f I K ut um J A s o C S
  obtain ⟨g,W,f,_⟩:=uiO (extra) F (by decide);obtain ⟨Q,n⟩|⟨Q,n,YJ,YG⟩|⟨Q,n,YJ,YG⟩|⟨Q,n,YJ,YG,YV⟩|⟨Q,n,YJ,YG,YV⟩:=h.ubv high;exact Zpt 9 V n h.pay.floor R av F s lm B E U I yn ya N f C A J;obtain P|P:=ubS h.q.hp (by decide) (42);obtain o|o:=step53 p (862);obtain x|x:=step53 p (373);exact ZbP 8 YC YG P F n B x YE D J;exact Zpt 0 E U f x I F R V lm P YC N ut Q D hg A yn ya;exact Zpt 1 E U f o I F R V lm P YC N ut Q D hg A yn ya;obtain o|o:=step53 p (399)
  obtain ⟨x,YF⟩|x|⟨x,YF,YQ,YI⟩|⟨x,YF,YQ,YI⟩:=h.ueM high;exact Zar 13 YC n o YF F B P un Q J;exact Zgg 12 YG E R F s B P U I N f ut Q A o D x J;obtain YL|YL:=ubS h.q.hp (by decide) (43);exact Zps 17 s B YI R YJ F n YL E U f I N ut Q J A YF;exact Zps 19 n YJ YI F B s YL E U I N f R ut Q A S J;obtain YL|⟨YL,YT,Yo,Yn,Ym,Yj⟩:=h.vCases;exact Zgg 11 YI R F YJ n B E U f o I N ut Q A YF J YL;exact yk 5 YF YT;obtain x|⟨x,YF,YQ,YI,YU,YP⟩:=h.vCases;exact Zps 15 B F n E U I N f o R ut Q A P C S J x
  exact Zgg 2 E U YG I N f R O F A YP B P s x YF J S;obtain P|⟨P,m,YH,d,YO,Yx⟩:=h.vCases;exact Zpt 2 E U YG I R F B lm n S N f yn ya ut Q A J P;exact Zag 9 YC YJ V S m P;exact Zgg 7 n YG F B lm E U f I N R ut Q A s C D J;exact Zgg 7 n YG F B lm E U f I N R ut Q A s C D J
  obtain ⟨g,W⟩:=ued (extra) F (by decide);obtain ⟨Q,n⟩|Q:=se J F;simp only at n;obtain ⟨P,m⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d,YO⟩|⟨P,m,YH,d,YO⟩:=h.ubv high;exact Zpt 10 V m h.pay.floor R av F s lm B E n I K yn ya W C A J;exact Zps 20 m d B F V E n I K W R s ut P A C D J;exact Zgg 4 high.w5 m d lm F V s E W n I K R S ut P A J;exact Zgg 8 m d F B lm E W n I K R ut P A s C D J;exact Zgg 8 m d F B lm E W n I K R ut P A s C D J;obtain ⟨P,m⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d⟩|⟨P,m,YH,d,YO⟩|⟨P,m,YH,d,YO⟩:=h.ubv high
  exact Zpt 11 V m h.pay.floor R av Q s lm B E N I K yn ya W C A J;exact Zps 21 m d B Q V E N I K W R s ut P A C D J;exact Zgg 5 high.w5 m d lm Q V s E N W I K R S ut P A J;exact Zgg 9 m d Q B lm E N W I K R ut P A s C D J;exact Zgg 9 m d Q B lm E N W I K R ut P A s C D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YB|⟨YB,YR⟩|YB:=hb2 J;exact Zpt 5 YB j B E av D y K M YA y2 l O S yn ya A C J;exact Zpu 21 YB j B E av D y M YA y2 YR l O S yn ya A C J;obtain ⟨g,W⟩|⟨g,W,f,YD⟩|⟨g,W,f,YD⟩|⟨g,W,f,YD,YW⟩|⟨g,W,f,YD,YW⟩:=h.ubv high;exact Zgg 14 V W h.pay.floor R YB B lm av s E y YA y2 K un C A J;exact Zps 22 W YD B YB V E y K YA y2 R s ut g A C D J;exact Zgg 6 high.w5 W YD lm YB V s E y y2 K YA R S ut g A J;exact Zgg 10 W YD YB B lm E y y2 K YA R ut g A s C D J
  exact Zgg 10 W YD YB B lm E y y2 K YA R ut g A s C D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain YB|⟨YB,YR,Yf⟩|YB:=hb3 J;exact Zpt 6 YB j B E av D y K M cm y2 l O S yn ya A C J;exact Zpu 26 Yf j R M y y2 cm av V B lm J YR yn ya O S A C;exact Zpt 8 V h.pay.floor YB R av s lm B E y yn ya cm y2 K C O A J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpu 27 E j av V B lm J R M y y2 K YA yn ya O S A C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xh0 (z:wb9) (J:ℚ) (b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):qsr z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,zwL⟩
 dsimp only [qsr,holds,coords,qqv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem xPr (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):qsr z:=by
 have h:=pay ⟨26274500,22917117,-30978148,5583886,18135911,-21225837,-3760044,0,740388,37599302,598861,4279776,-10556971,0,982764,15411,353594⟩ (566241) (0) ⟨by decide,by decide,by decide,zwL⟩
 dsimp only [qsr,holds,coords,qqv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qhb:JRulesB72 .z .psi 32 ⟨28766067,26774082,-32773669,7149338,19398596,-26547794,1173336,0,9721826,19857151,645316,3470300,-17173908,3421297,2574416,0,191947⟩ 0 3999999999:=by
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
  obtain ⟨B,D,YF,V⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨g,s,YB,YE⟩|⟨g,s,YB,YE,YG⟩:=uqn (mix) B (by decide)
   ·obtain ⟨M,j⟩|⟨M,j⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩|⟨M,j,d,YA⟩:=h.ucJ
    ·exact ZjU 24 h.q.hs B O Q re un V E J I D M A C N U
    ·obtain K|⟨K,S⟩|K:=h.noGPay
     ·exact ZjU 23 h.q.hs B O Q V E J I m D A C N G un U
     ·exact yk 8 M K
     ·obtain YD|YD:=ubS h.q.hp (by decide) (0)
      ·exact ZjU 25 h.q.hs B O Q re V E J I m D un A C N U
      ·exact ZjU 18 V E J B m YD x kz uv un I D A C N U
    ·exact ZjV 23 B j d O Q x V E J I D m M A C N U
    ·obtain K|K:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 l d K B j
     ·exact ZjU 17 o B O Q K V E J I m D un A C N U
    ·exact ZjV 23 B j d O Q x V E J I D m M A C N U
    ·exact ZeQ 4 d YA j B O V J I D x l m M A C N U
    ·exact ZeQ 5 d YA j B O V J x G I D l m M A C U
   ·exact ZjU 22 h.q.hs B O Q ue V E J h.pay.pole.1 D YE A C N un U
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨g,s⟩|⟨g,s,YB⟩:=uhz (mix) B (by decide)
   ·obtain M|⟨M,j⟩|M:=h.noGPay
    ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩:=h.ucJ
     ·exact ZeQ 6 O M S az J B hz.hw Q D E F I C A G un U
     ·exact ZjV 24 B M h.so S P D E F I m K A C x f G U
     ·exact ZeQ 8 D R B O o J F P f I W m K A C G U
     ·exact ZjV 27 M R J B O P x Q re D F I m C A un U
     ·exact ZeQ 7 D R J B n O x G F re W I m K A C U
     ·exact ZjV 26 M R B D F J I C m K A P x f G W U
     ·exact ZeQ 1 Q M R B J x f P D F I m K A C W U
    ·exact ZeQ 0 h.pay.floor O j az J B hz.hw Q re G E D F I C A U
    ·obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩|⟨K,S,n,R⟩:=h.ucJ
     ·exact ZeQ 3 S M D J F av Q B O W I C A x o G U
     ·exact ZjV 25 B M S D F J P x Q l G I m C A un U
     ·exact ZeQ 8 D R B O o J F P f I W m K A C G U
     ·exact ZeQ 2 x M R B P Q ue D F J N I m C A un U
     ·exact ZeQ 7 D R J B n O x G F re W I m K A C U
     ·exact ZeQ 9 M R J B P O x Q re D F m un I C A U
     ·exact ZeQ 10 M R J B O P x Q re D F I m un C A U
   ·exact ZjU 16 W rb J B O Q D E h.pay.pole.1 F s C un A G U
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨g,s⟩:=ugc (mix) B (by decide)
   exact ZeQ 11 rb h.pay.floor av B Q O W D F o J I C A f G U
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨g,s⟩:=ugT (mix) B (by decide)
   exact ZeQ 12 rb h.pay.floor av B Q O W D F o J I C A f G U
  ·have U:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨g,s,YB⟩|⟨g,s,YB⟩|⟨g,s⟩:=uqo (mix) B (by decide)
   ·exact ZjU 20 D E J m x uv B YC uk um F I A C N U
   ·exact ZjU 21 D E J m x uv B YC uk um F s A C N U
   ·exact ZjU 19 D E m g YC uk uv x l J F I A C N U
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
  have P:0<=yJ:=by norm_num[urn,ujE] at jet;exact jet
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩:=cost
  obtain ⟨I,F⟩|⟨I,F,W⟩:=ulh (ucN mix hp) B (by decide);obtain N|N:=hf;exact Zmz 19 lf D h.pay.floor V R j s S N C J K O h.q.he.2 A Q f P;exact ZjW 23 B D h.so N V h.q.hv.1 E K O h.pay.pole.1 h.q.he.2 h.b0 m n A J Q f P;exact ZjX 16 h.b0 D h.so I E K R Q gr her U S C O A J P
  obtain ⟨I,F,W⟩:=uet (ucN mix hp) B (by decide);exact ZjX 17 h.b0 h.so B D E K R Q gr her U S C O A J P;obtain ⟨I,F,W⟩|⟨I,F⟩:=umh (ucN mix hp) B (by decide);obtain N|N:=step53 i (0);exact ZjX 20 B M h.so E R Q gr her U S C F O A j h.b0 P;exact ZjX 21 M E j O R B F hw Q gr her U A o C N P;exact ZjY 7 M h.pay.floor V j K O R I Q gr hw her U A S C J P
  obtain ⟨I,F⟩:=uqh (ucN mix hp) B (by decide);exact ZjY 1 M h.pay.floor V j K O R B Q gr hw her U A S C J P
  obtain ⟨I,F⟩:=uqi (ucN mix hp) B (by decide);exact ZjY 0 D h.pay.floor V j K O R B Q gr hw her U A S C J P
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,ujE] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩:=zIV eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide)
  have lh:=(logs rfl I).1 hL;obtain E|E:=nu;exact Zpv 22 hs N E f h.q.hv.1 wx1 B Q O J wx0 lh C n o A K F S P;exact Zmz 23 Q N hk wx1 B lh O W K C j V A E F wx0 S P;obtain E|E:=nu;exact Zpv 23 hs N E f h.q.hv.1 wx3 B Q O J wx0 wx1 C n o A K F S P;exact Zmz 24 Q N hk wx3 B wx1 O W K C j V A E F wx0 S P;obtain E|E:=nu;exact Zpv 24 hs N E f h.q.hv.1 wx3 B Q O J wx0 wx1 C n o A K F S P;obtain m|⟨m,g⟩:=h.cash67;exact Zmz 25 Q N hk E F wx3 B wx1 O W K C j s A wx0 S P
  exact ZjW 21 N g hk f j V E wx3 B Q O wx1 m K C A wx0 S P
  have lz:=(logs rfl I).2 wx0;obtain E|E:=nu;exact ZjW 22 N lmu E hk wx2 B f rv re C Q O J S K s A F P;exact ZjX 22 h.bi uk N hk W x ur rv wx2 B O lz A K F I P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67
  have P:=rest3 (by omega);norm_num[urn,ujE] at P;obtain U|U:=nu;exact Zpv 21 y71 B N Q lmu U hs x C O J f s n o F d A I P;obtain E|⟨E,l⟩:=uca nuq;exact Zmz 22 Q N hk y71 B lmu O W d U E I C j V A F P;exact Zmz 26 Q U N hk W x ur rv y71 B l E O d I A F P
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
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,ujE] at jm
   obtain ⟨C,W,O,YK⟩|⟨C,W,O⟩|⟨C,W,O⟩|⟨C,W⟩|⟨C,W,O,YK⟩|⟨C,W,O⟩|⟨C,W,O,_⟩|⟨C,W⟩:=one
   ·have V:0<=yJ:=by clear*-jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,YN⟩:=wcn (extra) C (by decide)
    exact Zaa 6 I YF C B x Q hw R hg
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YH⟩:=wco (extra) C (by decide)
    exact Zaa 13 I YF C B x Q hw R hg
   ·have V:0<=yJ:=by clear*-jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH⟩:=uqj (extra) C (by decide)
    exact Zmz 21 ie hw la x C B av O D lz I M P J hg A R V
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB⟩:=uqk (extra) C (by decide)
    exact ZjW 17 C la B av I E yn ya W D K S M P A J R hg V
   ·have V:0<=yJ:=by clear*-jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,YN⟩:=uql (extra) C (by decide)
    exact ZjW 18 C la B av I E yn ya YK D S M P lz A J R hg V
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB,YH⟩:=uqm (extra) C (by decide)
    obtain j|j:=ubS h.q.hp (by decide) (11)
    ·obtain U|U:=step53 i (0)
     ·obtain f|f:=ubS h.q.hp (by decide) (10)
      ·exact Zar 6 E C la B f YF R I hg U
      ·obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zmz 27 YF f la C B av un O D K s M P A J R hg V
       ·exact ZaH 21 E C x R B j YG ya U I hg
     ·obtain f|f:=ubS h.q.hp (by decide) (10)
      ·exact Zah 22 E C x R B f Q YF I hg
      ·exact Zmz 17 C x g av B O D R K M f ie Q J F A U V
    ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·obtain f|⟨f,YP⟩:=h.cash67
      ·obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact ZjW 20 h.pay.floor C B ie j O D K s M J g YG ay f A S F V
       ·exact ZjX 18 R x C O D K j ie uv g f M J A F S V
      ·exact Zmz 16 C x B av uv ie j O D R K M f F A J S V
     ·obtain f|f:=ubS h.q.hp (by decide) (12)
      ·exact ZjW 19 C x j B O D g uv I K R hg M J S U ya A V
      ·exact ZjX 19 R x C O D K g uv ie f YJ M J A F S V
   ·have V:0<=yJ:=by clear*-jm C;omega
    have lz:=(logs rfl F).1 W
    obtain ⟨YC,YB,YH,_⟩:=uiO (extra) C (by decide)
    obtain j|⟨j,YA⟩:=h.cash67
    ·obtain ⟨U,n⟩|⟨U,n,d,m⟩|⟨U,n,d,m⟩|⟨U,n,d,m,YL⟩|⟨U,n,d,m,YL⟩:=h.ubv high
     ·exact yk 8 j U
     ·exact ZjY 5 d m B C N O s Q lz M J E g j A I F V
     ·exact ZjY 2 high.w5 l m C B N Q s O lz M J g j A E F V
     ·exact ZjY 3 n m C B l s ie E O lz M J g j A I F V
     ·exact ZjY 3 n m C B l s ie E O lz M J g j A I F V
    ·exact ZjY 15 N YA av C B l O ie YJ j s lz M J A S F V
   ·have V:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YC,YB⟩:=ued (extra) C (by decide)
    obtain ⟨j,YA⟩|j:=se F C
    ·simp only at YA
     obtain ⟨U,n⟩|⟨U,n,d,m⟩|⟨U,n,d,m⟩|⟨U,n,d,m,YL⟩|⟨U,n,d,m,YL⟩:=h.ubv high
     ·exact ZjY 10 N n h.pay.floor s C B l ie av Q YA K M un J A F V
     ·exact ZjY 6 d m B C N YA K s Q M J E g U A I F V
     ·obtain f|f:=ubS h.q.hp (by decide) (10)
      ·exact ZaB 15 E B N n l f YF hg
      ·exact Zmz 20 Q m l s N high.w5 C YA K f M J E g U A F V
     ·exact ZjY 4 n m C B l s ie E YA K M J g U A I F V
     ·exact ZjY 4 n m C B l s ie E YA K M J g U A I F V
    ·exact ZjY 9 N h.pay.floor j B l ie s av Q W K M P un J A F V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   obtain ⟨YD,YE⟩|⟨YD,YE,YI,YM⟩|⟨YD,YE,YI,YM⟩|⟨YD,YE,YI,YM,YO⟩|⟨YD,YE,YI,YM,YO⟩:=h.ubv high
   ·exact ZjY 13 N la B l av y D un K E R M YD S o A F V
   ·exact ZjY 8 N l la YI B av y D K M g R S un o F A V
   ·exact ZjY 11 N la B l av y D K E R M g S un o A F V
   ·exact Zmz 18 B x YE l y D K R M ie YJ I g o YD A F V
   ·exact Zmz 18 B x YE l y D K R M ie YJ I g o YD A F V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   exact ZjY 12 N la B l av y D un K E R M P S cm A F V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have V:=jr (by omega)
   norm_num[urn,ujE] at V
   exact ZjY 14 N la B l av y D un K E F R M P S o A V
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xVJ (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xGz z:=by
 have h:=pay ⟨28766067,26774082,-32773669,7149338,19398596,-26547794,1173336,0,9721826,19857151,645316,3470300,-17173908,3421297,2574416,0,191947⟩ (0) (3999999999) ⟨by decide,by decide,by decide,qhb⟩
 dsimp only [xGz,holds,coords,xDf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qnu:JRulesB72 .z .psi 32 ⟨16016738,16016738,-16851739,5130037,8794994,-13924891,-382913,0,4425774,9396881,105170,970995,-7811427,5357286,1171603,0,86881⟩ 0 3999999999:=by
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
  obtain ⟨B,D,YB,M⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  ·have Q:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨V,S,o,YA⟩|⟨V,S,o,YA,YD⟩:=uqn (mix) B (by decide)
   ·obtain N|⟨N,l⟩:=h.cash67
    ·obtain ⟨W,P⟩|⟨W,P⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩|⟨W,P,U,j⟩:=h.ucJ
     ·exact yk 8 N W
     ·obtain g|⟨g,YC⟩:=h.neg hz
      ·exact Zpw 25 kz B K R E M m D A C F G J n Q
      ·exact Zpw 24 h.q.he.1 B R E M m D A C F g G J n Q
     ·exact ZjZ 21 B P U K E M D A s f m N C F G Q
     ·exact ZjZ 21 B P U K E M D A s f m N C F G Q
     ·exact ZjZ 21 B P U K E M D A s f m N C F G Q
     ·exact ZjZ 23 U j P B K M D A s f m N C F G Q
     ·exact ZjZ 24 U j P B K M D A s f m N C F G Q
    ·exact ZmA 4 h.q.hs B K R x E M N D A n C G F Q
   ·exact ZmA 3 h.q.hs B K R x E M I D A n C G YA Q
  ·have Q:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨V,S⟩|⟨V,S,o⟩:=uhz (mix) B (by decide)
   ·obtain N|⟨N,l⟩|N:=h.noGPay
    ·exact ZjZ 26 az N B K D E O I A R h.q.hr n C F J Q
    ·exact ZjZ 22 l h.pay.floor D az O B K x R h.q.hr A h.q.he.1 C J F Q
    ·exact ZjZ 25 N D B K x R h.q.hr av n O J I A C F Q
   ·exact Zpw 23 h.q.hr rb B K x R D I O n A C J S Q
  ·have Q:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨V,S⟩:=ugc (mix) B (by decide)
   exact ZmA 1 ur rb B K x R D I O n A C J F Q
  ·have Q:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨V,S⟩:=ugT (mix) B (by decide)
   exact ZmA 2 ur rb B K x R D I O n A C J F Q
  ·have Q:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨V,S,o⟩|⟨V,S,o⟩|⟨V,S⟩:=uqo (mix) B (by decide)
   ·exact Zpw 26 kz D m s uv B uk d E O A C F G Q
   ·exact Zpw 27 kz D m s uv B uk d E O A C S G Q
   ·exact ZmA 0 kz D m s uv V uk d E O A C F G Q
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
  have Q:0<=yJ:=by norm_num[urn,ujE] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,O⟩|⟨C,D,O⟩|⟨C,D⟩:=cost
  obtain ⟨J,M⟩|⟨J,M,j⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zpx 27 h.pay.floor lf D V B F A S U N h.q.hK K E P R f Q;exact Zpy 21 C D h.so K I F V h.q.hv.1 B A n o S E h.b0 P R f Q;exact ZmB 27 J D h.so I R gr her W U m B F h.b0 A P E Q
  obtain ⟨J,M,j⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZmB 25 C h.so I D B F U N K E h.b0 A S P R f Q;exact Zpx 20 C h.so K D I F B A S E V h.q.hv.1 h.b0 P R s f Q;obtain ⟨J,M,j⟩|⟨J,M⟩:=umh (ucN mix hp) C (by decide);exact Zpz 0 C O h.so I R gr her W U m B h.b0 M A P E Q;exact Zka 2 h.pay.floor V O J R gr hw her W B F A P U N E Q
  obtain ⟨J,M⟩:=uqh (ucN mix hp) C (by decide);exact Zka 1 h.pay.floor V O C R gr hw her W B F A P U N E Q
  obtain ⟨J,M⟩:=uqi (ucN mix hp) C (by decide);exact Zka 0 h.pay.floor V D C R gr hw her W B F A P U N E Q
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,ujE] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=zIV eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide)
  have lh:=(logs rfl J).1 hL;obtain F|F:=nu;exact ZpA 22 hs F K wx1 C W U B wx0 lh A O m n P E I N V Q;exact Zka 4 K hk C wx1 B f l F I O lh A P E N wx0 V Q;obtain F|F:=nu;exact ZpA 23 hs F K wx3 C W U B wx0 wx1 A O m n P E I N V Q;exact Zka 5 K hk C wx3 B f l F I O wx1 A P E N wx0 V Q;obtain F|F:=nu;exact ZpA 24 hs F K wx3 C W U B wx0 wx1 A O m n P E I N V Q;exact Zka 6 K hk C wx3 B f l F I O wx1 A P E N wx0 V Q
  have lz:=(logs rfl J).2 wx0;exact ZmB 26 K uk hk d s g rv C wx2 O lz A P I N J Q
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,ujE] at Q;obtain S|S:=nu;obtain F|F:=ubS h.q.hp (by decide) (35);exact Zpy 17 hk y71 lmu S K C B s A E I W U O N j o J Q;exact Zpy 18 hk K S W C y71 lmu hL F E B A O o j J I N Q;obtain F|⟨F,x⟩:=uca nuq;exact Zka 3 K hk C y71 S I B O f o lmu A F j J E N Q;exact Zka 8 K S hk d s g rv C y71 x O F A j J I N Q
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
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,YB⟩|⟨E,YB⟩|⟨E,YB⟩:=h.bucket hg
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize jm E
   simp only[Main,urn,ujE] at jm
   obtain ⟨B,P,O,YE⟩|⟨B,P,O⟩|⟨B,P,O⟩|⟨B,P⟩|⟨B,P,O,YE⟩|⟨B,P,O⟩|⟨B,P,O,_⟩|⟨B,P⟩:=one
   ·have R:0<=yJ:=by clear*-jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,YK⟩:=wcn (extra) B (by decide)
    exact Zaa 6 W h.q.ha B C h.so h.q.hv.2 hw f hg
   ·have R:0<=yJ:=by clear*-jm B;omega
    obtain ⟨YA,l,YD⟩:=wco (extra) B (by decide)
    exact Zaa 13 W h.q.ha B C h.so h.q.hv.2 hw f hg
   ·have R:0<=yJ:=by clear*-jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD⟩:=uqj (extra) B (by decide)
    exact Zka 14 hw la B C M o n J O F W lz A I f N hg R
   ·have R:0<=yJ:=by clear*-jm B;omega
    obtain ⟨YA,l⟩:=uqk (extra) B (by decide)
    exact Zpx 21 B C la P M o n J F D K W A I N hg f R
   ·have R:0<=yJ:=by clear*-jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,YK⟩:=uql (extra) B (by decide)
    exact Zpx 22 B C la YE M o n J F D W lz A I N hg f R
   ·have R:0<=yJ:=by clear*-jm B;omega
    obtain ⟨YA,l,YD⟩:=uqm (extra) B (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (10)
    ·exact Zah 22 F B h.so f C S h.q.hv.2 h.q.ha W hg
    ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain j|⟨j,YH⟩:=h.cash67
      ·exact Zka 15 h.q.ha B la S C o M O n j K D A hg I f N R
      ·exact Zka 7 h.so o la B C M O S F j K A D hg I f N R
     ·obtain j|j:=ubS h.q.hp (by decide) (11)
      ·exact Zpy 20 O M K n h.so B A o I f N W C V ya j F hg R
      ·exact Zpx 23 B n h.so C o uv ie j M O K f A I N E D R
   ·have R:0<=yJ:=by clear*-jm B;omega
    have lz:=(logs rfl E).1 P
    obtain ⟨YA,l,YD,_⟩:=uiO (extra) B (by decide)
    obtain ⟨S,U⟩|⟨S,U,YC,g⟩|⟨S,U,YC,g⟩|⟨S,U,YC,g,YJ⟩|⟨S,U,YC,g,YJ⟩:=h.ubv high
    ·exact Zka 13 uv U h.pay.floor o B Q C x O lz A F I D N E R
    ·exact Zpx 24 C x g B YC Q o O n lz A un I D N E R
    ·exact Zka 11 o g B Q C x O lz A n S I F D N E R
    ·exact Zka 16 U YC g B C x ie O lz A I D N n S E R
    ·exact Zka 16 U YC g B C x ie O lz A I D N n S E R
   ·have R:0<=yJ:=by clear*-jm B;omega
    obtain ⟨YA,l⟩:=ued (extra) B (by decide)
    obtain ⟨S,U⟩|S:=se E B
    ·simp only at U
     obtain ⟨V,m⟩|⟨V,m,d,s⟩|⟨V,m,d,s⟩|⟨V,m,d,s,YF⟩|⟨V,m,d,s,YF⟩:=h.ubv high
     ·obtain j|⟨j,YH,YG,YM,YL⟩:=h.uCases
      ·exact Zka 10 o m h.pay.floor B Q C x U K F j A D I N E R
      ·exact Zka 9 m h.pay.floor B C x h.q.he.1 U K D A I N YG E uv j R
     ·exact Zpx 25 C x s B d Q o U K n A un I D N E R
     ·exact Zka 12 o s B Q C x U K A n V I F D N E R
     ·exact Zka 17 m d s B C x ie U K A I D N n V E R
     ·exact Zka 17 m d s B C x ie U K A I D N n V E R
    ·obtain V|⟨V,m,d,s,YF,YI⟩:=h.vCases
     ·exact Zpy 19 P h.pay.floor K S C x F J o yn ya A D I N E V R
     ·exact Zpx 26 C h.pay.floor S Q P m K J A I F D N E YI V R
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   exact Zka 18 Q la C x o y M n J K F A D f N YB E R
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   exact Zka 19 Q la C x o y M n J K F A D f N cm E R
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have R:=jr (by omega)
   norm_num[urn,ujE] at R
   exact Zka 20 Q la C x o y M n J K F E A D f N YB R
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VmW (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):jvb z:=by
 have h:=pay ⟨16016738,16016738,-16851739,5130037,8794994,-13924891,-382913,0,4425774,9396881,105170,970995,-7811427,5357286,1171603,0,86881⟩ (0) (3999999999) ⟨by decide,by decide,by decide,qnu⟩
 dsimp only [jvb,holds,coords,jru,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYB:Rules53 .p 512 ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩:=by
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
  obtain ⟨B,C,F,M⟩|⟨B,C,F,M,YD⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩:=cost
  obtain N|⟨N,YC,YH,YG,YF,YE⟩:=h.vCases;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩|⟨Q,S,W,x⟩:=h.ucJ;exact Zkb 25 h.q.hr ue B R P re G D C F M A E Q;exact ZmC 1 h.q.hK g ue j B R re G D C F M A N;exact ZhJ 10 B Q j S W G D C F M A n o ay O N;exact ZhJ 10 B Q j S W G D C F M A n o ay O N;exact ZhJ 10 B Q j S W G D C F M A n o ay O N
  exact ZhJ 11 B Q j x W S G C F M A s N n o ay;exact ZhJ 13 Q W j x B S G C F M A s N n o ay;exact ZhJ 14 U ue o ya B R P re G D C F M A E l;exact ZhJ 12 um B h.so j G D C F M A U s N h.b0 V ya O;exact ZmC 0 G D C F M A l B P s kz n g N;exact Zkb 24 h.b0 ue h.so B R P M D C F YD A l g E;obtain N|⟨N,YC⟩|N:=h.noGPay;exact Zae 10 YA B N az h.so hz.hw h.b0 J E;exact ZpB 10 G YC h.pay.floor I K C A az B hz.hw P s J E g;obtain ⟨V,m⟩|⟨V,m⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩|⟨V,m,d,f⟩:=h.ucJ
  exact ZpB 8 m N G I K C A az B hz.hw P g s J E;exact ZpB 7 B N m G I K C A U P s J E j g;exact ZpB 13 G f I K C A U B R P j g YA J E;exact ZpB 9 R f B U hz.hw s P G I K C A E j g;exact ZpB 14 V j G f I K C A B d R h.q.hr s J E;exact ZpB 11 G f B R U P s uv I K C A n j g;exact ZpB 12 G f I K C A B R U P s J E j g;exact Zkb 26 YA rb B R P C I K F A j um J E;exact Zkb 27 YA rb B R P G I K C A j um J E;exact Zkb 21 h.so uk j B YB h.q.hK s G I D C F A h.b0 O;exact Zkb 22 h.so uk j B YB h.q.hK s C I D K F A h.b0 O
  exact Zkb 23 h.so uk j C B YB h.q.hK s G I D K A h.b0 O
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
  obtain ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact ZpC 11 Q R E J A h.so f O D N M F h.q.hi h.b0 C K;exact ZpD 0 B A h.so F Q R J E N D P U V h.b0 M h.q.hv.1 K C;exact ZpC 15 S A h.so O Q R E J I N h.b0 M h.q.hi gr K C;obtain F|F:=hf;exact ZpC 13 S B h.so O Q E A J I N F M h.q.hv.1 h.b0 C K;exact ZpE 18 hw B ef F M P Q E A J I N h.b0 D W K C;exact ZpE 13 Q R h.pay.floor P J O D A N B hw gr K M C h.q.hi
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,N,R⟩|⟨D,I,N,R⟩|⟨D,I,N⟩:=eqn;obtain C|C:=nu;exact ZpF 21 j C V P hs O hL A hX I F D Q S E W f U B;exact ZpE 10 m V O A hL P hs hX I F C S E Q D B U;obtain C|C:=nu;exact ZpF 22 j C V P hs O I A N R F D Q S E W f U B;exact ZpE 11 m V O A I P hs N R F C S E Q D B U;obtain C|C:=nu;exact ZpF 23 j C V P hs O I A N R F D Q S E W f U B;exact ZpE 12 m V O A I P hs N R F C S E Q D B U;obtain C|C:=nu
  exact ZpF 25 x lmu xmu C P n hs S O A J N F o Q W f K B;exact ZpC 12 O A D P hs I N F Q n S h.q.hi K J o B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZpF 24 D P hs xmu y lmu O hL A s Q K j W f S E J B;exact ZpE 15 O A lmu h.q.hs hs xmu y s D n o J K S B h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,E,Q,d⟩|⟨D,E,Q⟩|⟨D,E,Q⟩|⟨D,E⟩|⟨D,E,Q,d⟩|⟨D,E,Q⟩|⟨D,E,Q,_⟩|⟨D,E⟩:=one;exact Zaa 10 B h.q.ha D A m h.q.hv.2 hw n hg;exact Zaa 17 B h.q.ha D A m h.q.hv.2 hw n hg;exact ZpE 4 A j m D hw O E F K Q C P n x hg un B;obtain U|U:=ubS h.q.hp (by decide) (230);exact ZmD 26 D m j A U O N K F E C P n x hg B un;exact ZpE 7 x D A m o O N K F E C n J j f U I;obtain U|U:=ubS h.q.hp (by decide) (204);exact ZpE 0 D m j A U O K E Q d C P n x hg B un
  obtain M|M:=step53 k (307);exact ZpE 8 x D A o m U j O E K Q d C J n M B;exact ZmD 27 D A O K E Q d C hg P x un j I M f;obtain U|U:=ubS h.q.hp (by decide) (179);obtain M|M:=step53 e (0);exact Zam 18 B D m j n A h.q.ha hg U M;obtain R|⟨R,YA,YH,YD,YG,YF⟩:=h.vCases;exact ZeR 25 x D o m A O N K E Q C h.q.hv.2 B n yn ya hg M;exact Zal 3 h.q.he.2 D YD A U YA hg;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZeR 27 x o O N K E Q C D A M ay j f J U I;obtain R|R:=step53 k (333)
  exact ZpC 14 um D o m U j O N K E Q C J n R B;obtain l|⟨l,YE,YM,YL,YK,YJ⟩:=h.vCases;exact ZeR 24 x D o A O N K E Q C hg M ya f R I l;exact Zac 3 ya M YE;obtain U|⟨U,YC,YP,YO,YN,YI⟩:=h.vCases;obtain ⟨M,S⟩|⟨M,S,s,V⟩|⟨M,S,s,V⟩|⟨M,S,s,V,YB⟩|⟨M,S,s,V,YB⟩:=h.ubv high;exact ZpE 16 W S h.pay.floor x D A lm O E F Q C j B I J;exact ZpE 19 M S o V D A W O E F Q C j B J I;exact ZpD 3 M o O V E F D A lm yn ya Q C S f J U;obtain R|R:=ubS h.q.hp (by decide) (171);exact ZpE 23 M S o V D A lm R j O E F Q C J B
  exact ZpE 21 M o O E V F Q C A D high.w5 j B R I J;exact ZpE 22 M S o V D A lm O E F Q C j B I J;exact ZpE 1 A h.pay.floor D W O E F Q C P YC YI J j f U;obtain ⟨U,YC⟩|U:=se J D;simp only at YC;obtain ⟨M,S⟩|⟨M,S,s,V⟩|⟨M,S,s,V⟩|⟨M,S,s,V,YB⟩|⟨M,S,s,V,YB⟩:=h.ubv high;exact ZpE 17 W S h.pay.floor x D A lm O N F E C j B I J;obtain R|R:=ubS h.q.hp (by decide) (170);exact ZpD 1 M o O N V F E C D j lm S hg R h.q.he.2 yn ya;obtain l|l:=step53 p (4239);exact ZpE 6 A M V o D S R j O N F E C B l J
  exact ZpE 5 A M o D S O N l F E C R j I J f;obtain R|⟨R,YA,YH,YD,YG,YF⟩:=h.vCases;exact ZpD 2 M o O V N F D A lm yn ya E C S f J R;exact Zag 9 h.q.he.2 s W f YA R;exact ZpE 24 M S o V D A lm O N F E C j B I J;obtain R|R:=ubS h.q.hp (by decide) (171);exact ZpE 25 M S o V D A lm R j O N F E C J B;exact ZpE 20 M o O N V F E C A D high.w5 j B R I J;obtain M|M:=ubS h.q.hp (by decide) (170);exact ZeR 26 x A o h.pay.floor U W j M O N F J E C yn ya B;exact ZpE 9 x o O N h.pay.floor F E C U A lm j f M I J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpE 2 A m W O N F K x un y g J n P j B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpE 3 A m W O N F K x un y cm J n P j B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpE 14 O N F K m W lm cm y g n P x j B un I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qER (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):qPi z:=by
 have h:=pay ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩ ⟨by decide,by decide,by decide,zYB⟩
 dsimp only [qPi,holds,coords,qFl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zZk:weh .f 1024 ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ 3893361439:=by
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
  obtain ⟨C,I,YB,YA⟩|⟨C,I⟩|⟨tn71,I⟩:=cost
  obtain E|⟨E,R,V,j,l,YC⟩:=h.vCases;obtain ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩:=h.ucJ;exact ZcV 18 h.q.hs S x C P I A E B D J;obtain g|g:=ubS h.q.hp (by decide) (0);exact ZcV 17 h.q.hK C P re I E B A D W S;exact ZcV 10 C m I n g U A W E B D S;exact Zau 11 C G N P I U E B A D W S;exact Zau 11 C G N P I U E B A D W S;exact Zau 11 C G N P I U E B A D W S;exact Zau 11 C G N P I U E B A D W S;exact Zau 11 C G N P I U E B A D W S
  obtain ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩:=h.ucJ;exact yk 8 l J;exact Zau 14 G C I O K R B A D M E S;exact ZcV 16 I C O S f s E B A D M;exact ZcV 16 I C O S f s E B A D M;exact ZcV 16 I C O S f s E B A D M;exact ZcV 16 I C O S f s E B A D M;exact ZcV 16 I C O S f s E B A D M;obtain E|⟨E,R⟩|E:=h.noGPay;exact Zaq 7 K C E az m hz.hw n h.q.hv.2 h.q.hv.1;exact ZcV 14 K h.q.hr C P O F S B A D E;obtain ⟨J,G⟩|⟨J,G⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩|⟨J,G,N,Q⟩:=h.ucJ
  exact ZcV 14 K h.q.hr C P O F S B A D J;exact Zau 12 C G F h.limit O f o B A D W S;exact ZcV 13 K x C P O F B A D W S;exact ZcV 13 K x C P O F B A D W S;exact ZcV 15 K h.q.hr C P O F B A D W S;exact ZcV 13 K x C P O F B A D W S;exact ZcV 13 K x C P O F B A D W S
  have tf:4*(k-r+w)<= -1024:=(by omega);obtain ⟨E,R⟩|⟨E,R⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩|⟨E,R,V,j⟩:=h.ucJ;exact ZcV 12 o tf uk d s f F B A D E;exact ZcV 11 m tf d s f F n B A D W S;exact Zau 13 tf V R m f o F n W B A D S;exact Zau 13 tf V R m f o F n W B A D S;exact Zau 13 tf V R m f o F n W B A D S;exact Zau 13 tf V R m f o F n W B A D S;exact Zau 13 tf V R m f o F n W B A D S
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 C E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,J,O,I,D,V,P,N,Q,K,M,U,F,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,B⟩|⟨A,B⟩:=cost
  exact Zpb 23 A h.so sB her E D I h.q.hL h.b0 h.pay.pole.1 h.cz F C h.q.hi;exact Zpb 22 h.q.hL ef h.b0 h.cz h.pay.pole.1 F C sB hw her E D J h.q.hi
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step Q
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,J⟩|⟨B,J,R,W⟩|⟨B,J,R,W⟩|⟨B,J,R⟩:=eqn;obtain D|D:=nu;exact Zkc 4 D sB hk K hL B U P E F O N A C S Q;exact ZmE 6 K hk sB V A hL O F N D B P E C Q;obtain D|D:=nu;exact Zkc 5 D sB hk K J B U P E F O N A C S Q;exact ZmE 7 K hk sB V A J O F N D B P E C Q;obtain D|D:=nu;exact Zkc 6 D sB hk K J B U P E F O N A C S Q;exact ZmE 8 K hk sB V A J O F N D B P E C Q;exact Zpb 21 hk K P rv f B h.q.hr O I A F C N sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact Zkc 7 sB lmu B hk K U P h.q.he.1 O S C N A j sn I;exact ZmE 0 hk K P rv f lmu B h.q.hr O A C N j I sn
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
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket s
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,M,W,YF⟩|⟨E,M,W⟩|⟨E,M,W⟩|⟨E,M⟩|⟨E,M,W,YF⟩|⟨E,M,W⟩|⟨E,M,W,_⟩|⟨E,M⟩:=one;exact Zaa 11 YA h.q.ha E A m l hw V s;exact Zaa 18 YA h.q.ha E A m l hw V s;exact Zkc 2 hw S sB m E A M f B YA D J V yn ya s;exact ZjI 25 E m sB A I S av uv D V J B C o s;exact ZjI 26 E m sB A M S av uv D V J B C o s;obtain O|⟨O,R,U,g,YE,YG⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (358);exact ZpG 26 E la sB S K A I f B yn ya D J O V s
  obtain YB|YB:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zkc 3 I E sB f B D J A YB ay K P C F O;exact ZpG 25 E m sB A I f B P D C V J YB ya s O;exact ZjI 27 E m sB A I S D V J B R l s YG C;obtain ⟨O,R⟩|⟨O,R,U,g⟩|⟨O,R,U,g⟩|⟨O,R,U,g,YE⟩|⟨O,R,U,g,YE⟩:=h.ubv high;exact ZmE 12 N E A d av uv S M F D C J sn O;obtain K|K:=ubS h.q.hp (by decide) (341);exact ZmE 4 A N E sB U d av K M D J f s o;exact ZmE 1 A E sB U M D J f K S uv o F C;obtain K|⟨K,Q,j,x,YC,YD⟩:=h.vCases
  exact ZpG 27 E M f sB o A d F R yn ya D C J K;exact Zag 9 h.q.he.2 U N C Q K;obtain K|K:=ubS h.q.hp (by decide) (341);exact Zak 26 YA A R d K S l s;exact ZmE 11 U E sB A d K S M f o D J F C;exact ZmE 9 R U E sB A d S M f o F D J C;obtain ⟨O,R⟩|O:=se F E;simp only at R;obtain K|⟨K,Q,j,x,YC,YD⟩:=h.vCases;exact ZmE 5 d E A N I f P C B F K D J sn;exact ZmE 2 A E N I Q YD B S F K D C J sn;obtain ⟨K,Q⟩|⟨K,Q,j,x⟩|⟨K,Q,j,x⟩|⟨K,Q,j,x,YC⟩|⟨K,Q,j,x,YC⟩:=h.ubv high;exact ZmE 13 N O A d av uv S I F D C J sn K
  exact ZmE 3 A O Q N I S P f F D C J o sn;exact Zpb 24 high.w5 Q O N S I f F D C J o sn;exact ZmE 10 Q j O sB A d S I f o F D J C;exact ZmE 10 Q j O sB A d S I f o F D J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zkc 0 A m N I V f yn ya S P C J B n F sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zkc 8 N m A I av yn ya V S P C B J cm F sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zkc 1 A m N I cm V f yn ya S P C J B n sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSV (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 1024 d E -> 0<=T0 1024 z d+E*z.x23):xwl z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ (3893361439) (by decide) (by decide) (by decide) zZk
 dsimp only [xwl,holds,coords,xCw,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZb:EvenRules53 32 ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩:=by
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
  obtain N|N|N:=cost
  obtain E|⟨E,J,O,j,g,s⟩:=h.vCases;obtain ⟨K,G⟩|⟨K,G⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩:=h.ucJ;exact ZbZ 8 B l M L m f N n W U C K;obtain F|F:=ubS h.q.hp (by decide) (0);exact ZbZ 14 B h.q.hs W N f F C l R P;exact ZbZ 1 N G L B U C R M P F A E;obtain F|F:=ubS h.q.hp (by decide) (1);obtain S|S:=ubS h.q.hp (by decide) (0);exact Zab 21 A I S N G;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbZ 7 B G n N S C R P o U E;exact ZbZ 9 B o L N C R M P S A E
  exact ZbZ 12 B n L N U C R M P F A E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F N G;exact ZbZ 11 B n L N U C R M P F A E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F N G;exact ZbZ 11 B n L N U C R M P F A E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F N G;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbZ 7 B G n N F C R P S U E;exact ZbZ 10 B S L f C M R P F A E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F N G
  exact ZbZ 13 B n L f U C M R P F A E;obtain ⟨K,G⟩|⟨K,G⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩|⟨K,G,I,Q⟩:=h.ucJ;exact yk 8 g K;exact ZbZ 16 G N W C D m h.q.he.1 B J E P;exact ZbZ 3 I N s W J C D V x B E;exact ZbZ 5 W C D I m V x J B E P;exact ZbZ 3 I N s W J C D V x B E;exact ZbZ 3 I N s W J C D V x B E;exact ZbZ 5 W C D I m V x J B E P;exact ZbZ 15 h.q.he.1 B l f N n R W U D C;obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩|⟨E,J,O,j⟩:=h.ucJ;exact ZbZ 6 W uk N L x V B M C E A
  exact ZbZ 2 L W N d C R V B M P A;exact ZbZ 4 O N J L U C R V A M P B;exact ZbZ 4 O N J L U C R V A M P B;exact ZbZ 4 O N J L U C R V A M P B;exact ZbZ 4 O N J L U C R V A M P B;exact ZbZ 4 O N J L U C R V A M P B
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
  obtain O|O:=ubV hb0 (by decide) (-1)
  exact ZpH 24 L N K M E C O h.so h.b0 A h.q.hK V F;obtain D|D:=ubV hb0 (by decide) (0);obtain J|J:=step53 k (1);obtain B|⟨B,n,Q,P,m,j⟩:=h.vCases;exact ZpH 17 W L K h.so hw f h.q.hr C h.b0 R S B;exact gk 7 O Q P J;obtain B|B:=ubS h.q.hp (by decide) (0);exact ZpH 23 L N K M C A D B J U E F;obtain I|I:=step53 k (2);exact ZpH 26 D L K h.so U B F C R S I h.b0;exact ZpH 25 L N K M E C D h.so h.b0 A I V F;exact ZpH 15 h.so L D hw N K M E C h.b0 A V F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  obtain R|⟨R,g,Z2,Z3,Z4,d⟩:=h.vCases
  obtain E|E:=ubV hb0 (by decide) (2);obtain F|F:=ubS h.q.hp (by decide) (12);exact ZpH 11 B R la E S U I av A f O s n;obtain L|L:=ubS h.q.hp (by decide) (13);obtain N|N:=step53 k (19);obtain M|M:=ubV hb0 (by decide) (1);exact Zar 21 J O S M B L I h.q.ha h.q.hv.1 n;exact Zml 4 M B S ie F f n j V s O h.q.hv.1 N;exact ZpH 19 U F B E f n j V s D N R;exact ZpH 27 E B S f n V D j A L C O R;obtain F|F:=ubS h.q.hp (by decide) (10);exact ZpH 16 av U x E Q I A f n F J h.q.hv.1
  obtain L|⟨L,o⟩|⟨L,o⟩|⟨L,o⟩:=h.bucket n;obtain N|N|N:=high.step66 (0) D C A;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zml 0 V A K E D B M j F C R L;obtain P|P:=ubS h.q.hp (by decide) (11);obtain W|W:=step53 i (0);obtain l|l:=step53 e (0);exact Zai 15 ya x M W n P l;exact ZpH 22 O h.bi M x E B K V P s l L R;exact Zml 5 E B x F j K V s ie L I W;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zml 1 V A K E D B W j P C R L
  exact Zml 2 V j B N E YA ie K P C L R;exact ZpH 18 U K A E D B F C av L N s;obtain M|M:=ubS h.q.hp (by decide) (11);exact ZpH 13 x E YA M j K V I s L N R;obtain P|P|P:=high.step66 (1) D C A;exact Zml 2 V j B P E YA ie K M C L R;exact Zml 3 V j A K E D B P M C R L;exact ZpH 7 B E YA V j ie K A P C L R;exact ZpH 20 D x S Q B U C V o L A O R;obtain N|N:=ubV hb0 (by decide) (7);exact ZpH 12 B R la N S U I av A f O s L;exact ZpH 21 D x S Q B U C V f L A O R;exact ZpH 14 S B x ie C V U f o h.q.ha A O R
  obtain E|⟨E,m⟩|⟨E,m⟩|⟨E,m⟩:=h.bucket n;obtain F|F:=ubV hb0 (by decide) (2);exact ZpH 4 B F S J d U K I D A g O n;exact ZpH 8 B F Q J d U K A D g R E;obtain F|F:=ubV hb0 (by decide) (5);exact ZpH 5 B F S J d U I D A g m O E;exact ZpH 9 B F Q J d U A m D g R E;obtain F|F:=ubV hb0 (by decide) (7);exact ZpH 6 B F S J d U I D A f g O E;exact ZpH 10 B F Q J d U A f D g R E;exact ZpH 3 B S Q J d D U g f m R O A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zUB (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):qgF z:=by
 have h:=pay ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zZb⟩⟩
 dsimp only [qgF,holds,coords,qlr,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXa:EvenRules53 256 ⟨755611958,623917048,-626012872,351567787,258504746,-235017533,-348211197,-27916258,86186410,569952381,0,55832523,109168,0,0,0,0⟩:=by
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
  obtain L|L|L:=cost
  obtain G|G:=ubS h.q.hp (by decide) (4);obtain P|P:=ubS h.q.hp (by decide) (0);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhK 10 f D N J hz.hw E h.q.hK F B M A;exact ZhK 9 h.bi D E L J C P N O B M A;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZhK 7 D P L E m F I B A N n M;exact ZhK 4 L D E C F O B P S I M A;exact ZhK 5 L D E C F O B G S I M A;obtain ⟨G,K⟩|⟨G,K⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩|⟨G,K,R,Q⟩:=h.ucJ
  exact ZhK 11 hz.hw G C J L E I F O B M A;exact ZhK 6 E L U K C O j B h.bi I S M;exact ZhK 12 hz.hw U C J L E I F O B M A;exact ZhK 12 hz.hw U C J L E I F O B M A;exact ZhK 13 hz.hw U C J L E h.bi O I B M A;exact ZhK 13 hz.hw U C J L E h.bi O I B M A;exact ZhK 13 hz.hw U C J L E h.bi O I B M A;exact ZhK 8 D C L E V W F I O B S M
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,Q,K,C,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=ubV hb0 (by decide) (0)
  obtain B|B:=step53 e (0);exact ZpI 14 A E h.limit hw h.so h.b0 C h.q.hK h.q.hc D I h.q.hi h.q.hv.1;exact ZpI 15 F A h.so E h.limit h.q.hi C h.q.hc J h.b0 D h.q.hv.1 B;exact ZpI 17 F A h.limit h.so hw E h.b0 C I h.q.hc h.q.hi D h.q.he.1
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
  have hw:r+1<=w:=high.hw
  obtain ⟨Q,la,lb⟩:=h.peak high.toHigh53
  obtain M|M:=ubV hb0 (by decide) (2)
  obtain D|D:=ubS h.q.hp (by decide) (101);exact Zar 23 h.q.he.2 O N M B D h.q.hv.2 h.q.ha C R;obtain F|F:=step53 i (0);exact ZpI 8 B A la M N J P F O K E C R;exact ZpI 16 M A B N J P O K R D L F C;obtain D|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩:=h.bucket R;obtain F|F:=ubS h.q.hp (by decide) (86);exact ZpI 18 high.w2 A Q M high.w5 F L J h.q.hc h.bi K h.q.hi D;exact ZpI 13 E F A B M high.w5 L J h.q.hc h.bi K h.q.hi D;exact ZpI 10 Q A B la N L J I D O C K E;obtain F|F:=ubV hb0 (by decide) (7)
  exact ZpI 9 B A la F N J P L O K E D C;exact ZpI 11 Q A B la N L J P D O C K E;exact ZpI 12 Q A B la N L J P I O C K E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDc (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):zPZ z:=by
 have h:=pay ⟨755611958,623917048,-626012872,351567787,258504746,-235017533,-348211197,-27916258,86186410,569952381,0,55832523,109168,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zXa⟩⟩
 dsimp only [zPZ,holds,coords,zQF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qkA:uAos .skip 256 ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ 0 4518288:=by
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
  obtain ⟨A,G,l,g⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩|⟨A,G⟩:=cost
  ·have P:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain J|⟨J,s,YD,YC,YB,YA⟩:=h.vCases
   ·obtain ⟨N,I⟩|⟨N,I⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩:=h.ucJ
    ·exact Zdv 22 D ur j o A M P G F N C B J
    ·obtain m|m:=ubS h.q.hp (by decide) (0)
     ·exact Zdv 24 h.q.hs D P A M re f V G F C B J
     ·exact Zdv 21 D P f V h.so M G h.b0 C m R B J
    ·exact Zbp 12 D A P I O M f V G R F C B J
    ·exact Zbp 12 D A P I O M f V G R F C B J
    ·exact Zbp 13 D d P I O M f V G R F C B J
    ·exact Zbp 12 D A P I O M f V G R F C B J
    ·exact Zbp 12 D A P I O M f V G R F C B J
   ·exact Zdv 20 D P G F S A Q V C n x J B
  ·have P:-512<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain J|⟨J,s⟩|J:=h.noGPay
   ·exact Zae 9 E A J d h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1
   ·exact Zdv 16 E W A M Q K P D F V J C B
   ·obtain ⟨N,I⟩|⟨N,I⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩|⟨N,I,O,U⟩:=h.ucJ
    ·exact Zdv 16 E W A M Q K P D F V N C B
    ·exact Zbp 11 A I K P D F f h.limit Q C n uv B V
    ·exact Zdv 17 E W A M Q K P D F f C B V
    ·exact Zdv 17 E W A M Q K P D F f C B V
    ·exact Zdv 17 E W A M Q K P D F f C B V
    ·exact Zdv 15 o A M Q E K P D F f C B V
    ·exact Zdv 15 o A M Q E K P D F f C B V
  ·have P:-512<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zdv 18 E W A M Q K P D F S V C B
  ·have P:-512<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zdv 19 E W A M Q K P D F S V C B
  ·have P:-512<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain J|J:=ubS h.q.hp (by decide) (31)
   ·exact Zai 0 h.q.hv.1 A j n J
   ·exact Zdv 23 A h.so J n x F f S P K D C B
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
  have I:-512<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  exact Zkd 20 B h.so J A I E h.cz h.b0 K her gr M F D;exact Zkd 15 B h.so J A I E h.cz h.b0 K her gr M F D;exact Zkd 17 h.so B ef her K J A E M F I h.b0 h.cz D;exact Zkd 18 J A E M F I h.cz B h.bi hw her K h.q.hv.2 D;exact Zkd 19 J A E M F I h.cz B h.bi hw her K h.q.hv.2 D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 F;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,J⟩,N⟩|⟨⟨B,J,U,n⟩,N⟩|⟨⟨B,J,U,n⟩,N⟩|⟨⟨B,J,U⟩,N⟩:=wms eqn lo eqn3 ud (by decide);obtain E|E:=nu;exact ZmF 27 hs E O hL N f R K Q P B A V W I S C;exact ZmG 20 O hs N P hL Q A R j m I E B S C;obtain E|E:=nu;exact Zpe 0 hs E O J N f R K Q P B A V W I S C;exact ZmG 21 O hs N P J Q A R j m I E B S C;obtain E|E:=nu;exact Zpe 1 hs E O J N f R K Q P B A V W I S C;exact ZmG 22 O hs N P J Q A R j m I E B S C
  exact Zkd 22 d O hs rv x A B N Q P I F K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have N:=rest3 (by omega);norm_num[urn,urj] at N;obtain B|B:=nu;exact ZmF 26 f lmu B O hs o rv R N P Q A V W s F C;exact ZmG 19 O hs N P lmu B o rv R K Q A s F C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket x
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   obtain ⟨B,M,j,YC⟩|⟨B,M,j⟩|⟨B,M,j⟩|⟨B,M⟩|⟨B,M,j,YC⟩|⟨B,M,j⟩|⟨B,M,j,_⟩|⟨B,M⟩:=one
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    exact Zaa 9 l h.q.ha B A U h.q.hv.2 hw W x
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    exact Zaa 16 l h.q.ha B A U h.q.hv.2 hw W x
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    exact ZmG 15 A m U B hw M Q K C E W d x l s
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    exact ZmG 18 U B la A d J Q K C E m I W x D
   ·have Q:-256<=yJ:=by clear*-jm B;omega
    obtain N|N:=ubS h.q.hp (by decide) (102)
    ·exact ZhM 10 la U B A N M Q K d s C E W yn ya x
    ·exact Zkd 16 B U o C Q K M N m I W E F D
   ·have Q:256<=yJ:=by clear*-jm B;omega
    obtain N|N:=ubS h.q.hp (by decide) (89)
    ·exact ZhM 11 la U B A N J Q K d s C E W yn ya x
    ·obtain ⟨R,O⟩|R|⟨R,O,S,f⟩|⟨R,O,S,f⟩:=h.ueM high
     ·exact ZmG 12 B d A U J Q K N m I W F R E D
     ·exact ZmG 27 o C J Q K B V E A m N I R F D
     ·exact ZmG 26 I B U A m J Q K o s E W x O D
     ·exact ZmG 17 A S B U J o s Q K E D l W h.q.he.2 x
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    obtain N|⟨N,YB,YG,YF,YE,YD⟩:=h.vCases
    ·obtain ⟨R,O⟩|⟨R,O,S,f⟩|⟨R,O,S,f⟩|⟨R,O,S,f,YA⟩|⟨R,O,S,f,YA⟩:=h.ubv high
     ·exact Zke 4 P d B A g Q K M V R E D F I N
     ·exact ZmG 13 A B O P Q K o s M V E N I F D
     ·exact ZhM 12 M Q K o s B A g yn ya V E O F D N
     ·exact Zke 2 O B A g V D Q K o s M E F I N
     ·exact Zke 2 O B A g V D Q K o s M E F I N
    ·exact ZmG 14 A B P Q K M V C YB E YD m F D N
   ·have Q:-512<=yJ:=by clear*-jm B;omega
    obtain ⟨N,YB⟩|N:=se F B
    ·simp only at YB
     exact Zke 0 high.w5 g A B P m o C Q J K V E F D
    ·obtain ⟨R,O⟩|⟨R,O,S,f⟩|⟨R,O,S,f⟩|⟨R,O,S,f,YA⟩|⟨R,O,S,f,YA⟩:=h.ubv high
     ·exact Zke 1 high.w5 g N A P uv m Q J K V R E F D
     ·exact ZmG 16 A N O P Q J m I K o s V E F D
     ·exact Zkd 21 high.w5 O N P m Q J K o s V E F D
     ·exact Zke 3 O S N A g m Q J K o s V E F D
     ·exact Zke 3 O S N A g m Q J K o s V E F D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZmG 23 la d U A P Q J K W C m n F I D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZmG 24 la d U A P Q J K W C cm m F I D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZmG 25 la d U A P cm Q J K W C m n I D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wm0 (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 256 d C E -> 0<=T0 256 z d+C*z.mix+E*J):jv4 z:=by
 have h:=pay ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ (0) (4518288) ⟨by decide,by decide,by decide,qkA⟩
 dsimp only [jv4,holds,coords,zmw,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (4518288:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qhj:Rules53 .a 64 ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩:=by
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
  obtain ⟨A,B,E,I⟩|⟨A,B,E,I,x⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩:=cost
  obtain S|⟨S,YE,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨K,P⟩|⟨K,P⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩|⟨K,P,Q,f⟩:=h.ucJ;exact Zdw 21 d R g O A V E I B N C K D J G;obtain s|s:=step53 i (0);exact Zdw 19 h.q.hK V A O re E I B C N j K D J h.b0;exact Zdw 11 A V h.so E I B J j K N D h.q.hr n C s;exact Zdw 10 A P Q O o E I B C N j K D M J G;exact Zdw 10 A P Q O o E I B C N j K D M J G;exact Zdw 10 A P Q O o E I B C N j K D M J G;exact Zdw 10 A P Q O o E I B C N j K D M J G;exact Zdw 10 A P Q O o E I B C N j K D M J G
  exact Zdw 15 V E I B N F A D J R un n kz G S;exact Zdw 14 W V A O R E x B I F D J un G C;exact Zdw 17 l R A g O V m B U N C F D J G;exact Zdw 16 l R A g O V m E U B C F D J G;exact Zdw 18 l R A g O V m B U N C F D J G;obtain S|S:=ubS h.q.hp (by decide) (7);exact Zad 8 C A W n S;exact Zdw 20 az A av j d h.so n S o B E U J N D G;exact Zdw 12 h.so V A d W m E U B n M J F D G;exact Zdw 13 h.so V A d W m B U N n M J F D G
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact ZpJ 15 N E h.so V K h.pay.pole.1 A P h.bi h.cz M h.q.hv.2 J F D I;exact ZpJ 17 B h.so F E N A P h.b0 h.cz O h.q.ha h.pay.pole.1 S h.q.hv.1 J D I;exact ZpJ 14 B h.so O R E C P M S h.bi h.cz K U J gr I D;exact ZpE 26 B ef O R E C A K Q M S h.bi h.cz J gr I D;exact ZpJ 16 N E A P h.cz J gr K Q B h.bi hw her M h.q.hv.2 D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step R
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,F⟩|⟨C,F,K,P⟩|⟨C,F,K,P⟩|⟨C,F,K⟩:=eqn;obtain E|E:=nu;exact ZpD 9 E hk N U hX F hL h.b0 O C S n B I A Q R D;exact ZpD 4 hk N S j hX F hL m V W f A O E C I D R;obtain E|E:=nu;exact ZpD 10 E hk N U K P F h.b0 O C S n B I A Q R D;exact ZpD 5 hk N S j K P F m V W f A O E C I D R;obtain E|E:=nu;exact ZpD 11 E hk N U K P F h.b0 O C S n B I A Q R D;exact ZpD 6 hk N S j K P F m V W f A O E C I D R
  exact ZpJ 21 h.q.hs hk U N o rv F K C O m B I A J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZpD 8 U N m xmu y lmu C hs o O S Q B A n s D J;exact ZpD 7 hk U xmu y lmu N C rv x V B m O s J A D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,C,K,s⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩|⟨B,C,K,s⟩|⟨B,C,K⟩|⟨B,C,K,_⟩|⟨B,C⟩:=one;exact Zaa 7 D S B A V h.q.hv.2 hw o hg;exact Zaa 14 D S B A V h.q.hv.2 hw o hg;exact ZpJ 9 A l V B hw j O K C N M n I S o hg D;exact ZpE 27 B V A O j C Q o N n S M I E D hg F;obtain P|⟨P,YA,YJ,YI,YH,YE⟩:=h.vCases;obtain R|R:=ubS h.q.hp (by decide) (25);exact ZpJ 12 V la B R A j K s C g n N I S o D hg;exact ZpJ 1 B g n A V ay K s W C N I J P R E F
  exact ZpJ 0 B V A j K s C o N M I hg YA l P YE F;obtain P|⟨P,YA⟩:=h.cash67;obtain R|R:=ubS h.q.hp (by decide) (22);obtain m|m:=step53 i (0);exact ZpJ 5 B la A R j C K Q N g P I S D o m hg;exact ZpJ 3 B V A j C K Q o g P N I S hg l D m;exact ZpJ 2 B A V ay C K Q W N g P I l J R E F;obtain R|R:=ubS h.q.hp (by decide) (22);exact ZpJ 13 V la B R A j C K Q N n P I S o D hg;exact ZpJ 4 B n A V ay W C K Q N l J P I R E F;obtain P|⟨P,YA⟩:=h.cash67
  obtain ⟨R,f⟩|⟨R,f,d,YC⟩|⟨R,f,d,YC⟩|⟨R,f,d,YC,YD⟩|⟨R,f,d,YC,YD⟩:=h.ubv high;exact yk 8 P R;exact ZpJ 10 A j B f U O K C g P N E W I F D J;exact ZpJ 11 lm B f U A j ay O K C N g P I W F J;exact ZpJ 19 f d B A lm l ay O K C g P N W I F J;obtain m|m:=ubS h.q.hp (by decide) (21);exact Zak 22 D A f lm m l h.q.hv.2 hg;exact ZpJ 20 d B A lm m l ay O K C N g P I W F J;obtain R|⟨R,f,d⟩:=h.fix;exact yk 6 P R;exact ZpJ 22 U j n B A lm O K C N P W I F E J f;obtain ⟨P,YA⟩|P:=se J B;simp only at YA
  exact ZpJ 23 U j g n B A lm O C Q N l W I E F J;exact ZpJ 24 U j g n P A lm O C Q N l W I E F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpJ 7 A V U j O y Q W n S N M E D x J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YB|⟨YB,YG,YF⟩|YB:=hb3 J;exact ZpJ 18 YB V A O j y Q o N n S M E D cm F J;exact ZpJ 6 YB j V U lm n y YF YG W N M cm J E F un;exact ZpJ 25 U j g n YB A lm O y Q N l W E cm J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpJ 8 A V U j O y Q W J n S N M E D x F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qWO (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):xhh z:=by
 have h:=pay ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩ ⟨by decide,by decide,by decide,qhj⟩
 dsimp only [xhh,holds,coords,xkz,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zOV:Rules53 .f 256 ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩:=by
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
  obtain ⟨C,B,l,O⟩|⟨C,B⟩|⟨tn71,B⟩:=cost
  obtain I|⟨I,m,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨J,G⟩|⟨J,G⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩:=h.ucJ;exact ZjJ 4 h.q.hs V d C N O B A E D J I;obtain K|K:=ubS h.q.hp (by decide) (0);obtain o|o:=step53 i (0);exact ZeS 25 S C N g W V O B A E h.b0 I;exact ZeS 20 C h.so O U j h.q.hv.1 E B A P S o;exact ZeS 21 C h.so W V O E B A K R D I;exact ZaE 22 C G Q N W V O B A E R D I;exact ZaE 22 C G Q N W V O B A E R D I;exact ZaE 22 C G Q N W V O B A E R D I;obtain K|K:=ubS h.q.hp (by decide) (0)
  exact Zab 21 R Q K C G;exact ZeS 22 h.so C N K W V O B A E D I;exact ZaE 22 C G Q N W V O B A E R D I;exact ZjJ 1 O B A E P C U V j s I D;obtain I|⟨I,m⟩|I:=h.noGPay;exact Zaq 5 M C I az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact ZeS 27 M S B C N U F A E I V D;obtain ⟨J,G⟩|⟨J,G⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩|⟨J,G,Q,f⟩:=h.ucJ;exact ZeS 27 M S B C N U F A E J V D;obtain K|K:=step53 p (2123);exact ZaE 23 C B G F A E W h.limit U j x D V;exact ZaE 23 C B G F A E W h.limit U j x D V
  obtain K|K:=step53 i (0);exact ZeS 26 M S B C N U F A W E h.b0 V;exact ZjJ 2 W V B F C A E N j h.q.hv.2 S K;exact ZjJ 0 M S B C N U F A E W D V;exact ZjJ 0 M S B C N U F A E W D V;exact ZeS 23 d B C N U M F A E W D V;obtain K|K:=step53 i (0);exact ZjJ 6 g B C N U M F A W E h.b0 V;exact ZjJ 2 W V B F C A E N j h.q.hv.2 S K
  have tf:4*(k-r+w)<= -256:=(by omega);obtain I|⟨I,m⟩:=h.neg hz;obtain J|J:=ubS h.q.hp (by decide) (31);exact Zai 0 h.q.hv.1 tf n j J;obtain K|K:=ubV hb0 (by decide) (-2);exact ZjJ 5 uk B K s W P F A E D I R;exact ZjJ 3 K B J j s W P F I A E D;exact ZeS 24 n B tf j m W P F A E I D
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
  obtain ⟨C,B⟩|⟨C,B⟩:=cost
  obtain M|M:=hf;obtain D|D:=more (by omega);exact Zgh 3 h.so B D P I Q F h.b0 A M K O J E;exact Zkf 25 C B D h.so N A F h.bi K I Q E J;obtain D|D:=more (by omega);exact Zgh 4 h.so B C D F h.b0 P I h.q.he.1 A K J E O;exact Zkf 25 C B D h.so N A F h.bi K I Q E J;exact Zkf 24 C h.so B F h.bi K gr her I R N A E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,O,K⟩|⟨D,I,O,K⟩|⟨D,I,O⟩:=eqn;obtain B|B:=nu;exact ZbD 21 B hk J I hL h.b0 D F A N S P V W Q C;exact Zkg 22 hk J I R hL F A N U P B D C Q;obtain B|B:=nu;exact ZbD 22 B hk J K I h.b0 D F A N S P V W Q C;exact Zkg 23 hk J K R I F A N U P B D C Q;obtain B|B:=nu;exact ZbD 23 B hk J K I h.b0 D F A N S P V W Q C;exact Zkg 25 hk J K R I F A N U P B D C Q;obtain B|B:=nu;exact ZcX 4 hk lmu B J O h.b0 S n N rv h.q.hr E F A C
  exact ZmH 0 o hk J rv j A O R D F m E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZcX 8 J R y lmu D hs rv S N m A f P E C;obtain B|⟨B,s⟩:=uca nuq;exact Zkg 21 hk J y R lmu f D B E U N h.q.hv.2 A C;exact Zkg 24 hk J j A y R B D f E rv N m C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,W⟩|⟨F,W⟩|⟨F,W⟩:=h.bucket x
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,J,I,g⟩|⟨C,J,I⟩|⟨C,J,I⟩|⟨C,J⟩|⟨C,J,I,g⟩|⟨C,J,I⟩|⟨C,J,I,_⟩|⟨C,J⟩:=one;exact Zaa 9 P h.q.ha C A R YB hw m x;exact Zaa 16 P h.q.ha C A R YB hw m x;exact ZcX 7 A V R C hw I J l D B m yn ya x P;obtain N|N:=ubS h.q.hp (by decide) (115);exact Zkg 18 C la V A N J K D B l P j m x;exact Zkf 21 C R J K O N V uv f B D F E;obtain N|N:=ubS h.q.hp (by decide) (102);exact Zkg 19 C la V A N g J D B l P j m x;exact Zkf 22 C R g O N V uv f B J D F E
  obtain N|N:=ubS h.q.hp (by decide) (89);exact ZcX 9 la R C A N I K D B l j m yn ya x;obtain ⟨Q,YA⟩|Q|⟨Q,YA,YE,YG⟩|⟨Q,YA,YE,YG⟩:=h.ueM high;exact Zkg 20 C l A R N V M m I K D F Q E;exact Zgh 5 f B I K C A V N M D O Q F E;obtain n|n:=ubS h.q.hp (by decide) (90);obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay s YA;exact ZcX 10 E R f j I K C D m A n h.q.he.2 s ya x;obtain s|⟨s,YF,YM,YL,YK,YJ⟩:=h.vCases;obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact ZcX 11 f j I K C D O A YD ay n M E F s;exact Zkf 23 C R f j I K O D F n M E s;exact yk 5 YA YF;exact Zkg 27 A YE C R f j I K D E P m h.q.he.2 x;obtain ⟨N,S⟩|⟨N,S,o,YC⟩|⟨N,S,o,YC⟩|⟨N,S,o,YC,YH⟩|⟨N,S,o,YC,YH⟩:=h.ubv high;exact Zgh 9 U C A lm l uv V I J D O N F E;obtain Q|Q:=ubS h.q.hp (by decide) (85);obtain n|n:=step53 i (0);exact ZcX 6 A C o Q f j I J P D O yn ya x n;exact ZcX 5 A C S f j I h.q.he.2 J D O yn ya F YB n;exact Zkg 26 A S C o Q V f j I J D O F E
  exact Zkf 26 high.w5 S C U V f j I J D O F E;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact Zak 24 P A S lm Q V YB x;exact Zgh 8 o C A lm Q V f j I J D O F E;obtain Q|Q:=ubS h.q.hp (by decide) (86);exact Zgh 7 S o C A lm V f j I J D O F E;exact Zkf 27 o C high.w5 Q V f j I J D O F E;obtain ⟨N,S⟩|N:=se F C;simp only at S;exact Zgh 0 lm C A U f B S K V M D O F E;exact Zgh 1 lm N A U f B J K V M D O F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain d|⟨d,YI⟩|d:=hb2 F;exact Zgh 6 d R A y K m l V M B W F E j;exact ZcX 3 d R A y YI m B V l j yn ya W F E;exact Zgh 2 lm d A U f B y K V M O W F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zgh 10 U R A O y K l V M B j cm F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZcX 12 U R A O y K F l yn ya V M B W E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zku (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):zys z:=by
 have h:=pay ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩ ⟨by decide,by decide,by decide,zOV⟩
 dsimp only [zys,holds,coords,zxg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRh:Rules53 .p 256 ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩:=by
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
  obtain ⟨B,C,E,M⟩|⟨B,C,E,M,x⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩:=cost
  obtain Q|⟨Q,YA,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩:=h.ucJ;exact ZpK 23 P B W F f V I C E M A R G m;obtain s|s:=step53 i (0);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhN 6 h.q.hK B P re I C E M A n m Q F s;exact ZpL 1 h.limit o ya B P re I C E M A n m Q F s;obtain o|o:=step53 k (-1);exact ZhN 5 I C E M A l D W B f J U o G;exact ZhN 4 I C E M A B U n m f J F o s;exact ZdP 15 W S O B P F f I C E M Q A n m
  exact ZdP 15 W S O B P F f I C E M Q A n m;exact ZdP 15 W S O B P F f I C E M Q A n m;exact ZdP 15 W S O B P F f I C E M Q A n m;exact ZdP 15 W S O B P F f I C E M Q A n m;exact ZpK 24 d B V F f kz I C E M A m D Q;obtain Q|Q:=step53 i (0);exact ZhN 0 G W V P B M C E x A m D F Q;exact ZpK 22 B Q W F f V M C E x A D G m;obtain Q|⟨Q,YA⟩|Q:=h.noGPay;exact Zae 9 h.q.he.1 B Q az W hz.hw h.b0 J G;exact ZhN 9 hz.hw V B P F f I K N C A U Q h.q.he.1
  obtain ⟨R,O⟩|⟨R,O⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩|⟨R,O,S,j⟩:=h.ucJ;exact ZhN 9 hz.hw V B P F f I K N C A U R h.q.he.1;exact ZdP 16 d B O h.limit V F f I K N C A n uv m;exact ZhN 7 hz.hw B P V I K N C A n m F J G;exact ZhN 3 I K N C A B P U f n m F J G;exact ZhN 3 I K N C A B P U f n m F J G;exact ZhN 1 U B P V I K N C A n m F J G;exact ZhN 7 hz.hw B P V I K N C A n m F J G;exact ZhN 8 hz.hw V B P f J F C K N E A U D;exact ZhN 2 I K N C A V B P U f D F J G;exact ZpK 25 d B f W g l F I K C E A n D
  exact ZpK 26 d B f W g l F C K N E A n D;exact ZpK 27 d C B f W g l F I K N A n D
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
  obtain ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩:=ucN cost hp
  obtain F|F:=hf;exact ZpM 12 B h.so I h.q.hv.2 h.cz O E S M h.bi F N K A J;exact Zdx 26 C B h.so F h.cz O E U K h.bi I P h.q.hv.1 A Q R J;exact ZpM 13 B h.so h.cz O E D M K I P A h.bi N gr J;exact ZpM 9 C ef h.cz B E D I P M K A gr J h.bi N;exact ZpM 14 ef K gr C hw h.cz O E B M A I h.q.hv.2 h.bi N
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,K,Q⟩|⟨E,I,K,Q⟩|⟨E,I,K⟩:=eqn;obtain D|D:=nu;exact ZpN 24 D hk N O hL hX I F W E P R B C A U V S;exact Zkh 27 hk N O hL hX I F D P R B C f A E S;obtain D|D:=nu;exact ZpN 25 D hk N O I K Q F W E P R B C A U V S;exact ZhO 0 hk N O I K Q F D P R B C f A E S;obtain D|D:=nu;exact ZpN 26 D hk N O I K Q F W E P R B C A U V S;exact ZhO 1 hk N O I K Q F D P R B C f A E S;obtain D|D:=nu
  exact ZpO 0 lmu xmu D W N hs P R C O J K F U V h.q.hr B A;exact ZpM 11 hk N O E I K F n P R h.q.hi B h.q.hr A J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZpN 27 E hs N O lmu y xmu hX W j P R B C A U V J;exact ZhO 16 h.q.hs lmu xmu y N hs m E rv P R O j B J A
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
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,x⟩|⟨J,x⟩|⟨J,x⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,D,P,g⟩|⟨I,D,P⟩|⟨I,D,P⟩|⟨I,D⟩|⟨I,D,P,g⟩|⟨I,D,P⟩|⟨I,D,P,_⟩|⟨I,D⟩:=one;exact Zaa 9 N h.q.ha I A f h.q.hv.2 hw h.b0 hg;exact Zaa 16 N h.q.ha I A f h.q.hv.2 hw h.b0 hg;exact ZhO 7 f I av la A hw j M D E P C h.b0 B hg N;exact Zkh 21 I av A la f M K E D C O j N B hg F;obtain V|V:=ubS h.q.hp (by decide) (102);obtain R|R:=step53 i (0);exact Zkh 23 I la A V M D P g C B h.b0 av N l hg R;exact Zkh 22 I A la f M D P g C o O B hg j R N
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdx 25 M D P g C o B I A j V F O R ay Q J;exact Zdx 22 I A f M D P g C o O j N B R ya hg F;obtain V|V:=ubS h.q.hp (by decide) (89);exact Zdx 24 f la I j A V M K D P C av yn ya B N hg;obtain ⟨R,U⟩|R|⟨R,U,W,n⟩|⟨R,U,W,n⟩:=h.ueM high;exact Zkh 25 I av A f M K D P C O j Q J R V F;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhO 8 M K D P C o B I A j V F O R Q J;exact Zac 4 ya s R
  obtain s|s:=ubS h.q.hp (by decide) (90);exact Zkh 24 I f A s O j M K D P C o l U N hg;exact ZpM 10 I f M K D P C O j Q o l J s F;exact ZhO 6 A W I f M K D P C O h.b0 o l N YB hg;obtain V|⟨V,YC,YN,YM,YL,YF⟩:=h.vCases;obtain ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩:=h.ubv high;exact ZhO 18 S av I A d M D E P C O j F R J V;exact ZhO 2 A I U S M D E P C O j V F o l J;exact Zdx 23 I A d O U YB M D E P C yn ya o l J V;exact ZhO 13 U I A d M D E P C O j F o l J V
  exact ZhO 13 U I A d M D E P C O j F o l J V;exact ZhO 3 A I S M D E P C YC YF O j Q B J V;obtain ⟨V,YC⟩|V:=se J I;simp only at YC;obtain ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩:=h.ubv high;exact ZhO 22 S I A d av uv j M K E D C O Q R J;exact ZhO 4 A I U S M K E D C j O Q F o l J;obtain s|⟨s,YE,YK,YJ,YI,YH⟩:=h.vCases;exact Zdx 27 I A d O U YB M K E D C yn ya o l J s;exact Zag 9 YB W S Q YE s;exact ZhO 14 U W I A d j M K E D C o l O Q J;exact ZhO 14 U W I A d j M K E D C o l O Q J
  obtain ⟨R,U⟩|⟨R,U,W,n⟩|⟨R,U,W,n⟩|⟨R,U,W,n,YA⟩|⟨R,U,W,n,YA⟩:=h.ubv high;exact ZhO 23 S V A d av uv j M K E D C O Q R J;exact ZhO 5 A V U S M K E D C j O Q F o l J;exact ZhO 19 S high.w5 V A d j M K E D C O Q o l J;exact ZhO 15 U W V A d j M K E D C o l O Q J;exact ZhO 15 U W V A d j M K E D C o l O Q J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YD⟩|m:=hb2 J;exact ZhO 9 m av A la f M K E y x O j N B J F;exact Zkh 26 m av A la f M YD E y x O j N B J F;exact ZhO 20 S high.w5 m A d j M K E y x o B O Q J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YD,YG⟩|m:=hb3 J;exact ZhO 10 m av A la f M K E y cm O j N B J F;exact ZhO 17 S m av d la f O j M YD y YG cm J B F;exact ZhO 21 S high.w5 m A d j M K E y cm o B O Q J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|m:=ubV hb0 (by decide) (26);exact ZhO 11 m av d la f S M K E y x O j N F B;exact ZhO 12 m av cm d S la f M K E y O j N F B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qok (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):qvE z:=by
 have h:=pay ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩ ⟨by decide,by decide,by decide,zRh⟩
 dsimp only [qvE,holds,coords,qvs,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qiM:JRulesB72 .d .psi 2048 ⟨4000000500,4000000500,-3999999980,1045672310,2191527478,-3237199648,-578293050,0,252081858,4000000010,56346989,883792460,-1334725270,4000000002,127249807,24381063,32482874⟩ 75080778 4876211:=by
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
  obtain ⟨B,E,W,V⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩:=cost
  ·have S:0<=yJ:=by clear*-lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M,YC,d⟩|⟨YB,M,YC,d,YI⟩:=uqn (mix) B (by omega)
   ·obtain ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩|⟨Q,j,YA,YE⟩:=h.ucJ
    ·exact ZhP 20 h.q.hs B O U S W V K E d D Q A g F C I
    ·obtain s|⟨s,x⟩|s:=h.noGPay
     ·exact ZhP 19 m B O U S W V K E d D o A F C I g
     ·exact yk 8 Q s
     ·exact ZhP 18 h.b0 h.so B O U S W V K E d D o A F C I g
    ·exact ZhQ 16 YA j B O S W V K E d D o g ez N A F I
    ·exact ZhQ 16 YA j B O S W V K E d D o g ez N A F I
    ·exact ZhQ 16 YA j B O S W V K E d D o g ez N A F I
    ·exact ZhQ 17 YA YE j B O S W V E d D o g C N F A I
    ·exact ZhQ 18 YA YE j B O S W V E d D o g ez F A C I
   ·exact ZhQ 19 h.b0 h.so B O U ue S W V K E YI D g P A F d lev
  ·have S:-(2*H)<=yJ:=by clear*-lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M⟩|⟨YB,M,YC⟩:=uhz (mix) B (by omega)
   ·obtain Q|⟨Q,j⟩|Q:=h.noGPay
    ·exact Zam 11 R B Q az lev h.so hz.hw h.b0 YD C
    ·exact ZpP 15 j h.pay.floor S J E M G av U B lev D O m YD A R C I
    ·obtain ⟨s,x⟩|⟨s,x⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩|⟨s,x,YF,l⟩:=h.ucJ
     ·exact ZpP 16 x Q S J E M G av U B lev D O m YD A R I C
     ·exact ZpP 14 B Q x S J E M G D f U ez N lev A o F g I
     ·exact ZpP 22 S J E l G M B lev D f O F U R o A g C I
     ·exact ZpP 23 S J E l G M B lev D f O U N F o A C I g
     ·exact ZpP 25 hz.hw l YF B O U S J E G M lev D F o A g C I
     ·obtain n|n|n|⟨n,YH⟩|n|n|n:=h.zero67
      ·exact yk 8 s n
      ·exact gk 0 x n
      ·exact ZpP 20 S J E n G M B lev D o g f O F m A R C I
      ·exact ZpP 19 S J E YH G M B lev D O ue f F C o g m A I
      ·exact ZpP 24 l n S J E M G B lev o g D O C hz.hw F A m I
      ·exact ZpP 18 S n J E M G B lev O ue D f F o g C A m I
      ·exact ZpP 17 n S J E M G B lev O R f o g D F A C m I
     ·exact ZpP 21 S J E l G M B lev D O f U ez N o A F I g
   ·exact ZhQ 20 m O rb o U B hz.hw ez S J E YC G D A C M lev
  ·have S:-(2*H)<=yJ:=by clear*-lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M⟩:=ugc (mix) B (by omega)
   exact ZhQ 21 R P rb B O U o S J E M G lev D A YD C I
  ·have S:-(2*H)<=yJ:=by clear*-lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M⟩:=ugT (mix) B (by omega)
   exact ZhQ 22 R P rb B O U o S J E M G lev D A YD C I
  ·have S:-(2*H)<=yJ:=by clear*-lev jet B h;have:=h.cz;omega
   obtain ⟨YB,M,YC⟩|⟨YB,M,YC⟩|⟨YB,M⟩:=uqo (mix) B (by omega)
   ·obtain Q|Q:=ubS h.q.hp (by omega) (255)
    ·exact ZaB 6 lev B YG ez Q C
    ·exact ZhQ 15 h.so S E M YC G B YG K o P D h.b0 Q A ez N F I
   ·exact ZhQ 14 h.so E B YG S J K o P YC G D h.b0 A ez N F M lev
   ·exact ZhQ 23 S J E K G o P M YB lev D YG kz ez A F N I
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
  have U:-(2*H)<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,S⟩|⟨C,D,S⟩|⟨C,D⟩:=cost
  obtain ⟨N,K⟩|⟨N,K,P⟩:=ulh (ucN mix hp) C (by omega);obtain M|M:=hf;exact ZpQ 24 U I D K h.pay.floor E j J O uk l M f lev B W A Q F R;linarith only[lev,A,O,J,I,d,F,h.q.hv.1,x,s,R,E,B,j,n,o,f,C,D,K,lev,U,M];obtain M|M:=hf;exact ZpR 0 N D s U I E P J O W g V x B A M F f lev R;linarith only[lev,A,O,J,I,d,F,h.q.hv.1,x,s,R,E,B,j,n,o,f,C,D,P,lev,U,M]
  obtain ⟨N,K,P⟩:=uet (ucN mix hp) C (by omega);obtain M|M:=hf;exact ZhR 27 C s U I D E V B P J O x A W Q M F f lev R;linarith only[lev,A,O,J,I,d,F,x,s,R,E,B,V,j,n,o,f,C,D,P,lev,U,M];obtain ⟨N,K,P⟩|⟨N,K⟩:=umh (ucN mix hp) C (by omega);exact ZpR 2 lev O C S s U I P m gr her W E V B K x A F R;exact ZpQ 27 U I S h.pay.floor j J K V B m N gr hw her lev A W Q R F
  obtain ⟨N,K⟩:=uqh (ucN mix hp) C (by omega);exact ZpQ 26 U I S h.pay.floor j J K V B m C gr hw her lev A W Q R F
  obtain ⟨N,K⟩:=uqi (ucN mix hp) C (by omega);exact ZpQ 25 U I D h.pay.floor j J K V B m C gr hw her lev A W Q R F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega);obtain F|F:=nu;linarith only[lev,A,K,I,E,Q,O,P,C,B,S,f,j,U,W,hs,hX,lmu,wx0,wx1,wx3,lev,N,F];exact ZpQ 17 N O hs hX wx1 C S B wx3 lmu K Q F wx0 U lev A W h.q.hv.2 E P;obtain F|F:=nu
  linarith only[lev,A,K,I,E,Q,O,P,C,B,S,f,j,U,W,hs,wx0,wx1,wx2,wx3,wx7,lev,N,F];exact ZpQ 18 N O hs xmu wx3 C S B wx7 wx1 K Q F wx0 U lev A W h.q.hv.2 E P;obtain F|F:=nu;linarith only[lev,A,K,I,E,Q,O,P,C,B,S,m,f,j,U,hs,lmu,wx0,wx2,wx3,wx7,lev,N,F];exact ZpQ 19 N O hs wx2 wx3 C wx7 lmu F wx0 U lev K W s S Q B A E P;obtain F|F:=nu;linarith only[lev,A,K,I,E,h.q.hr,Q,O,P,C,B,x,m,W,hs,lmu,xmu,J,wx2,wx5,lev,N,F];exact ZpR 3 h.q.hs lev O hs n rv N wx1 wx2 wx0 wx5 J C K Q I B A E P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,dSpec] at N;obtain V|V:=nu;linarith only[lev,A,I,E,h.q.hv.1,Q,O,P,C,B,m,f,j,o,hs,hL,hX,lmu,J,y71,w71,lev,N,V];exact ZpQ 23 N O hs xmu y71 C w71 lmu o V J lev Q rv n S B A I E P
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,YC⟩|⟨M,YC⟩|⟨M,YC⟩:=h.bucket hg
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,dSpec] at jm
   obtain ⟨C,K,R,YF⟩|⟨C,K,R⟩|⟨C,K,R⟩|⟨C,K⟩|⟨C,K,R,YF⟩|⟨C,K,R⟩|⟨C,K,R,_⟩|⟨C,K⟩:=one
   ·have U:(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m,YJ⟩:=wcn (extra) C (by omega)
    exact Zan 15 D h.q.ha C B YE h.q.hv.2 hw s hg lev
   ·have U:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m⟩:=wco (extra) C (by omega)
    exact Zay 2 lev h.q.ha B hg C YE hw s h.q.hv.2 D
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m⟩:=uqj (extra) C (by omega)
    exact ZpQ 10 l lev la U I R m C hg B hw av P d J K F A D s Q
   ·have U:(4*H)<=yJ:=by clear*-lev jm C;omega
    have ineq:=ex rfl rfl M C
    obtain ⟨YB,o⟩:=uqk (extra) C (by omega)
    obtain f|f:=ubS h.q.hp (by omega) (921)
    ·exact ZpQ 11 la YE C B f U I K P O ineq F J hg lev A s av D Q g
    ·linarith only[lev,A,F,O,I,E,N,D,s,YE,Q,P,J,av,yn,ya,hg,B,C,K,U,ineq,f]
   ·have U:(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m,YJ⟩:=uql (extra) C (by omega)
    linarith only[lev,A,F,E,N,D,s,YE,Q,P,J,av,yn,ya,hg,B,C,K,R,YF,YJ,lev,U]
   ·have U:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m⟩:=uqm (extra) C (by omega)
    obtain f|f:=ubS h.q.hp (by omega) (144758)
    ·obtain W|W:=step53 k (268836)
     ·obtain YD|YD:=ubS h.q.hp (by omega) (144757)
      ·exact ZpQ 4 C lev O hg B la U K R P m N av D F d J A E s Q
      ·obtain YI|YI:=ubS (show (a-a%2)%2=0 by omega) (by omega) (1)
       ·exact ZpR 1 U K R P m O d g F M C A YE l YD E s D Q W
       ·linarith only[lev,A,F,O,E,N,s,YE,Q,P,g,d,ya,hg,l,B,C,K,R,m,U,YD,YI]
     ·obtain YD|YD:=step53 w (537670)
      ·exact ZpQ 6 C O hg B U K R P m F J av l YD A uv W N Q g
      ·exact ZpQ 9 l la av B C f O hg U K R P m F A N s J g W Q
    ·exact ZpQ 5 C f la B O hg U K R P m N F av D d J A E s Q
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o,m,_⟩:=uiO (extra) C (by omega)
    obtain ⟨f,n⟩|⟨f,n,YH,YA⟩|⟨f,n,YH,YA⟩|⟨f,n,YH,YA,YK⟩|⟨f,n,YH,YA,YK⟩:=h.ubv high
    ·exact ZhS 3 S n h.pay.floor av C B lm U I R m K M lev F l E N A Q
    ·exact ZpQ 13 n YA B C S U I R m M lev K F d g E A N D Q
    ·obtain ⟨W,V⟩|W|⟨W,V,x,j⟩|⟨W,V,x,j⟩:=h.ueM high
     ·exact yk 8 f W
     ·exact ZpQ 16 n YA lm C S B U I R m M lev K F d g W N A Q
     ·exact ZpQ 8 B n j C x l U I R m M lev K F d g A V N Q
     ·exact ZpQ 20 high.w5 lm j B C S l U I R m M lev K F d g N A Q
    ·exact ZhS 0 n YA C B lm U l D I R m d g K M lev F A E Q
    ·exact ZhS 0 n YA C B lm U l D I R m d g K M lev F A E Q
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YB,o⟩:=ued (extra) C (by omega)
    obtain ⟨f,n⟩|f:=se M C
    ·simp only at n
     obtain ⟨W,V⟩|⟨W,V,x,j⟩|⟨W,V,x,j⟩|⟨W,V,x,j,YG⟩|⟨W,V,x,j,YG⟩:=h.ubv high
     ·exact ZhS 4 S V h.pay.floor av C B lm U I n o O F l E M lev N A Q
     ·exact ZpQ 14 V j B C S U I n O o M lev F d g E A N D Q
     ·exact ZpQ 21 high.w5 lm j B C S l U I n O o M lev F d g N A Q
     ·exact ZhS 1 V j C B lm U l D I n o O d g F M lev A E Q
     ·exact ZhS 1 V j C B lm U l D I n o O d g F M lev A E Q
    ·obtain ⟨W,V⟩|⟨W,V,x,j⟩|⟨W,V,x,j⟩|⟨W,V,x,j,YG⟩|⟨W,V,x,j,YG⟩:=h.ubv high
     ·exact ZhS 5 S V h.pay.floor av f B lm U I K o O F l E N M lev A Q
     ·exact ZpQ 15 V j B f S U I K O o F d g M lev E A N D Q
     ·exact ZpQ 22 high.w5 lm j B f S l U I K O o F d g M lev N A Q
     ·exact ZhS 2 V j f B lm U l D I K o O d g F M lev A E Q
     ·exact ZhS 2 V j f B lm U l D I K o O d g F M lev A E Q
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   exact ZpQ 7 B la S U I y P O y2 av YC M lev d J s A E N D Q
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   exact ZpQ 12 la YE av B S U I y P y2 O cm M lev s A E J N D Q
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,dSpec] at U
   linarith only[lev,A,O,I,E,N,D,s,YE,Q,P,J,av,yn,ya,B,S,M,YC,y,y2,lev,U]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qm6 (z:wb9) (J:ℚ) (b:J+4096<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jBT z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1045672310,2191527478,-3237199648,-578293050,0,252081858,4000000010,56346989,883792460,-1334725270,4000000002,127249807,24381063,32482874⟩ (75080778) (4876211) ⟨by decide,by decide,by decide,qiM⟩
 dsimp only [jBT,holds,coords,qqY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (19504844:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qbK:JRulesB72 .z .psi 64 ⟨39303910,27287617,-120514387,24075133,42190332,-66265325,-3212032,0,29823117,140782156,0,19489119,-35935934,5865740,5971686,0,11771⟩ 0 0:=by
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
  obtain ⟨C,D,YD,O⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨m,j,g,YB⟩|⟨m,j,g,YB,YH⟩:=uqn (mix) C (by decide);obtain N|⟨N,l,YG,YF,YC,YE⟩:=h.vCases;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ;exact ZcA 13 uk ue G P C Q o O I D B N K;obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcA 11 f ue d n G P C o O I D B N;exact ZeT 19 h.limit f ue YA ya n G P C o O I D B N;exact ZaW 1 E C K M R P G n O I D B U N;exact ZaW 1 E C K M R P G n O I D B U N;exact ZaW 1 E C K M R P G n O I D B U N
  exact ZaW 1 E C K M R P G n O I D B U N;exact ZaW 1 E C K M R P G n O I D B U N;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ;exact yk 8 YC K;exact ZaW 2 M C O I D G B Q h.q.he.1 E F l N f;exact ZcA 12 O C I D G B Q x s E F f N;exact ZcA 12 O C I D G B Q x s E F f N;exact ZcA 12 O C I D G B Q x s E F f N;exact ZcA 12 O C I D G B Q x s E F f N;exact ZcA 12 O C I D G B Q x s E F f N;exact ZcA 8 E s C P Q o G O D YB B F f;obtain ⟨m,j⟩|⟨m,j,g⟩:=uhz (mix) C (by decide)
  obtain N|⟨N,l⟩|N:=h.noGPay;exact ZaW 3 um az n N C P D J I G B h.q.he.1 h.q.hv.2 W;exact ZcA 3 E S C P Q o G D J I B f N;exact ZcA 9 S ue C P Q o G D J I B F f;exact ZcA 4 E S C P Q o G D J j B F f
  obtain ⟨m,j⟩:=ugc (mix) C (by decide);obtain N|⟨N,l⟩|N:=h.noGPay;exact Zae 12 h.q.he.1 C N az h.so hz.hw h.b0 h.q.hv.2 W;exact ZcA 5 E S C P Q o G D J I B f N;obtain ⟨K,M⟩|⟨K,M⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩|⟨K,M,R,V⟩:=h.ucJ;exact ZcA 10 S ue C P Q o G D J I B f K;exact ZaW 0 C M D J I G h.limit Q x uv B E n f;exact ZcA 6 E S C G P Q D J I W B n f;exact ZcA 6 E S C G P Q D J I W B n f;exact ZcA 6 E S C G P Q D J I W B n f;exact ZcA 6 E S C G P Q D J I W B n f;exact ZcA 6 E S C G P Q D J I W B n f
  obtain ⟨m,j⟩:=ugT (mix) C (by decide);exact ZcA 7 E S C P Q o G D J I B F f;obtain ⟨m,j,g⟩|⟨m,j,g⟩|⟨m,j⟩:=uqo (mix) C (by decide);exact ZcA 14 uk n D C d s x U J I G B E;exact ZcA 15 uk n D C d s x U J j G B E;exact ZcA 16 uk n D m d s x U J I G B E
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩:=cost
  obtain ⟨D,F⟩|⟨D,F,R⟩:=ulh (ucN mix hp) B (by decide);exact Zki 17 C h.so M her gr N Q J O P W K h.pay.pole.1 E;exact Zki 23 U D C h.so K P J O M her N gr Q E
  obtain ⟨D,F,R⟩:=uet (ucN mix hp) B (by decide);exact Zki 22 U B h.so K C P J O M her N gr Q E;obtain ⟨D,F,R⟩|⟨D,F⟩:=umh (ucN mix hp) B (by decide);exact Zki 24 U B I h.so K P O M her F N gr Q E;exact Zki 20 S K I J O N gr D hw her M V P E
  obtain ⟨D,F⟩:=uqh (ucN mix hp) B (by decide);exact Zki 19 S K I J O N gr B hw her M V P E
  obtain ⟨D,F⟩:=uqi (ucN mix hp) B (by decide);exact Zki 18 S K C J O N gr B hw her M V P E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl E).1 hL;obtain D|D:=nu;exact ZpS 8 hs D J h.b0 wx1 K wx0 lh V N B C Q S P I F;exact ZpT 3 J W hk U wx1 j N n K lh I D wx0 B P;obtain D|D:=nu;exact ZpS 9 hs D J h.b0 wx3 K wx0 wx1 V N B C Q S P I F;exact ZpT 4 J W hk U wx3 j N n K wx1 I D wx0 B P;obtain D|D:=nu;exact ZpS 10 hs D J h.b0 wx3 K wx0 wx1 V N B C Q S P I F;exact ZpT 5 J W hk U wx3 j N n K wx1 I D wx0 B P
  have lz:=(logs rfl E).2 wx0;exact Zki 21 wx2 m h.q.hr J N F K lz j I h.q.hK C E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67;obtain O|O:=nu;obtain D|D:=ubS h.q.hp (by decide) (76);exact ZpS 11 h.q.hs o y71 J hk lmu O U N F h.q.hr K Q S f E B;exact ZpS 7 V hk U J O f y71 lmu j Q S hL K D N F B;exact ZpT 1 hk y71 J lmu O m N K s h.q.hK j C f E B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket d
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,J,N,s⟩|⟨C,J,N⟩|⟨C,J,N⟩|⟨C,J⟩|⟨C,J,N,s⟩|⟨C,J,N⟩|⟨C,J,N,_⟩|⟨C,J⟩:=one
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,m,YD⟩:=wcn (extra) C (by decide);exact Zaa 7 I h.q.ha C E Q h.q.hv.2 hw R d
  obtain ⟨W,V,m⟩:=wco (extra) C (by decide);exact Zaa 14 I h.q.ha C E Q h.q.hv.2 hw R d
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,m⟩:=uqj (extra) C (by decide);exact ZcY 6 E f Q C hw N O lz B U K R yn ya d I
  obtain ⟨W,V⟩:=uqk (extra) C (by decide);exact ZpT 9 S C Q E U f J M R O K B d F un
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,m,YD⟩:=uql (extra) C (by decide);obtain P|P:=ubS h.q.hp (by decide) (25);exact ZcY 5 C Q f P E s O lz R B U K I yn ya d;exact ZpT 7 U C E Q x s l O lz K P f F D S
  obtain ⟨W,V,m⟩:=uqm (extra) C (by decide);obtain P|⟨P,g,YH,YG,YF,YC⟩:=h.vCases;obtain YB|YB:=ubS h.q.hp (by decide) (22);obtain YA|YA:=step53 i (0);exact ZcY 8 U C x la E YB N M O K I R yn ya d YA;exact ZcY 7 U C x Q E N M R O d K f I yn ya YA;exact ZpT 8 U C E Q x N l M O S K D YB P F;exact Zci 27 C Q E N M R O K B d f P g S YC
  have lz:=(logs rfl D).1 J
  obtain ⟨W,V,m,_⟩:=uiO (extra) C (by decide);exact ZpT 12 N C o lm U l f I O lz x B K D F
  obtain ⟨W,V⟩:=ued (extra) C (by decide);obtain ⟨P,g⟩|P:=se D C;simp only at g;exact ZpT 11 g C o lm U l f I M O x B K D F;exact ZpT 2 E P o lm U f l J M O x B K D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZpT 6 Q R y E lm M O B U f F S un j D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain n|⟨n,YE,YI⟩|n:=hb3 D;exact ZpT 10 S n Q E U f y M R O B cm F un D;exact ZpT 0 n Q y l O YE lm U f F B cm D S un;exact ZpT 13 y n o lm U l f I cm D M O x B F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZpT 14 l o E la U f y D M O x R B j F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSq (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jx6 z:=by
 have h:=pay ⟨39303910,27287617,-120514387,24075133,42190332,-66265325,-3212032,0,29823117,140782156,0,19489119,-35935934,5865740,5971686,0,11771⟩ (0) (0) ⟨by decide,by decide,by decide,qbK⟩
 dsimp only [jx6,holds,coords,xwB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zWA:MixRules62 .psi 256 ⟨34797222,34797222,-25495781,7415074,13015001,-20429935,-4893936,0,470727,19158777,144976,4060501,-6940322,21239,681892,0,468096⟩ 0:=by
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
  obtain ⟨E,F,YD,m⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩:=cost
  obtain ⟨d,Q,YA,YC⟩|⟨d,Q,YA,YC,YE⟩:=uqn (mix) E (by decide);obtain ⟨R,j⟩|⟨R,j⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩|⟨R,j,x,g⟩:=h.ucJ;exact ZpK 8 l N E K re M O C m F R A B;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZpK 9 kz E K N M O C m F V A f B;exact Zgi 8 G S ya E K N M O C m F V A f B;exact ZeU 9 R x V j E K M O C m ez F P B;exact ZeU 9 R x V j E K M O C m ez F P B;exact ZeU 9 R x V j E K M O C m ez F P B;exact ZeU 10 R x V g j E K M C m F A P B
  exact Zct 12 E R V g j x K M C m F A P B;exact ZpK 7 l E K N YC O C m F YB f A B;obtain ⟨d,Q⟩|⟨d,Q,YA⟩:=uhz (mix) E (by decide);obtain R|⟨R,j⟩|R:=h.noGPay;exact Zae 9 J E R az h.so hz.hw h.b0 h.q.hv.2 A;exact ZeU 7 re j az ur E K hz.hw M C F D R A B;obtain ⟨S,U⟩|⟨S,U⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩:=h.ucJ;exact ZeU 7 re U az ur E K hz.hw M C F D S A B;exact Zct 13 E R U M C D F G N ez P V f B;exact Zct 23 M W C F D G E K ue n V f A B;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67;exact yk 8 S I
  exact gk 0 U I;exact Zct 21 M I E K ue V f C F D G A n B;exact Zct 19 M s C F D G E K N J V A f B;exact ZeU 5 W I M C F D E K N J V f B A;exact Zct 22 M I C D G F E K N J V B A f;exact Zct 16 I M G C D F E K N J V B A f;exact ZeU 1 az W o E K N M C F D V A f B;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67;exact yk 8 S I;exact gk 0 U I;exact Zct 21 M I E K ue V f C F D G A n B;exact Zct 19 M s C F D G E K N J V A f B;exact ZeU 3 W I M C D F E K N J V B A f;exact Zct 22 M I C D G F E K N J V B A f
  exact Zct 16 I M G C D F E K N J V B A f;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67;exact yk 8 S I;exact gk 0 U I;exact Zct 21 M I E K ue V f C F D G A n B;exact Zct 20 M s C F D G E K A ue n V f B;exact Zct 15 N W I E K hz.hw M C D F V A f B;exact Zct 22 M I C D G F E K N J V B A f;exact Zct 17 I M G C D F E K A ue n V f B;obtain R|⟨R,j⟩|R:=h.noGPay;exact Zae 9 J E R az h.so hz.hw h.b0 h.q.hv.2 A;exact ZeU 8 re j az ur E K hz.hw Q C F D R A B
  obtain ⟨S,U⟩|⟨S,U⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩|⟨S,U,o,W⟩:=h.ucJ;exact ZeU 8 re U az ur E K hz.hw Q C F D S A B;exact Zct 14 E R U Q C D F G N ez P V f B;exact ZeU 0 Q W C F D G E K ue n V f A B;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67;exact yk 8 S I;exact gk 0 U I;exact Zct 25 Q I E K ue V f C F D G A n B;exact Zct 24 Q s C F D G E K N J V A f B;exact ZeU 6 W I Q C F D E K N J V f B A;exact Zct 26 Q I C D G F E K N J V B A f;exact Zct 18 I Q G C D F E K N J V B A f
  exact ZeU 2 az W o E K N Q C F D V A f B;obtain I|I|I|⟨I,s⟩|I|I|I:=h.zero67;exact yk 8 S I;exact gk 0 U I;exact Zct 25 Q I E K ue V f C F D G A n B;exact Zct 24 Q s C F D G E K N J V A f B;exact ZeU 4 W I Q C D F E K N J V B A f;exact Zct 26 Q I C D G F E K N J V B A f;exact Zct 18 I Q G C D F E K N J V B A f;exact Zct 27 Q W C F D E G K N P V A f B
  obtain ⟨d,Q⟩:=ugc (mix) E (by decide);exact ZpK 10 ur rb E N K re M C D F YB B A
  obtain ⟨d,Q⟩:=ugT (mix) E (by decide);exact ZpK 11 ur rb E N K re M C D F YB B A;obtain ⟨d,Q,YA⟩|⟨d,Q,YA⟩|⟨d,Q⟩:=uqo (mix) E (by decide);exact ZpK 4 h.so uk V F E l M O C D h.b0 ez P B;exact ZpK 5 h.so uk V F E l Q O C D h.b0 ez P B;exact ZpK 6 h.so uk V F d l M O C D h.b0 ez P B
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
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,P⟩|⟨B,D,P⟩|⟨B,D⟩:=cost
  obtain ⟨N,O⟩|⟨N,O,W⟩:=ulh (ucN mix hp) B (by decide);obtain K|K:=hf;obtain V|V:=ubV hb0 (by decide) (-49);exact ZpM 4 M lf D V I Q C S f K R h.q.hK F E;exact ZpU 21 M h.pay.floor D V U Q I C A d x K R F E;exact ZmI 15 B D n K M J I Q C U s A j m o R E;obtain K|K:=hf;exact ZpM 2 f N D n S M J I Q C o F K E R;exact ZmI 15 B D n K M J I Q C U s A j m o R E
  obtain ⟨N,O,W⟩:=uet (ucN mix hp) B (by decide);obtain K|K:=hf;exact ZpM 1 f B n S M J I Q D C o F K E R;exact ZmI 11 B n K M J I Q D C U s A j m o R E;obtain ⟨N,O,W⟩|⟨N,O⟩:=umh (ucN mix hp) B (by decide);exact ZpM 3 f B P n S M J Q O gr her g F o E;exact ZpU 24 M h.pay.floor Q P N gr hw her C U S A I F E
  obtain ⟨N,O⟩:=uqh (ucN mix hp) B (by decide);exact ZpU 22 M h.pay.floor Q B gr hw her C U S A P I F E
  obtain ⟨N,O⟩:=uqi (ucN mix hp) B (by decide);exact ZpU 23 M h.pay.floor Q B gr hw her C U S A D I F E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step Q
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact ZeV 23 E J hs K A F hL wx1 D f wx0 P N B V W Q C;exact ZpU 17 m U K A F J hs hL wx1 D N O E wx0 C Q;obtain E|E:=nu;exact ZeV 24 E J hs K A F wx1 wx3 D f wx0 P N B V W Q C
  exact ZpU 18 m U K A F J hs wx1 wx3 D N O E wx0 C Q;obtain E|E:=nu;exact ZeV 25 E J hs K A F wx1 wx3 D f wx0 P N B V W Q C;exact ZpU 19 m U K A F J hs wx1 wx3 D N O E wx0 C Q;obtain E|E:=nu;exact ZeV 26 h.q.hs lmu E J d hs f rv K V W A F wx2 N I B C;obtain j|⟨j,g⟩:=uca nuq;exact ZpU 20 m U K A F J hs wx0 wx2 D N O E j I C;exact ZpM 0 J n hs rv K A x U F N wx2 wx0 B I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain S|S:=nu;exact ZeV 22 S J hs K A y71 lmu hL o D f P N B V W I C;exact ZpU 25 K A o J hs lmu y71 n S rv s U I N B C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,s⟩|⟨D,s⟩|⟨D,s⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,N,R,YJ⟩|⟨C,N,R⟩|⟨C,N,R⟩|⟨C,N⟩|⟨C,N,R,YJ⟩|⟨C,N,R⟩|⟨C,N,R,_⟩|⟨C,N⟩:=one
  obtain ⟨m,x,YA,YD⟩:=wcn (extra) C (by decide);exact Zaa 9 M YK C A YB YF hw V hg
  obtain ⟨m,x,YA⟩:=wco (extra) C (by decide);exact Zaa 16 M YK C A YB YF hw V hg
  obtain ⟨m,x,YA⟩:=uqj (extra) C (by decide);exact ZpU 14 av l j la YB C A hw J K E N R V hg M
  obtain ⟨m,x⟩:=uqk (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (115);obtain I|I:=step53 e (0);exact Zam 15 M C YB l V A YK hg O I;obtain U|U:=ubS h.q.hp (by decide) (114);exact Zah 15 S C YB V A U YF YK M hg;exact ZpU 15 av la C A J K E N F j un U hg I B V;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmI 14 av j J K E N F C A l O Q I ay D B;exact ZpU 11 av C A YB j J K E F N l O Q V D B
  obtain ⟨m,x,YA,YD⟩:=uql (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (102);exact ZmI 12 C la O A J K E N YJ av yn ya B f M V hg;exact ZpU 12 av C A YB j J K E N YJ l O Q V D B
  obtain ⟨m,x,YA⟩:=uqm (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (89);obtain I|I:=step53 i (0);exact Zar 7 S C la A O YK V M hg I;exact ZmI 13 av C j YB A J K E R F M S V yn ya hg I;obtain ⟨I,W⟩|I|⟨I,W,g,n⟩|⟨I,W,g,n⟩:=h.ueM high;exact ZpV 27 C av A YB J K E F R D l O Q V I B;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZpU 16 av j J K E R F C A l O Q I D B;exact Zac 4 ya U I;obtain U|U:=ubS h.q.hp (by decide) (90)
  obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YG W;exact ZmI 16 I j J K E YB C A O S R F V YG ya hg B;obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZmI 17 I j J K E R F C A l U Q YG ay D B;exact ZpW 27 C I YB j J K E F R U l M V D B;exact ZpU 6 A I j h.pay.floor g C YB J E R F B V M S hg
  obtain ⟨m,x,YA,_⟩:=uiO (extra) C (by decide);obtain ⟨O,o⟩|⟨O,o,YC,YE⟩|⟨O,o,YC,YE⟩|⟨O,o,YC,YE,YR⟩|⟨O,o,YC,YE,YR⟩:=h.ubv high;exact ZeW 0 P o C A lm av uv l J E R N O B D;obtain I|I:=ubS h.q.hp (by decide) (85);exact ZpU 2 A P YE C YC lm av I J E D R N j un;obtain ⟨U,YI⟩|U|⟨U,YI,YL,YH⟩|⟨U,YI,YL,YH⟩:=h.ueM high;exact yk 8 O U;exact ZeW 6 O j J YE E R N C A l I Q U B D;exact ZpU 3 A O o j YH C YC I l J E R N D B;exact ZpU 4 A O o j YH C YC I l J E R N D B;obtain I|I:=ubS h.q.hp (by decide) (85)
  obtain U|⟨U,YI,YL,YH,YQ,YP⟩:=h.vCases;exact ZmI 19 O I j YE C lm A J E N R yn ya B D U;exact ZaB 10 S A YC P I hg U;obtain U|⟨U,YI,YL,YH,YQ,YP⟩:=h.vCases;exact ZeW 7 O j J YE E R A N C YO I o B D U;exact ZaB 2 B P YC U A I D YI;obtain I|I:=ubS h.q.hp (by decide) (85);exact Zak 24 M A o lm I l YF hg;exact ZeW 11 O YC j YE C A lm I l J E N R D B;obtain I|I:=ubS h.q.hp (by decide) (85);exact Zak 24 M A o lm I l YF hg;exact ZeW 11 O YC j YE C A lm I l J E N R D B
  obtain ⟨m,x⟩:=ued (extra) C (by decide);obtain ⟨O,o⟩|O:=se D C;simp only at o;obtain ⟨I,W⟩|⟨I,W,g,n⟩|⟨I,W,g,n⟩|⟨I,W,g,n,YM⟩|⟨I,W,g,n,YM⟩:=h.ubv high;exact ZeW 1 P W C A lm av uv l J E o F I B D;exact ZeW 4 I W j n lm C A P J E o F M D B;exact ZpU 7 lm I n A C P YO j J S E o F D B;exact ZeW 8 I W g j n C A lm l J E F o B D;exact ZeW 8 I W g j n C A lm l J E F o B D;obtain ⟨I,W⟩|⟨I,W,g,n⟩|⟨I,W,g,n⟩|⟨I,W,g,n,YM⟩|⟨I,W,g,n,YM⟩:=h.ubv high;exact ZeW 2 P W O A lm av uv l J E N F I B D
  exact ZeW 5 I W j n lm O A P J E N F M D B;exact ZpU 8 lm I n A O P YO j J S E N F D B;exact ZeW 9 I W g j n O A lm l J E F N B D;exact ZeW 9 I W g j n O A lm l J E F N B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YN⟩|d:=hb2 D;exact ZpU 26 d A la J K s y F av M j f Q D B V;exact ZpU 0 d A la J K s y av YN M j f Q D B V;obtain ⟨m,x⟩|⟨m,x,YA,YD⟩|⟨m,x,YA,YD⟩|⟨m,x,YA,YD,YS⟩|⟨m,x,YA,YD,YS⟩:=h.ubv high;exact ZeW 3 P x d A lm av uv l J s y F m B D;obtain O|O:=ubS h.q.hp (by decide) (170);exact ZmI 18 m j J YD s y F d P A yn ya D O S M;exact ZpU 5 A m x j YD d YA O l J s y F D B;exact ZpU 9 lm m YD A d P YO j J S s y F D B
  exact ZeW 10 m x YA j YD d A lm l J F s y B D;exact ZeW 10 m x YA j YD d A lm l J F s y B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YN,YT⟩|d:=hb3 D;exact ZpU 27 d A la J K cm y F av M j f Q D B V;exact ZpU 1 d la P av lm J K cm y YN j f D Q V B;exact ZpU 13 av h.pay.floor d P A lm J cm y F Q j f B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZpU 10 YB av j la A P J K D s y F Q M V B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xN2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):xKw z:=by
 have h:=pay ⟨34797222,34797222,-25495781,7415074,13015001,-20429935,-4893936,0,470727,19158777,144976,4060501,-6940322,21239,681892,0,468096⟩ (0) ⟨by decide,by decide,by decide,zWA⟩
 dsimp only [xKw,holds,coords,xDk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdB:uAos .skip 128 ⟨4000000500,4000000500,-3999999980,1180547984,2086118146,-1528660475,-855282028,0,1377899290,4000000010,59400244,615418028,-1117269263,303057087,165670940,0,0⟩ 0 151528542:=by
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
  obtain ⟨A,F,YA,l⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩:=cost
  ·have N:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩|⟨G,J,M,P⟩:=h.ucJ
   ·exact Zkj 0 R E N I A S B ue x F K G C D
   ·obtain O|O:=ubS h.q.hp (by decide) (0)
    ·obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zkj 3 E N B R I F U re h.q.hr S Q C K x
     ·exact ZaS 22 E G N Q B A I V F O h.limit f s C K
    ·exact Zkj 1 R E G N Q I A S B F C O D K
   ·exact ZpX 2 E A G N I M J R m Q S B F C K
   ·obtain O|O:=ubS h.q.hp (by decide) (0)
    ·exact Zab 21 h.q.he.2 M O A J
    ·exact Zkj 2 R E G N Q I m S B F O D C K
   ·exact ZpX 0 R E A G I M J N Q S B F D C K
   ·exact ZpX 3 E G M P I R j A J N Q B F S C
   ·exact ZpX 4 E G M P I R j A J N Q B F S C
  ·have N:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain G|⟨G,J⟩|G:=h.noGPay
   ·exact Zae 8 D A G j R hz.hw S h.q.hv.2 V
   ·exact ZpX 1 h.q.hv.2 J h.pay.floor j U A I hz.hw D W N h.q.hr E C
   ·exact ZaS 21 av n Q G A I hz.hw h.q.hr W N E yn s C D
  ·have N:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zkj 5 g A I U W Q N E C d n D V
  ·have N:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zkj 6 g A I U W Q N E C d n D V
  ·have N:-256<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zkj 4 A m o uk Q h.pay.pole.1 B W N E K C h.q.he.2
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
  have K:-256<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩:=cost
  exact Zkk 0 Q A h.so M E D K S h.b0 O F N gr C I;obtain J|J:=hf;exact ZpY 25 Q A h.so M E D K S h.b0 O F J C N I;exact ZcB 22 R A M h.so J E D h.q.hv.1 K S C h.b0 U V N F I;exact ZpY 26 Q A ef M E D K h.b0 S O F N gr I C;exact ZpZ 10 h.pay.floor R M h.pay.pole.1 D N I K A hw her O h.q.hv.2 S C;exact ZpZ 11 h.pay.floor R M h.pay.pole.1 D N I K A hw her O h.q.hv.2 S C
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 J;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨F,O⟩,N⟩|⟨⟨F,O,W,s⟩,N⟩|⟨⟨F,O,W,s⟩,N⟩|⟨⟨F,O,W⟩,N⟩:=wms eqn lo eqn3 ud (by decide);obtain I|I:=nu;obtain V|V:=ubS h.q.hp (by decide) (68);exact Zqa 23 I P hs A hL N Q n F E g R C f j K S B;exact ZpY 27 l m A P hs hL N Q R K U J V B E;exact ZpZ 20 o m A P hs hL N Q R I F K U B E S;obtain I|I:=nu;exact Zqa 24 I P hs A O N Q n F E g R C f j K S B;exact ZpZ 21 o m A P hs O N Q R I F K U B E S;obtain I|I:=nu
  exact Zqa 25 I P hs A O N Q n F E g R C f j K S B;exact ZpZ 22 o m A P hs O N Q R I F K U B E S;exact Zkk 1 A P hs F N Q R C K U B x E J un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have N:=rest3 (by omega);norm_num[urn,urj] at N;obtain F|F:=nu;exact Zqa 26 h.q.hs P lmu F n hs rv A R f j N Q C E d J B;exact ZpZ 17 A P hs lmu N F x rv h.q.hr Q E R C d J B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   obtain ⟨C,N,l,YE⟩|⟨C,N,l⟩|⟨C,N,l⟩|⟨C,N⟩|⟨C,N,l,YE⟩|⟨C,N,l⟩|⟨C,N,l,_⟩|⟨C,N⟩:=one
   ·have S:-256<=yJ:=by clear*-jm C;omega
    exact Zaa 8 M h.q.ha C A YB h.q.hv.2 hw W hg
   ·have S:-256<=yJ:=by clear*-jm C;omega
    exact Zaa 15 M h.q.ha C A YB h.q.hv.2 hw W hg
   ·have S:-256<=yJ:=by clear*-jm C;omega
    exact ZpZ 12 YB d C m la A hw n J N S K D hg W M
   ·have S:-256<=yJ:=by clear*-jm C;omega
    exact Zkl 27 C A la J d P m E S K n M D hg B W
   ·have S:-128<=yJ:=by clear*-jm C;omega
    obtain O|O:=ubS h.q.hp (by decide) (51)
    ·exact ZcB 20 C la n O A J N S K d yn ya E D M W hg
    ·exact ZpZ 15 d C A YB m J N S K W D n F O B I
   ·have S:128<=yJ:=by clear*-jm C;omega
    obtain O|O:=ubS h.q.hp (by decide) (44)
    ·exact ZpZ 0 C la n O A J P S K E d D un W hg M
    ·obtain R|R:=step53 k (83)
     ·exact ZpZ 16 d C A m YB O n J P S K D F W R M
     ·obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·exact ZpZ 13 YB d A m C O n W J P S K F D R I
      ·exact ZcB 23 uv C m YB A J P S R K I W D s ya hg B
   ·have S:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨O,V⟩|⟨O,V,YA,x⟩|⟨O,V,YA,x⟩|⟨O,V,YA,x,YG⟩|⟨O,V,YA,x,YG⟩:=h.ubv high
    ·exact ZpZ 26 Q V h.pay.floor d C A lm S K N D n B I F
    ·obtain ⟨R,U⟩|R|⟨R,U,g,f⟩|⟨R,U,g,f⟩:=h.ueM high
     ·exact yk 8 O R
     ·exact ZpZ 7 A O m x C V Q N S K D I B M F
     ·exact ZpZ 4 A O V m f C YA n N S K D U I F
     ·exact ZpZ 5 A O V m f C YA n N S K D U I F
    ·obtain ⟨R,U⟩|R|⟨R,U,g,f⟩|⟨R,U,g,f⟩:=h.ueM high
     ·exact yk 8 O R
     ·exact ZpZ 9 lm O m x C V Q A N S K R D I F
     ·exact ZpZ 6 A O V m f C g n N S K D U I F
     ·obtain s|s:=ubS h.q.hp (by decide) (52)
      ·exact ZhT 0 Q O V m f lm C YD n N S K D I F
      ·exact ZhT 2 O V m h.pay.floor A C YD s n N S K D F I
    ·exact ZhT 3 O V m x C A lm n I N S K D B F
    ·obtain R|R:=ubS h.q.hp (by decide) (43)
     ·exact ZhT 4 O V m x C A lm R n N S K D F M
     ·obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
      ·exact ZcB 24 O m x N S K C D n I A s ay R B F
      ·exact ZcB 21 A O m x C YD N S K n I s ya D B F
   ·have S:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨O,V⟩|O:=se F C
    ·simp only at V
     exact ZpZ 23 Q h.pay.floor C A lm d n P S K m E D B F
    ·obtain ⟨R,U⟩|⟨R,U,g,f⟩|⟨R,U,g,f⟩|⟨R,U,g,f,YF⟩|⟨R,U,g,f,YF⟩:=h.ubv high
     ·exact ZpZ 27 Q U h.pay.floor d O A lm S P K D n B I F
     ·exact ZpZ 8 A R m f O U Q P S K D I B M F
     ·exact ZhT 1 Q R U m f lm O YD n P S K D I F
     ·exact ZhT 5 R U m f O A lm P n I S K D B F
     ·exact ZhT 5 R U m f O A lm P n I S K D B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   obtain j|⟨j,YC⟩|j:=hb2 F
   ·exact ZpZ 18 j A la J d P m E S K n M o B W F
   ·exact ZpZ 1 j A la J d m E S YC K n M o B W F
   ·exact ZpZ 24 Q h.pay.floor j A lm d n P S K m E o F B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   obtain j|⟨j,YC,YH⟩|j:=hb3 F
   ·exact ZpZ 19 j A la J d P m E S K n M cm B W F
   ·exact ZpZ 2 j la Q d lm J S YC K m E I W cm F B
   ·exact ZpZ 25 Q h.pay.floor j A lm d n P S K m E cm F B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have S:=jr (by omega)
   norm_num[urn,urj] at S
   obtain j|j:=ubV hb0 (by decide) (26)
   ·exact ZpZ 3 A j lm Q la d J P m E S K I W o B
   ·exact ZpZ 14 YB d j Q A lm cm J W S P K m E I B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wzR (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 128 d C E -> 0<=T0 128 z d+C*z.mix+E*J):jsC z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1180547984,2086118146,-1528660475,-855282028,0,1377899290,4000000010,59400244,615418028,-1117269263,303057087,165670940,0,0⟩ (0) (151528542) ⟨by decide,by decide,by decide,qdB⟩
 dsimp only [jsC,holds,coords,zQV,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (151528542:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qxx:JRulesB72 .e .psi 512 ⟨100000500,97895237,-98699711,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ 0 990211:=by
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
  obtain ⟨C,E,YI,j⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  ·have U:0<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,YA,YE,YG⟩|⟨YB,YA,YE,YG,YP⟩:=uqn (mix) C (by decide)
   ·obtain S|⟨S,YD,YO,YN,YM,YL⟩:=h.vCases
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain ⟨N,o⟩|⟨N,o⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩|⟨N,o,l,YC⟩:=h.ucJ
      ·exact ZcC 1 h.q.hs V C R re U M j J E G N A D B I
      ·exact ZcC 2 h.q.hs N m C R re U M j J E S A D B I
      ·exact Zgj 11 N l m C o U M j J E A Q ay P D S B I
      ·exact Zgj 11 N l m C o U M j J E A Q ay P D S B I
      ·exact Zgj 11 N l m C o U M j J E A Q ay P D S B I
      ·exact Zgj 12 N l m YC C o U j J E ez S A Q ay D B I
      ·exact Zgj 9 C N m YC l o U j J E A Q ay P D S B I
     ·obtain N|N:=step53 e (0)
      ·exact Zgj 10 uk C h.so m U M j E h.b0 A K D Q ya S N B I
      ·exact Zqb 21 C ue R U M j J E s ez N A D B I
    ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZcC 0 U M j J E C s A V un ez kz D S B I
     ·exact Zac 3 ya Q YD
   ·exact Zqb 22 h.so C R V U M j J E s A D G un B YG
  ·have U:-1024<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,YA⟩|⟨YB,YA,YE⟩:=uhz (mix) C (by decide)
   ·obtain S|⟨S,YD⟩|S:=h.noGPay
    ·exact Zae 10 O C S az h.so hz.hw h.b0 x G
    ·exact Zkm 0 x ez YD h.pay.floor J az V C R hz.hw re U E F A B I
    ·obtain ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩:=h.ucJ
     ·exact Zkm 2 x ez f S J az V R C hz.hw re E U F A B I
     ·exact Zqc 26 C S f U E F J K V ez P m A D un B I
     ·exact Zkm 19 Q m U W E F C R O J K D n A G B I
     ·exact Zkm 10 U W E F J C K R V P D G m A un B I
     ·exact Zkm 14 O W C g R V U E F J D m A G un B I
     ·obtain N|⟨N,o,l,YC,YK,YJ⟩:=h.vCases
      ·obtain d|d|d|⟨d,YH⟩|d|d|d:=h.zero67
       ·exact yk 8 Q d
       ·exact gk 0 f d
       ·exact Zkm 9 U d J K C R ue n E F m un A O G B I
       ·exact Zkm 6 U YH E C R N F J K ue D m un n A B I
       ·exact Zkm 21 Q W d m U E F C R O J G D n A B I
       ·exact Zkm 11 d U E C R N F J K ue D m un n A B I
       ·exact Zkm 20 Q m d C R re U E F J K G D n A B I
      ·exact Zkm 16 S W C U J E F s A V O D o N un B I
     ·obtain N|N|N|⟨N,o⟩|N|N|N:=h.zero67
      ·exact yk 8 Q N
      ·exact gk 0 f N
      ·exact Zkm 8 U N E F J K C R D V m un A O G B I
      ·exact Zkm 7 U o E F J K C R V D G m un n A B I
      ·exact Zkm 22 Q W N m U F J E C R O D G A n B I
      ·exact Zkm 12 N U E F J K C R V D G m un n A B I
      ·exact Zkm 13 N U E F J K C R D V O m A G un B I
   ·exact Zqb 26 R rb m V C hz.hw re J ez U E F G A B YA
  ·have U:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,YA⟩:=ugc (mix) C (by decide)
   obtain S|⟨S,YD⟩|S:=h.noGPay
   ·exact Zae 15 O C S az h.so hz.hw h.b0 x G
   ·exact Zkm 1 x ez YD h.pay.floor J az V C R hz.hw re U E F A B I
   ·obtain ⟨Q,f⟩|⟨Q,f⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩|⟨Q,f,g,W⟩:=h.ucJ
    ·exact Zkm 3 x ez f S J az V R C hz.hw re E U F A B I
    ·exact Zqc 27 C S f U E F J K V ez P m A D un B I
    ·exact Zkm 18 Q m U W E F C R O J K D n A G B I
    ·exact Zkm 5 U W E F J C K R V P D G m A un B I
    ·exact Zkm 15 O W C g R V U E F J D m A G un B I
    ·exact Zkm 17 S W C U J E F K V ez P m A D un B I
    ·exact Zkm 4 U W E F J C R K V ez P m A D un B I
  ·have U:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,YA⟩:=ugT (mix) C (by decide)
   exact Zqb 27 O rb C R V m s U E F J A x G B I
  ·have U:-2048<=yJ:=by clear*-jet C h;have:=h.cz;omega
   obtain ⟨YB,YA,YE⟩|⟨YB,YA,YE⟩|⟨YB,YA⟩:=uqo (mix) C (by decide)
   ·obtain S|S:=ubS h.q.hp (by decide) (63)
    ·exact Zad 27 G C YF ez S
    ·exact Zqb 23 h.so uv m E YB kz ez S J U M F A D B I
   ·exact Zqb 24 h.so uk m E C YF U M F h.b0 A ez P D B YA
   ·exact Zqb 25 h.so uk m E YB YF U M F h.b0 A ez P D B I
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
  have R:-2048<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩:=cost
  obtain ⟨N,O⟩|⟨N,O,d⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zkn 6 lf h.pay.floor F U V o s R J h.bi uk l B A K I M S Q;exact Zkn 14 C F n K R E J V f W B o s A I D M S Q;obtain K|K:=hf;exact Zqd 2 g N F n j R E J W A U D K I M S Q;exact Zkn 14 C F n K R E J V f W B o s A I D M S Q
  obtain ⟨N,O,d⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zqd 1 g C n j R E F J W A U D K I M S Q;obtain x|x:=h.far1 Q more C;obtain m|m:=ubS h.q.hp (by decide) (281);exact Zkn 7 U n C K m R E F J B V A W f o s M S Q;exact Zko 4 V C K n j E F R J W A U m D I M S Q;exact Zkn 0 C n K R E F J V f W B o s A I D M S x;obtain ⟨N,O,d⟩|⟨N,O⟩:=umh (ucN mix hp) C (by decide);exact Zqd 3 g C P ef j R E O W A U D gr I M S Q;exact Zko 9 R h.pay.floor V U D P J h.bi j B N A hw gr I M S Q
  obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide);exact Zko 8 R h.pay.floor V U D P J h.bi j B C A hw gr I M S Q
  obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide);exact Zko 7 R h.pay.floor V U D F J h.bi j B C A hw gr I M S Q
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain K|K:=nu;obtain S|S:=ubS h.q.hp (by decide) (268);exact Zqe 9 U N hs K S P B wx1 hL Q E j wx0 A V o m W J O;exact Zkn 20 wx0 K j n B N hs wx1 P hL Q A U I S C F J O;exact Zko 13 x n P B N hs wx1 hL Q K wx0 A U C F W J O
  obtain K|K:=nu;exact Zqe 11 K N hs P B wx3 j V wx1 Q wx0 E o m A F W C J O;exact Zko 14 x n P B N hs wx3 wx1 Q K wx0 A U C F W J O;obtain K|K:=nu;exact Zqe 12 K N hs P B wx3 j V wx1 Q wx0 E o m A F W C J O;exact Zko 15 x n P B N hs wx3 wx1 Q K wx0 A U C F W J O;obtain K|K:=nu;exact Zkn 15 g N lmu K j s h.q.hs hs rv P B wx2 I E A F C J O;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqd 4 P B N hs wx2 wx0 Q E I A U C s F d J O
  exact Zkn 16 g n P B N hs wx2 wx0 Q A U C h.limit S m I F J O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have P:=rest3 (by omega);norm_num[urn,eSpec] at P;obtain f|f:=nu;exact Zqe 10 f N hs y71 lmu hL P B j V Q E o m A F C O l I;exact Zko 10 P B N hs y71 lmu Q f E s d A U C F O l I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YG⟩|⟨F,YG⟩|⟨F,YG⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,O,W,YF⟩|⟨C,O,W⟩|⟨C,O,W⟩|⟨C,O⟩|⟨C,O,W,YF⟩|⟨C,O,W⟩|⟨C,O,W,_⟩|⟨C,O⟩:=one
   ·have j:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,YP⟩:=wcn (extra) C (by decide)
    exact Zaa 10 I YL C B g YE hw s hg
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=wco (extra) C (by decide)
    exact Zaa 17 I YL C B g YE hw s hg
   ·have j:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqj (extra) C (by decide)
    exact Zkn 1 B o g C hw j N W O U av A yn ya s hg I D K
   ·have j:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (230)
    ·exact Zkn 8 o g C B S j N O M U av A s I yn ya hg D K
    ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zkn 12 av ut j V N O M C A B J ay o S E F P D K
     ·exact Zkn 10 av C ut g B j N O M o s A P J ya hg E D K
   ·have j:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,YP⟩:=uql (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (204)
    ·exact Zkn 9 o g C B S j N YF O U av A s I yn ya hg D K
    ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·obtain R|R:=step53 k (307)
      ·exact ZaH 5 I g C o B S s J ay F R
      ·exact ZhU 25 C B j N YF V O hg av o E U un A R P D K
     ·exact Zkn 11 av C ut g B j N YF O o s A P J ya hg E D K
   ·have j:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI⟩:=uqm (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (179)
    ·obtain J|J:=step53 e (0)
     ·exact Zam 18 I C g o s B YL hg S J
     ·obtain R|⟨R,n,YB,x,YJ,YQ⟩:=h.vCases
      ·obtain YA|YA:=ubS h.q.hp (by decide) (178)
       ·exact Zah 25 YK C g s B YA YE YL I hg
       ·exact Zko 5 av C ut la B j N hg W M A P s R YA J D K
      ·exact Zal 3 YK C x B S n hg
    ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zkn 13 av ut j V N W M C A B J ay o S E F P D K
     ·obtain R|R:=step53 k (333)
      ·exact Zqd 5 um C ut g o S j N W M F A s R I D K
      ·exact Zko 6 av B ut j V N W M C A S o E F R P D K
   ·have j:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC,YI,_⟩:=uiO (extra) C (by decide)
    obtain S|⟨S,d,YS,YR,YO,YN⟩:=h.vCases
    ·obtain ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩:=h.ubv high
     ·exact Zko 16 Q f h.pay.floor av C B lm W j V O o S A E F D K
     ·obtain R|R:=ubS h.q.hp (by decide) (170)
      ·exact Zkn 4 lm J ut m V C Q o R j W F O yn ya A I D K
      ·obtain YA|YA:=step53 p (1679)
       ·exact Zko 1 B J m ut C f V o R j W O YA A S F D K
       ·obtain YM|YM:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zkn 18 J ut j W YA V O C A B YM ay P F S R E D K
        ·exact Zkn 2 B J ut C f j V W YA O A YM ya F E P S D K
     ·exact Zkn 19 J ut m W j V O C B lm yn ya A f P F S D K
     ·exact Zko 20 J f ut m C B lm j V o I W O A E F D K
     ·obtain R|R:=ubS h.q.hp (by decide) (171)
      ·exact Zko 23 J f ut m V C B lm R o j W O F A I D K
      ·exact Zko 19 J ut j m V O W B C high.w5 A o R S E F D K
    ·obtain ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩:=h.ubv high
     ·exact yk 8 YO J
     ·exact Zko 0 B m C Q j V W O d U A YN F o P S D K
     ·exact Zag 9 YK l Q P d S
     ·exact Zad 0 o Q f d S
     ·exact Zad 0 o Q f d S
   ·have j:-2048<=yJ:=by clear*-jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by decide)
    obtain ⟨S,d⟩|S:=se F C
    ·simp only at d
     obtain J|J:=ubS h.q.hp (by decide) (170)
     ·obtain ⟨R,n⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x,YJ⟩|⟨R,n,YB,x,YJ⟩:=h.ubv high
      ·exact Zkn 17 Q n h.pay.floor V av C o lm B J j d M F A yn ya D K
      ·exact Zkn 5 lm R ut x V C Q o J j d M F yn ya A I D K
      ·exact ZaB 17 YK B Q n lm J YL hg
      ·exact Zak 25 I B n lm J o YE hg
      ·exact Zak 25 I B n lm J o YE hg
     ·obtain ⟨R,n⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x⟩|⟨R,n,YB,x,YJ⟩|⟨R,n,YB,x,YJ⟩:=h.ubv high
      ·exact Zko 3 n h.pay.floor j V d M av C B lm J A o E P F D K
      ·exact Zko 18 R n ut x C B j d M V J o E A F P D K
      ·exact Zko 11 high.w5 R n ut x lm C Q o j V d M A P F D K
      ·exact Zko 21 R n ut x C B lm j V o I d M A E F D K
      ·exact Zko 21 R n ut x C B lm j V o I d M A E F D K
    ·obtain ⟨J,f⟩|⟨J,f,l,m⟩|⟨J,f,l,m⟩|⟨J,f,l,m,YH⟩|⟨J,f,l,m,YH⟩:=h.ubv high
     ·exact Zko 17 Q f h.pay.floor av S B lm O j M V o P A E F D K
     ·exact Zkn 3 B J ut m S Q f j V O M yn ya A P E F D K
     ·exact Zko 12 high.w5 J f ut m lm S Q o j V O M A P F D K
     ·exact Zko 22 J f ut m S B lm j V o I O M A E F D K
     ·exact Zko 22 J f ut m S B lm j V o I O M A E F D K
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZhU 26 B g Q lm av N j M y s U un A P E K YG F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact ZhU 27 B g Q lm av N j M y s U un A P E K cm F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact Zko 2 g Q lm F j N y M s U av o A un E P K YG
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzJ (z:wb9) (J:ℚ) (b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jxx z:=by
 have h:=pay ⟨100000500,97895237,-98699711,19951326,57241771,-77192957,-14337762,0,4000000010,174482899,1409826,21451974,-31558324,4000000002,3054433,0,1708873⟩ (0) (990211) ⟨by decide,by decide,by decide,qxx⟩
 dsimp only [jxx,holds,coords,qO1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3960844:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem qjd:JRulesB72 .z .skip 512 ⟨318750500,159375500,-249999980,58005069,66995046,-124999975,-6808569,0,46070762,443600177,0,30093208,-66449510,4000000002,9554580,1338578,567380⟩ 0 0:=by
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
  obtain ⟨B,C,K,J⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain G|⟨G,o,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨I,P⟩|⟨I,P⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩|⟨I,P,Q,V⟩:=h.ucJ;exact Zgk 4 h.q.hs U G O B J K C I E m N D M;exact Zgk 5 h.q.hs I W B O l J K C E N D G M;exact Zcu 24 B I W P Q O J K C E R N D G M;exact Zcu 24 B I W P Q O J K C E R N D G M;exact Zcu 24 B I W P Q O J K C E R N D G M;exact Zcu 24 B I W P Q O J K C E R N D G M;exact Zcu 24 B I W P Q O J K C E R N D G M;exact Zgk 2 J K B C F E U m d x G N D M;obtain G|⟨G,o⟩|G:=h.noGPay
  exact Zae 10 S B G az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zgh 27 S s B O U C f j G E m N D M;exact Zgh 26 S s B O U C f j F E m N D M;exact Zgk 0 S s B O U C f j F E m N D M;exact Zgk 1 S s B O U C f j F E m N D M;exact Zgk 3 C f B d x n g W F j E N D M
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain M|M:=hf;exact ZmJ 16 h.so W C P F I h.q.hK O M N D K S E R;exact ZmK 8 B C h.so M F I h.pay.pole.1 f O N V K S E D R;exact ZmJ 20 Q B h.so P C F I O gr K N D S E R;exact ZmJ 18 U B J ef P F I O gr K N D S E R;exact ZmJ 22 Q P J F I B O hw gr K N D S E R;exact ZmJ 21 Q P C F I B O hw gr K N D S E R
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,N,R⟩|⟨D,J,N,R⟩|⟨D,J,N⟩:=eqn
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact Zpl 18 hs F O J hX D lh j K C V W U S Q E B P;exact ZmK 9 m hk O f J hX lh K F D U S B Q E P;obtain F|F:=nu;exact Zpl 19 hs F O R N D J j K C V W U S Q E B P;exact ZmK 10 m hk O f R N J K F D U S B Q E P;obtain F|F:=nu;exact Zpl 20 hs F O R N D J j K C V W U S Q E B P;exact ZmK 11 m hk O f R N J K F D U S B Q E P
  have lz:=(logs rfl I).2 D;exact ZmJ 19 N J O s n lz C K rv I S B Q E P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zpl 17 hs D O y lmu xmu hX j C V W o S I Q E B P;exact ZmK 7 n hk O f y xmu lmu D o I rv S B Q E P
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,N,S,g⟩|⟨F,N,S⟩|⟨F,N,S⟩|⟨F,N⟩|⟨F,N,S,g⟩|⟨F,N,S⟩|⟨F,N,S,_⟩|⟨F,N⟩:=one
  have lz:=(logs rfl E).1 N;exact Zaa 10 U h.q.ha F B m h.q.hv.2 hw h.b0 hg;exact Zaa 17 U h.q.ha F B m h.q.hv.2 hw h.b0 hg
  have lz:=(logs rfl E).1 N;exact Zkp 21 B f m F hw S I lz K C h.b0 s hg un U O;obtain Q|Q:=ubS h.q.hp (by decide) (230);exact Zkp 25 m la f F B Q N I J K C s U un hg O;exact ZmK 0 s F B m o N I J C E Q f D R M O
  have lz:=(logs rfl E).1 N;obtain Q|Q:=ubS h.q.hp (by decide) (204);exact Zkp 26 m la f F B Q g S lz K C s U un hg O;obtain P|P:=step53 k (307);exact ZmK 1 s F B o m Q f g S lz C E h.b0 P U O;exact ZmK 4 g S s B F lz K E Q C f D P R M O;obtain Q|Q:=ubS h.q.hp (by decide) (179);exact Zkp 27 m la f F B Q S N J K C s U un hg O;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqf 25 s o S N J F C B P ay R f Q D E M O;exact ZmK 2 s F B m o S N J C E Q f D R M O
  have lz:=(logs rfl E).1 N;obtain Q|⟨Q,j,YJ,YI,YH,YC⟩:=h.vCases;exact ZmK 3 s lm o B F W S I lz Q C E R M D O;exact Zkp 20 B F W S I j lz K C YC E R f M Q O;obtain ⟨Q,j⟩|Q:=se E F;simp only at j;obtain ⟨P,V⟩|⟨P,V,n,d⟩|⟨P,V,n,d⟩|⟨P,V,n,d,YA⟩|⟨P,V,n,d,YA⟩:=h.ubv high;exact ZmK 13 W F s B lm j I J P C E f D R M O;exact Zkp 22 B P o V F W j I f J C R M E D O;obtain x|⟨x,YB,YG,YF,YE,YD⟩:=h.vCases;exact Zqf 26 P o j I J F B lm yn ya C E R V M x O;exact Zag 9 h.q.he.2 n W M YB x
  exact ZmK 15 P V o F B lm j I J C E f D R M O;obtain x|x:=ubS h.q.hp (by decide) (171);exact Zkp 24 B P o F R V lm x f j I J C hg U O;exact ZmJ 23 P o j I J F high.w5 C x f D R E M O;obtain ⟨P,V⟩|⟨P,V,n,d⟩|⟨P,V,n,d⟩|⟨P,V,n,d,YA⟩|⟨P,V,n,d,YA⟩:=h.ubv high;exact ZmK 14 W Q s B lm N I J P C E f D R M O;exact Zkp 23 B P o V Q W N I f J C R M E D O;exact ZmJ 17 f high.w5 P o Q W V N I J C E R h.b0 O;exact ZmK 16 P V o Q B lm N I J C E f D R M O;exact ZmK 16 P V o Q B lm N I J C E f D R M O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmK 5 y I m B lm J K s l E R un f D M O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmK 6 y I m B lm J K s cm E R un f D M O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmK 12 W la B y I s E J o K f l R h.b0 D O
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zVa (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xYf z:=by
 have h:=pay ⟨318750500,159375500,-249999980,58005069,66995046,-124999975,-6808569,0,46070762,443600177,0,30093208,-66449510,4000000002,9554580,1338578,567380⟩ (0) (0) ⟨by decide,by decide,by decide,qjd⟩
 dsimp only [xYf,holds,coords,qgo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zX9:Rules53 .a 64 ⟨127099424,84733116,-128939682,33758719,30711247,-64469826,-8607636,0,23609732,86573404,0,28857801,-28637531,7869909,1669316,761875,1311650⟩:=by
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
  obtain ⟨D,C,I,S⟩|⟨D,C,I,S,o⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C,I⟩|⟨D,C⟩:=cost
  obtain f|⟨f,YH,YS,YR,YQ,YP⟩:=h.vCases;obtain ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩:=h.ucJ;exact ZbQ 18 h.q.hs j ue Q D I C S J A F B R f;obtain N|N:=ubS h.q.hp (by decide) (0);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain g|g:=step53 i (0);exact ZbQ 6 U D Q re I C S J A n F h.b0 j f;exact ZeX 23 D l I S C W ez YC J A U F K g;obtain g|g:=step53 e (0);exact ZbD 13 D l I S C J A F n j ar V ya f N g;exact ZbQ 13 I C S J A D Q re n F j ez g B
  exact ZeX 24 D l I S C J A N O F n j B f;exact ZaK 5 D P m Q I C S J A O n F B j f;exact ZaK 5 D P m Q I C S J A O n F B j f;exact ZaK 5 D P m Q I C S J A O n F B j f;exact ZaK 5 D P m Q I C S J A O n F B j f;exact ZaK 5 D P m Q I C S J A O n F B j f;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbQ 12 I C S J D A K W j F ez kz f B;exact Zac 3 ya R YH;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩:=h.ucJ
  exact ZbQ 0 ue W kz Q D I C o S A j R F B;obtain N|N:=step53 i (0);obtain V|⟨V,s,YA,YD,YM,YL⟩:=h.vCases;exact ZbQ 17 h.q.hK D Q re I C o S A n F h.b0 j V;exact ZaK 13 P D I C o S A K W G s F h.b0 V j;exact ZeX 25 D l I o C ez h.q.hv.2 S A U F n j N;exact ZaK 9 l P m Q W ez I C o S A n F h.b0 j;exact ZaK 10 m P Q I o C av S ez uv A F n B j;exact ZaK 8 W kz m P Q D I C o S A n F B j;exact ZaK 11 m P Q I o C av S ez G A F n B j;exact ZaK 10 m P Q I o C av S ez uv A F n B j;obtain R|⟨R,P,m,x,YO,YN⟩:=h.vCases
  obtain N|N:=step53 i (0);exact ZbD 16 d W R f ya Q D I C o S A K j F h.b0;exact ZeX 26 D l I o C S A W ez YC F K j N;exact Zac 3 ya f P;obtain f|⟨f,YH⟩|f:=h.noGPay;exact ZaK 12 az f D Q M E C J n A K F ez G YC;exact ZbQ 9 G U D Q W M E C J A j f F B;obtain ⟨R,P⟩|⟨R,P⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩|⟨R,P,m,x⟩:=h.ucJ;exact ZbQ 9 G U D Q W M E C J A j R F B;exact ZaK 7 D P M E C J A n d W F ez uv B j;obtain N|N|N|⟨N,YG⟩|N|N|N:=h.zero67;exact yk 8 R N;exact gk 0 P N
  exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbQ 10 G U D Q W M E C J A n F B j;obtain V|V|V|V|⟨V,s⟩|V|V|V:=h.ucM;exact yk 8 R V;exact gk 0 P V;exact Zac 4 ya N V;exact ZbD 15 G d N ya D Q W M E C J A n F B j;obtain g|g:=step53 e (0);exact ZbD 15 G d N ya D Q W M E C J A n F B j
  exact ZbQ 16 M E C J D A Q re n F j ez g B;exact ZbD 15 G d N ya D Q W M E C J A n F B j;exact ZbD 15 G d N ya D Q W M E C J A n F B j;exact ZbD 15 G d N ya D Q W M E C J A n F B j;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbD 15 G d N ya D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 10 G U D Q W M E C J A n F B j;exact ZbQ 8 G U D Q W M E I C A K j F B;exact ZbQ 11 G U D Q W M E C J A K j F B
  obtain f|f:=ubS h.q.hp (by decide) (7);exact Zad 8 YC D YE ez f;obtain R|⟨R,P⟩:=h.neg hz;obtain N|⟨N,YG,YK,YJ,YI,YF⟩:=h.vCases;obtain ⟨V,s⟩|⟨V,s⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩|⟨V,s,YA,YD⟩:=h.ucJ;exact ZeX 27 D l uk C E I J A f V O F B N;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YB|YB:=step53 e (0);exact ZbQ 1 C E I D J A n f h.q.hK F B j YB N;exact ZbD 14 D s C E I J A n F j g ay ez f B YB;obtain YB|YB:=step53 k (0)
  exact ZbQ 5 B F l D f C E I J A n YC j YB;exact ZbQ 3 C E I J D A n R O F j YB B N;exact ZaK 6 D YA s l C I E J A F n j O B N;exact ZaK 6 D YA s l C I E J A F n j O B N;exact ZaK 6 D YA s l C I E J A F n j O B N;exact ZaK 6 D YA s l C I E J A F n j O B N;exact ZaK 6 D YA s l C I E J A F n j O B N;exact ZbQ 2 C E I J D A K R YF F ez kz N B;obtain N|⟨N,YG,YK,YJ,YI,YF⟩:=h.vCases;exact ZbQ 4 YE D f C E I J n A K F R B N;obtain V|V:=ubS h.q.hp (by decide) (8);exact Zad 2 B D P ez V N
  exact ZbQ 7 G D V C E I J A K YF F R h.q.hv.2 B;exact ZbQ 15 M E I D C n A YE kz ez O K F B;exact ZbQ 14 M E C J D n A YE kz ez O K F B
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
  obtain ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩:=ucN cost hp
  obtain D|D:=hf;exact ZmL 4 I K B h.so f P Q A N M D R O J F;exact Zqg 22 C h.so D M W S U I K B Q R N A V O F;obtain D|D:=hf;exact ZmL 3 C h.so I E K Q P A M R N D J O F;exact Zqg 23 B h.so D M W S U I K E Q R N A V O F;exact ZmL 1 C h.so I E B N gr Q P her M J A R F;exact ZmL 5 I K B Q N gr P C A hw her R M J F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step W
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,N⟩|⟨D,N,O,S⟩|⟨D,N,O,S⟩|⟨D,N,O⟩:=eqn;obtain C|C:=nu;exact Zqg 26 C hk I f Q P hX hL N D J F K W A j B;exact ZmM 9 hk I hX N hL J U A Q C D F K W V B;obtain C|C:=nu;exact Zqg 27 C hk I f Q P O N S D J F K W A j B;exact ZmM 10 hk I O S N J U A Q C D F K W V B;obtain C|C:=nu;exact Zbq 0 C hk I f Q P O N S D J F K W A j B;exact ZmM 11 hk I O S N J U A Q C D F K W V B;obtain C|C:=nu
  exact ZfU 25 hk xmu lmu C I O f s n Q rv h.q.hr J E F K A B;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmL 8 x hk I rv N O D J U P A F K E B;exact Zqg 17 hk I N O D Q rv h.limit R n J U A F K E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zqg 18 hk xmu y lmu D I f Q rv h.q.hr J K A j m E B;obtain C|⟨C,o⟩:=uca nuq;exact ZmM 13 hk I xmu y lmu J U A Q D C m E K V B;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmM 12 hk I xmu y C D rv Q P J U A m E K B;exact ZfU 24 hk I xmu y C Q rv h.limit R n o J U A m E K B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩:=h.bucket l
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,J,M,YD⟩|⟨C,J,M⟩|⟨C,J,M⟩|⟨C,J⟩|⟨C,J,M,YD⟩|⟨C,J,M⟩|⟨C,J,M,_⟩|⟨C,J⟩:=one;exact Zaa 7 N YI C A o j hw YG l;exact Zaa 14 N YI C A o j hw YG l;exact ZmM 16 A x o C hw F J M YG K E B av l N un;exact ZmM 3 C o A av x Q F V J K E O l B un D;obtain R|R:=ubS h.q.hp (by decide) (25);exact ZmM 19 o la C A R M J YD K E av N YG B un l;exact ZmL 2 C o M YD J R x uv ut K E O B I D;obtain R|R:=ubS h.q.hp (by decide) (22);obtain f|f:=step53 i (0)
  exact ZmM 4 C la A R J V M f K E av N YG B un l;obtain P|P:=ubS h.q.hp (by decide) (21);exact Zah 23 m C o YG A P j YI N l;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqg 19 N C A x P J V M K E ut O un U ay I f;exact ZaH 22 m C o YG A R j U ya N l;obtain f|⟨f,W,d,YB,YF,YP⟩:=h.vCases;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqg 21 J V M K ut C E B O A P ay R Q D I f;exact Zqg 16 C o A J V M K ut E Q O B P ya l D f
  exact ZmM 7 f C A x R J V M K E B YP O W I D;obtain R|⟨R,YC,YU,YT,YR,YQ⟩:=h.vCases;obtain ⟨f,W⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB,YF⟩|⟨f,W,d,YB,YF⟩:=h.ubv high;exact ZmM 26 S av C A lm F M J K E Q O D I f R;obtain P|P:=ubS h.q.hp (by decide) (21);obtain U|U:=step53 i (0);exact Zqg 20 N C d A P F J M K E ut O un yn ya l U;obtain n|n:=ubS h.q.hp (by decide) (20);exact Zaj 6 m lm n j N YI l;exact ZmM 14 A C W F J M K E ut O un n x j I U;obtain ⟨U,YK⟩|U|⟨U,YK,YN,YO⟩|⟨U,YK,YN,YO⟩:=h.ueM high
  exact yk 8 f U;exact ZmM 21 F J M K C E ut O un A U P Q D I R;exact ZmM 15 A C W P F J M K E ut YK O un I D R;exact ZmM 18 A YN C W P F M J K E O ut un I D R;obtain P|P:=ubS h.q.hp (by decide) (21);obtain U|U:=step53 i (0);obtain n|n:=step53 e (0);exact Zap 0 D lm d S W l P n;obtain YJ|YJ:=ubS h.q.hp (by decide) (20);exact Zab 19 m lm YJ YI U l;obtain YM|YM:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YE|YE:=step53 k (53);exact Zak 1 A C lm n I U YE;obtain YH|YH:=step53 p (194)
  exact ZbP 2 m YB U YH A C P l R YE;exact ZmL 6 F J M C K E ut I YJ un n YE O YG R;exact Zal 16 m lm P YM ya U l;exact gk 8 m W R U;exact ZmL 7 F M J K C g E O ut un P W D I R;obtain P|P:=ubS h.q.hp (by decide) (21);exact Zak 22 N A W lm P x j l;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 13 Q A W P U ay I;obtain n|n:=step53 k (53);exact ZmL 9 g O C P x F J M K E ut un N I n;exact ZmM 17 A W C F J M K l E ut Q O un D R n;obtain P|P:=ubS h.q.hp (by decide) (21)
  exact Zak 22 N A W lm P x j l;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 13 Q A W P U ay I;obtain n|n:=step53 k (53);exact ZmL 9 g O C P x F J M K E ut un N I n;exact ZmM 17 A W C F J M K l E ut Q O un D R n;obtain ⟨f,W⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB⟩|⟨f,W,d,YB,YF⟩|⟨f,W,d,YB,YF⟩:=h.ubv high;exact yk 8 YR f;obtain P|P:=ubS h.q.hp (by decide) (21);exact Zch 9 m j S A YC P l R;exact ZmM 8 R C A x P F J M K E B YQ O YC I D;exact Zag 9 m d S D YC R;exact Zad 0 x S W YC R;exact Zad 0 x S W YC R
  obtain ⟨R,YC⟩|R:=se I C;simp only at YC;exact ZmM 22 g lm A C S x F V J K ut E B O I D;exact ZmM 23 g lm A R S x F V J K ut E B O I D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain s|⟨s,YL⟩|s:=hb2 I;exact Zqg 24 s o A x av yn ya F V y K O YA B un I D;exact ZmM 5 s o A av x Q F y YL K O YA B un I D;exact ZmM 24 g lm A s S x F V y K ut B YA I O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain s|⟨s,YL,YS⟩|s:=hb3 I;exact Zqg 25 s o A x av yn ya F V y K O cm B un I D;exact ZmM 6 s o av A S y YS YL K x cm I Q O B D;exact ZmM 25 g lm A s S x F V y K ut B cm I O D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain s|s:=ubV hb0 (by decide) (26);exact Zbq 1 S o A F y V I K x av un yn ya O B YA D;exact ZmM 20 o cm A s S F V y av x K ut Q B O D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FyJ (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):jJw z:=by
 have h:=pay ⟨127099424,84733116,-128939682,33758719,30711247,-64469826,-8607636,0,23609732,86573404,0,28857801,-28637531,7869909,1669316,761875,1311650⟩ ⟨by decide,by decide,by decide,zX9⟩
 dsimp only [jJw,holds,coords,jbA,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zPb:JRulesB72 .e .psi 128 ⟨97895237,97895237,-95070155,20623872,56569226,-77192957,-14787556,0,2573275,95070185,1409826,20890804,-31149172,0,2982674,0,1721012⟩ 93376 792305:=by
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
  obtain ⟨E,G,YJ,o⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have U:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q,s,YA⟩|⟨YB,Q,s,YA,YD⟩:=uqn (mix) E (by decide)
   ·obtain ⟨S,j⟩|⟨S,j⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩:=h.ucJ
    ·exact Zqh 13 YH YG E N n ue YA U R o C G l D S A
    ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zqh 15 K E N n YA U R o C G f A D B l
     ·exact Zqi 27 I P ya E N n YA U R o C G f A D B l
    ·exact Zgl 11 E S f j x N YA U R o C G ez O A D
    ·exact Zgl 11 E S f j x N YA U R o C G ez O A D
    ·exact Zgl 11 E S f j x N YA U R o C G ez O A D
    ·exact Zdy 6 S x f g j E N YA U o C B G O D A
    ·exact Zdy 8 S x f g j E N YA U o C G D O B A
   ·obtain ⟨S,j⟩|⟨S,j⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩|⟨S,j,x,g⟩:=h.ucJ
    ·exact Zqh 14 YH YG E N n ue YD U R o C G l D S A
    ·exact Zqh 12 YF E N n YD U R o C G f A D B l
    ·exact Zgl 12 E S f j x N YD U R o C G ez O A D
    ·exact Zgl 12 E S f j x N YD U R o C G ez O A D
    ·exact Zgl 12 E S f j x N YD U R o C G ez O A D
    ·exact Zdy 7 S x f g j E N YD U o C B G O D A
    ·exact Zdy 9 S x f g j E N YD U o C G D O B A
  ·have U:-256<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩|⟨YB,Q,s⟩:=uhz (mix) E (by decide)
   ·obtain S|⟨S,j⟩|S:=h.noGPay
    ·exact Zae 8 J E S az YG hz.hw YH YE B
    ·exact Zgl 16 ez j h.pay.floor av n E N hz.hw Q U G C F K A B
    ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩:=h.ucJ
     ·exact Zgl 19 N W S az n E hz.hw re ez Q U B G C F A
     ·exact Zgl 13 E S W Q U G C F I n ez O f A D l
     ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zqi 24 P f Q U V G C F E N J M ay D K A B
      ·exact Zqi 25 P f Q U V G C F E N J I D M ya A B
     ·obtain M|M|M|⟨M,YC⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zdy 13 P f Q U M G C F I E N D K A J B
      ·exact Zgl 26 Q U YC G C F I E N D n J f A B l
      ·exact Zdy 5 V M Q U G C F E N n J D f A B l
      ·exact Zdy 0 Q M U G C F I E N D n J f A B l
      ·exact Zdy 10 P f M Q E N J U G C F I D B K A
     ·exact Zqi 15 yn P ya V E d N re f Q U G C F D B A
     ·obtain M|M|M|⟨M,YC⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·obtain m|m:=step53 a (0)
       ·exact Zgl 22 M V E Q U G C F A f D re K av m l
       ·exact Zdy 13 P f Q U M G C F I E N D K A J B
      ·exact Zgl 25 Q U YC G C F E N B I ue D f l K A
      ·exact Zdy 16 P V M f Q U G C F E N hz.hw B D K A
      ·exact Zgl 27 Q M U G C F E N B ue f l I D K A
      ·exact Zdy 10 P f M Q E N J U G C F I D B K A
     ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain m|m|m|⟨m,YI⟩|m|m|m:=h.zero67
       ·exact yk 8 P m
       ·exact gk 0 W m
       ·exact Zqi 23 P f Q U m G C F M ay E N D K A J B
       ·exact Zqi 17 Q U YI G C F E N B ue f l M ay D A K
       ·exact Zdy 18 P V m f Q U C F G E N J D B A K
       ·exact Zqi 18 Q m U G C F E N B ue f l M ay D K A
       ·exact Zqi 20 P f m Q E N J U G C F M ay D B K A
      ·obtain m|m|m|⟨m,YI⟩|m|m|m:=h.zero67
       ·exact yk 8 P m
       ·exact gk 0 W m
       ·exact Zqi 22 P f Q U m G C F E N I D M ya A J B
       ·exact Zqi 13 ue YI E N re I Q U f l G C F B M ya A
       ·exact Zqi 26 P V f m E N Q U C F YE G J M ya A B
       ·exact Zqi 19 P f m E N re I K Q U G C F B M ya A
       ·exact Zqi 21 P f m Q E N J U G C F I K B M ya A
   ·obtain S|⟨S,j⟩|S:=h.noGPay
    ·exact Zae 8 J E S az YG hz.hw YH YE B
    ·exact Zgl 17 ez j h.pay.floor av n E N hz.hw s U G C F K A B
    ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩:=h.ucJ
     ·exact Zgl 20 N W S az n E hz.hw re ez s U B G C F A
     ·exact Zgl 14 E S W s U G C F I n ez O f A D l
     ·exact Zdy 15 P f s U V G C F E N J I D K A B
     ·exact Zdy 2 s U V G C F E I N n O D B f A l
     ·exact Zqi 16 yn P ya V E d N re f s U G C F D B A
     ·obtain M|M|M|⟨M,YC⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zdy 14 P f s U M G C F I E N D K A J B
      ·exact Zdy 1 s U YC G C F E N B I ue D f l K A
      ·exact Zdy 17 P V M f s U G C F E N hz.hw B D K A
      ·exact Zdy 3 s M U G C F E N B ue f l I D K A
      ·exact Zdy 11 P f M s E N J U G C F I D B K A
     ·obtain M|M|M|⟨M,YC⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 W M
      ·exact Zdy 14 P f s U M G C F I E N D K A J B
      ·exact Zdy 1 s U YC G C F E N B I ue D f l K A
      ·exact Zdy 19 P V M f s U C F G E N J D B A K
      ·exact Zdy 3 s M U G C F E N B ue f l I D K A
      ·exact Zdy 11 P f M s E N J U G C F I D B K A
  ·have U:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugc (mix) E (by decide)
   obtain S|⟨S,j⟩|S:=h.noGPay
   ·exact Zae 13 J E S az YG hz.hw YH YE B
   ·exact Zgl 18 ez j h.pay.floor av n E N hz.hw Q U G C F K A B
   ·obtain ⟨P,W⟩|⟨P,W⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩|⟨P,W,d,V⟩:=h.ucJ
    ·exact Zgl 21 N W S az n E hz.hw re ez Q U B G C F A
    ·exact Zgl 15 E S W Q U G C F I n ez O f A D l
    ·exact Zdy 12 P f Q U V G C F E N J I D K A B
    ·exact Zgl 24 Q U V G C F E I N n O D B f A l
    ·exact Zqi 14 yn ya V E d N ue n Q U G C F B f l A
    ·exact Zdy 4 S V E Q U G C F I n ez O f A D l
    ·exact Zgl 23 Q U V G C F E N I n ez O f A D l
  ·have U:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q⟩:=ugT (mix) E (by decide)
   exact Zqh 16 J rb E N n Q f um U G C F A YE B
  ·have U:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YB,Q,s⟩|⟨YB,Q,s⟩|⟨YB,Q⟩:=uqo (mix) E (by decide)
   ·exact Zqh 10 YG uk f G E YF s U C R F YH A ez O D
   ·exact Zqh 11 YG uk f G E YF s U C R F YH A ez O D
   ·exact Zqh 9 YG uk f Q G YB YF U C R F YH A ez O D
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
  have S:-512<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,W⟩|⟨D,I,W⟩|⟨D,I⟩:=cost
  obtain ⟨V,O⟩|⟨V,O,N⟩:=ulh (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZhV 16 lf O h.pay.floor I S o F s x J h.q.hK j B uv un A n;exact ZmN 21 D O I R J S C F s o K M A E P B yn ya n;obtain J|J:=hf;exact ZhW 19 V I R N S C s F x uv ut P B A J E n;exact ZmN 20 D I R J N S C F s o K M A E P B yn ya n
  obtain ⟨V,O,N⟩:=uet (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZhW 14 D R N S C s I F x uv ut P B A J E n;obtain YC|YC:=h.far1 n more D;obtain f|f:=ubS h.q.hp (by decide) (70);obtain Q|Q:=step53 e (0);exact Zam 13 K D R x P J h.q.ha n f Q;obtain d|d:=ubS h.q.hp (by decide) (69);exact Zah 2 m D R P J d j h.q.ha K n;obtain YB|⟨YB,YE,YH,YD,YG,YF⟩:=h.vCases;obtain U|⟨U,YA⟩|⟨U,YA⟩|⟨U,YA⟩:=h.bucket n;obtain l|l:=step53 k (57);exact ZhV 22 o J ut N S h.q.hc C I F R D A K P U d l Q
  exact ZhX 2 N S h.q.hc C I F o J U O B d A Q YB l E;exact gk 19 m f gr U;exact gk 20 m f gr U;exact gk 21 m f gr U;exact Zai 17 m D YD J f YE n;obtain Q|⟨Q,g⟩|⟨Q,g⟩|⟨Q,g⟩:=h.bucket n;exact ZhV 18 o D J R ut N S C I h.q.hc F P x f M A Q E;exact ZmN 12 D R J N S C I F g o K M A E P B yn ya Q;exact ZmN 14 D R J N S C I F s o K M A E P B yn ya Q;exact ZmN 13 D R J N S C I F g o K M A E P B yn ya Q;exact ZmN 15 D R J N S C I F s o K M A E P B yn ya YC;obtain ⟨V,O,N⟩|⟨V,O⟩:=umh (ucN mix hp) D (by decide)
  obtain J|J:=hf;exact ZhW 20 D W R N S C s O x uv ut P B A J E n;exact ZhX 6 D W ef J N S C o x s O P A M E B n un;exact ZhX 1 O S h.pay.floor o W F ut B s V gr hw her x A j E
  obtain ⟨V,O⟩:=uqh (ucN mix hp) D (by decide);exact ZhX 0 O S h.pay.floor o W F s D gr hw her x uv j B A E
  obtain ⟨V,O⟩:=uqi (ucN mix hp) D (by decide);exact ZhV 27 O S h.pay.floor o I F s D gr hw her x uv j B A E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain E|E:=h.step j
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;specialize eqn3 E;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;obtain O|O:=ubS h.q.hp (by decide) (67);exact Zqj 22 d hs K F O S wx3 Q B wx1 J hL h.q.hv.1 N wx0 A C g x j;obtain U|U:=step53 k (45);exact ZhW 17 f hk S K O V wx3 Q B wx1 J hL E A N U h.q.hv.1
  exact ZhW 16 K f S hs V O wx3 Q B wx1 J N hL U E A C;exact ZhX 3 wx3 Q J B K hs wx1 hL N V f S I A F C wx0 j;obtain F|F:=nu;exact Zqj 23 d F K hs S wx7 Q B wx3 J wx1 V wx0 P N A C g x j;exact ZhX 5 wx7 Q J B K hs wx3 wx1 N V f S I A F C wx0 j;obtain F|F:=nu;exact Zqj 24 d F K hs S wx7 Q B wx3 J wx1 V wx0 P N A C g x j;obtain O|O:=ubS h.q.hp (by decide) (31);exact ZhV 24 f S wx7 Q J B K hs wx3 wx1 N A V F O h.q.he.2 wx0 j;exact ZhW 18 f S wx7 Q J B K hs wx3 wx1 N A V O P E C;obtain F|F:=nu
  exact ZmN 22 wx5 Q B wx2 J lmu F d ur K hs E N rv P h.q.hr I A C;exact ZhW 21 uk S wx5 Q J B h.q.hs hs wx2 rv h.q.hr wx0 P A E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain W|W:=nu;exact Zqj 25 W K hs w71 y71 lmu hL Q B m d h.q.hv.1 P N A C I g x E;obtain F|⟨F,s⟩:=uca nuq;obtain O|O:=step53 k (21);exact ZhV 17 h.q.hv.2 f S V K hk W w71 Q B y71 m lmu F E N O A;exact ZhV 14 w71 Q B m K hs y71 lmu W F E N V f S I A C;obtain O|O:=step53 k (2);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZhX 7 ur hk K S w71 Q B m y71 W F E N V rv A h.q.hr C;obtain o|⟨o,l,YD,YC,YB,YA⟩:=h.vCases
  obtain n|n:=ubS h.q.hp (by decide) (0);exact Zqj 26 h.limit hk K ue n w71 Q B m y71 F s E N S A un U x o;exact ZhX 13 uk hk K S w71 Q B m y71 F s E N A n P C o;exact Zac 3 x U l;exact ZmN 17 h.pay.floor d V hk rv w71 B Q S I y71 m F s E A O C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YA⟩|⟨I,YA⟩|⟨I,YA⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,Q,V,YL⟩|⟨D,Q,V⟩|⟨D,Q,V⟩|⟨D,Q⟩|⟨D,Q,V,YL⟩|⟨D,Q,V⟩|⟨D,Q,V,_⟩|⟨D,Q⟩:=one
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f,YF⟩:=wcn (extra) D (by decide)
    exact Zaa 8 C YN D B YB YK hw j hg
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f⟩:=wco (extra) D (by decide)
    exact Zaa 15 C YN D B YB YK hw j hg
   ·have W:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f⟩:=uqj (extra) D (by decide)
    exact ZhV 25 hw D B la l f W F M av o O V Q A j hg C
   ·have W:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U⟩:=uqk (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (57)
    ·obtain N|N:=step53 i (0)
     ·exact Zar 0 d D la B S YN j C hg N
     ·obtain R|R:=ubS h.q.hp (by decide) (56)
      ·exact Zah 14 d D YB j B R YK YN C hg
      ·exact ZhV 19 av D B YB o U W M Q F K j R l C A I N
    ·obtain ⟨N,m⟩|N|⟨N,m,YI,YE⟩|⟨N,m,YI,YE⟩:=h.ueM high
     ·exact ZhV 4 D av B YB U W M Q F K I j l N A S E J
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact ZhV 23 av o U W F M Q K D A B l S E N I J
      ·exact Zac 4 ya R N
     ·obtain R|⟨R,s,YH,YC,YQ,Yd⟩:=h.vCases
      ·obtain YD|YD:=ubS h.q.hp (by decide) (58)
       ·exact ZhV 5 D N o YB YD B U W M F K Q C J j A m hg
       ·exact ZhW 15 D N YB o U W F M Q K j A I YD E J R
      ·exact yk 5 m s
     ·exact Zay 6 d D YB YI B hw YK j hg C
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f,YF⟩:=uql (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (51)
    ·obtain N|N:=step53 e (0)
     ·exact Zam 16 C D YB l j B YN hg S N
     ·exact ZhV 6 D la B YF W M F Q YL av C o J O A j hg N
    ·obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZmN 19 av o YF W F M YL D Q A B l S E N ay I J
     ·exact ZhV 20 av D B YB o YF W M YL F Q j l S E A I J
   ·have W:0<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f⟩:=uqm (extra) D (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (44)
    ·exact ZhV 15 YB la D S B f W M V F K O A av C j un hg
    ·obtain N|N:=step53 e (0)
     ·obtain R|R:=step53 k (83)
      ·exact Zak 12 C D YB l j S N R
      ·exact ZhV 21 av B o f W F M V K D A I S l N R J
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact ZmN 18 av D o la f W F M V K R ay A j I YK S N J
      ·exact ZmN 16 D YB B f W M F K uv o O V j N A J R ya hg
   ·have W:-256<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U,f,_⟩:=uiO (extra) D (by decide)
    obtain ⟨S,n⟩|⟨S,n,YM,YG⟩|⟨S,n,YM,YG⟩|⟨S,n,YM,YG,Yf⟩|⟨S,n,YM,YG,Yf⟩:=h.ubv high
    ·exact ZhX 15 P n h.pay.floor av D B lm f W V F Q l E A J I
    ·obtain N|N:=ubS h.q.hp (by decide) (42)
     ·exact ZmN 24 S o f W YG F D P lm V Q yn ya A N d I C
     ·obtain R|R:=step53 p (399)
      ·obtain ⟨YD,YJ⟩|YD|⟨YD,YJ,YU,YP⟩|⟨YD,YJ,YU,YP⟩:=h.ueM high
       ·exact Zar 13 d n R YJ D B N un S I
       ·exact Zqk 0 S YG o D l B N f W V F Q A R YD C I
       ·exact ZhX 26 S YM o l YP D n B f W F Q V R A YJ I
       ·obtain YT|⟨YT,YV,Ys,Yo,Yn,Ym⟩:=h.vCases
        ·exact ZhX 27 S YP o D YM n B f W V R F Q A YJ I YT
        ·exact yk 5 YJ YV
      ·obtain YD|⟨YD,YJ,YU,YP,Yx,YW⟩:=h.vCases
       ·exact ZhV 10 B S o D n f W V R F Q A N E I J YD
       ·exact ZhX 4 f W YG V F Q D O A B N l YD YJ YW J I
    ·obtain N|⟨N,m,YI,YE,YO,YR⟩:=h.vCases
     ·obtain R|R:=ubS h.q.hp (by decide) (42)
      ·exact Zal 13 d lm n N R YN hg
      ·exact ZhX 20 S o f W YG V F Q D B lm R n A J I N
     ·exact Zag 9 d YM P J m N
    ·obtain N|⟨N,m,YI,YE,YO,YR⟩:=h.vCases
     ·exact ZhX 21 S n o YG D B lm f W V F Q l C A E I
     ·exact Zad 0 l P n m N
    ·obtain N|N:=ubS h.q.hp (by decide) (43)
     ·exact ZhX 22 S n o YG D B lm N l f W V F Q A C I
     ·exact ZhX 19 S o f W YG F Q V B D high.w5 A l J N E I
   ·have W:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨g,U⟩:=ued (extra) D (by decide)
    obtain ⟨S,n⟩|S:=se I D
    ·simp only at n
     obtain N|⟨N,m,YI,YE,YO,YR⟩:=h.vCases
     ·obtain ⟨R,s⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC,YQ⟩|⟨R,s,YH,YC,YQ⟩:=h.ubv high
      ·exact ZhX 16 P s h.pay.floor av D B lm U W n F K A l E N I
      ·exact ZhV 11 B R o YC D s P U W n F K E J A C I
      ·exact ZmN 23 R o U W YC F n K D B lm yn ya s J A I N
      ·exact ZhX 23 R s o YC D B lm U W n F K l C A E I
      ·exact ZhX 23 R s o YC D B lm U W n F K l C A E I
     ·obtain ⟨R,s⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC⟩|⟨R,s,YH,YC,YQ⟩|⟨R,s,YH,YC,YQ⟩:=h.ubv high
      ·exact yk 8 YO R
      ·exact ZhV 9 B YC D P U W n F K m O l A J I YR N
      ·exact Zag 9 d YH P J m N
      ·exact Zad 0 l P s m N
      ·exact Zad 0 l P s m N
    ·obtain ⟨N,m⟩|⟨N,m,YI,YE⟩|⟨N,m,YI,YE⟩|⟨N,m,YI,YE,YO⟩|⟨N,m,YI,YE,YO⟩:=h.ubv high
     ·exact ZhX 17 P m h.pay.floor av S B lm U W Q F K l E A J I
     ·exact ZhV 12 B N o YE S m P U W Q F K E J A C I
     ·exact ZhX 10 high.w5 N m YE lm S P l o U W Q F K J A I
     ·exact ZhX 24 N m o YE S B lm U W Q F K l C A E I
     ·exact ZhX 24 N m o YE S B lm U W Q F K l C A E I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|⟨x,YS⟩|x:=hb2 I
   ·exact ZhX 8 x la B y2 W M K YA y av C o J O A E j I
   ·exact ZhV 7 x la B y2 W M YA y YS av C o J O A E j I
   ·obtain ⟨g,U⟩|⟨g,U,f,YF⟩|⟨g,U,f,YF⟩|⟨g,U,f,YF,Yj⟩|⟨g,U,f,YF,Yj⟩:=h.ubv high
    ·exact ZhX 18 P U h.pay.floor av x B lm y2 W y K YA l E A J I
    ·exact ZhV 13 B g o YF x U P y2 W y K YA E J A C I
    ·exact ZhX 11 high.w5 g U YF lm x P l o y2 W y K YA J A I
    ·exact ZhX 25 g U o YF x B lm y2 W y K YA l C A E I
    ·exact ZhX 25 g U o YF x B lm y2 W y K YA l C A E I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|⟨x,YS,Yg⟩|x:=hb3 I
   ·exact ZhX 9 x la B y2 W M K cm y av C o J O A E j I
   ·exact ZhV 8 B x P lm av y2 W M y cm YS o O A E I J
   ·exact ZhX 14 P h.pay.floor x B lm av l y2 W cm y K o O A E I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   obtain x|x:=ubV hb0 (by decide) (26)
   ·exact ZhV 26 la YB av B P y2 I W M YA y K E j O A J C
   ·exact ZhX 12 x cm av B la YB P y2 W M y K j E O A C J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xOc (z:wb9) (J:ℚ) (b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jfL z:=by
 have h:=pay ⟨97895237,97895237,-95070155,20623872,56569226,-77192957,-14787556,0,2573275,95070185,1409826,20890804,-31149172,0,2982674,0,1721012⟩ (93376) (792305) ⟨by decide,by decide,by decide,zPb⟩
 dsimp only [jfL,holds,coords,xHi,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3169220:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zZ3:EvenRules53 256 ⟨98061787,74672918,-114468408,32559457,24674872,-57234189,-32782985,4054092,8043914,10,0,-6081132,192019,0,0,0,0⟩:=by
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
  obtain M|M|M:=cost
  obtain I|⟨I,O,o,n,YB,d⟩:=h.vCases;obtain ⟨N,G⟩|⟨N,G⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩:=h.ucJ;exact ZaZ 6 L j V l R M f N W A D B;obtain F|F:=ubS h.q.hp (by decide) (0);obtain J|J:=step53 i (0);exact ZaZ 7 h.q.hr V M R F U Q A L D h.b0;obtain x|x:=step53 k (-1);exact ZaZ 13 l C G j M W A x h.q.hr s L J;exact ZaZ 0 m V C A M F D s h.q.hv.2 x J;exact ZbJ 27 M G j U D Q W A I F E B;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 E K F M G
  obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaZ 3 G M F U Q A D f B J W I;exact ZbJ 26 M J j D U Q A F B I E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 E K F M G;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaZ 3 G M F U Q A D f B J W I;exact ZaZ 11 J U Q A j D R F I E B;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 E K F M G;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaZ 3 G M F U Q A D f B J W I
  exact ZbJ 26 M J j D U Q A F B I E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 E K F M G;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaZ 3 G M F U Q A D f B J W I;exact ZbJ 26 M J j D U Q A F B I E;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 E K F M G;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZaZ 3 G M F U Q A D f B J W I;exact ZaZ 4 G j R U J ya Q I A D B E;obtain ⟨N,G⟩|⟨N,G⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩|⟨N,G,K,S⟩:=h.ucJ
  exact yk 8 YB N;exact ZaZ 12 G M C V A D m P O B I Q;exact ZaZ 5 K d M C V O A D s g B I;exact ZaZ 10 C V A K m s D g O B I Q;exact ZaZ 5 K d M C V O A D s g B I;exact ZaZ 5 K d M C V O A D s g B I;exact ZaZ 10 C V A K m s D g O B I Q;obtain ⟨I,O⟩|⟨I,O⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩|⟨I,O,o,n⟩:=h.ucJ;exact ZaZ 8 P V hz.hw ur R M f I W A D B;exact ZaZ 1 m M O h.limit U W A D s uv Q B;exact ZaZ 9 P L V R M f U Q W A D B;exact ZaZ 9 P L V R M f U Q W A D B;exact ZaZ 9 P L V R M f U Q W A D B
  exact ZaZ 9 P L V R M f U Q W A D B;exact ZaZ 9 P L V R M f U Q W A D B;exact ZaZ 2 j l V M YA D C A s E B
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
  obtain M|M:=ubV hb0 (by decide) (0)
  obtain N|⟨N,j,P,O,f,J⟩:=h.vCases;obtain D|D:=step53 k (-1);exact Zpk 8 S K L h.so F A E h.b0 Q B h.q.hv.1 D;exact Zql 24 M R K h.so L h.bi A E Q I N B;obtain D|D:=step53 k (1);obtain C|C:=ubV hb0 (by decide) (-1);exact Zpk 9 J K L A E C h.so h.bi B h.q.hK F I;exact gk 6 P C O D;obtain C|C:=ubS h.q.hp (by decide) (0);exact Zpk 10 J K L A E M C h.bi B D F I;exact Zql 25 M J K h.so L h.bi A E C F B I;exact Zql 19 h.so V W K M hw L A E h.bi U B I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  obtain W|W:=ubV hb0 (by decide) (2)
  obtain I|I:=ubS h.q.hp (by decide) (102);obtain F|F:=step53 i (0);exact Zql 27 W U f la B A m P F I C V s;exact Zql 10 B U f la W S A V m D s C F;obtain F|⟨F,R⟩|⟨F,R⟩|⟨F,R⟩:=h.bucket s;obtain J|⟨J,YD,YK,YI,YJ,YH⟩:=h.vCases;exact Zql 26 W U B S A L x N F I J C E;obtain K|K:=ubV hb0 (by decide) (1);exact Zab 12 s YI B YD K hw;exact Zpk 11 YH A f N K L B I d D YD F E;exact Zql 18 S U f la B W hw P A R V F C;exact Zaa 26 P g S B D W hw V F;exact Zaa 27 P g S B D W hw V F
  obtain I|⟨I,o⟩|⟨I,o⟩|⟨I,o⟩:=h.bucket s;obtain F|⟨F,R,YG,YF,YE,j⟩:=h.vCases;obtain J|J:=ubS h.q.hp (by decide) (85);obtain K|K:=ubS h.q.hp (by decide) (84);exact Zaj 7 C n K D P g s;obtain Q|Q:=step53 i (0);obtain M|M:=step53 k (213);exact Zap 3 g n B W J I Q M;obtain O|O:=ubV hb0 (by decide) (3);exact Zql 21 f s U un N O J C M L V F;exact Zpk 3 U A f N O B n J L V C I F;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpk 1 U un N W L B K d D M x I Q
  exact ZaB 22 C n J D P M ya s;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zql 17 n U W J B A N L K x E I F;obtain Q|Q:=step53 k (213);obtain M|M:=step53 i (0);exact Zae 19 h.q.he.1 n K ya YB W I Q M;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zpk 2 U un N W L B J d D O x I M;exact Zql 13 B W YB U O ya un N L C I D M;obtain M|M:=ubV hb0 (by decide) (3);obtain O|O:=ubS h.q.hp (by decide) (86);exact Zpk 7 U K s A N M O L C Q E F
  exact Zpk 5 U A x B N W YB L E O C I F;exact Zpk 6 U K A M YB J N L E C I F;obtain J|J:=ubS h.q.hp (by decide) (85);exact Zch 10 C D YC B R J s F;exact Zpk 12 j A f N W L B J d D R I E;exact Zql 20 la U S YC B n A o I L x E C;obtain F|⟨F,R,YG,YF,YE,j⟩:=h.vCases;obtain J|J:=ubV hb0 (by decide) (8);obtain K|K:=ubV hb0 (by decide) (7);exact Zql 11 B U f la K S A V m E I F C;obtain Q|Q:=ubS h.q.hp (by decide) (255);exact Zaj 3 C n Q D P g I
  obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain O|O:=step53 e (0);exact Zql 12 B U f la J S A V m d I E O;exact Zpk 4 U A m K L B M x Q O E I F;obtain O|O:=ubS h.q.hp (by decide) (256);obtain YA|YA:=step53 i (0);exact Zal 15 C n O M ya YA I;obtain l|l:=step53 k (511);exact ZaC 19 P K S Q d D V l;exact Zql 23 M U un m I J O L C l D YA;exact Zpk 0 J U B S m I A L x F O C E;exact Zql 22 f U J B n A x m L E C I F;obtain J|J:=ubV hb0 (by decide) (7)
  exact Zql 15 B j J S V A f m R D I E C;obtain K|K:=ubS h.q.hp (by decide) (256);exact Zch 6 C D YC B R K I F;exact Zpk 13 j A f m J L B K d D R I E;obtain F|⟨F,R,YG,YF,YE,j⟩:=h.vCases;exact Zql 16 n U f B la S A m o L E C F;exact Zql 14 B j S YC A m o f R F L E C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xVj (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xHg z:=by
 have h:=pay ⟨98061787,74672918,-114468408,32559457,24674872,-57234189,-32782985,4054092,8043914,10,0,-6081132,192019,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zZ3⟩⟩
 dsimp only [xHg,holds,coords,xJn,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWX:MixRules62 .aux 128 ⟨12329923,12329923,-23930580,6184744,11945382,-18129986,-360798,0,7256338,30476106,334027,5792261,-10476531,2576347,654418,0,157568⟩ 429390:=by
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
  obtain ⟨B,D,YJ,Q⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  obtain ⟨d,K,l,W⟩|⟨d,K,l,W,g⟩:=uqn (mix) B (by decide);obtain J|J:=ubS h.q.hp (by decide) (0);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨N,f⟩|⟨N,f⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩|⟨N,f,n,YF⟩:=h.ucJ;exact Zqm 4 h.q.hs R B P re Q E W C D M A O N;exact Zqm 3 h.q.hs B P R re Q E W D M A O j un;exact Zab 21 I n J B f;exact Zab 21 I n J B f;exact Zab 21 I n J B f;exact Zab 21 I n J B f;exact Zab 21 I n J B f;obtain N|N:=step53 i (0)
  exact ZjZ 11 U S ya B P R ue re Q E W D M A h.bi YD YG;exact Zkq 20 R m F Q E W D M A B hz.hw YC YG N;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zkq 22 YH uv B j Q E D W YD M J m A F O;exact Zkq 21 YH m B R J Q E j D W YD M YG A O;obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩|⟨J,V,x,YB⟩:=h.ucJ;exact Zkq 27 YD YH R B P re Q E g C D W A O J;exact Zkq 26 YD YH B P R Q E g D W A O j C un;exact ZhY 23 J x j V B P Q E g m I D W A O;exact ZhY 23 J x j V B P Q E g m I D W A O
  exact ZhY 23 J x j V B P Q E g m I D W A O;exact ZhY 24 J x j YB V B P Q m C g D I W A;exact ZhY 25 J x YB j V B P m E Q g D C W A;obtain ⟨d,K⟩|⟨d,K,l⟩:=uhz (mix) B (by decide);obtain J|⟨J,V⟩|J:=h.noGPay;exact Zae 8 YA B J az YH hz.hw YD F C;obtain S|S:=ubS h.modT (by decide) (0);exact ZhY 19 D K V G az M B P R S J A YA F C;exact ZhY 15 F P V h.pay.floor az R m B hz.hw re D K G M A;obtain ⟨S,s⟩|⟨S,s⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩|⟨S,s,YE,o⟩:=h.ucJ
  exact ZhY 16 P s J az R B hz.hw re m F D K G M A;exact ZhY 14 B J s D U R m F G K C M A j un;exact Zpw 1 S j D o K G U M B A P m YA YC C;exact ZhY 20 D o B P U R m F K G M A j C un;exact Zpw 0 S j D o B YE P m F K G M A C YC;obtain N|N|N|⟨N,f⟩|N|N|N:=h.zero67;exact yk 8 S N;exact gk 0 s N;exact ZhY 18 D N K G U M B A j P m R un YA C;exact ZhY 27 S j D f K G U B P F C M re A YC;exact ZhY 22 o N D G B P R K j un M F C A YC;exact ZhY 26 S j N D G K U B P F C M re YC A;exact ZhY 17 N D G U K M B A P R YA F j C un
  exact ZhY 21 J o B D K G U R m I O M A j un;exact Zqm 2 rb D G l B j R hz.hw re m F C K A
  obtain ⟨d,K⟩:=ugc (mix) B (by decide);exact Zqm 1 rb D G K B j R hz.hw re m F C M A
  obtain ⟨d,K⟩:=ugT (mix) B (by decide);exact Zqm 0 rb D G K B j R hz.hw re m F C M A;obtain ⟨d,K,l⟩|⟨d,K,l⟩|⟨d,K⟩:=uqo (mix) B (by decide);exact Zkq 24 YH uk j D B YI E G l YD M m I A O;exact Zkq 23 YH uk j D B YI E G l YD K m I A O;exact Zkq 25 YH uk j D d YI E G K YD M m I A O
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
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩:=cost
  obtain ⟨K,I⟩|⟨K,I,M⟩:=ulh (ucN mix hp) A (by decide);obtain J|J:=hf;exact ZmB 9 lf h.pay.floor B V x s I E J P D N C Q h.q.he.2 S;exact Zpx 18 V A R B m J F I E P D N o n W f Q S;obtain J|J:=hf;exact Zqn 12 j K B m R F E M n N P h.q.he.2 J D Q S;exact Zpx 19 V A R B m J F M E P D N o n W f Q S
  obtain ⟨K,I,M⟩:=uet (ucN mix hp) A (by decide);obtain J|J:=hf;exact Zqn 11 j A m R B F E M n N P U J D Q S;exact Zpx 15 A m J B F E M P V h.q.hv.1 N n C W f o Q S;obtain ⟨K,I,M⟩|⟨K,I⟩:=umh (ucN mix hp) A (by decide);exact Zqn 13 j A O m R F I M n N P her Q gr S D;exact ZmB 16 O h.pay.floor V R C I E Q gr K hw her P U N D
  obtain ⟨K,I⟩:=uqh (ucN mix hp) A (by decide);exact ZmB 15 O h.pay.floor V R C I E Q gr A hw her P U N D
  obtain ⟨K,I⟩:=uqi (ucN mix hp) A (by decide);exact ZmB 14 B h.pay.floor V R C I E Q gr A hw her P U N D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step P
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Zpy 14 C hk I wx1 A hL wx3 N V Q J wx0 K B f j P E D;exact ZmB 4 I hk wx1 A hL wx3 K J N m U B C S E wx0 P;obtain C|C:=nu;exact Zpy 15 C hk I wx3 A wx1 wx7 N V Q J wx0 K B f j P E D
  exact ZmB 5 I hk wx3 A wx1 wx7 K J N m U B C S E wx0 P;obtain C|C:=nu;exact Zpy 16 C hk I wx3 A wx1 wx7 N V Q J wx0 K B f j P E D;obtain W|W:=step53 k (20);exact ZmB 8 I x U hk C N wx3 A wx7 wx1 Q K J W E wx0 P;exact ZmB 7 I m hk U wx3 A wx1 wx7 K J N h.q.hv.2 E C S wx0 P;obtain C|C:=nu;exact Zpx 16 N hk lmu C I V rv n wx2 A wx5 J K F E D B s;exact Zqn 14 h.q.hs I hk n N rv wx2 A wx5 wx0 K J E B D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-512+2*U67<=yW:=Zaf 8 y2 ur67;obtain O|O:=nu;exact Zpy 13 rv y71 lmu w71 O hs I d N V A K J B f j D o F;obtain C|⟨C,g⟩:=uca nuq;exact ZmB 6 I m hk U y71 A lmu w71 K J N h.q.hv.2 O C o F S;exact ZmB 3 I hk y71 A w71 C O n rv N S K J o F D B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket l
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,K,M,s⟩|⟨B,K,M⟩|⟨B,K,M⟩|⟨B,K⟩|⟨B,K,M,s⟩|⟨B,K,M⟩|⟨B,K,M,_⟩|⟨B,K⟩:=one
  obtain ⟨n,j,S,YC⟩:=wcn (extra) B (by decide);exact Zaa 8 E h.q.ha B A V h.q.hv.2 hw W l
  obtain ⟨n,j,S⟩:=wco (extra) B (by decide);exact Zaa 15 E h.q.ha B A V h.q.hv.2 hw W l
  obtain ⟨n,j,S⟩:=uqj (extra) B (by decide);exact ZmB 12 hw B V A f M D K S O I W C o l un E
  obtain ⟨n,j⟩:=uqk (extra) B (by decide);exact ZeY 26 B V A K D U j O f o E W C l I J un
  obtain ⟨n,j,S,YC⟩:=uql (extra) B (by decide);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmB 2 V B la A o s D K YC O f E C l I J W;obtain Q|Q:=ubS h.q.hp (by decide) (51);exact Zpx 17 o B ut V f Q A s D K YC O I E W N ya l;exact ZmB 11 o B A V ut s D YC K W O I Q f J F YD
  obtain ⟨n,j,S⟩:=uqm (extra) B (by decide);obtain N|N:=ubS h.q.hp (by decide) (44);exact ZeY 27 B V f N A M D S U O I W C o l E un;obtain Q|Q:=step53 k (83);obtain m|⟨m,YA⟩:=h.cash67;exact Zqn 10 B m ut V N f M D S U O I F W Q E;exact ZmB 0 B o A V f N M D S U O F I m W Q E;exact ZmB 13 C o A ut B N f M D S U O I Q F YD
  obtain ⟨n,j,S,_⟩:=uiO (extra) B (by decide);obtain ⟨N,R⟩|⟨N,R,YB,d⟩|⟨N,R,YB,d⟩|⟨N,R,YB,d,YH⟩|⟨N,R,YB,d,YH⟩:=h.ubv high;obtain Q|⟨Q,YG⟩:=h.cash67;exact yk 6 N Q;exact ZmB 22 P YG R o B A g f M K S N O I J F;exact ZmB 23 N R ut d A B P M K S O f I J E F;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact ZaB 16 h.q.he.2 A P R g Q h.q.ha l;obtain ⟨m,YA⟩|m|⟨m,YA,YF,YE⟩|⟨m,YA,YF,YE⟩:=h.ueM high;exact yk 8 N m;exact ZaC 25 YD P R YB A Q F m;exact ZmB 1 A N R ut YE B YF f M K S O I YA YD F
  exact ZmB 10 f high.w5 N YE g B P R ut M K S YD O I F;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact Zak 23 E A R g Q f h.q.hv.2 l;exact ZmB 24 N R ut d B A g M S K O I f J E F;exact ZmB 24 N R ut d B A g M S K O I f J E F
  obtain ⟨n,j⟩:=ued (extra) B (by decide);obtain ⟨N,R⟩|N:=se F B;simp only at R;exact ZmB 17 P h.pay.floor B A g o f R U j O un J I C F;exact ZmB 18 P h.pay.floor N A g o f K U j O un J I C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZmB 19 P V A g f o y D U y2 O W C un x F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZmB 20 P V A g f o y D U y2 O W C un cm F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZmB 21 P V A g f o y D U y2 F O W C un x J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):qNs z:=by
 have h:=pay ⟨12329923,12329923,-23930580,6184744,11945382,-18129986,-360798,0,7256338,30476106,334027,5792261,-10476531,2576347,654418,0,157568⟩ (429390) ⟨by decide,by decide,by decide,zWX⟩
 dsimp only [qNs,holds,coords,qLt,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zNU:MixRules62 .aux 128 ⟨22051446,21527669,-27733073,6498119,15337949,-21835927,385937,0,9734840,23658347,490533,6280129,-13539971,4000000002,835266,0,181449⟩ 571065:=by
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
  obtain ⟨D,E,YG,f⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩:=cost
  obtain ⟨x,M,l,n⟩|⟨x,M,l,n,YF⟩:=uqn (mix) D (by decide);obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨V,W⟩|⟨V,W⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩|⟨V,W,s,YA⟩:=h.ucJ;exact Zqo 6 kz D O R ue f G N E n U un V B K;exact Zqo 8 h.q.hs D O R f G N E n ut B U C un K;exact ZeE 14 O s d D W S ay f G N E n ut V B U K;exact ZeE 14 O s d D W S ay f G N E n ut V B U K;exact ZeE 14 O s d D W S ay f G N E n ut V B U K;exact ZeE 15 O s YA d D W f G E n ut V S ay B U K
  exact ZeE 16 O s YA d D W f G E n ut V S ay B U K;exact ZeE 17 Q S ya D O R f G N E n A B U C un K;exact Zqo 9 h.q.hs D O R f G N E YF A B U C un n;obtain ⟨x,M⟩|⟨x,M,l⟩:=uhz (mix) D (by decide);obtain S|⟨S,YC,YJ,YI,YH⟩:=h.uCases;obtain V|⟨V,W⟩|V:=h.noGPay;exact Zae 8 J D V az h.so hz.hw h.b0 I C;exact Zkr 9 W h.pay.floor E F G M az D hz.hw d R J B C un K;obtain ⟨m,j⟩|⟨m,j⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩|⟨m,j,YB,o⟩:=h.ucJ;exact ZeE 13 j V E G M F yn ya B D O g J I S C K
  exact Zkr 7 D V j E G F M Q d R C h.q.he.2 A un B K;exact Zkr 18 E o G F M Q D O I R S J A B C K;exact Zkr 19 E o G F D O Q ue R C M h.q.he.2 A B un K;exact Zkr 23 hz.hw o G D YB O d R E F M S A B C K;obtain P|P|P|⟨P,YE⟩|P|P|P:=h.zero67;exact yk 8 m P;exact gk 0 j P;exact Zkr 12 O P G Q D hz.hw I R E F M S J A B K;exact Zkr 14 P YE G Q O D R un E F M C g A B K;exact Zkr 21 o P E G D O I R J M F B g A S K;exact Zkr 10 I d P G Q O R D E F M A B g S K;exact Zkr 16 P E G F Q D O R M I C A B g S K
  obtain P|P|P|⟨P,YE⟩|P|P|P:=h.zero67;exact yk 8 m P;exact gk 0 j P;exact Zkr 17 E P G F M Q D O d R S A B J C K;exact Zkr 14 P YE G Q O D R un E F M C g A B K;exact Zkr 22 o P E F G M D O d A R un B J C K;exact Zkr 15 P E G F M Q D O I R J A un B C K;exact Zkr 16 P E G F Q D O R M I C A B g S K;obtain V|⟨V,W⟩|V:=h.noGPay;exact Zae 8 J D V az h.so hz.hw h.b0 I C;exact Zkr 8 W h.pay.floor E F G M az D B O I R S J C K;obtain m|⟨m,j⟩:=h.cash67;exact yk 6 YC m;exact Zkr 20 E G j F M az D YC B O U R S J C K
  exact Zqo 5 J rb D O R E G F l ut um B I C M
  obtain ⟨x,M⟩:=ugc (mix) D (by decide);obtain S|⟨S,YC⟩|S:=h.noGPay;exact Zae 13 J D S az h.so hz.hw h.b0 I C;exact Zkr 11 I YC h.pay.floor G az D hz.hw d R re E F M un B K;exact Zkr 13 O S G az D hz.hw d R E F M C A un B K
  obtain ⟨x,M⟩:=ugT (mix) D (by decide);exact Zqo 7 rb E G F M ut D hz.hw R um d I C B K;obtain ⟨x,M,l⟩|⟨x,M,l⟩|⟨x,M⟩:=uqo (mix) D (by decide);exact Zqo 3 uv E ut uk d kz D YD G N l F B U K;exact Zqo 2 uv E ut uk d kz D YD G N l F B U M;exact Zqo 4 uv E ut uk d kz x YD G N M F B U K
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
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩:=cost
  obtain ⟨M,F⟩|⟨M,F,N⟩:=ulh (ucN mix hp) A (by decide);obtain I|I:=hf;exact ZeZ 27 x lf B h.pay.floor h.bi V S W R h.q.hK I J D F Q U O;exact Zqp 18 A B n I E V f D F s C o K j m Q U O;obtain I|I:=hf;exact Zqn 27 C n B M S I E D N o R f K Q U O;exact Zqp 19 A B n I E V f D N s C o K j m Q U O
  obtain ⟨M,F,N⟩:=uet (ucN mix hp) A (by decide);obtain I|I:=hf;exact Zqn 22 A n B E D N o S W R J I C Q U O;exact Zqp 13 A n I B E V f D N s C o K j m Q U O;obtain ⟨M,F,N⟩|⟨M,F⟩:=umh (ucN mix hp) A (by decide);exact Zqn 26 n P A E W R Q gr her S J F N o C O;exact ZeZ 25 P h.bi h.pay.floor V D F W R Q gr M hw her S J C O
  obtain ⟨M,F⟩:=uqh (ucN mix hp) A (by decide);exact ZeZ 21 P h.bi h.pay.floor V D F W R Q gr A hw her S J C O
  obtain ⟨M,F⟩:=uqi (ucN mix hp) A (by decide);exact ZeZ 19 B h.bi h.pay.floor V D F W R Q gr A hw her S J C O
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain K|K:=ubS h.q.hp (by decide) (66);exact Zud 2 h.q.he.2 wx0 E hs K P h.q.ha h.q.hv.1 S;exact Zmf 7 E hk N wx1 A j f hL wx3 D wx0 C O B o s S I J;exact ZeZ 14 N hk wx1 A hL wx3 O U W m I P E C wx0 S J
  obtain E|E:=nu;exact Zmf 8 E hk N wx3 A j f wx1 wx7 D wx0 C O B o s S I J;exact ZeZ 15 N hk wx3 A wx1 wx7 O U W m I P E C wx0 S J;obtain E|E:=nu;exact Zmf 9 E hk N wx3 A j f wx1 wx7 D wx0 C O B o s S I J;obtain K|K:=ubS h.q.hp (by decide) (31);exact ZeZ 16 N hk wx3 A wx1 wx7 O W l I P E K h.q.he.2 wx0 S J;obtain V|⟨V,YA⟩:=h.cash67;exact ZoV 1 D N hk U K wx3 A wx1 wx7 O W V I F C J;exact Zqn 25 N hk wx3 A wx1 wx7 O m U V I K D F C J;obtain E|E:=nu
  exact Zqp 20 wx2 h.bi A lmu E hs j rv U wx5 uk f D I B F C J;exact ZoV 2 h.q.hs hk wx2 h.bi A wx0 wx5 D rv g W B I C F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-512+2*U67<=yW:=Zaf 8 y2 ur67;obtain Q|Q:=nu;exact Zqp 21 h.q.hs N y71 lmu w71 Q hk rv j A D C O B n f F J;obtain E|⟨E,d⟩:=uca nuq;exact ZeZ 13 N hk y71 A lmu w71 U m P Q C O B E n F J;obtain K|⟨K,YE,YD,YC,YB,x⟩:=h.vCases;exact ZeZ 26 h.q.hs hk y71 h.bi A w71 E D Q g C h.q.hr B n F K J;exact ZeZ 12 N hk y71 A w71 E O U d B n F x C rv K J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,P,K,YH⟩|⟨B,P,K⟩|⟨B,P,K⟩|⟨B,P⟩|⟨B,P,K,YH⟩|⟨B,P,K⟩|⟨B,P,K,_⟩|⟨B,P⟩:=one
  obtain ⟨YB,o,V,YK⟩:=wcn (extra) B (by decide);exact Zaa 8 N h.q.ha B A x YC hw f hg
  obtain ⟨YB,o,V⟩:=wco (extra) B (by decide);exact Zaa 15 N h.q.ha B A x YC hw f hg
  obtain ⟨YB,o,V⟩:=uqj (extra) B (by decide);exact ZeZ 17 l hw la B A K C V P av g E D hg N f M
  obtain ⟨YB,o⟩:=uqk (extra) B (by decide);exact ZeZ 18 J B la A l av g P C Q o F E hg D f M
  obtain ⟨YB,o,V,YK⟩:=uql (extra) B (by decide);obtain S|S:=ubS h.q.hp (by decide) (51);exact Zqp 14 B la l S A YH C YK P av yn ya D N E f hg M;exact ZeZ 5 B x A av g YH l S F C P YK f D I J M
  obtain ⟨YB,o,V⟩:=uqm (extra) B (by decide);obtain S|S:=ubS h.q.hp (by decide) (44);exact Zqp 15 B la l S A K C V Q av yn ya D N E f hg M;obtain O|⟨O,U⟩:=h.cash67;obtain W|⟨W,YI,YL,YP,YO,YN⟩:=h.vCases;obtain ⟨n,YA⟩|n|⟨n,YA,YG,YF⟩|⟨n,YA,YG,YF⟩:=h.ueM high;exact yk 8 O n;obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqn 23 B x K C Q V f g O D J I S F W M;exact Zac 4 ya YE n;obtain YE|YE:=ubS h.q.hp (by decide) (45);exact ZeZ 7 B YE x A K C Q V g O J W f D hg YA M
  exact Zqn 24 B x K C Q V f g O D J I YE F W M;exact ZeZ 10 h.pay.floor B x YG A C K V Q g O D f h.q.he.2 N hg M;exact ZeZ 22 K m C Q V B A S l W E YI D YN I J M;obtain W|⟨W,YI,YL,YP,YO⟩:=h.uCases;exact ZoV 0 F B x l S K C Q V f O D I W J M;exact ZeZ 6 B x A K C Q V F J f hg O D uv N YL M
  obtain ⟨YB,o,V,_⟩:=uiO (extra) B (by decide);obtain S|⟨S,d,YT,YS,YR,YQ⟩:=h.vCases;obtain ⟨O,U⟩|⟨O,U,s,j⟩|⟨O,U,s,j⟩|⟨O,U,s,j,YJ⟩|⟨O,U,s,j,YJ⟩:=h.ubv high;obtain W|⟨W,YI⟩:=h.cash67;exact yk 6 O W;exact ZoR 3 R YI U av B A lm K m V P l S D F I M;obtain W|W:=step53 p (373);exact ZeZ 24 s j B U A K m P V g O W D YC N I M;exact Zqp 17 U j m lm B A K F V P g O D yn ya I S M;obtain W|W:=ubS h.q.hp (by decide) (42);exact Zal 13 h.q.he.2 lm U S W h.q.ha hg
  obtain ⟨n,YA⟩|n|⟨n,YA,YG,YF⟩|⟨n,YA,YG,YF⟩:=h.ueM high;exact yk 8 O n;exact ZaC 14 J U s A W I S n;exact ZeZ 8 A YF B YG K m P V g O U J D YA I S M;exact ZeZ 20 K YF m V P B A lm W U J g O D I S M;exact ZeZ 23 U j B A lm K m V P g O D l F N I M;exact ZeZ 23 U j B A lm K m V P g O D l F N I M;obtain ⟨O,U⟩|⟨O,U,s,j⟩|⟨O,U,s,j⟩|⟨O,U,s,j,YJ⟩|⟨O,U,s,j,YJ⟩:=h.ubv high;exact yk 8 YR O;exact ZeZ 9 A j B R K m l J V P d D E I YQ S M;exact Zag 9 h.q.he.2 s R J d S;exact Zad 0 l R U d S;exact Zad 0 l R U d S
  obtain ⟨YB,o⟩:=ued (extra) B (by decide);obtain ⟨S,d⟩|S:=se I B;simp only at d;obtain O|⟨O,U⟩:=h.cash67;exact Zqp 16 h.pay.floor B R lm d m o Q yn ya l g O YC D I N M;exact ZoR 4 R U av B A lm d m o Q O D l F J I M;exact ZoR 5 R m h.pay.floor S A lm l YC av P o Q un D E I M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZoR 0 R x A lm av y C y2 Q f F J E un YD I M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZoR 1 R x A lm av y C y2 Q f F J E un cm I M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain YM|YM:=ubV hb0 (by decide) (26);exact ZoR 2 R la A lm av y g C y2 Q I F J f E YD M;exact ZeZ 11 h.pay.floor cm lm YM R C y m Q y2 J F av g E N M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xRV (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):xyE z:=by
 have h:=pay ⟨22051446,21527669,-27733073,6498119,15337949,-21835927,385937,0,9734840,23658347,490533,6280129,-13539971,4000000002,835266,0,181449⟩ (571065) ⟨by decide,by decide,by decide,zNU⟩
 dsimp only [xyE,holds,coords,xID,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
