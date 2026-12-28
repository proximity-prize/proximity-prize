import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRows85
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
theorem uATp (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F511 z:=by
 have h:=pay ⟨100000000,44647,-100000000,25312481,25022375,-50290209,-5914414,0,14259779,-7377442,0,100000000,-22445314,7344250,1333037,0,1186003⟩ ⟨by decide,by decide,by decide,uDEi⟩
 dsimp only [F511,holds,coords,R511,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F512 z:=by
 exact (le_refl (0:ℚ))
theorem uAwe (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F513 z:=by
 exact (le_refl (0:ℚ))
theorem uCJL (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F514 z:=by
 exact (le_refl (0:ℚ))
theorem uCJM (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F515 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAwf (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F516 z:=by
 exact (le_refl (0:ℚ))
theorem uCJN (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F517 z:=by
 exact (le_refl (0:ℚ))
theorem uAwg (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤T0 1024 z d+C*z.mix):F518 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJO (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F519 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤T0 512 z d+C*z.mix):F520 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F521 z:=by
 exact (le_refl (0:ℚ))
theorem uAwh (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F522 z:=by
 exact (le_refl (0:ℚ))
theorem uCJR (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F523 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfl (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F524 z:=by
 exact (le_refl (0:ℚ))
theorem uCJS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F525 z:=by
 exact (le_refl (0:ℚ))
theorem uAwi (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C → 0≤T0 1024 z d+C*z.mix):F526 z:=by
 have h:=pay ⟨100000000,65489195,-100000000,22356241,27643812,-50000000,-18099079,0,40305178,0,0,100000000,-10322122,172,70,1501567,646402⟩ (0) ⟨by decide,by decide,by decide,uDEe⟩
 dsimp only [F526,holds,coords,R526,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F527 z:=by
 exact (le_refl (0:ℚ))
theorem uAwk (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F528 z:=by
 have h:=pay ⟨100000000,65631913,-100000000,24724354,25392410,-50102753,-15858627,0,2172001,0,0,100000000,-12574688,17064054,582264,935951,1240394⟩ ⟨by decide,by decide,by decide,uDER⟩
 dsimp only [F528,holds,coords,R528,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F529 z:=by
 exact (le_refl (0:ℚ))
theorem uCJU (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F530 z:=by
 exact (le_refl (0:ℚ))
theorem uCJV (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F531 z:=by
 exact (le_refl (0:ℚ))
theorem uCJW (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F532 z:=by
 exact (le_refl (0:ℚ))
theorem uCJX (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F533 z:=by
 exact (le_refl (0:ℚ))
theorem uCJY (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F534 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJZ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F535 z:=by
 exact (le_refl (0:ℚ))
theorem uCJa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F536 z:=by
 exact (le_refl (0:ℚ))
theorem uCJb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F537 z:=by
 exact (le_refl (0:ℚ))
theorem uAwl (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F538 z:=by
 exact (le_refl (0:ℚ))
theorem uAwm (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F539 z:=by
 exact (le_refl (0:ℚ))
theorem uCJc (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤T0 512 z d+C*z.mix):F540 z:=by
 have h:=pay ⟨100000000,63765313,-100000000,25641287,24370723,-49987990,-6279844,0,11186665,0,0,100000000,-22201646,100000000,1342328,37381,266808⟩ (966605) ⟨by decide,by decide,by decide,uDD3⟩
 dsimp only [F540,holds,coords,R540,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJd (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F541 z:=by
 exact (le_refl (0:ℚ))
theorem uCJe (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F542 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F543 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJg (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F544 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfm (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F545 z:=by
 have h:=pay ⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩ ⟨by decide,by decide,by decide,uDEp⟩
 dsimp only [F545,holds,coords,R545,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJh (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F546 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJi (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F547 z:=by
 exact (le_refl (0:ℚ))
theorem uCJj (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F548 z:=by
 have h:=pay ⟨100000000,63750044,-100000000,24449033,25551001,-11308724,-13786817,0,2190331,0,0,100000000,-14764819,0,1163900,1684870,168521⟩ ⟨by decide,by decide,by decide,uDEO⟩
 dsimp only [F548,holds,coords,R548,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAwn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F549 z:=by
 have h:=pay ⟨100000000,65586253,-100000000,25338800,24740625,-34792541,-6191317,0,11365501,0,0,100000000,-22371119,5871113,1335907,0,270534⟩ (975682) ⟨by decide,by decide,by decide,uDDV⟩
 dsimp only [F549,holds,coords,R549,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJk (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F550 z:=
 let d:Line53:=⟨100000000,63541274,-100000000,28635045,21410577,-7177912,-28630165,3592280,7237519,0,0,100000000,45622,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDt⟩⟩)
theorem uAwo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤T0 64 z d+C*z.mix):F551 z:=by
 have h:=pay ⟨100000000,847455,-100000000,23236759,26800499,-49254850,-18804510,0,4046270,100000000,0,100000000,-9806463,3001320,0,784726,865289⟩ (0) ⟨by decide,by decide,by decide,uDFf⟩
 dsimp only [F551,holds,coords,R551,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F552 z:=by
 exact (le_refl (0:ℚ))
theorem uAfn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F553 z:=by
 exact (le_refl (0:ℚ))
theorem uCJm (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F554 z:=by
 exact (le_refl (0:ℚ))
theorem uCJn (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F555 z:=by
 exact (le_refl (0:ℚ))
theorem uAwp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F556 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F557 z:=
 let d:Line53:=⟨100000000,63751310,-100000000,22540872,27460426,-50000927,-18349692,4634,3870753,99999629,0,100000000,-10302822,365,0,1579422,618655⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDC7⟩)
theorem uAwq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤T0 64 z d+C*z.mix):F558 z:=by
 exact (le_refl (0:ℚ))
theorem uCJp (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F559 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAfo (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F560 z:=by
 have h:=pay ⟨100000000,25948,-100000000,23430194,27659621,-49818364,-9586565,0,8106462,-25462333,0,100000000,-19177178,0,1423412,0,474037⟩ ⟨by decide,by decide,by decide,uDEo⟩
 dsimp only [F560,holds,coords,R560,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCJq (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 128 d E → 0≤T0 128 z d+E*z.x23):F561 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCJr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 128 d C E → 0≤T0 128 z d+C*z.mix+E*z.x23):F562 z:=by
 exact (le_refl (0:ℚ))
theorem uCJs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F563 z:=by
 exact (le_refl (0:ℚ))
theorem uCJt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F564 z:=by
 exact (le_refl (0:ℚ))
theorem uCJu (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 32 d C E → 0≤T0 32 z d+C*z.mix+E*z.x23):F565 z:=by
 exact (le_refl (0:ℚ))
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75e297k7:JRulesB72 .e .psi 256 ⟨32076817,21976707,-28216444,5094367,17536483,-22630710,-3861925,0,1443235,-3073847,493128,5121451,-9602313,53011,924625,0,519837⟩ 5915 300475:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.he.1
  have I:=h.bi
  have J:=h.limit
  have K:=h.q.hr
  have M:=h.cz
  have P:=h.q.hv.2
  have Q:=h.q.he.2
  have R:=h.q.hi
  have W:=h.pay.pos
  have YD:=h.pay.pole.1
  have YG:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,n,S,kz,YK,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨D,F,YN,YA⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have j:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YF,N,x,YC⟩|⟨YF,N,x,YC,YL⟩
   ·rcases h.ucJ with ⟨U,g⟩|⟨U,g⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩
    ·linarith only[A,B,G,R,I,M,W,un,ue,n,S,D,F,YA,YC,j,U]
    ·rcases step53 i (0) with O|O
     ·linarith only[A,B,C,h.b0,I,YG,M,W,un,s,n,S,D,F,YA,YC,j]
     ·linarith only[A,B,C,K,I,YG,M,W,s,l,D,F,YA,YC,j,U,O]
    ·linarith only[A,B,Q,R,I,M,W,s,l,S,D,F,YA,YC,j,U,g,YE]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·linarith only[A,Q,D,g,YE,O]
     ·linarith only[A,B,G,R,I,M,W,un,s,uv,S,D,F,YA,YC,j,O]
    ·linarith only[A,B,Q,R,I,M,W,s,l,S,D,F,YA,YC,j,U,g,YE]
    ·linarith only[A,B,Q,C,I,M,s,l,S,D,F,YA,YC,j,U,g,YE,YH]
    ·linarith only[A,B,Q,C,I,M,s,l,S,D,F,YA,YC,j,U,g,YE,YH]
   ·rcases step53 i (0) with U|U
    ·linarith only[A,B,C,h.b0,I,YG,W,YD,un,n,S,D,F,YA,YC,YL,j]
    ·linarith only[A,B,C,I,YG,W,YD,un,l,n,D,F,YA,YC,YL,j,U]
  ·have j:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YF,N⟩|⟨YF,N,x⟩
   ·rcases h.noGPay with U|⟨U,g⟩|U
    ·linarith only[A,G,C,P,h.b0,YG,az,hz.hw,D,U]
    ·linarith only[A,B,E,G,C,K,I,M,h.pay.floor,av,l,n,S,D,F,N,j,g]
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩
     ·linarith only[A,B,E,G,C,K,I,M,av,l,n,S,D,F,N,j,U,m]
     ·linarith only[A,B,E,Q,R,I,M,J,un,s,l,n,D,F,N,j,U,m]
     ·linarith only[A,B,E,G,C,P,K,I,M,J,s,S,D,F,N,j,O,f]
     ·linarith only[A,B,E,Q,R,C,I,M,J,un,s,n,S,D,F,N,j,f]
     ·linarith only[A,B,E,C,K,I,M,s,l,n,S,D,F,N,j,O,d,f]
     ·rcases h.neg hz with o|⟨o,YJ⟩
      ·rcases h.zero67 with V|V|V|⟨V,YI⟩|V|V|V
       ·linarith only[A,O,V]
       ·linarith only[A,m,V]
       ·linarith only[A,B,E,G,I,M,J,un,s,l,n,S,hz.hw,D,F,N,j,V]
       ·linarith only[A,B,E,G,K,I,M,J,s,l,S,D,F,N,j,O,V,YI]
       ·linarith only[A,B,E,G,C,P,K,I,M,s,S,D,F,N,j,O,f,V]
       ·linarith only[A,B,E,C,P,K,I,M,J,s,l,S,D,F,N,j,O,V]
       ·linarith only[A,B,E,G,C,P,K,I,M,J,s,S,D,F,N,j,O,V]
      ·rcases h.vCases with V|⟨V,YI,YR,YQ,YP,YO⟩
       ·rcases h.zero67 with YB|YB|YB|⟨YB,YM⟩|YB|YB|YB
        ·linarith only[A,O,YB]
        ·linarith only[A,m,YB]
        ·linarith only[A,B,E,R,K,I,M,J,re,s,D,F,N,j,O,o,V,YB]
        ·linarith only[A,B,E,K,I,M,J,re,un,s,ue,D,F,N,j,o,V,YM]
        ·linarith only[A,B,E,R,K,I,M,un,s,ue,yn,ya,D,F,N,j,o,V,YB]
        ·linarith only[A,B,E,K,I,M,J,re,un,s,ue,D,F,N,j,o,V,YB]
        ·linarith only[A,B,E,K,I,M,J,re,un,s,ue,D,F,N,j,o,V,YB]
       ·linarith only[A,B,E,G,R,I,M,YD,un,n,D,F,N,j,U,f,V,YI]
     ·rcases h.zero67 with o|o|o|⟨o,YJ⟩|o|o|o
      ·linarith only[A,O,o]
      ·linarith only[A,m,o]
      ·linarith only[A,B,E,G,I,M,J,un,s,l,n,S,hz.hw,D,F,N,j,o]
      ·linarith only[A,B,E,C,P,K,I,M,J,s,l,S,D,F,N,j,O,YJ]
      ·linarith only[A,B,E,G,C,P,K,I,M,s,S,D,F,N,j,O,f,o]
      ·linarith only[A,B,E,C,P,K,I,M,J,s,l,S,D,F,N,j,O,o]
      ·linarith only[A,B,E,G,C,P,K,I,M,J,s,S,D,F,N,j,O,o]
   ·rcases h.noGPay with U|⟨U,g⟩|U
    ·linarith only[A,G,C,P,h.b0,YG,az,hz.hw,D,U]
    ·linarith only[A,B,E,G,C,K,I,h.pay.floor,av,l,n,S,D,F,N,x,j,g]
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩
     ·linarith only[A,B,E,G,C,K,I,av,l,n,S,D,F,N,x,j,U,m]
     ·linarith only[A,B,E,Q,R,I,J,un,s,l,n,D,F,N,x,j,U,m]
     ·linarith only[A,B,E,G,C,P,K,I,J,s,S,D,F,N,x,j,O,f]
     ·linarith only[A,B,E,Q,R,C,I,J,un,s,n,S,D,F,N,x,j,f]
     ·linarith only[A,B,E,C,K,I,s,l,n,S,D,F,N,x,j,O,d,f]
     ·rcases h.vCases with o|⟨o,YJ,YV,YU,YT,YS⟩
      ·rcases h.zero67 with V|V|V|⟨V,YI⟩|V|V|V
       ·linarith only[A,O,V]
       ·linarith only[A,m,V]
       ·linarith only[A,B,E,G,C,P,K,I,J,s,S,D,F,N,x,j,O,V]
       ·linarith only[A,B,E,K,I,J,s,l,S,D,F,N,x,j,O,o,V,YI]
       ·linarith only[A,B,E,G,C,P,K,I,s,S,D,F,N,x,j,O,f,V]
       ·linarith only[A,B,E,C,P,K,I,J,s,l,S,D,F,N,x,j,O,V]
       ·linarith only[A,B,E,G,C,P,K,I,J,s,S,D,F,N,x,j,O,V]
      ·linarith only[A,B,E,G,R,I,YD,un,n,D,F,N,x,j,U,f,o,YJ]
     ·linarith only[A,B,E,Q,R,I,J,un,s,l,n,D,F,N,x,j,U,f]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YF,N⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with U|⟨U,g⟩|U
   ·linarith only[A,G,C,P,h.b0,YG,az,hz.hw,D,U]
   ·linarith only[A,B,E,G,C,K,I,M,h.pay.floor,av,l,n,S,D,F,N,j,g]
   ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩
    ·linarith only[A,B,E,G,C,K,I,M,av,l,n,S,D,F,N,j,U,m]
    ·linarith only[A,B,E,Q,R,I,M,J,un,s,l,n,D,F,N,j,U,m]
    ·linarith only[A,B,E,G,C,P,K,I,M,J,s,S,D,F,N,j,O,f]
    ·linarith only[A,B,E,Q,R,C,I,M,J,un,s,n,S,D,F,N,j,f]
    ·linarith only[A,B,E,C,K,I,M,re,s,l,S,D,F,N,j,O,d,f]
    ·linarith only[A,B,E,Q,R,I,M,J,un,s,l,n,D,F,N,j,U,f]
    ·linarith only[A,B,E,Q,R,I,M,J,un,s,l,n,D,F,N,j,U,f]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YF,N⟩:=ugT (mix) D (by decide)
   linarith only[A,B,E,G,C,I,M,um,s,rb,l,n,S,D,F,N,j]
  ·have j:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YF,N,x⟩|⟨YF,N,x⟩|⟨YF,N⟩
   ·linarith only[A,B,E,Q,R,I,YG,M,W,s,uk,l,YK,D,F,x,j]
   ·linarith only[A,B,E,Q,R,I,YG,W,s,uk,l,YK,D,F,N,x,j]
   ·linarith only[A,B,E,Q,R,I,YG,M,W,s,uk,l,YK,F,YF,N,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V m hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,l,S,f,W,d,g,ue,o,s,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have E:=h.q.hi
  have F:=h.pay.pos
  have I:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,K⟩|⟨P,K,O⟩
   ·rcases hf with J|J
    ·linarith only[A,I,B,E,h.q.hK,N,M,h.pay.floor,S,W,d,U,V,m,lf,D,K,R,J]
    ·linarith only[A,I,B,E,N,j,M,F,h.pay.pole.1,S,W,o,s,U,V,C,D,K,R,J]
   ·rcases hf with J|J
    ·linarith only[A,I,B,E,h.q.hv.2,N,j,M,F,S,f,U,V,D,P,O,R,J]
    ·linarith only[A,I,B,E,N,j,M,F,h.pay.pole.1,S,W,o,s,U,V,C,D,O,R,J]
  ·obtain ⟨P,K,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,I,B,E,N,j,M,F,S,f,U,V,m,C,D,O,R,J]
   ·rcases h.far1 V more C with n|n
    ·linarith only[A,I,B,E,N,j,M,F,x,S,W,o,s,U,V,C,D,O,R,J]
    ·linarith only[A,I,B,E,N,j,M,F,x,S,W,o,s,U,C,D,O,R,J,n]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,K,O⟩|⟨P,K⟩
   ·linarith only[A,B,E,N,j,M,F,S,f,U,m,gr,her,C,Q,K,O,R]
   ·linarith only[A,I,B,E,N,M,h.pay.floor,S,f,W,U,m,hw,gr,her,Q,P,K,R]
  ·obtain ⟨P,K⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,B,E,N,M,h.pay.floor,S,f,W,U,m,hw,gr,her,C,Q,K,R]
  ·obtain ⟨P,K⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,B,E,h.q.hv.2,N,M,h.pay.floor,S,f,W,U,hw,gr,her,C,D,K,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev m g hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,d,x,uk,ur,o,yn,ya,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.he.2
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.bi
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step m with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩
   ·rcases nu with K|K
    ·linarith only[A,J,E,F,U,P,O,N,B,C,x,yn,ya,m,hs,hL,wx0,wx1,wx3,S,K]
    ·linarith only[A,J,E,F,P,O,N,B,C,d,m,g,hs,hL,wx0,wx1,wx3,S,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,F,U,P,O,N,B,C,x,yn,ya,m,hs,wx0,wx1,wx3,wx7,S,K]
    ·linarith only[A,J,E,F,P,O,N,B,C,d,m,g,hs,wx0,wx1,wx3,wx7,S,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,F,U,P,O,N,B,C,x,yn,ya,m,hs,wx0,wx1,wx3,wx7,S,K]
    ·linarith only[A,J,E,F,P,O,N,B,C,d,m,g,hs,wx0,wx1,wx3,wx7,S,K]
   ·rcases nu with K|K
    ·linarith only[A,J,E,F,P,O,N,B,C,un,x,o,hs,rv,lmu,I,wx2,wx5,S,K]
    ·rcases uca nuq with f|⟨f,l⟩
     ·linarith only[A,J,E,F,P,O,N,B,C,d,g,hs,I,wx0,wx2,wx5,S,K,f]
     ·rcases step53 k (0) with W|W
      ·rcases h.cash67 with Q|⟨Q,YC⟩
       ·rcases step53 i (0) with V|V
        ·linarith only[A,J,U,h.b0,O,N,B,C,re,uk,hk,I,wx0,wx2,wx5,S,W,V]
        ·linarith only[A,J,E,h.q.hv.2,P,O,N,B,re,ut,hk,I,wx0,wx2,wx5,S,Q,V]
       ·rcases h.fix with V|⟨V,YA,YE⟩
        ·linarith only[A,Q,V]
        ·linarith only[A,J,E,P,O,N,B,re,o,hk,I,wx0,wx2,wx5,S,W,Q,YA]
      ·rcases h.vCases with Q|⟨Q,YC,YH,YG,YF,YB⟩
       ·linarith only[A,J,E,F,P,N,B,C,o,hk,I,wx0,wx2,wx5,S,W,Q]
       ·rcases ubS h.q.hp (by decide) (0) with V|V
        ·linarith only[A,E,rv,Q,V]
        ·linarith only[A,J,E,F,h.q.hv.2,P,O,N,B,C,hs,I,wx0,wx2,wx5,S,YB,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have S:=rest3 (by omega)
   norm_num[urn,eSpec] at S
   rcases nu with n|n
   ·linarith only[A,E,F,U,P,O,N,B,C,x,o,yn,ya,s,hs,lmu,I,y71,w71,S,n]
   ·rcases uca nuq with K|⟨K,j⟩
    ·linarith only[A,E,F,P,O,N,B,ut,d,s,g,hs,lmu,I,y71,w71,S,n,K]
    ·rcases h.cash67 with f|⟨f,l⟩
     ·rcases h.vCases with W|⟨W,YL,YK,YJ,YI,YD⟩
      ·rcases step53 k (0) with Q|Q
       ·linarith only[A,E,U,h.b0,O,N,B,re,ut,s,hk,I,y71,w71,S,K,j,f,Q]
       ·linarith only[A,E,F,P,N,B,un,ut,o,s,hk,I,y71,w71,S,K,j,W,Q]
      ·linarith only[A,E,F,P,O,N,B,C,s,hs,rv,I,y71,w71,S,K,j,W,YD]
     ·linarith only[A,E,F,P,O,N,B,un,x,o,s,hs,I,y71,w71,S,K,j,f,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have C:=high.eq
  have E:=h.q.hv.2
  have F:=h.q.hv.1
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.pay.pos
  have N:=h.cz
  have P:=h.q.hi
  have S:=h.bi
  have V:=h.pay.pole.1
  have W:=high.w2
  have YB:=h.so
  have YC:=h.b0
  have YG:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,U,o,YL⟩|⟨D,U,o⟩|⟨D,U,o⟩|⟨D,U⟩|⟨D,U,o,YL⟩|⟨D,U,o⟩|⟨D,U,o,_⟩|⟨D,U⟩
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x,YD⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,E,YG,YC,YB,hg,hw,C,D]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,E,YG,YC,YB,hg,hw,C,D]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x⟩:=uqj (extra) D (by decide)
    linarith only[A,J,B,F,YC,N,M,V,ut,av,hg,hw,C,la,D,U,o,x,j]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f⟩:=uqk (extra) D (by decide)
    rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
    ·rcases ubS h.q.hp (by decide) (115) with O|O
     ·rcases h.vCases with Q|⟨Q,m,YF,YA,YM,YQ⟩
      ·rcases ubS h.q.hp (by decide) (114) with YE|YE
       ·linarith only[A,B,F,E,YG,YC,YB,hg,C,D,YE]
       ·linarith only[A,J,K,B,P,S,YB,N,M,ut,av,ay,I,D,U,f,j,R,Q,YE]
      ·linarith only[A,B,hg,C,D,O,m,YA]
     ·linarith only[A,J,K,P,E,S,N,V,h.pay.floor,av,ay,ie,C,I,D,U,f,j,R,O]
    ·rcases h.cash67 with O|⟨O,s⟩
     ·rcases h.vCases with Q|⟨Q,m,YF,YA,YM,YQ⟩
      ·linarith only[A,J,K,B,P,S,YB,N,M,ut,ya,hg,C,D,U,f,j,R,O,Q]
      ·linarith only[A,ya,R,m]
     ·linarith only[A,J,K,B,P,F,S,YB,N,M,av,ya,hg,C,D,U,f,j,R,O]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x,YD⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (101) with R|R
    ·linarith only[A,B,F,E,YG,YC,YB,hg,C,D,R]
    ·rcases h.vCases with O|⟨O,s,YI,YH,YP,YO⟩
     ·rcases h.cash67 with Q|⟨Q,m⟩
      ·rcases ubS h.q.hp (by decide) (102) with YE|YE
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YN|YN
        ·linarith only[A,J,B,P,S,N,M,ut,C,la,I,D,U,YL,YD,j,R,O,Q]
        ·linarith only[A,B,F,E,YC,YB,ya,hg,C,D,YE,YN]
       ·linarith only[A,J,B,P,S,YB,N,M,ut,I,D,U,YL,YD,j,O,Q,YE]
      ·linarith only[A,J,B,P,F,YC,YB,N,M,av,hg,C,la,D,U,YL,YD,j,Q]
     ·linarith only[A,J,B,P,E,S,YB,N,M,V,hg,C,D,U,YL,YD,j,s,YO]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with R|R
    ·rcases step53 i (0) with O|O
     ·linarith only[A,B,F,YG,YC,hg,C,la,D,R,O]
     ·rcases ubS h.q.hp (by decide) (88) with Q|Q
      ·linarith only[A,B,F,E,YG,YC,YB,hg,C,D,Q]
      ·linarith only[A,J,K,B,E,YB,N,M,ut,av,hg,C,la,D,o,x,j,O,Q]
    ·rcases h.cash67 with O|⟨O,s⟩
     ·rcases h.vCases with Q|⟨Q,m,YF,YA,YM,YQ⟩
      ·linarith only[A,J,K,B,P,S,YB,N,M,ut,I,D,o,x,j,R,O,Q]
      ·linarith only[A,J,K,P,E,S,N,M,V,ie,C,I,D,o,x,j,R,m,YQ]
     ·linarith only[A,J,K,B,P,S,YB,N,M,uv,C,I,D,o,x,j,R,O,s]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f,x,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨R,d⟩|⟨R,d,YK,YJ⟩|⟨R,d,YK,YJ⟩|⟨R,d,YK,YJ,YT⟩|⟨R,d,YK,YJ,YT⟩
    ·rcases h.fix with O|⟨O,s,YI⟩
     ·linarith only[A,R,O]
     ·rcases h.cash67 with Q|⟨Q,m⟩
      ·linarith only[A,O,Q]
      ·linarith only[A,J,B,P,S,N,av,yn,ya,C,lm,I,D,U,o,x,j,R,s,m]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·rcases ubS h.q.hp (by decide) (84) with Q|Q
      ·linarith only[A,B,F,E,YG,hg,lm,Q]
      ·rcases h.vCases with YE|⟨YE,YU,Ym,Yj,Yf,YW⟩
       ·linarith only[A,J,S,N,ut,C,lm,I,D,U,o,x,j,R,d,YK,YJ,Q,YE]
       ·linarith only[A,B,E,hg,C,W,O,YE,YU]
     ·linarith only[A,J,P,S,N,un,ut,uv,ie,C,I,D,U,o,x,j,YK,YJ,O]
    ·rcases h.vCases with O|⟨O,s,YI,YH,YP,YO⟩
     ·rcases ubS h.q.hp (by decide) (84) with Q|Q
      ·linarith only[A,B,E,YG,hg,lm,d,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
       ·rcases step53 i (0) with YN|YN
        ·rcases step53 k (213) with YS|YS
         ·linarith only[A,C,lm,I,D,d,O,YN,YS]
         ·linarith only[A,J,B,YC,S,N,ut,C,I,D,U,o,x,j,R,YJ,O,Q,YS]
        ·linarith only[A,B,d,O,YN]
       ·linarith only[A,J,B,S,N,ut,ya,C,lm,I,D,U,o,x,j,R,d,YJ,O,YE]
     ·linarith only[A,B,P,W,YK,O,s]
    ·linarith only[A,J,F,E,S,N,ut,ie,C,lm,I,D,U,o,x,j,R,d,YJ]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·linarith only[A,F,E,hg,ie,C,lm,d,O]
     ·linarith only[A,J,S,N,ut,ie,C,high.w5,lm,I,D,U,o,x,j,R,YK,YJ,O]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨n,f⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨R,d⟩|R
    ·simp only at d
     rcases h.ubv high with ⟨O,s⟩|⟨O,s,YI,YH⟩|⟨O,s,YI,YH⟩|⟨O,s,YI,YH,YP⟩|⟨O,s,YI,YH,YP⟩
     ·linarith only[A,J,K,B,F,E,S,N,h.pay.floor,av,C,W,lm,I,D,f,d,j,s]
     ·linarith only[A,J,K,B,F,E,S,N,ut,C,W,I,D,f,d,j,O,YI,YH]
     ·rcases h.vCases with Q|⟨Q,m,YF,YA,YM,YQ⟩
      ·linarith only[A,J,K,B,S,N,ut,yn,ya,C,lm,I,D,f,d,j,O,s,YH,Q]
      ·linarith only[A,B,P,W,YI,Q,m]
     ·linarith only[A,J,K,F,E,S,N,ut,ie,C,lm,I,D,f,d,j,O,s,YH]
     ·linarith only[A,J,K,B,F,S,N,ut,ie,C,lm,I,D,f,d,j,O,s,YH]
    ·rcases h.vCases with O|⟨O,s,YI,YH,YP,YO⟩
     ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA,YM⟩|⟨Q,m,YF,YA,YM⟩
      ·linarith only[A,J,K,B,F,E,S,N,h.pay.floor,av,C,W,lm,I,U,f,R,j,m]
      ·linarith only[A,J,K,B,F,E,S,N,ut,C,W,I,U,f,R,j,Q,YF,YA]
      ·linarith only[A,J,K,B,S,N,ut,yn,ya,C,lm,I,U,f,R,j,O,Q,m,YA]
      ·linarith only[A,J,K,F,E,S,N,ut,ie,C,lm,I,U,f,R,j,Q,m,YA]
      ·linarith only[A,J,K,F,E,S,N,ut,ie,C,lm,I,U,f,R,j,Q,m,YA]
     ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA,YM⟩|⟨Q,m,YF,YA,YM⟩
      ·linarith only[A,YP,Q]
      ·linarith only[A,J,K,B,E,S,N,V,C,W,I,U,f,R,j,O,s,YO,YA]
      ·linarith only[A,B,P,W,O,s,YF]
      ·linarith only[A,ie,W,O,s,m]
      ·linarith only[A,ie,W,O,s,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb2 I with g|⟨g,YR⟩|g
   ·rcases ubS h.q.hp (by decide) (191) with n|n
    ·linarith only[A,B,F,E,YG,YC,YB,C,I,g,n]
    ·linarith only[A,K,B,P,YC,N,M,V,ut,av,C,la,I,l,y,y2,j,g,n]
   ·linarith only[A,B,P,F,YC,N,M,V,ut,av,C,la,I,l,y,y2,j,g,YR]
   ·rcases h.ubv high with ⟨n,f⟩|⟨n,f,x,YD⟩|⟨n,f,x,YD⟩|⟨n,f,x,YD,YV⟩|⟨n,f,x,YD,YV⟩
    ·rcases h.cash67 with R|⟨R,d⟩
     ·linarith only[A,n,R]
     ·linarith only[A,K,B,S,N,uv,av,C,W,lm,I,l,y,y2,j,g,n,f,d]
    ·rcases step53 p (373) with R|R
     ·linarith only[A,K,F,E,S,N,ut,C,I,l,y,y2,j,g,n,f,x,YD,R]
     ·rcases h.vCases with O|⟨O,s,YI,YH,YP,YO⟩
      ·linarith only[A,K,B,S,N,ut,yn,ya,C,I,l,y,y2,j,g,n,x,YD,R,O]
      ·linarith only[A,K,B,E,S,N,V,C,W,I,l,y,y2,j,g,YD,O,s,YO]
    ·rcases h.vCases with R|⟨R,d,YK,YJ,YT,Yn⟩
     ·linarith only[A,K,B,S,N,ut,yn,ya,C,lm,I,l,y,y2,j,g,n,f,YD,R]
     ·linarith only[A,B,P,W,x,R,d]
    ·linarith only[A,K,F,E,S,N,ut,ie,C,lm,I,l,y,y2,j,g,n,f,YD]
    ·linarith only[A,K,B,F,S,N,ut,ie,C,lm,I,l,y,y2,j,g,n,f,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   rcases hb3 I with g|⟨g,YR,Yo⟩|g
   ·linarith only[A,K,B,P,F,YC,N,M,V,ut,av,cm,C,la,I,y,y2,j,g]
   ·rcases h.cash67 with n|⟨n,f⟩
    ·linarith only[A,B,P,YC,N,M,un,ut,av,yn,ya,cm,C,la,I,y,y2,j,g,YR]
    ·linarith only[A,B,P,YC,YB,N,M,av,cm,C,lm,la,I,y,y2,j,g,YR,n]
   ·linarith only[A,K,B,F,E,S,N,h.pay.floor,ut,av,cm,C,W,lm,I,y,y2,j,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,K,B,P,S,N,M,V,ut,av,C,W,lm,la,I,l,y,y2,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5196j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5196 z:=by
 have h:=pay ⟨32076817,21976707,-28216444,5094367,17536483,-22630710,-3861925,0,1443235,-3073847,493128,5121451,-9602313,53011,924625,0,519837⟩ (5915) (300475) ⟨by decide,by decide,by decide,jet75e297k7⟩
 dsimp only [F5196,holds,coords,R5196,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1201900:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75di298k3:JRulesB72 .d .psi 256 ⟨32578190,23818325,-26689640,4911416,18233518,-23144794,-3172843,0,607061,26203571,628590,4197088,-10850956,68820,1046048,1671,284117⟩ 684135 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have F:=h.q.hL
  have G:=h.q.he.1
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.q.hv.2
  have M:=h.pay.pos
  have N:=h.cz
  have P:=h.q.hr
  have Q:=h.limit
  have R:=h.q.he.2
  have W:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,S,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,E,n,m⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩
  ·rcases uqn (mix) D (by decide) with ⟨YA,V,YD,g⟩|⟨YA,V,YD,g,YC⟩
   ·rcases h.ucJ with ⟨f,l⟩|⟨f,l⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩
    ·linarith only[A,B,G,W,J,N,M,un,ue,s,S,D,E,n,m,g,f]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·rcases h.neg hz with U|⟨U,YF⟩
      ·rcases step53 i (0) with YI|YI
       ·linarith only[A,B,P,h.b0,J,N,M,re,un,d,s,S,D,E,n,m,g]
       ·rcases step53 k (-1) with YH|YH
        ·linarith only[A,B,C,P,h.so,N,M,h.pay.pole.1,uk,ez,E,n,m,YA,g,YI,YH]
        ·linarith only[A,B,C,P,J,N,M,h.pay.pole.1,ez,s,D,E,n,m,g,YI,YH]
      ·linarith only[A,B,W,J,N,M,re,un,d,s,YE,D,E,n,m,g,U]
     ·linarith only[A,B,W,J,N,M,d,uv,ez,S,kz,E,n,m,g,f,O]
    ·linarith only[A,B,R,W,J,N,M,d,ez,S,D,E,n,m,g,f,l,YB]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with O|O
     ·linarith only[A,B,R,W,J,N,M,d,ez,S,D,E,n,m,g,f,l,YB]
     ·linarith only[A,B,R,W,C,J,N,M,d,ya,S,D,E,n,m,g,f,l,O]
    ·linarith only[A,B,R,W,J,N,M,d,ez,S,D,E,n,m,g,f,l,YB]
    ·linarith only[A,B,R,C,J,N,d,ez,S,D,E,n,m,g,f,l,YB,YG]
    ·linarith only[A,B,C,J,h.so,N,d,ez,S,D,E,n,m,g,f,l,YB,YG]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
    ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩
     ·linarith only[A,B,G,W,J,M,un,ue,s,S,D,E,n,m,g,YC,O]
     ·linarith only[A,B,W,C,J,M,un,d,s,S,YE,D,E,n,m,g,YC]
     ·linarith only[A,B,R,W,J,M,d,ez,S,D,E,n,m,g,YC,O,j,x]
     ·linarith only[A,B,R,W,J,M,d,ez,S,D,E,n,m,g,YC,O,j,x]
     ·linarith only[A,B,R,W,J,M,d,ez,S,D,E,n,m,g,YC,O,j,x]
     ·linarith only[A,B,R,C,J,d,ez,S,D,E,n,m,g,YC,O,j,x,o]
     ·linarith only[A,B,C,J,h.so,d,ez,S,D,E,n,m,g,YC,O,j,x,o]
    ·linarith only[A,B,R,W,J,M,Q,d,ya,ez,s,S,D,E,n,m,g,YC,f]
  ·rcases uhz (mix) D (by decide) with ⟨YA,V⟩|⟨YA,V,YD⟩
   ·rcases h.noGPay with f|⟨f,l⟩|f
    ·linarith only[A,G,C,K,h.b0,h.so,az,hz.hw,D,f]
    ·rcases h.uCases with O|⟨O,j,x,o,YJ⟩
     ·linarith only[A,B,F,I,C,P,J,N,h.pay.floor,ez,S,az,hz.hw,D,E,V,l,O]
     ·linarith only[A,B,F,I,G,C,K,J,N,h.pay.floor,s,S,az,D,E,V,l,O]
    ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩
     ·linarith only[A,B,F,I,G,C,K,P,J,N,av,s,S,D,E,V,f,j]
     ·linarith only[A,B,F,I,R,C,J,N,Q,un,d,ez,s,D,E,V,f,j]
     ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,o]
     ·rcases h.ucM with U|U|U|U|⟨U,YF⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,j,U]
      ·linarith only[A,B,F,I,W,C,P,J,N,un,d,s,S,D,E,V,o,U]
      ·linarith only[A,B,F,I,G,J,N,Q,d,ez,s,S,hz.hw,D,E,V,O,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,YF]
      ·linarith only[A,B,F,I,C,K,P,J,N,d,ez,S,D,E,V,O,o,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
     ·linarith only[A,B,F,I,C,K,P,J,N,d,ez,S,D,E,V,O,x,o]
     ·rcases h.zero67 with U|U|U|⟨U,YF⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,j,U]
      ·linarith only[A,B,F,I,G,J,N,Q,d,ez,s,S,hz.hw,D,E,V,O,U]
      ·linarith only[A,B,F,I,C,K,P,J,N,Q,d,S,D,E,V,O,U,YF]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,d,S,D,E,V,O,o,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
     ·rcases h.zero67 with U|U|U|⟨U,YF⟩|U|U|U
      ·linarith only[A,O,U]
      ·linarith only[A,j,U]
      ·linarith only[A,B,F,I,G,J,N,Q,d,ez,s,S,hz.hw,D,E,V,O,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,YF]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,d,S,D,E,V,O,o,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
      ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,U]
   ·linarith only[A,B,F,I,G,C,K,J,h.pay.floor,um,rb,s,S,az,D,E,V,YD]
  ·obtain ⟨YA,V⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with f|⟨f,l⟩|f
   ·linarith only[A,G,C,K,h.b0,h.so,az,hz.hw,D,f]
   ·linarith only[A,B,F,I,G,C,P,J,N,h.pay.floor,av,ez,s,S,D,E,V,l]
   ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩
    ·linarith only[A,B,F,I,G,C,K,P,J,N,av,s,S,D,E,V,f,j]
    ·linarith only[A,B,F,I,R,C,J,N,Q,un,d,ez,s,D,E,V,f,j]
    ·linarith only[A,B,F,I,G,C,K,P,J,N,Q,d,S,D,E,V,O,o]
    ·linarith only[A,B,F,I,R,C,J,N,Q,un,d,ez,s,S,D,E,V,o]
    ·linarith only[A,B,F,I,C,K,P,J,N,d,ez,S,D,E,V,O,x,o]
    ·linarith only[A,B,F,I,R,W,J,N,Q,un,d,ez,s,D,E,V,f,o]
    ·linarith only[A,B,F,I,R,W,J,N,Q,un,d,ez,s,D,E,V,f,o]
  ·obtain ⟨YA,V⟩:=ugT (mix) D (by decide)
   linarith only[A,B,F,I,G,C,K,J,N,h.pay.floor,um,rb,s,S,az,D,E,V]
  ·rcases uqo (mix) D (by decide) with ⟨YA,V,YD⟩|⟨YA,V,YD⟩|⟨YA,V⟩
   ·rcases h.cash67 with f|⟨f,l⟩
    ·linarith only[A,B,F,R,W,J,N,M,d,ez,kz,YE,D,E,V,YD,f]
    ·linarith only[A,B,F,W,J,N,M,av,uk,ez,kz,YE,D,E,V,YD,f,l]
   ·linarith only[A,B,F,I,W,J,M,d,uv,uk,ez,kz,YE,D,E,V,YD]
   ·linarith only[A,B,F,I,W,J,N,M,d,uv,uk,ez,kz,YE,E,YA,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,o,x,W,uk,ur,ue,d,g,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.hX
  have J:=h.q.hL
  have K:=h.pay.pole.1
  have M:=h.q.hv.2
  have O:=h.cz
  have P:=h.bi
  have j:=h.so
  have m:=h.q.hv.1
  have n:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,E⟩|⟨B,E⟩|⟨B,E,S⟩|⟨B,E,S⟩|⟨B,E⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨R,N⟩|⟨R,N,Q⟩
   ·rcases hf with I|I
    ·linarith only[A,J,F,D,M,h.q.hK,P,O,K,h.pay.floor,W,uk,U,V,f,lf,E,N,I]
    ·linarith only[A,J,F,n,D,m,P,j,O,C,K,W,d,g,U,V,B,E,N,I]
   ·rcases hf with I|I
    ·linarith only[A,J,F,D,M,P,j,O,C,o,x,U,V,f,E,R,Q,I]
    ·linarith only[A,J,F,n,D,m,P,j,O,C,K,W,d,g,U,V,B,E,Q,I]
  ·obtain ⟨R,N,Q⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[A,J,F,D,M,P,j,O,C,o,x,U,V,f,B,E,Q,I]
   ·rcases h.far1 V more B with s|s
    ·linarith only[A,J,n,D,m,P,j,O,C,K,W,d,g,U,V,B,E,Q,I,s]
    ·linarith only[A,J,F,n,D,m,P,j,O,C,K,W,d,g,U,B,E,Q,I,s]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨R,N,Q⟩|⟨R,N⟩
   ·rcases hf with I|I
    ·linarith only[A,F,D,M,P,j,O,C,o,x,U,V,f,B,S,N,Q,I]
    ·linarith only[A,F,D,P,j,O,C,l,o,W,U,V,f,gr,S,R,N,Q,I]
   ·linarith only[A,J,F,D,M,P,O,h.pay.floor,o,x,W,U,f,hw,gr,her,S,R,N]
  ·obtain ⟨R,N⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,J,F,D,M,P,O,h.pay.floor,o,x,W,U,f,hw,gr,her,B,S,N]
  ·obtain ⟨R,N⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,J,F,D,M,P,O,h.pay.floor,o,x,W,U,f,hw,gr,her,B,E,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,S,m,f,d,o,ue,n,j,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.he.1
  have K:=h.cz
  have N:=h.bi
  have P:=h.so
  have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (134) with O|O
     ·linarith only[A,F,D,W,N,P,K,B,C,f,n,j,V,hs,hL,hX,wx0,wx1,wx3,E,O]
     ·linarith only[A,F,I,D,N,P,K,B,S,f,U,hs,hL,hX,J,wx0,wx1,wx3,E,O]
    ·linarith only[A,F,D,N,K,B,C,S,m,V,U,hk,hs,hL,hX,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[A,F,I,D,W,N,P,K,B,C,f,n,j,V,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·linarith only[A,F,D,N,K,B,C,S,m,V,U,hk,hs,wx0,wx1,wx2,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[A,F,I,D,W,N,P,K,B,C,f,n,j,V,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·rcases h.cash67 with O|⟨O,g⟩
     ·linarith only[A,F,h.b0,N,P,K,B,x,S,m,V,U,hs,wx0,wx1,wx2,wx3,wx7,E]
     ·linarith only[A,F,I,D,N,P,K,B,m,V,U,hs,wx0,wx1,wx2,wx3,wx7,E,O]
   ·rcases nu with E|E
    ·linarith only[A,F,I,D,N,P,K,B,C,x,f,o,hk,rv,lmu,xmu,J,wx2,wx5,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,F,I,D,N,K,B,C,S,d,o,hs,rv,J,wx0,wx1,wx2,wx5]
     ·linarith only[A,F,D,N,P,K,B,h.limit,S,o,j,U,hs,rv,J,wx0,wx1,wx2,wx5,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[A,I,D,W,N,P,K,B,C,f,n,j,s,hs,hL,hX,lmu,J,y71,w71,Q]
   ·rcases uca nuq with E|⟨E,l⟩
    ·linarith only[A,D,N,P,K,B,C,S,m,s,U,hs,lmu,xmu,J,y71,w71,Q,E]
    ·linarith only[A,I,D,N,K,B,S,d,o,s,U,hs,rv,xmu,J,y71,w71,Q,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.q.hX
  have I:=h.q.he.1
  have J:=h.pay.pos
  have K:=h.q.hL
  have N:=h.cz
  have Q:=h.bi
  have R:=h.pay.pole.1
  have U:=h.q.hi
  have W:=high.w2
  have j:=h.q.hv.2
  have s:=h.so
  have YB:=h.q.he.2
  have YH:=high.w5
  have YI:=h.b0
  have YJ:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,l⟩|⟨M,l⟩|⟨M,l⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨F,P,S,YF⟩|⟨F,P,S⟩|⟨F,P,S⟩|⟨F,P⟩|⟨F,P,S,YF⟩|⟨F,P,S⟩|⟨F,P,S,_⟩|⟨F,P⟩
   ·obtain ⟨YA,m,f,YD⟩:=compatibleMain67x0 (extra) F (by decide)
    linarith only[A,C,j,YJ,YI,s,hg,hw,B,F]
   ·obtain ⟨YA,m,f⟩:=compatibleMain67x1 (extra) F (by decide)
    linarith only[A,C,j,YJ,YI,s,hg,hw,B,F]
   ·obtain ⟨YA,m,f⟩:=uqj (extra) F (by decide)
    linarith only[A,D,E,C,YI,s,N,J,R,av,yn,ya,hg,ie,hw,B,F,P,S,f]
   ·have ineq:=ex rfl rfl M F
    obtain ⟨YA,m⟩:=uqk (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (115) with V|V
    ·rcases step53 i (0) with O|O
     ·rcases step53 e (0) with o|o
      ·linarith only[A,C,YJ,YI,s,hg,B,F,V,O,o]
      ·linarith only[A,D,K,E,C,YI,Q,N,J,R,ut,av,hg,B,la,F,P,ineq,o]
     ·linarith only[A,D,K,E,C,s,N,J,ut,av,yn,ya,hg,ie,B,la,F,P,ineq,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,D,K,E,I,U,Q,N,J,ut,av,ay,ie,B,M,F,P,ineq,V,O]
     ·linarith only[A,D,K,E,I,U,Q,s,N,J,ut,av,ie,B,M,F,P,ineq,V]
   ·obtain ⟨YA,m,f,YD⟩:=uql (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (102) with V|V
    ·rcases step53 i (0) with O|O
     ·linarith only[A,D,C,YI,N,J,R,av,yn,ya,hg,B,la,F,P,S,YF,YD,V,O]
     ·linarith only[A,D,C,s,N,J,ut,av,yn,ya,hg,ie,B,la,F,P,S,YF,YD,O]
    ·linarith only[A,D,I,U,Q,s,N,J,ut,av,ie,B,M,F,P,S,YF,YD,V]
   ·obtain ⟨YA,m,f⟩:=uqm (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (89) with V|V
    ·rcases step53 i (0) with O|O
     ·linarith only[A,YB,C,YJ,YI,hg,B,la,F,V,O]
     ·linarith only[A,D,K,C,s,N,J,ut,av,yn,ya,hg,ie,B,la,F,P,S,f,O]
    ·rcases h.ueM high with ⟨O,n⟩|O|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩
     ·rcases h.uCases with o|⟨o,YL,YO,YQ,YP⟩
      ·linarith only[A,D,K,I,U,Q,s,N,J,ie,M,F,P,S,f,V,O,o]
      ·linarith only[A,D,K,I,U,C,Q,s,N,J,uv,hg,B,F,P,S,f,O,YO]
     ·rcases h.cash67 with o|⟨o,YL⟩
      ·linarith only[A,D,K,I,U,Q,N,J,ut,ie,B,M,F,P,S,f,V,O,o]
      ·linarith only[A,D,K,I,U,Q,N,J,av,ie,B,M,F,P,S,f,V,O,o]
     ·rcases ubS h.q.hp (by decide) (90) with o|o
      ·linarith only[A,D,K,U,C,Q,s,N,J,ut,hg,B,F,P,S,f,O,n,o]
      ·linarith only[A,D,K,I,U,Q,s,N,J,ut,ie,M,F,P,S,f,O,o]
     ·linarith only[A,D,K,YB,C,YI,s,N,h.pay.floor,ut,hg,ie,B,F,P,S,f,O,YC]
   ·obtain ⟨YA,m,f,_⟩:=uiO (extra) F (by decide)
    rcases h.ubv high with ⟨V,g⟩|⟨V,g,YG,YE⟩|⟨V,g,YG,YE⟩|⟨V,g,YG,YE,YR⟩|⟨V,g,YG,YE,YR⟩
    ·rcases h.cash67 with O|⟨O,n⟩
     ·linarith only[A,V,O]
     ·linarith only[A,D,E,I,U,Q,N,av,ie,B,W,lm,M,F,P,S,f,V,n]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·rcases step53 i (0) with o|o
      ·linarith only[A,D,E,C,Q,N,ut,yn,ya,hg,B,F,P,S,f,V,YG,YE,O,o]
      ·rcases ubS h.q.hp (by decide) (84) with YK|YK
       ·linarith only[A,YB,C,j,YJ,hg,lm,YK]
       ·linarith only[A,D,E,j,Q,N,ut,ie,B,M,F,P,S,f,V,g,YE,o,YK]
     ·linarith only[A,D,E,U,Q,N,ut,ie,B,M,F,P,S,f,V,g,YG,YE,O]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·linarith only[A,D,E,YB,Q,N,ut,B,W,lm,M,F,P,S,f,V,g,YE,O]
     ·rcases h.vCases with o|⟨o,YL,YO,YQ,YP,YU⟩
      ·linarith only[A,D,E,U,Q,N,ut,B,YH,M,F,P,S,f,V,g,YE,O,o]
      ·linarith only[A,U,B,W,M,YG,O,o,YL]
    ·linarith only[A,D,E,I,C,Q,N,ut,ie,B,lm,M,F,P,S,f,V,g,YE]
    ·rcases ubS h.q.hp (by decide) (86) with O|O
     ·linarith only[A,D,E,I,C,Q,N,ut,ie,B,lm,M,F,P,S,f,V,g,YE]
     ·linarith only[A,D,E,I,C,Q,N,ut,ie,B,YH,M,F,P,S,f,V,YE,O]
   ·obtain ⟨YA,m⟩:=ued (extra) F (by decide)
    rcases se M F with ⟨V,g⟩|V
    ·simp only at g
     rcases h.ubv high with ⟨O,n⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d,YM⟩|⟨O,n,YC,d,YM⟩
     ·linarith only[A,D,K,E,j,Q,N,h.pay.floor,av,yn,ya,ie,B,W,lm,M,F,m,g,n]
     ·linarith only[A,D,K,E,C,Q,N,ut,ie,B,W,M,F,m,g,O,n,YC,d]
     ·linarith only[A,D,K,E,YB,j,Q,N,ut,B,W,YH,lm,M,F,m,g,O,d]
     ·linarith only[A,D,K,E,I,C,Q,N,ut,ie,B,lm,M,F,m,g,O,n,d]
     ·linarith only[A,D,K,E,I,C,Q,N,ut,ie,B,lm,M,F,m,g,O,n,d]
    ·rcases h.ubv high with ⟨O,n⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d,YM⟩|⟨O,n,YC,d,YM⟩
     ·linarith only[A,D,K,E,j,Q,N,h.pay.floor,av,yn,ya,ie,B,W,lm,M,P,m,V,n]
     ·linarith only[A,D,K,E,C,Q,N,ut,ie,B,W,M,P,m,V,O,n,YC,d]
     ·linarith only[A,D,K,E,YB,j,Q,N,ut,B,W,YH,lm,M,P,m,V,O,d]
     ·linarith only[A,D,K,E,I,C,Q,N,ut,ie,B,lm,M,P,m,V,O,n,d]
     ·linarith only[A,D,K,E,I,C,Q,N,ut,ie,B,lm,M,P,m,V,O,n,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 M with x|⟨x,YN⟩|x
   ·linarith only[A,K,E,I,U,C,Q,s,N,J,R,av,yn,ya,B,M,l,y,y2,x]
   ·linarith only[A,E,I,U,C,Q,s,N,J,R,av,yn,ya,B,M,l,y,y2,x,YN]
   ·rcases h.ubv high with ⟨YA,m⟩|⟨YA,m,f,YD⟩|⟨YA,m,f,YD⟩|⟨YA,m,f,YD,YS⟩|⟨YA,m,f,YD,YS⟩
    ·linarith only[A,K,E,j,Q,N,h.pay.floor,av,yn,ya,ie,B,W,lm,M,l,y,y2,x,m]
    ·linarith only[A,K,E,C,Q,N,ut,ie,B,W,M,l,y,y2,x,YA,m,f,YD]
    ·linarith only[A,K,E,YB,j,Q,N,ut,B,W,YH,lm,M,l,y,y2,x,YA,YD]
    ·linarith only[A,K,E,I,C,Q,N,ut,ie,B,lm,M,l,y,y2,x,YA,m,YD]
    ·linarith only[A,K,E,I,C,Q,N,ut,ie,B,lm,M,l,y,y2,x,YA,m,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 M with x|⟨x,YN,YT⟩|x
   ·linarith only[A,K,E,I,U,C,Q,s,N,J,R,av,yn,ya,cm,B,M,y,y2,x]
   ·linarith only[A,I,U,Q,s,N,J,R,av,yn,ya,cm,B,W,lm,M,y,y2,YN,YT]
   ·linarith only[A,K,E,j,Q,N,R,h.pay.floor,av,yn,ya,cm,ie,B,W,lm,M,y,y2,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ubV hb0 (by decide) (21) with x|x
   ·linarith only[A,K,E,I,U,C,Q,s,N,J,R,av,yn,ya,B,M,l,y,y2,x]
   ·linarith only[A,K,E,I,U,C,Q,s,N,J,R,av,yn,ya,B,W,l,y,y2,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5202j (z:Site74) (J:ℚ) (b:J+512≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5202 z:=by
 have h:=pay ⟨32578190,23818325,-26689640,4911416,18233518,-23144794,-3172843,0,607061,26203571,628590,4197088,-10850956,68820,1046048,1671,284117⟩ (684135) (0) ⟨by decide,by decide,by decide,jet75di298k3⟩
 dsimp only [F5202,holds,coords,R5202,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp357k0:MixRules62 .psi 512 ⟨17505231,13842536,-21136984,2449190,14447912,-16896962,-2495634,0,4000000010,45138451,480934,5976108,-7745937,44731,763997,0,297821⟩ 334945:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have D:=h.q.he.1
  have F:=h.q.hL
  have G:=h.bi
  have I:=h.pay.pos
  have J:=h.cz
  have K:=h.limit
  have N:=h.q.hr
  have R:=h.q.hv.2
  have U:=h.q.hi
  have W:=h.q.he.2
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,V,P,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,E,YK,S⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·rcases uqn (mix) C (by decide) with ⟨x,O,YD,n⟩|⟨x,O,YD,n,YJ⟩
   ·rcases h.ucJ with ⟨M,m⟩|⟨M,m⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩
    ·linarith only[A,U,G,J,I,un,ue,V,P,kz,C,E,S,n,M]
    ·rcases ubS h.q.hp (by decide) (0) with f|f
     ·rcases step53 i (0) with s|s
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
       ·linarith only[A,N,h.b0,G,J,I,re,un,j,V,P,C,E,S,n]
       ·linarith only[A,h.b0,G,J,I,K,re,un,j,ya,V,P,C,E,S,n,Q]
      ·rcases step53 k (-1) with Q|Q
       ·linarith only[A,B,N,h.so,J,I,d,uk,o,E,S,x,n,s,Q]
       ·linarith only[A,B,N,G,J,I,d,o,V,C,E,S,n,s,Q]
     ·linarith only[A,U,G,J,I,un,j,uv,o,kz,C,E,S,n,f]
    ·linarith only[A,W,U,G,J,I,j,o,P,C,E,S,n,M,m,YC]
    ·linarith only[A,W,U,G,J,I,j,o,P,C,E,S,n,M,m,YC]
    ·linarith only[A,W,U,G,J,I,j,o,P,C,E,S,n,M,m,YC]
    ·linarith only[A,B,G,J,I,j,o,P,C,E,S,n,M,m,YC,YE]
    ·linarith only[A,B,G,h.so,J,j,o,P,C,E,S,n,M,m,YC,YE]
   ·rcases h.noGPay with M|⟨M,m⟩|M
    ·linarith only[A,U,G,I,d,un,ue,V,P,kz,C,E,S,n,YJ]
    ·linarith only[A,U,G,I,un,ue,V,P,kz,C,E,S,n,YJ,M]
    ·linarith only[A,U,G,I,d,un,ue,V,P,kz,C,E,S,n,YJ]
  ·rcases uhz (mix) C (by decide) with ⟨x,O⟩|⟨x,O,YD⟩
   ·rcases h.cash67 with M|⟨M,m⟩
    ·rcases h.noGPay with f|⟨f,YB⟩|f
     ·linarith only[D,B,R,h.b0,h.so,az,hz.hw,C,f]
     ·linarith only[M,f]
     ·rcases h.ucJ with ⟨s,l⟩|⟨s,l⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩
      ·linarith only[M,s]
      ·linarith only[A,F,D,N,G,J,K,un,j,o,V,C,E,O,f,l]
      ·linarith only[A,F,D,B,N,G,J,K,j,o,P,C,E,O,M,g]
      ·linarith only[A,F,W,B,G,J,K,un,j,o,V,P,C,E,O,g]
      ·linarith only[A,F,D,B,N,G,J,j,o,P,C,E,O,M,YF,g]
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YI⟩|Q|Q|Q
       ·linarith only[M,Q]
       ·linarith only[l,Q]
       ·linarith only[A,F,D,B,N,G,J,K,j,o,P,C,E,O,M,Q]
       ·linarith only[A,F,D,B,R,N,G,J,K,j,P,C,E,O,M,YI]
       ·linarith only[A,F,D,B,R,N,G,J,j,P,C,E,O,M,g,Q]
       ·linarith only[A,F,D,B,R,N,G,J,K,j,P,C,E,O,M,Q]
       ·linarith only[A,F,D,B,R,G,J,K,un,j,V,P,C,E,O,Q]
      ·rcases h.zero67 with Q|Q|Q|⟨Q,YI⟩|Q|Q|Q
       ·linarith only[M,Q]
       ·linarith only[l,Q]
       ·linarith only[A,F,D,B,G,J,K,un,j,o,V,P,C,E,O,Q]
       ·linarith only[A,F,D,B,R,N,G,J,K,j,P,C,E,O,M,YI]
       ·linarith only[A,F,D,B,R,N,G,J,j,P,C,E,O,M,g,Q]
       ·linarith only[A,F,D,B,R,N,G,J,K,j,P,C,E,O,M,Q]
       ·linarith only[A,F,D,B,R,G,J,K,un,j,V,P,C,E,O,Q]
    ·linarith only[A,F,D,U,B,N,G,J,av,yn,ya,P,C,E,O,M,m]
   ·linarith only[A,F,D,B,G,um,j,rb,o,V,P,C,E,O,YD]
  ·obtain ⟨x,O⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with M|⟨M,m⟩|M
   ·linarith only[D,B,R,h.b0,h.so,az,hz.hw,C,M]
   ·linarith only[A,F,D,B,N,G,J,h.pay.floor,av,o,V,P,C,E,O,m]
   ·rcases h.ucJ with ⟨f,YB⟩|⟨f,YB⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩
    ·linarith only[A,F,D,B,N,G,J,av,o,V,P,C,E,O,M,YB]
    ·linarith only[A,F,D,N,G,J,K,un,j,o,V,C,E,O,M,YB]
    ·linarith only[A,F,D,B,N,G,J,K,j,o,P,C,E,O,f,YA]
    ·linarith only[A,F,W,B,G,J,K,un,j,o,V,P,C,E,O,YA]
    ·linarith only[A,F,D,B,N,G,J,j,o,P,C,E,O,f,YG,YA]
    ·linarith only[A,F,B,R,G,J,K,un,j,o,V,C,E,O,M,YA]
    ·linarith only[A,F,B,R,G,J,K,un,j,o,V,C,E,O,M,YA]
  ·obtain ⟨x,O⟩:=ugT (mix) C (by decide)
   linarith only[A,F,D,B,G,J,um,j,rb,o,V,P,C,E,O]
  ·rcases uqo (mix) C (by decide) with ⟨x,O,YD⟩|⟨x,O,YD⟩|⟨x,O⟩
   ·linarith only[A,F,W,U,G,J,I,j,uk,o,kz,YH,C,E,YD]
   ·linarith only[A,F,W,U,G,I,j,uk,o,kz,YH,C,E,O,YD]
   ·linarith only[A,F,W,U,G,h.so,J,I,j,uk,o,YH,E,x,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R U hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,x,W,o,f,s,d,l,m,n,ay,S,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have E:=h.q.hL
  have I:=h.q.hi
  have J:=h.pay.pos
  have M:=h.cz
  have P:=h.q.hv.1
  have V:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,F⟩|⟨N,F,O⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with j|j
     ·linarith only[E,A,P,h.q.hK,V,M,W,s,S,R,U,lf,D,F,K,j]
     ·linarith only[E,A,P,V,M,B,h.pay.floor,f,s,m,n,S,R,U,D,F,K,j]
    ·linarith only[E,A,I,P,h.b0,h.so,M,J,B,f,m,n,S,R,C,D,F,K]
   ·rcases hf with K|K
    ·linarith only[E,A,I,V,h.so,M,J,x,W,S,R,U,D,N,O,K]
    ·linarith only[E,A,I,P,h.b0,h.so,M,J,B,f,m,n,S,R,C,D,O,K]
  ·obtain ⟨N,F,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[E,A,I,V,h.so,M,J,W,o,S,R,U,C,D,O,K]
   ·linarith only[E,A,I,P,h.b0,h.so,M,J,B,f,m,n,S,R,C,D,O,K]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,F,O⟩|⟨N,F⟩
   ·linarith only[A,I,V,M,J,W,o,S,R,U,ef,gr,C,Q,F,O]
   ·linarith only[E,A,I,V,M,B,h.pay.floor,W,f,S,R,U,hw,gr,Q,N,F]
  ·obtain ⟨N,F⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[E,A,I,V,M,B,h.pay.floor,W,f,S,R,U,hw,gr,C,Q,F]
  ·obtain ⟨N,F⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[E,A,I,V,M,B,h.pay.floor,W,f,S,R,U,hw,gr,C,D,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P f hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,s,m,W,o,V,x,j,d,S,U,ay,n,l⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.cz
  have K:=h.bi
  have N:=h.so
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,K,N,J,A,C,V,S,U,P,hs,hL,wx0,wx1,wx3,E]
    ·linarith only[I,B,D,K,N,J,A,m,W,P,f,hs,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,K,N,J,A,C,V,S,U,P,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,B,D,K,N,J,A,m,W,P,f,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,K,N,J,A,C,V,S,U,P,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,B,D,K,N,J,A,m,W,P,f,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hs,K,J,A,C,V,j,S,U,hs,rv,lmu,F,wx2,wx5,E]
    ·linarith only[I,B,D,h.q.hr,h.q.hs,K,J,A,C,j,f,hs,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,D,O,K,N,J,A,C,V,S,U,n,hs,hL,lmu,F,y71,w71,Q]
   ·linarith only[B,D,h.q.hs,K,N,J,A,W,j,n,hs,rv,lmu,F,y71,w71,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.q.hL
  have K:=h.cz
  have N:=h.bi
  have R:=h.pay.pole.1
  have U:=high.w2
  have V:=h.so
  have W:=h.q.hi
  have s:=h.b0
  have YG:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YE⟩|⟨J,YE⟩|⟨J,YE⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,O,P,YD⟩|⟨D,O,P⟩|⟨D,O,P⟩|⟨D,O⟩|⟨D,O,P,YD⟩|⟨D,O,P⟩|⟨D,O,P,_⟩|⟨D,O⟩
   ·obtain ⟨YC,f,S,YH⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[B,h.q.hv.2,h.q.ha,s,V,hg,hw,A,D]
   ·obtain ⟨YC,f,S⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[B,h.q.hv.2,h.q.ha,s,V,hg,hw,A,D]
   ·obtain ⟨YC,f,S⟩:=uqj (extra) D (by decide)
    linarith only[C,B,s,V,K,E,R,av,yn,ya,hg,m,hw,A,D,O,P,S]
   ·obtain ⟨YC,f⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (230) with Q|Q
    ·linarith only[C,I,B,s,V,K,E,R,av,yn,ya,hg,m,A,D,O,f,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[C,I,F,W,N,K,E,g,av,ay,m,A,J,D,O,f,Q,M]
     ·linarith only[C,I,F,W,N,V,K,E,g,av,m,A,J,D,O,f,Q]
   ·obtain ⟨YC,f,S,YH⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (204) with Q|Q
    ·linarith only[C,B,s,V,K,E,R,av,yn,ya,hg,m,A,D,O,YD,YH,Q]
    ·rcases step53 k (307) with M|M
     ·linarith only[C,B,s,V,K,E,g,av,m,A,J,D,O,YD,YH,Q,M]
     ·linarith only[C,F,W,N,K,E,R,un,av,hg,m,A,D,O,YD,YH,M]
   ·obtain ⟨YC,f,S⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (179) with Q|Q
    ·rcases step53 i (0) with M|M
     ·rcases step53 e (0) with n|n
      ·linarith only[B,h.q.ha,s,V,hg,A,D,Q,M,n]
      ·linarith only[C,I,B,s,N,K,E,R,g,av,hg,A,la,D,P,S,n]
     ·rcases ubS h.q.hp (by decide) (178) with n|n
      ·linarith only[h.q.he.2,B,h.q.hv.2,h.q.ha,s,V,hg,A,D,n]
      ·rcases h.ueM high with ⟨x,YJ⟩|x|⟨x,YJ,YM,YP⟩|⟨x,YJ,YM,YP⟩
       ·linarith only[C,I,B,N,V,K,E,av,hg,m,A,D,P,S,M,n,x]
       ·linarith only[C,I,B,N,K,E,g,av,m,A,J,D,P,S,M,n,x]
       ·linarith only[C,I,B,V,K,E,g,hg,m,A,D,P,S,M,n,x,YJ]
       ·linarith only[h.q.he.2,B,s,V,hg,A,D,Q,YM]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·linarith only[C,I,F,W,N,K,E,g,av,ay,m,A,J,D,P,S,Q,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with n|n
      ·rcases step53 i (0) with x|x
       ·rcases h.cash67 with YF|⟨YF,YO⟩
        ·rcases step53 k (333) with YA|YA
         ·linarith only[B,s,V,m,D,Q,x,YA]
         ·linarith only[C,I,F,s,N,K,E,g,ya,hg,m,A,D,P,S,M,YF,YA]
        ·rcases h.uCases with YA|⟨YA,YT,YN,YS,YR⟩
         ·linarith only[C,I,F,s,N,V,K,E,m,J,D,P,S,Q,YF,YA]
         ·rcases ubS h.q.hp (by decide) (180) with YI|YI
          ·linarith only[C,I,B,s,V,K,E,uv,hg,A,D,P,S,x,YF,YN,YI]
          ·linarith only[C,I,F,s,N,K,uv,ay,A,J,D,P,S,n,YF,YO,YA,YI]
       ·linarith only[C,I,B,N,K,E,um,g,ay,m,A,J,D,P,S,Q,n,x]
      ·rcases ubS h.q.hp (by decide) (180) with x|x
       ·linarith only[C,I,B,s,V,K,E,um,g,ya,hg,m,A,D,P,S,n,x]
       ·linarith only[C,I,F,W,N,V,K,E,g,uv,m,J,D,P,S,x]
   ·obtain ⟨YC,f,S,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨Q,o⟩|⟨Q,o,YL,l⟩|⟨Q,o,YL,l⟩|⟨Q,o,YL,l,YQ⟩|⟨Q,o,YL,l,YQ⟩
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[C,B,N,K,h.pay.floor,av,m,A,U,lm,J,D,O,P,S,o,M]
     ·linarith only[C,F,B,N,K,h.pay.floor,av,m,A,lm,J,D,O,P,S,o,M]
    ·rcases ubS h.q.hp (by decide) (170) with M|M
     ·linarith only[C,B,N,K,g,yn,ya,m,A,U,J,D,O,P,S,Q,l,M]
     ·rcases step53 p (1679) with n|n
      ·linarith only[C,B,N,K,g,m,A,J,D,O,P,S,Q,o,l,M,n]
      ·linarith only[C,F,W,N,K,g,m,A,J,D,O,P,S,Q,o,M,n]
    ·linarith only[C,W,N,K,g,m,U,YG,lm,J,D,O,P,S,Q,o,l]
    ·rcases ubS h.q.hp (by decide) (171) with M|M
     ·linarith only[C,B,N,K,g,m,A,lm,J,D,O,P,S,Q,o,l,M]
     ·linarith only[C,F,B,N,K,g,m,A,YG,J,D,O,P,S,Q,l,M]
    ·rcases ubS h.q.hp (by decide) (171) with M|M
     ·linarith only[C,B,N,K,g,m,A,lm,J,D,O,P,S,Q,o,l,M]
     ·linarith only[C,F,B,N,K,g,m,A,YG,J,D,O,P,S,Q,l,M]
   ·obtain ⟨YC,f⟩:=ued (extra) D (by decide)
    rcases se J D with ⟨Q,o⟩|Q
    ·simp only at o
     rcases h.ubv high with ⟨M,j⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d,YK⟩|⟨M,j,YB,d,YK⟩
     ·linarith only[C,I,F,B,N,K,h.pay.floor,av,m,A,U,lm,J,D,f,o,j]
     ·linarith only[C,I,F,B,N,K,g,m,A,U,J,D,f,o,M,j,d]
     ·linarith only[C,I,W,N,K,g,m,U,YG,lm,J,D,f,o,M,j,d]
     ·linarith only[C,I,F,B,N,K,g,m,A,lm,J,D,f,o,M,j,d]
     ·linarith only[C,I,F,B,N,K,g,m,A,lm,J,D,f,o,M,j,d]
    ·rcases h.ubv high with ⟨M,j⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d,YK⟩|⟨M,j,YB,d,YK⟩
     ·linarith only[C,I,F,B,N,K,h.pay.floor,av,m,A,U,lm,J,O,f,Q,j]
     ·linarith only[C,I,F,N,K,g,yn,ya,m,A,U,J,O,f,Q,M,j,d]
     ·linarith only[C,I,W,N,K,g,m,U,YG,lm,J,O,f,Q,M,j,d]
     ·linarith only[C,I,F,B,N,K,g,m,A,lm,J,O,f,Q,M,j,d]
     ·linarith only[C,I,F,B,N,K,g,m,A,lm,J,O,f,Q,M,j,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[I,F,W,N,V,K,E,R,un,av,A,U,lm,J,YE,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[I,F,W,N,V,K,E,R,un,av,cm,A,U,lm,J,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[I,F,W,N,V,K,E,R,un,av,A,U,lm,J,YE,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5068 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F5068 z:=by
 have h:=pay ⟨17505231,13842536,-21136984,2449190,14447912,-16896962,-2495634,0,4000000010,45138451,480934,5976108,-7745937,44731,763997,0,297821⟩ (334945) ⟨by decide,by decide,by decide,cast75xp357k0⟩
 dsimp only [F5068,holds,coords,R5068,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh466k19:Rules53 .p 256 ⟨90503508,90503508,-102147363,19187823,48953485,-68141168,-17787670,0,4000000010,190200714,1409826,15582877,-22974919,469600,824494,1892470,2333276⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have F:=h.q.hi
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have M:=h.limit
  have N:=h.pay.pos
  have P:=h.q.hr
  have W:=h.pay.pole.1
  have x:=h.q.hv.2
  have YC:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,f,O,kz,d,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,E,Q,U⟩|⟨D,E,Q,U,YE⟩|⟨D,E⟩|⟨D,E,Q⟩|⟨D,E⟩|⟨D,E,Q⟩|⟨D,E,Q⟩|⟨D,E⟩
  ·rcases h.ucJ with ⟨S,j⟩|⟨S,j⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩
   ·linarith only[B,F,J,N,un,ue,f,O,d,D,E,Q,U,S]
   ·rcases h.neg hz with o|⟨o,YD⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[B,F,A,h.b0,h.so,J,N,un,V,f,O,D,E,Q,U]
     ·linarith only[B,F,A,J,N,M,V,ya,O,D,E,Q,U,S,o,R]
    ·linarith only[B,F,J,N,un,V,ue,f,d,D,E,Q,U,o]
   ·linarith only[B,YC,F,J,N,V,l,O,D,E,Q,U,S,j,s]
   ·linarith only[B,YC,F,J,N,V,l,O,D,E,Q,U,S,j,s]
   ·linarith only[B,YC,F,J,N,V,l,O,D,E,Q,U,S,j,s]
   ·linarith only[B,YC,F,A,J,V,O,D,E,Q,U,S,j,s,g]
   ·linarith only[B,F,A,J,V,l,O,D,E,Q,U,S,j,s,g]
  ·linarith only[B,F,N,W,un,ue,f,O,d,D,E,Q,U,YE]
  ·rcases ubS h.q.hp (by decide) (18) with S|S
   ·rcases h.noGPay with o|⟨o,YD⟩|o
    ·linarith only[A,x,l,az,hz.hw,D,S,o]
    ·linarith only[B,G,I,C,A,x,P,J,h.pay.floor,av,f,O,D,E,YD]
    ·rcases h.ucJ with ⟨R,m⟩|⟨R,m⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩
     ·linarith only[B,G,I,C,A,x,P,J,av,f,O,D,E,o,m]
     ·linarith only[B,G,I,F,J,M,un,V,uv,l,f,D,E,o,m]
     ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,n]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[m,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,YA]
      ·linarith only[B,G,I,C,F,P,J,V,O,hz.hw,D,E,R,n,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
     ·linarith only[B,G,I,A,J,un,V,ue,yn,ya,f,O,D,E,YB,n]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[m,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,YA]
      ·linarith only[B,G,I,C,F,A,P,J,V,O,D,E,R,n,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
      ·linarith only[B,G,I,C,F,A,J,M,un,V,f,O,D,E,K]
     ·rcases h.zero67 with K|K|K|⟨K,YA⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[m,K]
      ·linarith only[B,G,I,C,F,A,J,M,un,V,f,O,D,E,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,YA]
      ·linarith only[B,G,I,C,F,A,P,J,V,O,D,E,R,n,K]
      ·linarith only[B,G,I,C,F,A,P,J,M,V,O,D,E,R,K]
      ·linarith only[B,G,I,C,F,A,J,M,un,V,f,O,D,E,K]
   ·linarith only[B,G,I,C,A,x,J,h.pay.floor,um,V,O,az,D,E,S]
  ·linarith only[B,G,I,C,A,um,V,rb,l,f,O,D,E,Q]
  ·rcases h.noGPay with S|⟨S,j⟩|S
   ·linarith only[C,A,x,h.b0,h.so,az,hz.hw,D,S]
   ·linarith only[B,G,I,C,A,P,J,h.pay.floor,av,l,f,O,D,E,j]
   ·linarith only[B,G,I,C,A,J,W,V,av,l,f,O,D,E,S]
  ·linarith only[B,G,F,h.b0,h.so,J,N,W,V,uk,l,d,D,E,Q]
  ·linarith only[B,G,I,F,h.b0,h.so,N,W,V,uk,l,d,D,E,Q]
  ·linarith only[B,G,I,F,h.b0,h.so,J,N,W,V,uk,l,d,D,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,m,n,P,U,Q,f,j,o,V,W,d,O,x⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hi
  have K:=h.q.hX
  have R:=h.cz
  have S:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[S,K,C,J,h.b0,h.so,R,E,D,P,f,O,M,N,A,F]
   ·linarith only[S,K,C,J,h.b0,h.so,R,E,D,Q,V,W,O,M,N,B,A,F]
  ·linarith only[S,K,C,J,h.b0,h.so,R,E,P,U,O,M,N,gr,A,I]
  ·rcases hf with F|F
   ·linarith only[K,C,J,h.b0,h.so,R,E,P,U,O,M,N,B,A,I,F]
   ·linarith only[K,C,J,h.b0,R,E,D,Q,O,M,N,ef,gr,B,A,I,F]
  ·linarith only[S,K,C,J,R,D,h.pay.floor,P,Q,O,M,N,hw,gr,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,d,f,m,j,x,n,g,V,W,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,Q,O,P,A,B,j,V,W,U,S,hs,hL,hX,F,J,E]
    ·linarith only[I,C,D,Q,O,P,A,f,m,U,S,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,Q,O,P,A,B,j,V,W,U,S,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,O,P,A,f,m,U,S,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,Q,O,P,A,B,j,V,W,U,S,hs,F,J,N,R,E]
    ·linarith only[I,C,D,Q,O,P,A,f,m,U,S,hs,F,J,N,R,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,Q,O,P,A,B,s,n,V,W,S,hs,lmu,xmu,K,N,E]
    ·linarith only[I,C,D,h.q.hr,Q,O,P,A,B,n,S,hs,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,Q,O,P,A,B,j,V,W,o,S,hs,hX,lmu,xmu,K,y,F]
   ·linarith only[C,D,Q,O,P,A,B,f,x,o,hs,rv,lmu,xmu,K,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hi
  have D:=h.q.he.1
  have F:=h.q.hL
  have J:=h.q.hX
  have M:=h.cz
  have N:=h.pay.pos
  have O:=h.q.hv.1
  have R:=h.pay.pole.1
  have U:=high.w2
  have n:=h.so
  have o:=h.b0
  have YE:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YC⟩|⟨K,YC⟩|⟨K,YC⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,E,Q,YB⟩|⟨I,E,Q⟩|⟨I,E,Q⟩|⟨I,E⟩|⟨I,E,Q,YB⟩|⟨I,E,Q⟩|⟨I,E,Q,_⟩|⟨I,E⟩
   ·linarith only[O,YE,h.q.ha,o,n,hg,hw,A,I]
   ·linarith only[O,YE,h.q.ha,o,n,hg,hw,A,I]
   ·linarith only[B,J,O,o,n,M,N,R,av,yn,ya,hg,m,hw,A,I,E,Q]
   ·linarith only[B,F,J,D,C,o,n,M,N,R,av,yn,ya,hg,m,A,I,E]
   ·rcases ubS h.q.hp (by decide) (102) with V|V
    ·linarith only[B,O,o,n,M,N,R,av,yn,ya,hg,m,A,I,E,Q,YB,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[B,D,C,M,N,x,av,ay,m,A,K,I,E,Q,YB,V,P]
     ·linarith only[B,D,C,o,n,M,N,x,av,ya,hg,m,A,I,E,Q,YB,P]
   ·rcases ubS h.q.hp (by decide) (89) with V|V
    ·linarith only[B,F,O,o,n,M,N,R,av,yn,ya,hg,m,A,I,E,Q,V]
    ·rcases h.ueM high with ⟨P,S⟩|P|⟨P,S,s,f⟩|⟨P,S,s,f⟩
     ·linarith only[B,F,D,C,o,n,M,N,av,m,A,K,I,E,Q,V,P]
     ·rcases step53 e (0) with W|W
      ·rcases ubS h.q.hp (by decide) (90) with j|j
       ·linarith only[B,F,C,O,M,N,x,av,m,A,K,I,E,Q,V,P]
       ·linarith only[B,F,C,O,M,h.pay.floor,x,av,m,A,K,I,E,Q,P,j]
      ·linarith only[B,F,C,M,N,R,un,av,A,K,I,E,Q,V,P,W]
     ·rcases ubS h.q.hp (by decide) (90) with W|W
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
       ·linarith only[ay,S,j]
       ·linarith only[B,F,O,o,n,M,N,x,ya,hg,m,A,I,E,Q,P,W,j]
      ·linarith only[B,F,D,C,o,n,M,N,x,m,K,I,E,Q,P,W]
     ·linarith only[B,F,h.q.he.2,O,YE,o,n,M,h.pay.floor,x,hg,A,I,E,Q,P,s]
   ·rcases h.ubv high with ⟨V,d⟩|⟨V,d,YI,YA⟩|⟨V,d,YI,YA⟩|⟨V,d,YI,YA,YL⟩|⟨V,d,YI,YA,YL⟩
    ·linarith only[B,J,D,C,M,h.pay.floor,av,m,A,U,l,K,I,E,Q,d]
    ·linarith only[B,J,D,C,O,M,x,A,U,K,I,E,Q,V,d,YA]
    ·linarith only[B,J,C,M,x,m,U,high.w5,l,K,I,E,Q,V,d,YA]
    ·linarith only[B,J,D,C,M,x,m,A,l,K,I,E,Q,V,d,YA]
    ·linarith only[B,J,D,C,M,x,m,A,l,K,I,E,Q,V,d,YA]
   ·rcases se K I with ⟨V,d⟩|V
    ·simp only at d
     rcases h.ubv high with ⟨P,S⟩|⟨P,S,s,f⟩|⟨P,S,s,f⟩|⟨P,S,s,f,YH⟩|⟨P,S,s,f,YH⟩
     ·linarith only[B,F,J,D,C,M,h.pay.floor,av,m,A,U,l,K,I,E,S]
     ·rcases ubS h.q.hp (by decide) (85) with W|W
      ·linarith only[B,F,J,O,M,x,yn,ya,hg,m,A,U,I,E,P,f,W]
      ·rcases h.ueM high with ⟨j,YD⟩|j|⟨j,YD,YJ,YG⟩|⟨j,YD,YJ,YG⟩
       ·linarith only[P,j]
       ·rcases step53 p (2119) with g|g
        ·linarith only[B,F,J,O,M,x,m,A,K,I,E,P,f,W,j,g]
        ·linarith only[B,F,J,D,C,M,x,m,A,K,I,E,P,W,j,g]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
        ·linarith only[ay,YD,g]
        ·rcases step53 p (2109) with YF|YF
         ·linarith only[B,F,J,C,M,x,m,A,K,I,E,P,S,W,YG,YF]
         ·linarith only[B,F,J,C,M,x,ya,m,A,K,I,E,P,S,W,g,YF]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
        ·linarith only[ay,YD,g]
        ·linarith only[B,F,J,C,M,x,m,A,K,I,E,P,S,s,W,YG]
     ·rcases h.vCases with W|⟨W,YK,YP,YO,YN,YM⟩
      ·linarith only[B,F,J,C,M,x,yn,ya,A,l,K,I,E,P,S,f,W]
      ·linarith only[h.q.he.2,C,U,s,W,YK]
     ·rcases ubS h.q.hp (by decide) (85) with W|W
      ·linarith only[O,YE,hg,m,A,l,S,W]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
       ·linarith only[D,ay,A,K,S,W,j]
       ·linarith only[B,F,J,D,C,M,x,m,A,l,K,I,E,P,f,W]
     ·linarith only[B,F,J,D,C,M,x,m,A,l,K,I,E,P,S,f]
    ·rcases h.ubv high with ⟨P,S⟩|⟨P,S,s,f⟩|⟨P,S,s,f⟩|⟨P,S,s,f,YH⟩|⟨P,S,s,f,YH⟩
     ·linarith only[B,F,J,D,C,M,h.pay.floor,av,m,A,U,l,K,E,V,S]
     ·linarith only[B,F,J,D,C,O,M,x,A,U,K,E,V,P,S,f]
     ·linarith only[B,F,J,C,M,x,m,U,high.w5,l,K,E,V,P,S,f]
     ·linarith only[B,F,J,D,C,M,x,m,A,l,K,E,V,P,S,f]
     ·linarith only[B,F,J,D,C,M,x,m,A,l,K,E,V,P,S,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,J,D,C,o,n,M,N,R,un,av,A,U,l,K,YC,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,J,D,C,o,n,M,N,R,un,av,cm,A,U,l,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,J,D,C,o,n,M,N,R,un,av,cm,A,U,l,YC,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5142 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F5142 z:=by
 have h:=pay ⟨90503508,90503508,-102147363,19187823,48953485,-68141168,-17787670,0,4000000010,190200714,1409826,15582877,-22974919,469600,824494,1892470,2333276⟩ ⟨by decide,by decide,by decide,cast75xh466k19⟩
 dsimp only [F5142,holds,coords,R5142,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75z303k0:JRulesB72 .z .skip 256 ⟨30206426,26974993,-32963738,7420610,19283731,-26704200,2035835,0,12295649,36269223,648160,3312333,-18486334,0,2542174,662578,138408⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hi
  have G:=h.bi
  have I:=h.q.hv.1
  have P:=h.q.hX
  have Q:=h.q.hL
  have S:=h.q.hv.2
  have j:=h.q.he.2
  have x:=h.limit
  have g:=h.q.he.1
  have YB:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,M,kz,YD,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,K,J⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases h.noGPay with O|⟨O,f⟩|O
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
    ·rcases h.ucJ with ⟨U,V⟩|⟨U,V⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩
     ·linarith only[A,B,F,G,h.so,E,un,ue,N,M,C,D,K,J,U]
     ·linarith only[A,B,F,I,G,E,un,m,N,M,YD,C,D,K,J]
     ·linarith only[A,B,F,G,E,m,d,N,M,C,D,K,J,U,V,n]
     ·linarith only[A,B,F,G,E,m,d,N,M,C,D,K,J,U,V,n]
     ·linarith only[A,B,F,G,E,m,d,N,M,C,D,K,J,U,V,n]
     ·linarith only[A,B,F,G,m,ay,d,M,C,D,K,J,R,U,V,n,l]
     ·linarith only[A,B,F,G,m,ay,d,M,C,D,K,J,R,U,V,n,l]
    ·linarith only[A,B,F,G,E,h.pay.pole.1,x,un,ue,ya,N,M,C,D,K,J,R]
   ·linarith only[A,B,F,G,h.so,E,un,ue,N,M,C,D,K,J,O]
   ·rcases h.ucJ with ⟨R,W⟩|⟨R,W⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩
    ·linarith only[A,B,F,G,h.so,E,un,ue,N,M,C,D,K,J,R]
    ·linarith only[A,B,F,I,G,E,un,m,N,M,YD,C,D,K,J]
    ·linarith only[A,B,F,G,E,m,d,N,M,C,D,K,J,R,W,o]
    ·linarith only[A,B,g,F,G,E,m,d,M,C,D,K,J,R,W,o]
    ·linarith only[A,B,F,G,E,m,d,N,M,C,D,K,J,R,W,o]
    ·linarith only[A,B,j,F,G,m,d,M,C,D,K,J,R,W,o,YA]
    ·linarith only[A,B,j,F,G,m,d,M,C,D,K,J,R,W,o,YA]
  ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩
   ·linarith only[A,B,Q,P,g,I,S,YB,G,h.pay.floor,av,N,M,C,D,f]
   ·linarith only[A,B,Q,P,I,S,G,x,m,rb,d,N,C,D,O,f]
   ·linarith only[A,B,Q,P,I,S,YB,G,x,m,N,M,C,D,O,s]
   ·linarith only[A,B,Q,P,j,F,I,G,x,un,m,rb,N,C,D,s]
   ·linarith only[A,B,Q,P,YB,G,re,m,d,N,M,C,D,O,YC,s]
   ·linarith only[A,B,Q,P,j,I,G,x,un,m,rb,d,N,C,D,s]
   ·linarith only[A,B,Q,P,j,I,G,x,un,m,rb,d,N,C,D,s]
  ·rcases h.noGPay with O|⟨O,f⟩|O
   ·linarith only[A,g,I,S,h.b0,h.so,az,hz.hw,C,O]
   ·linarith only[A,B,Q,P,g,I,S,YB,G,h.pay.floor,av,N,M,C,D,f]
   ·linarith only[A,B,Q,P,I,S,YB,G,h.pay.pole.1,un,av,N,M,C,D,O]
  ·linarith only[A,B,Q,P,g,I,S,YB,G,h.pay.floor,av,rb,N,M,C,D]
  ·linarith only[A,B,Q,P,j,F,G,E,m,uv,uk,d,YD,C,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 I P hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,V,W,O,N,Q,f,j,m,S,U,s,M,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hX
  have E:=h.q.hL
  have J:=h.q.hi
  have R:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩
  ·rcases hf with K|K
   ·linarith only[A,E,D,h.q.hv.2,h.bi,h.pay.floor,W,O,N,Q,f,M,I,P,lf,C,K]
   ·linarith only[A,E,D,h.q.he.1,J,h.b0,h.so,R,h.pay.pole.1,V,Q,S,U,M,I,B,C,K]
  ·linarith only[A,E,D,J,h.bi,h.so,R,O,N,M,I,P,gr,her,B,C]
  ·linarith only[A,E,D,J,h.bi,R,O,N,M,I,P,ef,gr,her,B,F]
  ·linarith only[A,E,D,J,h.bi,h.pay.floor,O,N,Q,M,I,P,hw,gr,her,B,F]
  ·linarith only[A,E,D,J,h.bi,h.pay.floor,O,N,Q,M,I,P,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q W hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,V,o,R,j,f,s,m,x,S,U,l,n,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.hi
  have K:=h.q.hc
  have O:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N⟩
   ·have lh:=(logs rfl I).1 hL
    rcases nu with F|F
    ·linarith only[A,K,O,E,h.b0,h.so,C,B,V,f,S,U,Q,hs,hX,D,J,lh,F]
    ·linarith only[A,K,E,h.bi,C,B,R,j,Q,W,hk,hs,hX,D,J,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,K,O,E,h.b0,h.so,C,B,V,f,S,U,Q,hs,D,J,N,P,F]
    ·linarith only[A,K,E,h.bi,C,B,R,j,Q,W,hk,hs,D,J,N,P,F]
   ·rcases nu with F|F
    ·linarith only[A,K,O,E,h.b0,h.so,C,B,V,f,S,U,Q,hs,D,J,N,P,F]
    ·linarith only[A,K,E,h.bi,C,B,R,j,Q,W,hk,hs,D,J,N,P,F]
   ·have lz:=(logs rfl I).2 D
    linarith only[A,K,O,E,h.bi,C,B,R,m,hk,hs,rv,I,J,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,O,E,h.b0,h.so,C,B,V,f,S,U,n,hs,hL,lmu,xmu,I,y,D]
   ·linarith only[A,E,h.bi,C,B,R,m,n,W,hk,hs,rv,lmu,xmu,I,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,o,uk,ur,ue,g,l,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hc
  have K:=h.q.hv.1
  have O:=h.q.hX
  have P:=h.q.hL
  have Q:=h.q.hi
  have S:=high.w2
  have U:=h.so
  have V:=h.b0
  have j:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,M,YB⟩|⟨I,N,M⟩|⟨I,N,M⟩|⟨I,N⟩|⟨I,N,M,YB⟩|⟨I,N,M⟩|⟨I,N,M,_⟩|⟨I,N⟩
   ·have lz:=(logs rfl F).1 N
    linarith only[A,K,h.q.hv.2,h.q.ha,V,U,hg,hw,B,I]
   ·linarith only[A,K,h.q.hv.2,h.q.ha,V,U,hg,hw,B,I]
   ·have lz:=(logs rfl F).1 N
    linarith only[A,J,O,K,V,U,E,D,o,g,l,hg,s,hw,B,I,M,lz]
   ·linarith only[A,J,P,O,C,Q,V,U,E,D,un,o,g,l,hg,B,I,N]
   ·have lz:=(logs rfl F).1 N
    rcases ubS h.q.hp (by decide) (102) with R|R
    ·linarith only[A,J,K,V,U,E,D,o,g,l,hg,B,la,I,M,YB,lz,R]
    ·linarith only[A,J,C,Q,V,U,E,ut,o,s,B,F,I,M,YB,lz,R]
   ·rcases ubS h.q.hp (by decide) (89) with R|R
    ·linarith only[A,J,P,K,V,U,E,D,o,g,l,hg,B,la,I,N,M,R]
    ·rcases h.ueM high with ⟨f,YA⟩|f|⟨f,YA,YE,YF⟩|⟨f,YA,YE,YF⟩
     ·rcases ubS h.modT (by decide) (0) with x|x
      ·linarith only[A,J,P,C,Q,K,V,U,E,o,hg,B,I,N,M,f,x]
      ·linarith only[A,J,P,C,Q,V,U,E,o,s,B,F,I,N,M,R,x]
     ·linarith only[A,J,P,C,Q,j,E,ut,o,s,B,F,I,N,M,R,f]
     ·rcases ubS h.q.hp (by decide) (90) with x|x
      ·linarith only[A,J,P,Q,K,V,U,E,ut,hg,B,I,N,M,f,YA,x]
      ·linarith only[A,J,P,C,Q,j,U,E,ut,s,F,I,N,M,f,x]
     ·linarith only[A,J,P,h.q.he.2,K,V,U,h.pay.floor,ut,hg,s,B,I,N,M,f,YE]
   ·have lz:=(logs rfl F).1 N
    rcases h.ubv high with ⟨R,W⟩|⟨R,W,YC,d⟩|⟨R,W,YC,d⟩|⟨R,W,YC,d,YG⟩|⟨R,W,YC,d,YG⟩
    ·linarith only[A,J,O,C,j,h.pay.floor,o,g,l,s,B,S,lm,F,I,M,lz,W]
    ·linarith only[A,J,O,C,K,j,ut,s,B,S,F,I,M,lz,R,W,d]
    ·linarith only[A,J,O,Q,j,ut,B,S,high.w5,lm,F,I,M,lz,R,W,d]
    ·linarith only[A,J,O,C,K,j,ut,s,B,lm,F,I,M,lz,R,W,d]
    ·linarith only[A,J,O,C,K,j,ut,s,B,lm,F,I,M,lz,R,W,d]
   ·rcases se F I with ⟨R,W⟩|R
    ·simp only at W
     rcases h.cash67 with f|⟨f,YA⟩
     ·linarith only[A,J,P,O,C,K,j,h.pay.floor,ut,g,l,s,S,lm,F,I,W,f]
     ·linarith only[A,J,P,O,C,Q,j,o,s,B,S,lm,F,I,W,f,YA]
    ·linarith only[A,J,P,O,C,j,D,h.pay.floor,o,g,l,s,B,S,lm,F,N,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with m|⟨m,YD⟩|m
   ·linarith only[A,P,O,C,Q,V,U,E,D,un,o,g,l,B,F,n,y,m]
   ·linarith only[A,O,C,Q,V,U,E,D,un,o,g,l,B,F,n,y,m,YD]
   ·linarith only[A,P,O,C,j,D,h.pay.floor,o,g,l,s,B,S,lm,F,n,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with m|⟨m,YD,YH⟩|m
   ·linarith only[A,P,O,C,Q,V,U,E,D,un,o,g,l,cm,B,F,y,m]
   ·linarith only[A,C,Q,j,E,D,un,o,cm,B,S,lm,F,y,m,YD,YH]
   ·linarith only[A,P,O,C,j,D,h.pay.floor,o,g,l,cm,s,B,S,lm,F,y,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,P,O,C,Q,K,V,U,E,D,o,g,l,B,S,F,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5002j (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5002 z:=by
 have h:=pay ⟨30206426,26974993,-32963738,7420610,19283731,-26704200,2035835,0,12295649,36269223,648160,3312333,-18486334,0,2542174,662578,138408⟩ (0) (0) ⟨by decide,by decide,by decide,jet75z303k0⟩
 dsimp only [F5002,holds,coords,R5002,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5235 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F5235 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh620k0:EvenRules53 256 ⟨130334780,74017540,-113924133,32567590,24394602,-56962052,-32599598,8205066,8041552,10,0,-12307592,190577,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,M,g,av,f,W,ue,R,d,O,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have C:=h.q.he.2
  have I:=h.bi
  have Q:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,S,L,V,m,P,ar⟩:=h.noG hz
  rcases cost with K|K|K
  ·rcases h.vCases with J|⟨J,x,s,o,n,U⟩
   ·rcases h.ucJ with ⟨E,F⟩|⟨E,F⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩
    ·linarith only[B,A,h.q.hv.1,I,Q,R,O,S,L,P,K,E]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,A,h.q.hv.1,h.q.hs,I,M,R,L,K,E,D]
     ·linarith only[B,C,A,I,Q,M,O,K,J,E,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,F,G,D]
     ·linarith only[B,C,A,I,Q,M,O,P,K,J,E,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,F,G,D]
     ·linarith only[B,C,A,I,Q,M,O,P,K,J,E,D]
    ·linarith only[B,A,I,M,O,L,P,K,J,E,F,G]
    ·linarith only[B,A,I,M,O,L,P,K,J,E,F,G]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,K,F,G,D]
     ·linarith only[B,C,A,I,Q,M,O,P,K,J,E,D]
   ·linarith only[B,A,I,Q,h.pay.pole.1,R,j,V,K,J,U]
  ·linarith only[B,h.q.he.1,A,I,M,W,R,O,L,P,hz.hw,K]
  ·linarith only[B,C,A,I,Q,h.pay.pole.1,M,f,R,V,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 L g hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,Q,o,m,j,U,s,n,R,K,f,S,l,d⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hv.2
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with M|M
  ·rcases h.vCases with N|⟨N,W,P,O,V,J⟩
   ·linarith only[F,C,E,h.bi,h.so,A,Q,R,K,L,M,N]
   ·rcases step53 k (1) with I|I
    ·rcases ubV hb0 (by decide) (-1) with B|B
     ·linarith only[F,C,E,D,h.q.hK,h.bi,h.so,A,K,L,J,B]
     ·linarith only[P,O,I,B]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[F,C,E,D,h.bi,A,K,L,M,J,I,B]
     ·linarith only[F,C,E,D,h.bi,h.so,A,K,L,M,J,B]
  ·linarith only[F,C,E,D,h.bi,h.so,A,U,K,S,L,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,f,uv,j,uk,ur,ue,O,ya,g,U,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.bi
  have N:=h.q.hv.2
  have V:=h.so
  have W:=h.q.hv.1
  have o:=high.w2
  have d:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with R|R
  ·rcases ubS h.q.hp (by decide) (102) with I|I
   ·linarith only[A,W,h.b0,C,f,j,O,U,n,B,la,R,I]
   ·rcases h.vCases with F|⟨F,K,YB,m,YA,x⟩
    ·linarith only[A,E,J,V,f,j,O,g,U,B,R,I,F]
    ·rcases h.bucket n with D|⟨D,M⟩|⟨D,M⟩|⟨D,M⟩
     ·linarith only[d,A,E,N,J,V,C,O,B,I,K,x,D]
     ·linarith only[hw,B,R,K,m,D]
     ·linarith only[hw,B,R,K,m,D]
     ·linarith only[hw,B,R,K,m,D]
  ·rcases h.vCases with I|⟨I,Q,YE,YD,YC,P⟩
   ·rcases ubS h.q.hp (by decide) (85) with F|F
    ·rcases step53 k (213) with D|D
     ·rcases h.bucket n with L|⟨L,s⟩|⟨L,s⟩|⟨L,s⟩
      ·linarith only[d,A,J,f,j,O,B,S,R,I,F,D,L]
      ·linarith only[A,W,N,h.q.ha,S,F,L]
      ·linarith only[A,W,N,h.q.ha,S,F,L]
      ·linarith only[A,W,N,h.q.ha,S,F,L]
     ·linarith only[A,E,J,C,l,j,O,U,B,S,I,F,D]
    ·rcases h.bucket n with D|⟨D,M⟩|⟨D,M⟩|⟨D,M⟩
     ·linarith only[d,A,E,J,um,f,g,B,high.w5,R,I,F,D]
     ·linarith only[A,E,J,V,f,j,O,B,S,la,I,D,M]
     ·linarith only[A,E,J,V,f,j,O,U,B,S,la,I,D]
     ·linarith only[A,E,J,V,f,j,O,U,B,S,la,I,M]
   ·rcases h.bucket n with F|⟨F,K⟩|⟨F,K⟩|⟨F,K⟩
    ·linarith only[d,A,E,J,C,O,B,o,R,I,Q,P,F]
    ·linarith only[A,E,J,V,C,O,B,o,I,Q,P,F,K]
    ·rcases ubV hb0 (by decide) (7) with D|D
     ·linarith only[A,E,N,J,V,C,O,U,B,Q,P,F,D]
     ·linarith only[A,E,J,C,O,U,B,o,I,Q,P,F,D]
    ·linarith only[A,E,J,V,C,O,U,B,o,I,Q,P,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5049 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F5049 z:=by
 have h:=pay ⟨130334780,74017540,-113924133,32567590,24394602,-56962052,-32599598,8205066,8041552,10,0,-12307592,190577,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xh620k0⟩⟩
 dsimp only [F5049,holds,coords,R5049,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xi40k0:EvenRules53 128 ⟨50785492,50704089,-53299880,25676542,18162140,-29945693,-25108497,4471405,10731377,67475035,0,-8942803,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,j,um,L,f,av,m,ur,ue,P,l,K,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have N:=h.so
  have O:=h.b0
  have Q:=h.bi
  have R:=h.q.he.1
  have S:=h.q.hi
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,U,F,kz,W,M,ar⟩:=h.noG hz
  rcases cost with I|I|I
  ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩
   ·rcases h.uCases with G|⟨G,g,d,x,s⟩
    ·linarith only[B,S,A,O,N,n,P,F,I,C,G]
    ·linarith only[B,o,Q,f,m,K,V,U,M,I,C,G]
   ·rcases ubS h.q.hp (by decide) (0) with G|G
    ·linarith only[B,S,A,O,N,n,L,P,F,I,C]
    ·linarith only[B,S,A,O,N,L,K,F,I,C,D,G]
   ·rcases ubS h.q.hp (by decide) (0) with G|G
    ·linarith only[o,I,D,E,G]
    ·linarith only[B,S,A,O,N,L,K,F,M,I,C,G]
   ·linarith only[B,A,O,N,L,K,F,M,I,C,D,E]
   ·linarith only[B,A,O,N,L,K,F,M,I,C,D,E]
   ·linarith only[B,A,O,N,L,K,F,M,I,C,D,E]
   ·linarith only[B,A,O,N,L,K,F,M,I,C,D,E]
  ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩
   ·linarith only[B,A,Q,P,K,V,U,F,M,hz.hw,I,C]
   ·linarith only[B,S,Q,h.limit,j,L,f,K,V,U,I,D]
   ·linarith only[B,R,A,Q,L,P,K,F,M,I,C,E]
   ·linarith only[B,R,A,Q,L,P,K,F,M,I,C,E]
   ·linarith only[B,R,A,Q,L,P,K,F,M,I,C,E]
   ·linarith only[B,A,Q,L,P,K,F,M,hz.hw,I,C,E]
   ·linarith only[B,R,A,Q,L,P,K,F,M,I,C,E]
  ·linarith only[B,o,O,N,h.pay.pole.1,j,m,P,V,W,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,M,N,C,L,J,O,F,P,B,K,I,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.b0,h.so,C,F,B,E,D,hw,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,C,J,B,I,E,D,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,m,av,uk,l,ue,V,d,S,U,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hv.1
  have J:=h.q.hi
  have L:=h.b0
  have O:=h.so
  have Q:=h.q.hc
  have x:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have j:=high.hi
  have P:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with N|⟨N,o,n,Z3,Z4⟩
  ·rcases ubV hb0 (by decide) (2) with F|F
   ·rcases ubS h.q.hp (by decide) (51) with E|E
    ·rcases step53 i (0) with I|I
     ·linarith only[D,h.q.ha,L,A,V,U,j,B,la,N,F,E,I]
     ·linarith only[D,L,O,A,V,U,j,P,B,la,N,F,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·linarith only[C,J,D,L,O,A,S,U,B,N,F,E,I]
     ·linarith only[C,J,D,L,O,A,U,j,N,F,E,I]
   ·rcases h.bucket j with E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩
    ·rcases h.ubv high.toHigh53 with ⟨I,M⟩|⟨I,M,f,W⟩|⟨I,M,f,W⟩|⟨I,M,f,W,s⟩|⟨I,M,f,W,s⟩
     ·linarith only[Q,C,J,x,V,S,P,B,R,N,F,E,I]
     ·linarith only[Q,J,h.q.ha,x,A,V,P,B,high.w2,N,F,E,M]
     ·linarith only[Q,J,x,A,S,P,B,high.w2,high.w5,N,F,E,M]
     ·linarith only[Q,C,J,x,A,S,P,B,R,N,F,E,M]
     ·linarith only[Q,C,J,x,A,S,P,B,R,N,F,E,M]
    ·linarith only[C,D,L,O,A,V,P,B,R,la,N,E,K]
    ·linarith only[C,D,L,O,A,V,U,P,B,R,la,N,E]
    ·linarith only[C,D,L,O,A,V,U,P,B,R,la,N,K]
  ·rcases ubV hb0 (by decide) (2) with F|F
   ·linarith only[C,D,L,O,m,S,U,j,P,B,o,n,F]
   ·rcases h.bucket j with E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩
    ·linarith only[Q,C,J,x,m,S,B,R,N,o,n,F,E]
    ·linarith only[C,D,L,O,m,S,P,B,R,o,n,E,K]
    ·linarith only[C,D,L,O,m,S,U,P,B,R,o,n,E]
    ·linarith only[C,D,L,O,m,S,U,P,B,R,o,n,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5265 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F5265 z:=by
 have h:=pay ⟨50785492,50704089,-53299880,25676542,18162140,-29945693,-25108497,4471405,10731377,67475035,0,-8942803,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xi40k0⟩⟩
 dsimp only [F5265,holds,coords,R5265,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp584k0:EvenRules53 1024 ⟨516438813,379576397,-481187240,238977681,178091595,-61590421,-238275577,-19592549,358272384,344039411,0,39185106,19253,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,L,s,R,W,av,f,o,x,n,N,ay,l,d⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.limit
  have C:=h.q.hc
  have E:=h.pay.pole.1
  have F:=h.so
  have J:=h.q.hv.2
  have M:=h.bi
  have V:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,m,G,g,U,az,ar⟩:=h.noG hz
  rcases cost with K|K|K
  ·rcases ubS h.q.hp (by decide) (1) with D|D
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
    ·linarith only[C,V,A,M,F,E,j,L,hz.hw,K,Q]
    ·linarith only[C,V,A,h.b0,F,E,B,L,N,G,K,Q]
   ·linarith only[C,h.q.he.2,V,A,h.b0,F,E,B,L,N,K,D]
  ·rcases h.ucJ with ⟨D,I⟩|⟨D,I⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩
   ·linarith only[C,A,M,F,B,L,N,S,G,hz.hw,K,D]
   ·linarith only[C,V,M,F,B,L,R,W,N,S,K,I]
   ·linarith only[C,A,J,M,F,B,L,R,N,G,hz.hw,K]
   ·linarith only[C,A,J,M,F,B,L,R,N,G,hz.hw,K]
   ·linarith only[C,A,J,M,F,B,L,R,N,G,hz.hw,K]
   ·linarith only[C,A,J,M,F,B,L,R,N,G,hz.hw,K]
   ·linarith only[C,A,J,M,F,B,L,R,N,G,hz.hw,K]
  ·linarith only[C,h.q.he.2,M,F,E,B,L,f,N,S,U,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 D E hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,L,J,I,S,M,K,N,F,B,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pole.1,h.limit,C,B,D,hw,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,C,B,D,E,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨S,E,P,N,M,W,Q,O,R,L,D,V,I,U⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have F:=high.hi
  have J:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨K,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with C|C
  ·rcases ubS h.q.hp (by decide) (409) with B|B
   ·linarith only[h.q.hv.1,h.b0,h.so,A,E,D,I,F,J,high.eq,la,C,B]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,A,E,D,I,F,high.eq,C,B]
  ·rcases ubS h.q.hp (by decide) (342) with B|B
   ·linarith only[h.q.hi,h.bi,A,E,D,I,F,J,high.w2,high.w5,K,C,B]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,A,E,D,I,F,J,high.eq,high.w5,C,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5165 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F5165 z:=by
 have h:=pay ⟨516438813,379576397,-481187240,238977681,178091595,-61590421,-238275577,-19592549,358272384,344039411,0,39185106,19253,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp584k0⟩⟩
 dsimp only [F5165,holds,coords,R5165,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t976k0:uAos .skip 16 ⟨4000000500,2000000500,-2666666647,1301587347,1396825467,-1746031721,-698412700,0,705937891,-6581194,0,349206352,-821017126,182539685,142857144,0,0⟩ 0 91269840:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,um,S,uv,av,uk,m,o,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.cz
  have G:=h.bi
  have J:=h.q.he.1
  have M:=h.q.hr
  have N:=h.q.hL
  have R:=h.q.hi
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,U,K,x,f,W,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨B,I,l,g⟩|⟨B,I⟩|⟨B,I⟩|⟨B,I⟩|⟨B,I⟩
  ·have P:0≤yJ+2*z:=by clear * - jet B h;have:=h.cz;omega
   rcases h.ucJ with ⟨D,F⟩|⟨D,F⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩
   ·linarith only[C,A,M,G,V,E,o,U,K,B,I,P,D]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
    ·linarith only[C,A,G,E,s,n,S,o,K,x,B,I,P]
    ·linarith only[C,A,G,V,E,h.limit,s,S,ya,K,B,I,P,D,j]
   ·linarith only[C,A,G,V,E,S,K,W,B,I,P,D,F,O]
   ·linarith only[C,A,G,V,E,S,K,W,B,I,P,D,F,O]
   ·linarith only[C,A,G,V,E,S,K,W,B,I,P,D,F,O]
   ·linarith only[C,A,G,V,E,S,K,W,B,I,P,D,F,O]
   ·linarith only[C,A,G,V,E,S,K,W,B,I,P,D,F,O]
  ·have P:-32≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases h.ucJ with ⟨D,F⟩|⟨D,F⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩
   ·linarith only[C,N,J,A,M,G,E,m,U,K,B,P,D]
   ·linarith only[C,N,J,R,G,E,h.limit,n,S,d,U,B,P,F]
   ·linarith only[C,N,J,R,A,M,G,E,S,K,B,P,D]
   ·linarith only[C,N,J,R,A,M,G,E,S,K,B,P,D]
   ·linarith only[C,N,J,R,A,M,G,E,S,K,B,P,D]
   ·linarith only[C,N,R,A,M,G,E,S,K,hz.hw,B,P,D]
   ·linarith only[C,N,R,A,M,G,E,S,K,hz.hw,B,P,D]
  ·have P:-32≤yJ:=by clear * - jet B h;have:=h.cz;omega
   linarith only[C,N,J,A,M,G,E,h.pay.pole.1,m,U,K,B,P]
  ·have P:-32≤yJ:=by clear * - jet B h;have:=h.cz;omega
   linarith only[C,N,J,A,M,G,E,h.pay.pole.1,m,U,K,B,P]
  ·have P:-32≤yJ:=by clear * - jet B h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (1) with D|D
   ·linarith only[A,d,f,B,D]
   ·linarith only[U,K,J,h.q.hv.2,M,h.b0,x,f,hz.hw,av,n,um,uv,m,C,N,h.q.he.2,R,A,G,V,E,S,uk,B,P,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P d hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,V,S,M,O,W,n,m,o,f,j,g,K,x⟩:=h.basics
  have B:=h.q.he.2
  have D:=h.q.hL
  have E:=h.q.hv.2
  have F:=h.q.hi
  have Q:=h.cz
  have R:=h.bi
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  have J:-32≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩
  ·rcases hf with I|I
   ·linarith only[D,B,U,E,R,h.so,Q,S,M,K,P,A,J,I]
   ·linarith only[D,B,F,U,R,h.so,Q,h.pay.pole.1,V,W,K,P,A,J,I]
  ·linarith only[D,B,F,U,R,h.so,Q,S,M,K,gr,her,A,J]
  ·linarith only[D,B,F,E,R,h.so,Q,M,O,K,ef,gr,her,J]
  ·linarith only[D,B,F,E,R,Q,M,O,K,hw,gr,her,A,J]
  ·linarith only[D,B,F,E,R,Q,M,O,K,hw,gr,her,A,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R s hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,un,n,U,g,f,uk,ur,o,V,W,ay,x,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step R with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 I
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨F,Q⟩,P⟩|⟨⟨F,Q,j,d⟩,P⟩|⟨⟨F,Q,j,d⟩,P⟩|⟨⟨F,Q,j⟩,P⟩
   ·rcases nu with E|E
    ·linarith only[J,B,A,O,K,N,C,f,V,W,R,hk,hs,hL,F,P,E]
    ·linarith only[J,B,A,O,K,N,n,U,R,s,hk,hL,F,P,E]
   ·rcases nu with E|E
    ·linarith only[J,B,A,O,K,N,C,f,V,W,R,hk,hs,F,Q,P,E]
    ·linarith only[J,B,A,O,K,N,n,U,R,s,hk,F,Q,P,E]
   ·rcases nu with E|E
    ·linarith only[J,B,A,O,K,N,C,f,V,W,R,hk,hs,F,Q,P,E]
    ·rcases step53 k (1) with S|S
     ·linarith only[A,h.q.hv.2,h.b0,K,R,hk,F,E,S]
     ·linarith only[J,B,O,K,N,U,g,R,s,hk,F,Q,P,E,S]
   ·rcases nu with E|E
    ·linarith only[J,B,A,O,K,N,C,m,f,o,V,W,R,hs,lmu,P,E]
    ·linarith only[J,B,A,O,K,N,C,m,U,o,hk,I,F,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have P:=rest3 (by omega)
   norm_num[urn,urj] at P
   rcases nu with F|F
   ·linarith only[B,A,h.b0,O,K,N,C,m,f,V,W,x,hs,lmu,I,P,F]
   ·rcases uca nuq with E|⟨E,l⟩
    ·linarith only[B,A,h.q.hv.2,O,K,N,n,U,x,hk,lmu,I,P,F,E]
    ·linarith only[B,A,O,K,N,C,m,U,o,x,hs,I,P,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have E:=h.q.hv.1
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.bi
  have N:=high.w2
  have f:=h.pay.pole.1
  have d:=h.so
  have YB:=h.q.hi
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   rcases one with ⟨C,O,m,YG⟩|⟨C,O,m⟩|⟨C,O,m⟩|⟨C,O⟩|⟨C,O,m,YG⟩|⟨C,O,m⟩|⟨C,O,m,_⟩|⟨C,O⟩
   ·have R:-32≤yJ:=by clear * - jm C;omega
    linarith only[E,D,YC,h.b0,d,hg,hw,A,C]
   ·have R:-32≤yJ:=by clear * - jm C;omega
    linarith only[E,D,YC,h.b0,d,hg,hw,A,C]
   ·have R:-32≤yJ:=by clear * - jm C;omega
    linarith only[I,B,E,D,d,K,U,x,hg,hw,A,la,C,O,R]
   ·have R:-32≤yJ:=by clear * - jm C;omega
    linarith only[I,J,B,E,h.b0,M,d,K,U,x,hg,A,la,C,R]
   ·have R:-16≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (5) with Q|Q
    ·linarith only[B,E,D,YC,h.b0,d,hg,A,C,Q]
    ·linarith only[I,B,E,h.b0,M,d,K,U,x,hg,A,la,C,O,R]
   ·have R:16≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (5) with Q|Q
    ·linarith only[I,J,B,E,h.b0,K,f,U,x,hg,A,la,C,R,Q]
    ·linarith only[I,J,B,YB,E,M,d,K,U,x,A,F,C,R,Q]
   ·have R:-32≤yJ:=by clear * - jm C;omega
    rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,l,YE⟩|⟨Q,W,l,YE⟩|⟨Q,W,l,YE,YI⟩|⟨Q,W,l,YE,YI⟩
    ·linarith only[I,B,D,M,K,uv,x,A,N,V,F,C,O,R,Q]
    ·rcases ubS h.q.hp (by decide) (4) with P|P
     ·linarith only[B,E,D,YC,hg,V,P]
     ·rcases step53 i (0) with n|n
      ·linarith only[I,M,K,un,U,x,A,N,V,F,C,O,R,l,n]
      ·linarith only[I,B,D,M,K,U,A,F,C,O,R,Q,W,P,n]
    ·rcases ubS h.q.hp (by decide) (5) with P|P
     ·rcases ubS h.q.hp (by decide) (4) with n|n
      ·linarith only[B,D,YC,hg,V,W,n]
      ·linarith only[I,B,YB,M,K,U,A,N,V,F,C,O,R,Q,n]
     ·linarith only[I,B,YB,M,K,U,N,high.w5,F,C,O,R,Q,P]
    ·rcases ubS h.q.hp (by decide) (5) with P|P
     ·linarith only[E,D,hg,ie,A,V,W,P]
     ·linarith only[I,YB,M,K,U,ie,A,V,F,C,O,R,Q,l,P]
    ·rcases ubS h.q.hp (by decide) (5) with P|P
     ·linarith only[E,D,hg,ie,A,V,W,P]
     ·linarith only[I,YB,M,K,U,ie,A,V,F,C,O,R,Q,l,P]
   ·have R:-32≤yJ:=by clear * - jm C;omega
    rcases se F C with ⟨Q,W⟩|Q
    ·simp only at W
     rcases h.ubv high with ⟨P,o⟩|⟨P,o,g,YD⟩|⟨P,o,g,YD⟩|⟨P,o,g,YD,YH⟩|⟨P,o,g,YD,YH⟩
     ·linarith only[I,J,B,D,M,K,uv,x,A,N,V,F,C,R,P]
     ·linarith only[I,J,B,E,M,K,U,yn,ya,A,N,F,C,R,P,g]
     ·linarith only[I,J,B,M,K,un,U,x,A,N,V,F,C,R,o]
     ·linarith only[I,J,D,M,K,U,ie,A,V,F,C,R,P,o,g]
     ·linarith only[I,J,D,M,K,U,ie,A,V,F,C,R,P,o,g]
    ·linarith only[I,J,B,M,K,f,U,x,ie,A,N,V,F,Q,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   linarith only[J,B,D,M,K,f,U,x,A,N,V,la,F,S,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   linarith only[J,B,D,M,K,f,U,x,cm,A,N,V,la,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   rcases h.ubv high with ⟨j,s⟩|⟨j,s,YA,YF⟩|⟨j,s,YA,YF⟩|⟨j,s,YA,YF,YJ⟩|⟨j,s,YA,YF,YJ⟩
   ·linarith only[J,B,E,D,M,d,K,x,A,V,la,F,S,R,j]
   ·linarith only[J,B,E,M,K,U,yn,ya,N,V,la,F,S,R,j,YA]
   ·linarith only[J,B,M,K,un,U,x,A,N,V,la,F,S,R,s]
   ·linarith only[J,E,D,M,d,K,U,ie,A,V,F,S,R,j,s]
   ·linarith only[J,E,D,M,d,K,U,ie,A,V,F,S,R,j,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6012 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 16 d C E → 0≤T0 16 z d+C*z.mix+E*J):F6012 z:=by
 have h:=pay ⟨4000000500,2000000500,-2666666647,1301587347,1396825467,-1746031721,-698412700,0,705937891,-6581194,0,349206352,-821017126,182539685,142857144,0,0⟩ (0) (91269840) ⟨by decide,by decide,by decide,jet76t976k0⟩
 dsimp only [F6012,holds,coords,R6012,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (91269840:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa687k15:Rules53 .f 128 ⟨32229359,6250500,-99999980,23001404,26998711,-49999975,-9227503,0,12189141,100000010,0,9452546,-19376523,0,1328066,0,468812⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,S,um,W,g,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hL
  have E:=h.bi
  have F:=h.q.hv.2
  have O:=h.q.hr
  have Q:=h.q.hv.1
  have U:=h.q.hi
  have V:=h.so
  have m:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨R,s,N,kz,l,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨C,B,YB,M⟩|⟨C,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with K|⟨K,YA,YH,YG,YF,YE⟩
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩
    ·linarith only[A,Q,E,V,S,R,s,N,C,B,M,G]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·rcases step53 i (0) with f|f
      ·linarith only[A,h.q.hK,E,re,S,W,N,C,B,M,K,f]
      ·rcases step53 k (-1) with o|o
       ·linarith only[A,Q,F,O,V,m,uk,R,C,B,M,o]
       ·linarith only[A,F,O,E,S,W,R,C,B,M,f,o]
     ·rcases step53 i (0) with f|f
      ·linarith only[A,E,h.limit,re,S,W,ya,N,C,B,M,K,P,f]
      ·rcases step53 k (-1) with o|o
       ·linarith only[A,Q,F,O,V,m,uk,R,C,B,M,o]
       ·linarith only[A,F,O,E,S,W,R,C,B,M,f,o]
    ·linarith only[A,E,V,S,W,R,N,C,B,M,K,I,J]
    ·linarith only[A,E,V,S,W,R,N,C,B,M,K,I,J]
    ·linarith only[A,E,V,S,W,R,N,C,B,M,K,I,J]
    ·linarith only[A,E,V,S,W,R,N,C,B,M,K,I,J]
    ·linarith only[A,E,V,S,W,R,N,C,B,M,K,I,J]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with G|G
    ·linarith only[A,U,E,m,S,R,s,kz,C,B,M,K]
    ·linarith only[ya,YA,G]
  ·rcases h.noGPay with K|⟨K,YA⟩|K
   ·linarith only[h.q.he.1,Q,F,h.b0,V,az,hz.hw,C,K]
   ·linarith only[A,D,F,O,E,R,s,N,hz.hw,C,B,K]
   ·rcases h.vCases with G|⟨G,I,J,j,YD,YC⟩
    ·rcases h.ucJ with ⟨P,n⟩|⟨P,n⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩
     ·linarith only[A,D,Q,F,O,E,S,s,N,C,B,P]
     ·linarith only[A,D,E,h.limit,re,S,W,ue,R,C,B,G,n]
     ·linarith only[A,D,E,re,S,W,R,N,hz.hw,C,B,G]
     ·linarith only[A,D,F,O,E,S,W,R,N,C,B,G]
     ·linarith only[A,D,F,O,E,S,W,R,N,C,B,G]
     ·linarith only[A,D,F,O,E,S,W,R,N,C,B,G]
     ·linarith only[A,D,F,O,E,S,W,R,N,C,B,G]
    ·linarith only[A,D,h.q.he.1,F,E,m,S,s,N,C,B,G]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases ubS h.q.hp (by decide) (15) with K|K
   ·linarith only[Q,R,l,tf,K]
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩
    ·linarith only[A,D,U,E,g,uk,R,kz,l,B,K,G]
    ·rcases h.neg hz with P|⟨P,n⟩
     ·rcases ubV hb0 (by decide) (-2) with f|f
      ·linarith only[A,D,h.q.he.2,Q,E,S,W,R,kz,B,P,f]
      ·linarith only[A,D,U,E,S,W,R,kz,B,K,P,f]
     ·linarith only[A,D,U,E,S,W,R,B,tf,K,P,n]
    ·linarith only[A,D,U,E,V,S,W,g,R,B,tf,I,J]
    ·linarith only[A,D,U,E,V,S,W,g,R,B,tf,I,J]
    ·linarith only[A,D,U,E,V,S,W,g,R,B,tf,I,J]
    ·linarith only[A,D,U,E,V,S,W,g,R,B,tf,I,J]
    ·linarith only[A,D,U,E,V,S,W,g,R,B,tf,I,J]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,P,U,M,R,Q,V,S,W,N,O,m,J,j⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩
  ·rcases hf with K|K
   ·rcases more (by omega) with D|D
    ·linarith only[E,h.q.he.1,h.bi,h.so,A,P,Q,N,O,J,F,I,B,K,D]
    ·linarith only[E,h.q.hi,h.q.hv.2,h.bi,h.so,A,M,J,F,I,C,B,D]
   ·rcases more (by omega) with D|D
    ·linarith only[E,h.q.he.1,h.bi,h.so,A,P,Q,N,O,J,F,I,C,B,D]
    ·linarith only[E,h.q.hi,h.q.hv.2,h.bi,h.so,A,M,J,F,I,C,B,D]
  ·linarith only[E,h.q.hi,h.bi,h.so,A,M,J,F,I,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S O hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,f,W,n,uk,j,g,U,V,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.q.he.1
  have K:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,N⟩|⟨D,N,R,Q⟩|⟨D,N,R,Q⟩|⟨D,N,R⟩
   ·rcases nu with C|C
    ·linarith only[F,J,B,I,K,A,n,U,V,S,O,hk,hL,D,N,C]
    ·linarith only[F,B,I,K,A,f,W,S,O,hk,hL,D,N,C]
   ·rcases nu with C|C
    ·linarith only[F,J,B,I,K,A,n,U,V,S,O,hk,D,N,Q,C]
    ·linarith only[F,B,I,K,A,f,W,S,O,hk,D,N,Q,C]
   ·rcases nu with C|C
    ·linarith only[F,J,B,I,K,A,n,U,V,S,O,hk,D,N,Q,C]
    ·linarith only[F,B,I,K,A,f,W,S,O,hk,D,N,Q,C]
   ·rcases nu with C|C
    ·linarith only[F,J,B,I,K,A,d,j,U,V,O,hk,lmu,E,R,C]
    ·rcases uca nuq with P|⟨P,s⟩
     ·linarith only[F,B,I,K,A,f,W,O,hk,E,D,R,C,P]
     ·linarith only[F,B,h.q.hr,I,K,A,j,g,O,hk,E,D,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[J,B,I,K,A,n,j,U,V,m,O,hk,lmu,E,y,D]
   ·rcases uca nuq with C|⟨C,x⟩
    ·linarith only[B,I,K,A,f,W,m,O,hk,lmu,E,y,D,C]
    ·rcases h.vCases with P|⟨P,s,YB,YA,l,o⟩
     ·linarith only[J,h.q.hr,h.q.hs,I,A,j,m,O,hk,E,y,D,C,P]
     ·linarith only[B,I,K,A,m,O,hk,rv,E,y,C,x,P,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,l,d,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.q.he.1
  have F:=h.q.hc
  have J:=h.q.hv.1
  have M:=h.q.hi
  have N:=h.bi
  have P:=h.q.hL
  have R:=h.so
  have V:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have W:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with E|⟨E,o⟩|⟨E,o⟩|⟨E,o⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,j⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,j⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[J,h.q.hv.2,h.q.ha,h.b0,R,g,hw,B,C]
   ·linarith only[J,h.q.hv.2,h.q.ha,h.b0,R,g,hw,B,C]
   ·linarith only[F,J,h.b0,R,A,av,l,d,g,W,hw,B,C,I,K]
   ·linarith only[F,P,D,M,N,R,A,av,l,d,g,W,B,C,I]
   ·rcases ubS h.q.hp (by decide) (51) with Q|Q
    ·rcases step53 i (0) with O|O
     ·rcases ubS h.q.hp (by decide) (50) with S|S
      ·linarith only[h.q.he.2,J,h.q.ha,h.b0,g,B,la,C,O,S]
      ·linarith only[F,J,h.b0,A,un,av,g,B,la,C,I,j,Q,O]
     ·linarith only[F,J,R,A,n,l,d,g,W,B,la,C,I,j,O]
    ·rcases h.vCases with O|⟨O,U,YA,x,YD,YE⟩
     ·linarith only[F,D,N,R,A,n,W,E,C,I,j,Q,O]
     ·linarith only[F,M,N,A,W,B,E,C,I,j,Q,O,U,YE]
   ·rcases h.vCases with Q|⟨Q,m,YH,YG,YF,YB⟩
    ·rcases ubS h.q.hp (by decide) (44) with O|O
     ·linarith only[F,P,J,R,A,n,l,d,g,W,B,la,C,K,O]
     ·rcases step53 k (83) with S|S
      ·linarith only[F,P,J,h.b0,R,un,n,W,E,C,K,O,S]
      ·linarith only[F,P,D,M,N,A,n,l,d,B,E,C,K,Q,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[F,P,M,N,R,A,g,W,B,C,K,Q,m,YB]
     ·linarith only[d,m,O]
   ·rcases h.vCases with Q|⟨Q,m,YH,YG,YF,YB⟩
    ·rcases h.ubv high with ⟨O,U⟩|⟨O,U,YA,x⟩|⟨O,U,YA,x⟩|⟨O,U,YA,x,YD⟩|⟨O,U,YA,x,YD⟩
     ·linarith only[F,D,N,av,W,B,V,s,E,C,I,K,Q,O]
     ·rcases ubS h.q.hp (by decide) (42) with S|S
      ·rcases step53 p (373) with YC|YC
       ·linarith only[h.q.he.2,J,h.q.hv.2,B,E,C,U,x,S,YC]
       ·linarith only[F,J,N,un,n,l,d,W,V,s,E,C,I,K,S]
      ·linarith only[F,D,M,N,un,n,B,E,C,I,K,Q,U,S]
     ·linarith only[F,M,N,un,n,l,d,B,s,E,C,I,K,Q,U]
     ·linarith only[F,D,N,un,n,W,B,s,E,C,I,K,Q,U]
     ·linarith only[F,D,N,un,n,W,B,s,E,C,I,K,Q,U]
    ·linarith only[F,M,N,A,W,B,V,E,C,I,K,Q,m,YB]
   ·rcases se E C with ⟨Q,m⟩|Q
    ·simp only at m
     linarith only[F,P,D,M,N,A,n,W,B,V,s,E,C,m]
    ·linarith only[F,P,D,M,N,A,n,W,B,V,s,E,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,D,M,N,R,A,un,av,W,B,s,E,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with f|⟨f,YI,YJ⟩|f
   ·linarith only[P,D,M,N,R,A,av,l,d,cm,W,B,E,y,f]
   ·linarith only[D,M,N,R,A,un,av,cm,W,s,E,y,f,YI]
   ·linarith only[P,D,M,N,A,n,cm,W,B,V,s,E,y,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with f|f
   ·linarith only[P,D,M,N,R,A,av,l,d,W,B,s,E,o,y]
   ·linarith only[P,D,J,N,R,A,n,av,cm,W,B,V,y,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6022 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F6022 z:=by
 have h:=pay ⟨32229359,6250500,-99999980,23001404,26998711,-49999975,-9227503,0,12189141,100000010,0,9452546,-19376523,0,1328066,0,468812⟩ ⟨by decide,by decide,by decide,cast76xa687k15⟩
 dsimp only [F6022,holds,coords,R6022,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76d212k1:JRulesB72 .d .psi 128 ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ 605970 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.pay.pos
  have G:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have O:=h.limit
  have Q:=h.q.he.2
  have R:=h.q.hr
  have S:=h.q.hi
  have o:=h.q.hv.2
  have YC:=h.so
  have YL:=h.b0
  have YM:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,m,P,kz,YN,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,F,V,U⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·rcases uqn (mix) D (by decide) with ⟨YG,W,YH,YB⟩|⟨YG,W,YH,YB,YA⟩
   ·rcases h.ucJ with ⟨f,l⟩|⟨f,l⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩
    ·rcases ubS h.modT (by decide) (0) with M|M
     ·linarith only[A,B,Q,S,K,E,uv,uk,m,D,F,V,U,YB,f,M]
     ·linarith only[A,B,S,K,E,un,ue,m,P,kz,D,F,V,U,YB,M]
    ·rcases step53 i (0) with M|M
     ·rcases ubS h.q.hp (by decide) (0) with g|g
      ·rcases h.neg hz with N|⟨N,YI⟩
       ·linarith only[A,B,R,YL,K,E,re,un,n,m,P,D,F,V,U,YB]
       ·linarith only[A,B,R,YL,K,E,re,un,n,m,D,F,V,U,YB,N]
      ·linarith only[A,B,YL,K,YC,E,un,n,s,m,P,F,V,U,YB,g]
     ·rcases step53 k (-1) with g|g
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
       ·linarith only[A,B,o,R,YC,E,YM,uk,ay,s,F,V,U,YB,l,M,g,N]
       ·linarith only[A,B,C,R,YL,YC,E,YM,uk,s,F,V,U,YB,M,g]
      ·linarith only[A,B,o,R,K,E,n,s,D,F,V,U,YB,f,M,g]
    ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YB,f,l,YF]
    ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YB,f,l,YF]
    ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YB,f,l,YF]
    ·linarith only[A,B,Q,C,K,n,s,P,D,F,V,U,YB,f,l,YF,YK]
    ·rcases ubS h.q.hp (by decide) (5) with M|M
     ·linarith only[A,B,C,YC,E,n,s,P,D,F,V,U,YB,f,l,YF,YK]
     ·linarith only[A,B,S,YL,YC,E,un,n,uv,s,D,F,V,U,YB,M]
   ·rcases h.noGPay with f|⟨f,l⟩|f
    ·rcases h.ucJ with ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩
     ·linarith only[A,B,S,K,E,un,ue,m,P,kz,D,F,V,U,YA,M]
     ·rcases step53 k (-1) with g|g
      ·linarith only[A,B,C,R,h.q.hs,YC,E,n,s,kz,F,V,U,YA,M,g]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
       ·linarith only[A,B,S,C,K,E,un,n,m,P,kz,D,F,V,U,YA]
       ·linarith only[A,B,S,C,K,E,O,un,n,ya,m,P,D,F,V,U,YA,N]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,C,K,n,s,P,D,F,V,U,YA,M,j,x,d]
     ·linarith only[A,B,C,YC,E,n,s,P,D,F,V,U,YA,M,j,x,d]
    ·linarith only[A,B,S,K,E,un,ue,m,P,kz,D,F,V,U,YA,f]
    ·rcases h.ucJ with ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩
     ·linarith only[A,B,S,K,E,un,ue,m,P,kz,D,F,V,U,YA,M]
     ·rcases step53 i (0) with g|g
      ·linarith only[A,B,C,YL,K,YC,E,un,n,m,P,D,F,V,U,YA]
      ·linarith only[A,B,o,R,h.q.hs,YC,E,n,s,D,F,V,U,YA,M,g]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,S,K,E,n,s,P,D,F,V,U,YA,M,j,x]
     ·linarith only[A,B,Q,C,K,n,s,P,D,F,V,U,YA,M,j,x,d]
     ·linarith only[A,B,C,YC,E,n,s,P,D,F,V,U,YA,M,j,x,d]
  ·rcases uhz (mix) D (by decide) with ⟨YG,W⟩|⟨YG,W,YH⟩
   ·rcases h.noGPay with f|⟨f,l⟩|f
    ·linarith only[A,G,C,o,YL,YC,az,hz.hw,D,f]
    ·rcases h.cash67 with M|⟨M,j⟩
     ·linarith only[A,f,M]
     ·linarith only[A,B,I,J,G,S,C,R,K,av,yn,ya,P,D,F,W,l,j]
    ·rcases h.cash67 with M|⟨M,j⟩
     ·rcases h.ucJ with ⟨g,YD⟩|⟨g,YD⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩
      ·linarith only[A,M,g]
      ·linarith only[A,B,I,J,Q,C,K,O,un,n,s,m,D,F,W,f,YD]
      ·rcases h.ucM with N|N|N|N|⟨N,YI⟩|N|N|N
       ·linarith only[A,M,N]
       ·linarith only[A,YD,N]
       ·linarith only[A,B,I,J,G,C,R,K,n,P,D,F,W,M,YJ,YE,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,C,o,R,K,O,un,n,m,P,D,F,W,N]
       ·linarith only[A,B,I,J,G,C,o,R,K,n,P,D,F,W,M,YJ,N]
       ·linarith only[A,B,I,J,G,C,o,R,K,O,n,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,G,C,o,R,K,O,n,P,D,F,W,M,N]
      ·rcases h.zero67 with N|N|N|⟨N,YI⟩|N|N|N
       ·linarith only[A,M,N]
       ·linarith only[A,YD,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,YI]
       ·linarith only[A,B,I,J,G,C,R,K,n,s,P,D,F,W,M,YE,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,N]
      ·linarith only[A,B,I,J,G,C,R,K,n,s,P,D,F,W,M,YJ,YE]
      ·rcases h.zero67 with N|N|N|⟨N,YI⟩|N|N|N
       ·linarith only[A,M,N]
       ·linarith only[A,YD,N]
       ·linarith only[A,B,I,J,G,C,R,K,O,n,s,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,YI]
       ·linarith only[A,B,I,J,G,K,un,n,s,m,P,hz.hw,D,F,W,YE,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,N]
      ·rcases h.zero67 with N|N|N|⟨N,YI⟩|N|N|N
       ·linarith only[A,M,N]
       ·linarith only[A,YD,N]
       ·linarith only[A,B,I,J,G,C,K,O,n,s,m,P,D,F,W,M,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,YI]
       ·linarith only[A,B,I,J,G,K,un,n,s,m,P,hz.hw,D,F,W,YE,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,N]
       ·linarith only[A,B,I,J,G,K,O,un,n,s,m,P,hz.hw,D,F,W,N]
     ·linarith only[A,B,I,J,G,S,C,K,av,yn,ya,m,P,D,F,W,M,j]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (63) with f|f
    ·linarith only[A,B,I,J,G,C,K,h.pay.floor,um,rb,s,m,P,az,D,F,YH]
    ·rcases ubS h.q.hp (by decide) (31) with M|M
     ·linarith only[A,Q,C,O,ya,s,f,M]
     ·linarith only[A,B,I,J,G,C,YC,h.pay.floor,um,n,ya,s,P,D,F,YH,f,M]
  ·obtain ⟨YG,W⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with f|⟨f,l⟩|f
   ·linarith only[A,G,C,o,YL,YC,az,hz.hw,D,f]
   ·linarith only[A,B,I,J,G,C,R,K,h.pay.floor,av,s,m,P,D,F,W,l]
   ·rcases h.ucJ with ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩
    ·linarith only[A,B,I,J,G,C,R,K,av,s,m,P,D,F,W,f,j]
    ·linarith only[A,B,I,J,Q,C,K,O,un,n,s,m,D,F,W,f,j]
    ·linarith only[A,B,I,J,G,C,o,R,K,O,n,P,D,F,W,M,d]
    ·linarith only[A,B,I,J,Q,C,K,O,un,n,s,m,P,D,F,W,d]
    ·linarith only[A,B,I,J,G,C,R,K,n,s,P,D,F,W,M,x,d]
    ·linarith only[A,B,I,J,Q,S,K,O,un,n,s,m,D,F,W,f,d]
    ·linarith only[A,B,I,J,Q,S,K,O,un,n,s,m,D,F,W,f,d]
  ·obtain ⟨YG,W⟩:=ugT (mix) D (by decide)
   rcases h.noGPay with f|⟨f,l⟩|f
   ·linarith only[A,G,C,o,YL,YC,az,hz.hw,D,f]
   ·linarith only[A,B,I,J,G,C,R,K,h.pay.floor,yn,ya,s,m,P,D,F,W,l]
   ·linarith only[A,B,I,J,G,C,K,YM,n,av,s,m,P,D,F,W,f]
  ·rcases uqo (mix) D (by decide) with ⟨YG,W,YH⟩|⟨YG,W,YH⟩|⟨YG,W⟩
   ·linarith only[A,B,I,S,K,E,n,uv,uk,s,kz,YN,D,F,W,YH]
   ·linarith only[A,B,I,J,S,K,E,n,uv,uk,s,kz,YN,D,F,YH]
   ·linarith only[A,B,I,J,S,K,E,n,uv,uk,s,kz,YN,F,YG,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m n hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,j,uk,ur,ue,x,d,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.1
  have M:=h.q.hv.1
  have N:=h.q.hX
  have Q:=h.b0
  have R:=h.so
  have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,J⟩|⟨C,J⟩|⟨C,J,W⟩|⟨C,J,W⟩|⟨C,J⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨V,P⟩|⟨V,P,O⟩
   ·rcases hf with K|K
    ·linarith only[A,F,N,E,g,h.q.hK,h.bi,h.pay.floor,o,j,uk,f,m,n,lf,J,P,K]
    ·linarith only[A,F,N,I,E,M,Q,R,B,D,j,x,d,f,m,C,J,P,K]
   ·rcases hf with K|K
    ·linarith only[A,F,N,I,E,Q,R,B,o,uv,f,m,n,J,V,O,K]
    ·linarith only[A,F,N,I,E,M,Q,R,B,D,j,x,d,f,m,C,J,O,K]
  ·obtain ⟨V,P,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,F,N,I,E,Q,R,B,o,uv,f,m,n,C,J,O,K]
   ·rcases h.far1 m more C with U|U
    ·rcases ubS h.q.hp (by decide) (70) with YA|YA
     ·rcases step53 i (0) with S|S
      ·rcases step53 e (0) with l|l
       ·linarith only[A,M,h.q.ha,Q,R,m,C,K,YA,S,l]
       ·linarith only[A,F,M,Q,h.bi,R,B,D,j,x,d,f,m,C,J,O,K,U,l]
      ·linarith only[A,F,M,Q,R,B,o,j,x,d,f,m,n,C,J,O,K,U,S]
     ·rcases h.bucket m with S|⟨S,s⟩|⟨S,s⟩|⟨S,s⟩
      ·linarith only[A,h.q.hc,F,I,E,Q,R,B,o,j,n,C,J,O,K,U,YA,S]
      ·linarith only[A,F,I,E,M,Q,R,B,D,j,x,d,C,J,O,K,U,S,s]
      ·linarith only[A,F,I,E,M,Q,R,B,D,j,x,d,f,C,J,O,K,U,S]
      ·linarith only[A,F,I,E,M,Q,R,B,D,j,x,d,C,J,O,K,U,S,s]
    ·linarith only[A,F,N,I,E,M,Q,R,B,D,j,x,d,f,C,J,O,K,U]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨V,P,O⟩|⟨V,P⟩
   ·rcases hf with K|K
    ·linarith only[A,N,I,E,Q,R,B,o,uv,f,m,n,C,W,P,O,K]
    ·linarith only[A,N,I,E,Q,B,D,un,j,f,m,n,ef,C,W,P,O,K]
   ·linarith only[A,F,N,E,g,h.bi,h.pay.floor,o,uv,j,f,n,hw,gr,her,W,V,P]
  ·obtain ⟨V,P⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,F,N,E,g,h.bi,h.pay.floor,o,uv,j,f,n,hw,gr,her,C,W,P]
  ·obtain ⟨V,P⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,N,E,g,h.bi,h.pay.floor,o,uv,j,f,n,hw,gr,her,C,J,P]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,s,P,W,V,n,m,g,f,j,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have I:=h.q.hc
  have K:=h.bi
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (67) with N|N
     ·linarith only[A,I,U,h.so,B,E,V,f,j,S,Q,hk,hs,hL,hX,wx0,wx1,wx3,F,N]
     ·linarith only[A,I,C,D,K,B,P,V,Q,hk,hs,hL,hX,J,wx0,wx1,wx3,F,N]
    ·linarith only[A,I,C,D,K,B,P,W,S,Q,hk,hs,hL,hX,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,D,U,K,B,E,V,f,j,S,hk,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,I,C,D,K,B,P,W,S,Q,hk,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,D,U,K,B,E,V,f,j,S,hk,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·rcases step53 k (24) with N|N
     ·linarith only[A,I,C,D,K,B,P,W,S,Q,hk,hs,wx0,wx1,wx2,wx3,wx7,F]
     ·linarith only[A,I,D,h.q.hv.2,K,h.pay.floor,P,W,V,S,Q,hk,wx0,wx1,wx2,wx3,wx7,F,N]
   ·rcases nu with F|F
    ·linarith only[A,I,C,D,h.q.hs,K,B,E,V,n,m,hs,rv,lmu,xmu,J,wx2,wx5,F]
    ·linarith only[A,I,C,D,K,B,E,P,n,m,hs,rv,J,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with O|O
   ·linarith only[A,C,D,U,K,B,E,V,f,j,o,hk,hs,hL,hX,lmu,J,y71,w71,O]
   ·rcases uca nuq with F|⟨F,x⟩
    ·linarith only[A,D,h.b0,h.so,B,s,P,W,o,Q,hs,lmu,xmu,J,y71,w71,O,F]
    ·linarith only[A,C,D,K,B,P,n,m,o,Q,hs,rv,xmu,J,y71,w71,O,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have E:=h.q.hX
  have I:=h.q.hc
  have K:=h.q.hL
  have M:=h.pay.pos
  have P:=h.pay.pole.1
  have Q:=high.w2
  have R:=h.q.hi
  have S:=h.bi
  have n:=h.b0
  have l:=h.q.he.2
  have YF:=h.so
  have YH:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨F,N,V,YM⟩|⟨F,N,V⟩|⟨F,N,V⟩|⟨F,N⟩|⟨F,N,V,YM⟩|⟨F,N,V⟩|⟨F,N,V,_⟩|⟨F,N⟩
   ·obtain ⟨YA,f,m,YE⟩:=compatibleMain67x0 (extra) F (by decide)
    linarith only[A,C,YH,h.q.ha,n,YF,hg,hw,B,F]
   ·obtain ⟨YA,f,m⟩:=compatibleMain67x1 (extra) F (by decide)
    linarith only[A,C,YH,h.q.ha,n,YF,hg,hw,B,F]
   ·obtain ⟨YA,f,m⟩:=uqj (extra) F (by decide)
    linarith only[A,I,E,C,n,YF,M,g,av,hg,s,hw,B,la,F,N,V,m]
   ·have ineq:=ex rfl rfl J F
    obtain ⟨YA,f⟩:=uqk (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (57) with U|U
    ·rcases step53 i (0) with O|O
     ·linarith only[A,l,C,h.q.ha,n,hg,B,la,F,U,O]
     ·rcases ubS h.q.hp (by decide) (56) with j|j
      ·linarith only[A,l,C,YH,h.q.ha,n,YF,hg,B,F,j]
      ·linarith only[A,I,K,E,C,n,YF,M,g,av,s,B,J,F,N,ineq,O,j]
    ·rcases h.ueM high with ⟨O,W⟩|O|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩
     ·rcases h.cash67 with j|⟨j,YP⟩
      ·linarith only[A,O,j]
      ·rcases h.uCases with YC|⟨YC,YI,YO,YK,YV⟩
       ·linarith only[A,I,K,E,D,R,n,YF,M,s,J,F,N,ineq,U,O,YC]
       ·linarith only[A,I,K,E,D,R,C,n,YF,M,uv,hg,B,F,N,ineq,O,YO]
     ·rcases h.cash67 with j|⟨j,YP⟩
      ·linarith only[A,I,K,E,D,R,S,M,g,s,B,J,F,N,ineq,U,O,j]
      ·linarith only[A,I,K,E,D,R,S,M,av,s,B,J,F,N,ineq,U,O,j]
     ·linarith only[A,I,K,E,D,R,n,YF,M,g,hg,s,B,F,N,ineq,O,W]
     ·linarith only[A,l,C,YH,n,YF,hg,hw,B,F,YD]
   ·obtain ⟨YA,f,m,YE⟩:=uql (extra) F (by decide)
    linarith only[A,I,D,C,n,M,P,g,av,hg,s,B,la,F,N,V,YM,YE]
   ·obtain ⟨YA,f,m⟩:=uqm (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (44) with U|U
    ·linarith only[A,I,K,C,n,M,P,un,av,hg,s,B,la,F,N,V,m,U]
    ·rcases step53 k (83) with O|O
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with j|j
      ·linarith only[A,I,K,C,n,YF,M,g,av,s,B,J,F,N,V,m,U,O]
      ·linarith only[A,I,K,C,n,YF,M,um,g,ya,hg,s,B,F,N,V,m,O,j]
     ·rcases h.vCases with j|⟨j,YP,Yj,Yf,YW,YR⟩
      ·linarith only[A,I,K,D,R,S,M,g,av,yn,ya,hg,B,F,N,V,m,O,j]
      ·linarith only[A,I,K,R,S,M,P,s,B,J,F,N,V,m,U,j,YP,YR]
   ·obtain ⟨YA,f,m,_⟩:=uiO (extra) F (by decide)
    rcases h.ubv high with ⟨U,o⟩|⟨U,o,YJ,YG⟩|⟨U,o,YJ,YG⟩|⟨U,o,YJ,YG,YS⟩|⟨U,o,YJ,YG,YS⟩
    ·rcases h.cash67 with O|⟨O,W⟩
     ·linarith only[A,U,O]
     ·linarith only[A,I,E,D,R,S,av,s,B,Q,lm,J,F,N,V,m,U,W]
    ·rcases ubS h.q.hp (by decide) (42) with O|O
     ·rcases step53 p (373) with j|j
      ·linarith only[A,l,C,YH,B,J,F,o,YG,O,j]
      ·rcases step53 b (0) with YC|YC
       ·linarith only[A,I,E,l,C,g,yn,ya,hg,Q,lm,F,N,V,m,U,O,j,YC]
       ·linarith only[A,I,E,l,C,S,g,yn,ya,hg,Q,lm,F,N,V,m,U,O,j]
     ·rcases step53 p (414) with j|j
      ·rcases h.ueM high with ⟨YC,YI⟩|YC|⟨YC,YI,YO,YK⟩|⟨YC,YI,YO,YK⟩
       ·linarith only[A,l,un,B,J,F,U,o,O,j,YI]
       ·rcases step53 p (399) with YN|YN
        ·linarith only[A,I,E,C,S,g,s,B,J,F,N,V,m,U,YG,O,YC,YN]
        ·linarith only[A,I,E,D,R,S,g,s,B,J,F,N,V,m,U,O,YC,YN]
       ·linarith only[A,I,E,R,S,g,s,B,J,F,N,V,m,U,o,YJ,YI,YK]
       ·linarith only[A,I,E,R,S,g,s,B,J,F,N,V,m,U,o,YJ,YI,YK]
      ·linarith only[A,I,E,D,R,S,g,s,B,J,F,N,V,m,U,o,O,j]
    ·rcases h.vCases with O|⟨O,W,YD,x,YL,Ym⟩
     ·linarith only[A,I,E,R,S,g,yn,ya,B,lm,J,F,N,V,m,U,o,YG,O]
     ·linarith only[A,l,R,Q,YJ,O,W]
    ·linarith only[A,I,E,D,C,S,g,s,B,lm,J,F,N,V,m,U,o,YG]
    ·linarith only[A,I,E,D,C,S,g,s,B,lm,J,F,N,V,m,U,o,YG]
   ·obtain ⟨YA,f⟩:=ued (extra) F (by decide)
    rcases se J F with ⟨U,o⟩|U
    ·simp only at o
     rcases h.ubv high with ⟨O,W⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x,YL⟩|⟨O,W,YD,x,YL⟩
     ·linarith only[A,I,K,E,D,S,h.pay.floor,av,yn,ya,s,B,Q,lm,J,F,f,o,W]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,Q,J,F,f,o,O,W,x]
     ·linarith only[A,I,K,E,R,S,g,s,Q,high.w5,lm,J,F,f,o,O,W,x]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,lm,J,F,f,o,O,W,x]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,lm,J,F,f,o,O,W,x]
    ·rcases h.ubv high with ⟨O,W⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x,YL⟩|⟨O,W,YD,x,YL⟩
     ·linarith only[A,I,K,E,D,C,S,h.pay.floor,av,s,B,Q,lm,J,N,f,U,W]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,Q,J,N,f,U,O,W,x]
     ·linarith only[A,I,K,E,R,S,g,s,Q,high.w5,lm,J,N,f,U,O,W,x]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,lm,J,N,f,U,O,W,x]
     ·linarith only[A,I,K,E,D,C,S,g,s,B,lm,J,N,f,U,O,W,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 J with d|⟨d,YQ⟩|d
   ·linarith only[A,K,E,D,C,n,M,P,g,av,s,B,la,J,YB,y,y2,d]
   ·linarith only[A,E,D,C,n,M,P,g,av,s,B,la,J,YB,y,y2,d,YQ]
   ·rcases h.ubv high with ⟨YA,f⟩|⟨YA,f,m,YE⟩|⟨YA,f,m,YE⟩|⟨YA,f,m,YE,YT⟩|⟨YA,f,m,YE,YT⟩
    ·linarith only[A,K,E,D,C,S,h.pay.floor,av,s,B,Q,lm,J,YB,y,y2,d,f]
    ·linarith only[A,K,E,D,C,S,g,s,B,Q,J,YB,y,y2,d,YA,f,YE]
    ·linarith only[A,K,E,R,S,g,s,Q,high.w5,lm,J,YB,y,y2,d,YA,f,YE]
    ·linarith only[A,K,E,D,C,S,g,s,B,lm,J,YB,y,y2,d,YA,f,YE]
    ·linarith only[A,K,E,D,C,S,g,s,B,lm,J,YB,y,y2,d,YA,f,YE]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 J with d|⟨d,YQ,YU⟩|d
   ·linarith only[A,K,E,D,C,n,M,P,g,av,cm,s,B,la,J,y,y2,d]
   ·linarith only[A,D,R,M,P,g,av,cm,B,Q,lm,la,J,y,y2,d,YQ,YU]
   ·linarith only[A,K,E,D,S,P,h.pay.floor,av,yn,ya,cm,s,B,Q,lm,J,y,y2,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases ubV hb0 (by decide) (26) with d|d
   ·linarith only[A,K,E,D,R,C,n,M,P,g,av,B,Q,la,J,YB,y,y2]
   ·linarith only[A,K,E,D,R,n,M,P,g,av,cm,B,Q,lm,la,y,y2,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6036i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6036 z:=by
 have h:=pay ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ (605970) (0) ⟨by decide,by decide,by decide,jet76d212k1⟩
 dsimp only [F6036,holds,coords,R6036,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
theorem LF6036 (z:Site74) (J:ℚ) (b:J+256≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6036 z:=by
 have h:=pay ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ (605970) (0) ⟨by decide,by decide,by decide,jet76d212k1⟩
 dsimp only [F6036,holds,coords,R6036,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb270k2:JRulesB72 .e .psi 2048 ⟨26465156,25582684,-31646562,5255554,20364893,-25620308,-4500319,0,2293710,29211130,628453,4270074,-10855333,714713,965594,0,618506⟩ 23176 321863:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.cz
  have J:=h.bi
  have M:=h.q.hv.2
  have N:=h.q.he.1
  have P:=h.limit
  have Q:=h.pay.pos
  have R:=h.q.hr
  have S:=h.q.he.2
  have V:=h.q.hi
  have YC:=h.pay.pole.1
  have YG:=h.so
  have YH:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,o,U,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨D,F,YM,s⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
  ·have f:0≤yJ:=by clear * - lev jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by omega) with ⟨YB,O,YF,YD⟩|⟨YB,O,YF,YD,YL⟩
   ·rcases h.vCases with I|⟨I,W,g,m,YS,YR⟩
    ·rcases h.ucJ with ⟨K,j⟩|⟨K,j⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩
     ·rcases ubS h.modT (by omega) (0) with YE|YE
      ·linarith only[lev,A,B,S,V,C,J,G,Q,uk,o,U,F,s,YD,f,K,YE]
      ·linarith only[lev,A,B,J,G,Q,re,un,ue,U,YI,D,F,s,YD,f,I,YE]
     ·rcases step53 i (0) with YE|YE
      ·linarith only[lev,A,B,h.q.hK,YH,J,G,Q,re,n,U,D,F,s,YD,f,I,K]
      ·rcases step53 k (-1) with x|x
       ·linarith only[lev,A,B,C,R,YH,YG,G,Q,YC,uk,l,F,s,YD,f,YE,x]
       ·linarith only[lev,A,B,M,R,J,G,Q,n,l,D,F,s,YD,f,K,YE,x]
     ·linarith only[lev,A,B,S,V,J,G,Q,n,U,D,F,s,YD,f,I,K,j,YA]
     ·linarith only[lev,A,B,S,V,J,G,Q,n,U,D,F,s,YD,f,I,K,j,YA]
     ·linarith only[lev,A,B,S,V,J,G,Q,n,U,D,F,s,YD,f,I,K,j,YA]
     ·linarith only[lev,A,B,V,C,J,G,n,l,U,D,F,s,YD,f,K,j,YA,d]
     ·linarith only[lev,A,B,C,J,YG,G,n,l,U,D,F,s,YD,f,K,j,YA,d]
    ·linarith only[lev,A,B,V,J,G,Q,YC,un,l,o,kz,D,F,s,YD,f,I]
   ·linarith only[lev,A,B,V,J,Q,YC,un,ue,o,U,YI,D,F,s,YD,YL,lev,f]
  ·have f:-(2*H)≤yJ:=by clear * - lev jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by omega) with ⟨YB,O⟩|⟨YB,O,YF⟩
   ·rcases h.ucJ with ⟨I,W⟩|⟨I,W⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩
    ·rcases h.cash67 with K|⟨K,j⟩
     ·linarith only[lev,A,I,K]
     ·linarith only[lev,A,B,E,J,G,ur,ue,yn,ya,U,az,hz.hw,D,F,O,lev,f,I,W,j]
    ·linarith only[lev,A,B,E,N,R,J,G,P,n,rb,l,o,D,F,O,lev,f,I,W]
    ·linarith only[lev,A,B,E,N,C,M,J,G,P,n,o,U,D,F,O,lev,f,I,m]
    ·rcases h.zero67 with K|K|K|⟨K,j⟩|K|K|K
     ·linarith only[lev,A,I,K]
     ·linarith only[lev,A,W,K]
     ·linarith only[lev,A,B,E,C,J,G,P,un,n,l,o,U,D,F,O,lev,f,m,K]
     ·linarith only[lev,A,B,E,N,R,J,G,P,n,l,U,D,F,O,lev,f,I,m,j]
     ·linarith only[lev,A,B,E,C,M,R,J,G,n,l,U,D,F,O,lev,f,I,m,K]
     ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,K]
     ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,K]
    ·linarith only[lev,A,B,E,C,J,G,un,n,l,o,U,hz.hw,D,F,O,lev,f,g,m]
    ·rcases h.noGPay with K|⟨K,j⟩|K
     ·linarith only[lev,A,N,C,M,YH,YG,az,hz.hw,D,lev,K]
     ·linarith only[lev,A,I,K]
     ·rcases h.vCases with YE|⟨YE,YK,YQ,YP,YO,YN⟩
      ·rcases h.zero67 with x|x|x|⟨x,YJ⟩|x|x|x
       ·linarith only[lev,A,I,x]
       ·linarith only[lev,A,W,x]
       ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,x]
       ·linarith only[lev,A,B,E,C,M,R,J,G,P,n,l,U,D,F,O,lev,f,I,YJ]
       ·linarith only[lev,A,B,E,N,C,M,R,J,G,n,U,D,F,O,lev,f,I,m,x]
       ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,x]
       ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,x]
      ·linarith only[lev,A,B,E,N,V,J,G,YC,un,o,D,F,O,lev,f,m,K,YE,YK]
    ·rcases h.zero67 with K|K|K|⟨K,j⟩|K|K|K
     ·linarith only[lev,A,I,K]
     ·linarith only[lev,A,W,K]
     ·linarith only[lev,A,B,E,N,C,R,J,G,P,n,l,U,D,F,O,lev,f,I,K]
     ·linarith only[lev,A,B,E,C,M,R,J,G,P,n,l,U,D,F,O,lev,f,I,j]
     ·linarith only[lev,A,B,E,N,C,M,R,J,G,n,U,D,F,O,lev,f,I,m,K]
     ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,K]
     ·linarith only[lev,A,B,E,N,C,M,R,J,G,P,n,U,D,F,O,lev,f,I,K]
   ·rcases h.noGPay with I|⟨I,W⟩|I
    ·linarith only[lev,A,N,C,M,YH,YG,az,hz.hw,D,lev,I]
    ·linarith only[lev,A,B,E,C,R,J,h.pay.floor,av,l,o,U,hz.hw,D,F,O,YF,lev,f,W]
    ·linarith only[lev,A,B,E,C,J,YC,av,yn,ya,l,o,U,hz.hw,D,F,O,YF,lev,f,I]
  ·have f:-(4*H)≤yJ:=by clear * - lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O⟩:=ugc (mix) D (by omega)
   rcases h.noGPay with I|⟨I,W⟩|I
   ·linarith only[lev,A,N,C,M,YH,YG,az,hz.hw,D,lev,I]
   ·linarith only[lev,A,B,E,C,R,J,G,h.pay.floor,av,l,o,U,hz.hw,D,F,O,lev,f,W]
   ·rcases h.ucJ with ⟨K,j⟩|⟨K,j⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩
    ·linarith only[lev,A,B,E,C,R,J,G,av,l,o,U,hz.hw,D,F,O,lev,f,I,j]
    ·linarith only[lev,A,B,E,S,C,J,G,P,un,n,l,o,D,F,O,lev,f,I,j]
    ·linarith only[lev,A,B,E,N,C,M,J,G,P,n,o,U,D,F,O,lev,f,K,d]
    ·linarith only[lev,A,B,E,S,C,J,G,P,un,n,l,o,U,D,F,O,lev,f,d]
    ·linarith only[lev,A,B,E,C,M,R,J,G,un,n,o,U,D,F,O,lev,f,YA,d]
    ·linarith only[lev,A,B,E,S,V,J,G,P,un,n,l,o,D,F,O,lev,f,I,d]
    ·linarith only[lev,A,B,E,S,V,J,G,P,un,n,l,o,D,F,O,lev,f,I,d]
  ·have f:-(4*H)≤yJ:=by clear * - lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O⟩:=ugT (mix) D (by omega)
   linarith only[lev,A,B,E,N,C,J,G,h.pay.floor,um,rb,l,o,U,az,D,F,O,lev,f]
  ·have f:-(4*H)≤yJ:=by clear * - lev jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by omega) with ⟨YB,O,YF⟩|⟨YB,O,YF⟩|⟨YB,O⟩
   ·linarith only[lev,A,B,E,V,J,G,Q,n,uv,uk,l,kz,YI,D,F,YF,lev,f]
   ·linarith only[lev,A,B,E,V,J,Q,n,uv,uk,l,kz,YI,D,F,O,YF,lev,f]
   ·rcases h.ucJ with ⟨I,W⟩|⟨I,W⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩
    ·linarith only[lev,A,B,E,V,J,G,Q,av,uk,l,kz,YI,F,YB,O,lev,f,I,W]
    ·linarith only[lev,A,B,E,S,V,J,G,Q,n,l,kz,YI,F,YB,O,lev,f,I]
    ·linarith only[lev,A,B,E,S,C,YH,YG,G,h.pay.floor,n,l,F,YB,O,lev,f,I,W,g]
    ·linarith only[lev,A,B,E,S,V,YH,YG,G,n,l,F,YB,O,lev,f,I,W,g,m]
    ·linarith only[lev,A,B,E,S,C,YH,YG,G,h.pay.floor,n,l,F,YB,O,lev,f,I,W,g]
    ·linarith only[lev,A,B,E,S,V,YH,YG,G,n,l,F,YB,O,lev,f,I,W,g,m]
    ·linarith only[lev,A,B,E,S,V,YH,YG,G,n,l,F,YB,O,lev,f,I,W,g,m]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,j,f,W,l,ur,ue,n,o,ay,m,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hL
  have F:=h.pay.pos
  have K:=h.q.hv.2
  have M:=h.pay.pole.1
  have O:=h.q.hc
  have Q:=h.cz
  have s:=h.b0
  have x:=h.q.hv.1
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-(4*H)≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,R⟩|⟨B,C,R⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨N,I⟩|⟨N,I,P⟩
   ·rcases hf with J|J
    ·linarith only[lev,A,O,E,D,K,h.bi,Q,M,h.pay.floor,g,W,l,V,U,lf,C,I,lev,S,J]
    ·linarith only[lev,A,O,E,d,D,x,s,h.so,Q,F,M,W,n,o,V,B,C,I,lev,S,J]
   ·rcases hf with J|J
    ·linarith only[lev,A,O,E,D,K,s,h.so,Q,F,j,f,V,U,C,N,P,lev,S,J]
    ·linarith only[lev,A,O,E,d,D,x,s,h.so,Q,F,M,W,n,o,V,B,C,P,lev,S,J]
  ·obtain ⟨N,I,P⟩:=uet (ucN mix hp) B (by omega)
   rcases hf with J|J
   ·linarith only[lev,A,O,E,D,K,s,h.so,Q,F,j,f,V,U,B,C,P,lev,S,J]
   ·linarith only[lev,A,O,E,d,D,x,s,h.so,Q,F,M,W,n,o,V,B,C,P,lev,S,J]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨N,I,P⟩|⟨N,I⟩
   ·linarith only[lev,A,O,D,s,Q,F,j,f,m,U,ef,gr,her,B,R,I,P,lev,S]
   ·linarith only[lev,A,E,D,K,h.bi,Q,h.pay.floor,j,f,W,m,U,hw,gr,her,R,N,I,lev,S]
  ·obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,A,E,D,K,h.bi,Q,h.pay.floor,j,f,W,m,U,hw,gr,her,B,R,I,lev,S]
  ·obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,A,E,D,K,h.bi,Q,h.pay.floor,j,f,W,m,U,hw,gr,her,B,C,I,lev,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S n hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨re,g,l,V,o,f,x,s,ue,j,m,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.q.he.1
  have O:=h.cz
  have P:=h.so
  have Q:=h.q.hv.1
  have W:=h.b0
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
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩
   ·rcases nu with F|F
    ·linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,lmu,wx0,wx1,wx3,lev,N,F]
    ·linarith only[lev,A,J,E,h.q.hv.2,W,P,O,B,V,o,S,n,hs,hL,wx0,wx1,wx3,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,wx0,wx1,wx3,wx7,lev,N,F]
    ·linarith only[lev,A,J,E,W,P,O,B,C,V,o,S,n,hs,wx0,wx1,wx3,wx7,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,lmu,wx0,wx3,wx7,lev,N,F]
    ·linarith only[lev,A,J,E,h.q.hv.2,W,P,O,B,V,o,S,n,hs,lmu,wx0,wx3,wx7,lev,N,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,K,E,h.q.hr,h.q.hs,h.bi,O,B,C,V,f,hs,rv,lmu,I,wx2,wx5,lev,N,F]
    ·linarith only[lev,A,J,K,E,h.bi,O,B,C,V,x,s,hs,rv,I,wx0,wx2,wx5,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   have N:=rest3 (by omega)
   norm_num[urn,eSpec] at N
   rcases nu with U|U
   ·linarith only[lev,A,K,E,Q,h.q.hs,W,P,O,B,C,f,j,m,d,hs,lmu,I,y71,w71,lev,N,U]
   ·linarith only[lev,A,E,h.bi,P,O,B,V,x,s,d,n,hs,rv,lmu,I,y71,w71,lev,N,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.he.1
  have K:=h.q.hL
  have M:=h.pay.pole.1
  have O:=h.cz
  have P:=high.w2
  have Q:=h.pay.pos
  have f:=h.q.hi
  have m:=h.bi
  have x:=h.q.he.2
  have l:=h.so
  have YA:=h.b0
  have YG:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,J,R,YH⟩|⟨C,J,R⟩|⟨C,J,R⟩|⟨C,J⟩|⟨C,J,R,YH⟩|⟨C,J,R⟩|⟨C,J,R,_⟩|⟨C,J⟩
   ·have U:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n,YJ⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,D,YG,h.q.ha,YA,l,hg,hw,B,C,lev]
   ·have U:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,D,YG,h.q.ha,YA,l,hg,hw,B,C,lev]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,E,D,YA,l,O,Q,M,av,yn,ya,hg,g,hw,B,C,J,R,n,lev,U]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W⟩:=uqk (extra) C (by omega)
    linarith only[lev,A,E,K,F,f,D,YA,l,O,Q,M,av,yn,ya,hg,B,C,J,W,lev,U]
   ·have U:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n,YJ⟩:=uql (extra) C (by omega)
    linarith only[lev,A,E,F,f,D,YA,l,O,Q,M,av,yn,ya,hg,B,C,J,YH,YJ,lev,U]
   ·have U:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n⟩:=uqm (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (716) with S|S
    ·linarith only[lev,A,E,K,x,D,YA,l,O,Q,M,av,yn,ya,hg,B,C,R,n,lev,U,S]
    ·rcases step53 k (1331) with N|N
     ·linarith only[lev,A,E,K,D,YA,l,O,Q,ut,av,g,B,I,C,R,n,lev,U,S,N]
     ·linarith only[lev,A,E,K,F,f,D,YA,l,O,Q,M,av,yn,ya,hg,B,C,R,n,U,N]
   ·have U:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W,n,_⟩:=uiO (extra) C (by omega)
    rcases h.ubv high with ⟨S,j⟩|⟨S,j,YF,d⟩|⟨S,j,YF,d⟩|⟨S,j,YF,d,YK⟩|⟨S,j,YF,d,YK⟩
    ·rcases h.cash67 with N|⟨N,YC⟩
     ·linarith only[lev,A,S,N]
     ·linarith only[lev,A,E,F,f,m,O,av,g,B,P,lm,I,C,J,R,n,lev,U,S,YC]
    ·rcases ubS h.q.hp (by omega) (682) with N|N
     ·rcases step53 p (6773) with V|V
      ·linarith only[lev,A,x,D,YG,B,I,C,lev,j,d,N,V]
      ·linarith only[lev,A,E,D,m,O,ut,yn,ya,hg,B,P,C,J,R,n,lev,U,S,YF,N,V]
     ·rcases step53 k (1707) with V|V
      ·linarith only[lev,A,E,f,m,O,ut,g,B,I,C,J,R,n,U,S,j,YF,d,N,V]
      ·linarith only[lev,A,E,F,D,m,O,ut,g,B,P,I,C,J,R,n,U,S,j,d,V]
    ·rcases h.vCases with N|⟨N,YC,YO,YN,YM,YL⟩
     ·linarith only[lev,A,E,x,m,O,ut,yn,ya,B,lm,I,C,J,R,n,lev,U,S,j,d,N]
     ·linarith only[lev,A,x,f,P,YF,N,YC]
    ·linarith only[lev,A,E,F,D,m,O,ut,g,B,lm,I,C,J,R,n,lev,U,S,j,d]
    ·linarith only[lev,A,E,F,D,m,O,ut,g,B,lm,I,C,J,R,n,lev,U,S,j,d]
   ·have U:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,W⟩:=ued (extra) C (by omega)
    rcases se I C with ⟨S,j⟩|S
    ·simp only at j
     rcases h.cash67 with N|⟨N,YC⟩
     ·rcases h.ubv high with ⟨V,s⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o,YI⟩|⟨V,s,YB,o,YI⟩
      ·linarith only[lev,A,N,V]
      ·linarith only[lev,A,E,K,D,m,O,ut,g,B,P,I,C,W,j,lev,U,N,s,YB,o]
      ·linarith only[lev,A,E,K,x,m,O,ut,g,B,P,high.w5,lm,I,C,W,j,lev,U,N,o]
      ·linarith only[lev,A,E,K,F,D,m,O,ut,g,B,lm,I,C,W,j,lev,U,N,s,o]
      ·linarith only[lev,A,E,K,F,D,m,O,ut,g,B,lm,I,C,W,j,lev,U,N,s,o]
     ·linarith only[lev,A,E,K,F,f,m,O,av,g,B,P,lm,I,C,W,j,lev,U,N,YC]
    ·rcases h.cash67 with N|⟨N,YC⟩
     ·rcases h.ubv high with ⟨V,s⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o,YI⟩|⟨V,s,YB,o,YI⟩
      ·linarith only[lev,A,N,V]
      ·linarith only[lev,A,E,K,D,YG,m,O,ut,g,B,P,I,J,W,S,lev,U,N,s,o]
      ·linarith only[lev,A,E,K,x,m,O,ut,g,B,P,high.w5,lm,I,J,W,S,lev,U,N,o]
      ·linarith only[lev,A,E,K,F,D,m,O,ut,g,B,lm,I,J,W,S,lev,U,N,s,o]
      ·linarith only[lev,A,E,K,F,D,m,O,ut,g,B,lm,I,J,W,S,lev,U,N,s,o]
     ·linarith only[lev,A,E,K,F,f,m,O,av,g,B,P,lm,I,J,W,S,lev,U,N,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   linarith only[lev,A,K,F,f,D,YA,l,O,Q,M,av,yn,ya,B,P,I,YE,y,y2,lev,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   linarith only[lev,A,K,F,f,D,YA,l,O,Q,M,av,yn,ya,cm,B,P,I,y,y2,lev,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   linarith only[lev,A,K,F,f,D,YA,l,O,Q,M,av,yn,ya,B,P,I,YE,y,y2,lev,U]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6054 (z:Site74) (J:ℚ) (b:J+8192≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6054 z:=by
 have h:=pay ⟨26465156,25582684,-31646562,5255554,20364893,-25620308,-4500319,0,2293710,29211130,628453,4270074,-10855333,714713,965594,0,618506⟩ (23176) (321863) ⟨by decide,by decide,by decide,jet76eb270k2⟩
 dsimp only [F6054,holds,coords,R6054,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1287452:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1049k0:MixRules62 .psi 256 ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,1214907,4432790,0,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,ut,s,av,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hc
  have E:=h.q.hv.2
  have F:=h.limit
  have G:=h.q.hi
  have I:=h.q.hL
  have M:=h.bi
  have Q:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,O,S,o,f,d,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,K,l,g⟩|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩
  ·rcases uqn (mix) C (by decide) with ⟨R,P,V,n⟩|⟨R,P,V,n,YI⟩
   ·rcases h.vCases with J|⟨J,m,YH,YG,YF,YE⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[D,B,G,h.q.hr,h.q.hs,M,Q,A,ue,C,K,J,N]
     ·rcases ubS h.q.hp (by decide) (0) with j|j
      ·linarith only[D,M,h.so,Q,A,F,U,O,S,C,K,J,N,j]
      ·linarith only[D,B,G,h.b0,h.so,Q,A,F,ut,U,C,K,J,j]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[D,B,G,M,Q,A,W,O,o,C,K,J,N]
     ·linarith only[U,m,N]
   ·linarith only[D,B,G,E,h.b0,h.so,A,F,W,U,O,C,K,n]
  ·rcases uhz (mix) C (by decide) with ⟨R,P⟩|⟨R,P,V⟩
   ·rcases h.noGPay with J|⟨J,m⟩|J
    ·linarith only[B,h.q.hv.1,E,h.b0,h.so,d,hz.hw,C,J]
    ·linarith only[D,I,B,G,E,M,Q,F,W,U,O,S,C,J]
    ·rcases h.vCases with N|⟨N,x,YD,YC,YB,YA⟩
     ·linarith only[D,I,B,h.q.hr,M,Q,A,F,ur,U,O,S,C,N]
     ·linarith only[D,I,B,G,M,Q,A,W,U,O,S,C,N,x]
   ·linarith only[D,I,B,G,E,M,A,F,W,U,O,S,C,P]
  ·obtain ⟨R,P⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with J|⟨J,m⟩|J
   ·linarith only[B,h.q.hv.1,E,h.b0,h.so,d,hz.hw,C,J]
   ·linarith only[D,I,B,G,E,M,Q,F,W,U,O,S,C,J]
   ·linarith only[D,I,B,G,E,M,Q,A,F,W,U,O,S,C]
  ·obtain ⟨R,P⟩:=ugT (mix) C (by decide)
   linarith only[D,I,B,G,E,M,Q,A,F,W,U,O,S,C]
  ·rcases uqo (mix) C (by decide) with ⟨R,P,V⟩|⟨R,P,V⟩|⟨R,P⟩
   ·linarith only[D,I,B,G,E,M,Q,A,F,s,U,o,f,C]
   ·linarith only[D,I,B,G,E,M,A,F,s,U,o,f,C,P]
   ·linarith only[D,I,B,G,E,M,Q,A,F,s,U,o,f,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 M O hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,s,V,W,j,x,n,d,m,N,ay,P,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.limit
  have D:=h.q.hi
  have F:=h.q.hL
  have J:=h.q.he.1
  have Q:=h.cz
  have f:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,K⟩|⟨B,K⟩|⟨B,K,U⟩|⟨B,K,U⟩|⟨B,K⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨E,I⟩|⟨E,I,S⟩
   ·rcases hf with R|R
    ·linarith only[F,J,D,h.b0,h.so,Q,A,C,V,N,P,M,O,B,R]
    ·linarith only[F,J,D,h.q.ha,h.b0,h.so,Q,A,j,N,P,M,O,B,R]
   ·linarith only[F,J,D,h.b0,h.so,Q,A,C,V,N,P,M,O,gr,B]
  ·obtain ⟨E,I,S⟩:=uet (ucN mix hp) B (by decide)
   linarith only[F,J,D,h.b0,h.so,Q,A,C,V,N,P,M,O,gr,B]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨E,I,S⟩|⟨E,I⟩
   ·linarith only[J,D,h.b0,h.so,Q,A,C,V,N,P,M,O,gr,E,I]
   ·linarith only[F,f,D,h.bi,Q,A,C,W,N,P,M,O,hw,her,E]
  ·obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[F,f,D,h.bi,Q,A,C,W,N,P,M,O,hw,her,B]
  ·obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[F,f,D,h.bi,Q,A,C,W,N,P,M,O,hw,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,j,o,U,n,W,s,V,x,m,N,l,f,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have E:=h.q.hc
  have F:=h.limit
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 D
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[E,B,h.q.ha,S,K,I,J,A,W,N,P,O,hs,hL,wx0,C]
    ·linarith only[E,B,S,K,I,J,A,F,U,N,P,O,hs,hL,wx0,C]
   ·rcases nu with C|C
    ·linarith only[E,B,h.q.ha,S,K,I,J,A,W,N,P,O,hs,wx0,wx1,C]
    ·linarith only[E,B,S,K,I,J,A,F,U,N,P,O,hs,wx0,wx1,C]
   ·rcases nu with C|C
    ·linarith only[E,B,h.q.ha,S,K,I,J,A,W,N,P,O,hs,wx0,wx1,C]
    ·linarith only[E,B,S,K,I,J,A,F,U,N,P,O,hs,wx0,wx1,C]
   ·linarith only[E,B,S,K,I,J,A,F,j,V,N,O,hs,D,wx0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[B,h.q.hi,h.q.hr,K,I,J,A,F,V,N,f,O,hs,lmu,D,Q]
   ·linarith only[B,h.q.hi,h.q.hr,K,I,J,A,F,V,N,f,O,hs,lmu,D,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,g,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.cz
  have N:=h.q.hL
  have O:=h.q.hv.1
  have Q:=high.w2
  have S:=h.so
  have U:=h.bi
  have W:=h.q.ha
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with K|⟨K,x⟩|⟨K,x⟩|⟨K,x⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,I,m,YG⟩|⟨B,I,m⟩|⟨B,I,m⟩|⟨B,I⟩|⟨B,I,m,YG⟩|⟨B,I,m⟩|⟨B,I,m,_⟩|⟨B,I⟩
   ·obtain ⟨s,o,YA,YI⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[O,h.q.hv.2,W,j,S,n,hw,A,B]
   ·obtain ⟨s,o,YA⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[O,h.q.hv.2,W,j,S,n,hw,A,B]
   ·obtain ⟨s,o,YA⟩:=uqj (extra) B (by decide)
    linarith only[D,O,W,j,S,J,C,g,V,n,f,hw,A,B,I]
   ·obtain ⟨s,o⟩:=uqk (extra) B (by decide)
    linarith only[D,N,E,F,W,j,S,J,C,g,V,n,f,A,B]
   ·obtain ⟨s,o,YA,YI⟩:=uql (extra) B (by decide)
    rcases h.vCases with P|⟨P,R,d,YB,YF,YH⟩
    ·rcases ubS h.q.hp (by decide) (102) with M|M
     ·linarith only[D,O,W,j,S,J,C,g,V,n,f,A,B,I,M]
     ·linarith only[D,E,F,j,S,J,C,ut,V,n,A,B,I,P,M]
    ·linarith only[D,F,j,S,J,C,V,n,f,A,B,I,P,R,YH]
   ·obtain ⟨s,o,YA⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[D,N,O,W,j,S,J,C,g,V,n,f,A,B,P]
    ·rcases h.ueM high with ⟨M,l⟩|M|⟨M,l,YD,YE⟩|⟨M,l,YD,YE⟩
     ·linarith only[D,N,E,F,j,S,J,g,V,n,f,A,B,P,M]
     ·linarith only[D,N,E,F,U,J,C,ut,V,f,A,K,B,P,M]
     ·linarith only[D,N,E,F,j,S,J,un,ut,V,n,f,A,B,l]
     ·linarith only[D,N,h.q.he.2,O,j,U,S,J,un,ut,V,n,A,B,YD]
   ·obtain ⟨s,o,YA,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨P,R⟩|⟨P,R,d,YB⟩|⟨P,R,d,YB⟩|⟨P,R,d,YB,YF⟩|⟨P,R,d,YB,YF⟩
    ·linarith only[D,E,F,U,J,g,V,f,A,Q,lm,K,B,I,P]
    ·rcases ubS h.q.hp (by decide) (85) with M|M
     ·linarith only[D,O,W,U,J,un,ut,V,n,f,A,Q,B,I,M]
     ·linarith only[D,F,U,J,un,ut,V,f,A,K,B,I,R,d,M]
    ·rcases h.vCases with M|⟨M,l,YD,YE,YK,YJ⟩
     ·rcases ubS h.q.hp (by decide) (85) with YC|YC
      ·linarith only[D,W,U,J,un,ut,V,n,A,lm,B,I,R,M,YC]
      ·linarith only[D,F,U,J,un,ut,V,A,high.w5,K,B,I,R,M,YC]
     ·linarith only[h.q.he.2,F,Q,d,M,l]
    ·linarith only[D,E,F,U,J,un,ut,V,f,A,lm,K,B,I,R]
    ·rcases ubS h.q.hp (by decide) (85) with M|M
     ·linarith only[O,h.q.hv.2,n,f,A,lm,R,M]
     ·linarith only[D,E,F,U,J,un,ut,V,f,A,lm,K,B,I,M]
   ·obtain ⟨s,o⟩:=ued (extra) B (by decide)
    rcases se K B with ⟨P,R⟩|P
    ·simp only at R
     linarith only[D,N,E,F,U,J,C,g,V,f,A,Q,lm,K,B]
    ·linarith only[D,N,E,F,U,J,C,g,V,f,A,Q,lm,K,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,E,F,U,S,J,C,g,V,f,A,Q,lm,K,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,E,F,U,S,J,C,g,V,cm,f,A,Q,lm,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[N,E,F,U,S,J,C,g,V,cm,f,A,Q,lm,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6074 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6074 z:=by
 have h:=pay ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,1214907,4432790,0,0⟩ (0) ⟨by decide,by decide,by decide,cast76xt1049k0⟩
 dsimp only [F6074,holds,coords,R6074,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76tb1013k0:uAos .skip 2048 ⟨58245905,38129746,-130779626,36291321,38457813,-36619748,-20902595,0,25552281,57540111,0,10995244,-22515688,5495295,3568218,0,0⟩ 0 2747646:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  obtain ⟨l,S,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.cz
  have F:=h.pay.pole.1
  have G:=h.bi
  have J:=h.q.he.1
  have P:=h.q.hv.2
  have Q:=h.so
  have f:=h.q.hv.1
  have j:=h.q.hi
  have m:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,R,K,x,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,D,g,d⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩
  ·have N:0≤yJ+2*z:=by clear * - lev jet A h;have:=h.cz;omega
   rcases h.vCases with E|⟨E,s,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨O,I⟩|⟨O,I⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩
    ·linarith only[lev,B,j,f,h.q.hs,G,Q,C,S,R,A,D,N,O]
    ·rcases ubS h.q.hp (by omega) (0) with o|o
     ·linarith only[lev,B,j,h.q.hr,G,Q,C,l,S,V,A,D,N,E]
     ·linarith only[lev,B,J,j,G,Q,C,S,V,A,D,N,E,o]
    ·linarith only[lev,B,G,Q,C,S,V,W,K,A,D,N,E,I,M]
    ·linarith only[lev,B,G,Q,C,S,V,W,K,A,D,N,E,I,M]
    ·linarith only[lev,B,G,Q,C,S,V,W,K,A,D,N,E,I,M]
    ·linarith only[lev,B,G,Q,C,S,V,W,K,A,D,N,E,I,M]
    ·linarith only[lev,B,G,Q,C,S,V,W,K,A,D,N,E,I,M]
   ·linarith only[lev,B,j,G,C,F,S,W,R,x,A,D,N,E]
  ·have N:-(2*H)≤yJ:=by clear * - lev jet A h;have:=h.cz;omega
   rcases h.noGPay with E|⟨E,s⟩|E
   ·linarith only[lev,J,f,P,h.b0,Q,az,hz.hw,A,lev,E]
   ·linarith only[lev,B,m,J,P,G,C,S,R,K,hz.hw,A,lev,N,E]
   ·linarith only[lev,B,m,J,P,G,C,F,S,R,K,hz.hw,A,lev,N]
  ·have N:-(2*H)≤yJ:=by clear * - lev jet A h;have:=h.cz;omega
   linarith only[lev,B,m,J,f,P,h.q.hr,G,C,F,R,K,A,lev,N]
  ·have N:-(2*H)≤yJ:=by clear * - lev jet A h;have:=h.cz;omega
   linarith only[lev,B,m,J,P,G,C,F,S,R,K,hz.hw,A,lev,N]
  ·have N:-(2*H)≤yJ:=by clear * - lev jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by omega) (255) with E|E
   ·linarith only[lev,f,W,n,A,lev,E]
   ·linarith only[lev,B,m,j,G,Q,C,F,V,W,x,n,A,N,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨o,V,j,R,O,W,m,f,n,S,U,x,N,s⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hi
  have Q:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  have J:-(2*H)≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases hf with I|I
   ·linarith only[lev,D,E,F,h.q.hv.2,h.bi,h.so,Q,A,O,P,K,B,lev,J,I]
   ·linarith only[lev,D,E,h.q.he.1,h.q.hv.1,h.b0,h.so,Q,A,W,S,U,P,K,B,lev,J,I]
  ·linarith only[lev,D,E,F,h.bi,h.so,Q,A,R,N,K,gr,her,B,lev,J]
  ·linarith only[lev,D,E,F,h.bi,h.so,Q,A,R,N,K,ef,her,B,lev,J]
  ·linarith only[lev,D,E,F,h.q.hv.2,h.bi,Q,A,O,N,K,hw,her,B,lev,J]
  ·linarith only[lev,D,E,F,h.bi,Q,A,V,O,N,K,hw,her,B,lev,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨x,d,g,o,W,V,l,j,s,S,U,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 E
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by omega) with ⟨⟨B,O⟩,I⟩|⟨⟨B,O,R,f⟩,I⟩|⟨⟨B,O,R,f⟩,I⟩|⟨⟨B,O,R⟩,I⟩
   ·rcases nu with C|C
    ·linarith only[lev,F,n,N,J,K,A,V,S,U,Q,P,hk,hs,lmu,B,lev,I,C]
    ·linarith only[lev,F,h.q.he.2,h.q.hi,N,J,K,A,W,Q,P,hk,hL,B,lev,I,C]
   ·rcases nu with C|C
    ·linarith only[lev,F,n,N,J,K,A,V,S,U,Q,P,hk,hs,B,O,lev,I,C]
    ·linarith only[lev,F,h.q.hi,h.q.hv.2,N,J,K,A,W,Q,P,hk,B,O,lev,I,C]
   ·rcases nu with C|C
    ·linarith only[lev,F,n,N,J,K,A,V,S,U,Q,P,hk,hs,lmu,B,lev,I,C]
    ·linarith only[lev,F,h.q.he.2,h.q.hi,N,J,K,A,W,Q,P,hk,lmu,B,lev,I,C]
   ·linarith only[lev,F,h.q.he.1,h.q.hr,N,J,K,A,j,P,hk,rv,E,B,lev,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have I:=rest3 (by omega)
   norm_num[urn,urj] at I
   rcases nu with B|B
   ·linarith only[lev,N,J,K,A,x,V,j,S,U,m,P,hs,rv,lmu,E,lev,I,B]
   ·linarith only[lev,h.q.he.1,N,J,K,A,o,s,m,P,hk,rv,lmu,E,lev,I,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  obtain ⟨re,m,um,g,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=high.eq
  have F:=h.q.hc
  have I:=h.q.hv.1
  have J:=h.cz
  have K:=high.w2
  have M:=h.q.he.1
  have O:=h.q.hi
  have Q:=h.q.hL
  have V:=h.so
  have j:=h.bi
  have l:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have U:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket o with D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   rcases one with ⟨A,E,S,YA⟩|⟨A,E,S⟩|⟨A,E,S⟩|⟨A,E⟩|⟨A,E,S,YA⟩|⟨A,E,S⟩|⟨A,E,S,_⟩|⟨A,E⟩
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    linarith only[lev,I,h.q.hv.2,h.q.ha,l,V,o,hw,C,A,lev]
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    linarith only[lev,I,h.q.hv.2,h.q.ha,l,V,o,hw,C,A,lev]
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    linarith only[lev,F,I,l,V,J,B,s,yn,ya,o,U,hw,C,A,E,lev,N]
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    linarith only[lev,F,Q,M,I,l,V,J,B,m,s,o,U,C,A,lev,N]
   ·have N:-(1*H)≤yJ:=by clear * - lev jm A;omega
    linarith only[lev,F,M,I,l,V,J,B,m,s,o,U,C,A,E,lev,N]
   ·have N:(1*H)≤yJ:=by clear * - lev jm A;omega
    rcases ubS h.q.hp (by omega) (745) with P|P
    ·linarith only[lev,F,Q,M,I,l,V,J,B,s,yn,ya,o,U,C,A,lev,N]
    ·linarith only[lev,F,Q,M,I,l,V,J,B,m,s,o,U,C,A,N,P]
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    rcases h.ubv high with ⟨P,R⟩|⟨P,R,f,d⟩|⟨P,R,f,d⟩|⟨P,R,f,d,YC⟩|⟨P,R,f,d,YC⟩
    ·linarith only[lev,F,O,j,J,uv,U,C,K,high.w5,n,D,A,E,lev,N,P]
    ·linarith only[lev,F,M,O,j,J,m,g,U,C,K,D,A,E,lev,N,R]
    ·rcases h.vCases with x|⟨x,YB,YG,YF,YE,YD⟩
     ·linarith only[lev,F,O,j,J,m,g,yn,ya,C,n,D,A,E,lev,N,R,x]
     ·linarith only[lev,h.q.he.2,O,K,f,x,YB]
    ·linarith only[lev,F,O,j,J,m,g,U,C,n,D,A,E,lev,N,R,f]
    ·linarith only[lev,F,O,j,J,m,g,U,C,n,D,A,E,lev,N,R,f]
   ·have N:-(2*H)≤yJ:=by clear * - lev jm A;omega
    rcases se D A with ⟨P,R⟩|P
    ·simp only at R
     linarith only[lev,F,Q,O,j,J,B,g,U,C,K,high.w5,n,D,A,lev,N]
    ·linarith only[lev,F,Q,O,j,J,B,g,U,C,K,high.w5,n,D,P,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   linarith only[lev,Q,O,V,J,B,m,s,U,C,K,n,la,D,W,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   linarith only[lev,Q,M,I,j,V,J,B,s,yn,ya,cm,U,C,K,D,lev,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   linarith only[lev,Q,M,j,V,J,B,m,s,cm,U,C,K,n,W,lev,N]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6083 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 2048 d C E → 0≤T0 2048 z d+C*z.mix+E*J):F6083 z:=by
 have h:=pay ⟨58245905,38129746,-130779626,36291321,38457813,-36619748,-20902595,0,25552281,57540111,0,10995244,-22515688,5495295,3568218,0,0⟩ (0) (2747646) ⟨by decide,by decide,by decide,jet76tb1013k0⟩
 dsimp only [F6083,holds,coords,R6083,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (2747646:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76d298k1:JRulesB72 .d .psi 256 ⟨35098978,25282812,-31395169,6014521,19396363,-25410744,-3801692,0,661413,25539236,625323,4066198,-11511091,136497,1105146,0,314827⟩ 707987 4624:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hL
  have F:=h.q.he.1
  have I:=h.cz
  have J:=h.q.hr
  have K:=h.bi
  have M:=h.q.hv.2
  have O:=h.limit
  have S:=h.pay.pos
  have m:=h.q.hi
  have s:=h.q.he.2
  have YB:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,o,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  rcases cost with ⟨E,G,YJ,d⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have W:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YA,Q,YC,l⟩|⟨YA,Q,YC,l,YI⟩
   ·rcases h.vCases with j|⟨j,YG,YR,YQ,YP,YO⟩
    ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩
     ·rcases ubS h.modT (by decide) (0) with P|P
      ·linarith only[A,B,s,m,C,K,I,S,uk,o,R,G,d,l,W,N,P]
      ·rcases step53 k (-1) with U|U
       ·linarith only[A,B,C,J,h.so,I,S,uk,ez,kz,G,d,YA,l,W,P,U]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
        ·linarith only[A,B,K,I,S,un,ue,o,R,E,G,d,l,W,j,P,U]
        ·linarith only[A,B,K,I,S,O,un,ue,ya,o,R,E,G,d,l,W,j,P,g]
     ·rcases ubS h.q.hp (by decide) (0) with P|P
      ·rcases step53 i (0) with U|U
       ·linarith only[A,B,J,h.b0,K,I,S,re,n,R,E,G,d,l,W,j,N]
       ·rcases step53 k (-1) with g|g
        ·linarith only[A,B,C,J,h.so,I,S,YB,uk,ez,G,d,YA,l,W,U,g]
        ·linarith only[A,B,C,J,K,I,S,YB,ez,o,E,G,d,l,W,U,g]
      ·linarith only[A,B,s,m,K,h.so,I,S,n,R,G,d,l,W,j,N,P]
     ·linarith only[A,B,s,m,K,I,S,n,R,E,G,d,l,W,j,N,V,x]
     ·linarith only[A,B,s,m,K,I,S,n,R,E,G,d,l,W,j,N,V,x]
     ·linarith only[A,B,s,m,K,I,S,n,R,E,G,d,l,W,j,N,V,x]
     ·linarith only[A,B,m,C,K,I,n,ez,R,E,G,d,l,W,N,V,x,f]
     ·linarith only[A,B,C,K,h.so,I,n,ez,R,E,G,d,l,W,N,V,x,f]
    ·linarith only[A,B,m,K,I,S,YB,un,ez,o,kz,E,G,d,l,W,j]
   ·linarith only[A,B,m,K,S,YB,un,ue,o,R,YD,E,G,d,l,YI,W]
  ·have W:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YA,Q⟩|⟨YA,Q,YC⟩
   ·rcases h.noGPay with j|⟨j,YG⟩|j
    ·linarith only[A,F,C,M,h.b0,h.so,az,hz.hw,E,j]
    ·rcases h.cash67 with N|⟨N,V⟩
     ·linarith only[A,j,N]
     ·linarith only[A,B,D,F,m,C,J,K,I,av,yn,ya,R,E,G,Q,W,j,V]
    ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩
     ·linarith only[A,B,D,F,C,J,K,I,av,ez,o,R,E,G,Q,W,j,V]
     ·linarith only[A,B,D,s,C,K,I,O,un,n,ez,o,E,G,Q,W,j,V]
     ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,V,P]
      ·linarith only[A,B,D,F,C,J,K,I,n,R,E,G,Q,W,N,x,f,P]
      ·linarith only[A,B,D,F,C,J,K,I,O,n,ez,R,E,G,Q,W,N,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,YF]
      ·linarith only[A,B,D,F,C,M,J,K,I,n,R,E,G,Q,W,N,x,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
     ·rcases h.ucM with P|P|P|P|⟨P,YF⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,V,P]
      ·linarith only[A,B,D,m,C,J,K,I,un,n,o,R,E,G,Q,W,f,P]
      ·linarith only[A,B,D,F,K,I,O,n,ez,o,R,hz.hw,E,G,Q,W,N,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,YF]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
       ·linarith only[A,B,D,J,K,I,re,n,ay,o,R,E,G,Q,W,N,f,P,U]
       ·linarith only[A,B,D,F,C,M,K,I,n,ya,R,E,G,Q,W,N,f,P,U]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
     ·linarith only[A,B,D,C,M,J,K,I,n,ez,R,E,G,Q,W,N,x,f]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·rcases h.zero67 with U|U|U|⟨U,YE⟩|U|U|U
       ·linarith only[A,N,U]
       ·linarith only[A,V,U]
       ·linarith only[A,B,D,F,C,J,K,I,n,ay,R,E,G,Q,W,N,f,P,U]
       ·linarith only[A,B,D,J,K,I,re,n,ay,o,R,E,G,Q,W,N,P,U,YE]
       ·linarith only[A,B,D,J,K,I,re,n,ay,o,R,E,G,Q,W,N,f,P,U]
       ·linarith only[A,B,D,J,K,I,re,un,n,ay,o,R,E,G,Q,W,f,P,U]
       ·linarith only[A,B,D,J,K,I,re,n,ay,o,R,E,G,Q,W,N,f,P,U]
      ·rcases h.vCases with U|⟨U,YE,YN,YM,YL,YK⟩
       ·rcases h.zero67 with g|g|g|⟨g,YH⟩|g|g|g
        ·linarith only[A,N,g]
        ·linarith only[A,V,g]
        ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,g]
        ·linarith only[A,B,D,J,K,I,O,n,ez,R,E,G,Q,W,N,U,g,YH]
        ·linarith only[A,B,D,F,C,M,K,I,n,ya,R,E,G,Q,W,N,f,P,g]
        ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,g]
        ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,g]
       ·linarith only[A,ya,P,YE]
     ·rcases h.zero67 with P|P|P|⟨P,YF⟩|P|P|P
      ·linarith only[A,N,P]
      ·linarith only[A,V,P]
      ·linarith only[A,B,D,F,K,I,O,n,ez,o,R,hz.hw,E,G,Q,W,N,P]
      ·rcases h.ucM with U|U|U|U|⟨U,YE⟩|U|U|U
       ·linarith only[A,N,U]
       ·linarith only[A,V,U]
       ·linarith only[A,B,D,J,K,I,re,n,o,R,E,G,Q,W,N,f,YF,U]
       ·linarith only[A,B,D,F,C,J,K,I,O,n,ez,R,E,G,Q,W,N,U]
       ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,YE]
       ·linarith only[A,B,D,F,C,M,J,K,I,n,R,E,G,Q,W,N,f,U]
       ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,U]
       ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,U]
      ·linarith only[A,B,D,F,C,M,J,K,I,n,R,E,G,Q,W,N,f,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
      ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,P]
   ·linarith only[A,B,D,F,C,M,K,h.pay.floor,um,rb,o,R,az,E,G,Q,YC,W]
  ·have W:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YA,Q⟩:=ugc (mix) E (by decide)
   rcases h.noGPay with j|⟨j,YG⟩|j
   ·linarith only[A,F,C,M,h.b0,h.so,az,hz.hw,E,j]
   ·linarith only[A,B,D,F,C,J,K,I,h.pay.floor,av,ez,o,R,E,G,Q,W,YG]
   ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩
    ·linarith only[A,B,D,F,C,J,K,I,av,ez,o,R,E,G,Q,W,j,V]
    ·linarith only[A,B,D,s,C,K,I,O,un,n,ez,o,E,G,Q,W,j,V]
    ·linarith only[A,B,D,F,C,M,J,K,I,O,n,R,E,G,Q,W,N,f]
    ·linarith only[A,B,D,s,C,K,I,O,un,n,ez,o,R,E,G,Q,W,f]
    ·linarith only[A,B,D,C,M,J,K,I,n,ez,R,E,G,Q,W,N,x,f]
    ·linarith only[A,B,D,s,m,K,I,O,un,n,ez,o,E,G,Q,W,j,f]
    ·linarith only[A,B,D,s,m,K,I,O,un,n,ez,o,E,G,Q,W,j,f]
  ·have W:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YA,Q⟩:=ugT (mix) E (by decide)
   linarith only[A,B,D,F,C,M,K,I,h.pay.floor,um,rb,o,R,az,E,G,Q,W]
  ·have W:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YA,Q,YC⟩|⟨YA,Q,YC⟩|⟨YA,Q⟩
   ·linarith only[A,B,D,m,K,I,S,n,uv,uk,ez,kz,YD,E,G,YC,W]
   ·linarith only[A,B,D,m,K,S,n,uv,uk,ez,kz,YD,E,G,Q,YC,W]
   ·rcases ubS h.q.hp (by decide) (63) with j|j
    ·linarith only[A,C,ez,YD,YA,j]
    ·linarith only[A,B,D,m,K,I,S,n,uv,uk,ez,kz,YD,G,Q,W,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 n m hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,o,uk,ur,ue,yn,ya,ay,j,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hL
  have F:=h.q.hi
  have K:=h.cz
  have M:=h.q.hv.2
  have N:=h.bi
  have O:=h.q.hv.1
  have R:=h.q.he.1
  have S:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside n hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-512≤yJ:=by norm_num[urn,dSpec] at jet;exact jet
  rcases cost with ⟨D,I⟩|⟨D,I⟩|⟨D,I,V⟩|⟨D,I,V⟩|⟨D,I⟩
  ·rcases ulh (ucN mix hp) D (by decide) with ⟨f,Q⟩|⟨f,Q,P⟩
   ·rcases hf with J|J
    ·rcases h.vCases with x|⟨x,YC,YG,YF,YE,YB⟩
     ·linarith only[A,E,M,h.q.hK,N,K,h.pay.floor,d,uk,yn,ya,j,n,m,lf,I,Q,U,J,x]
     ·linarith only[A,E,F,M,h.q.hK,N,K,C,h.pay.floor,j,n,m,lf,I,Q,U,J,YC,YB]
    ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,j,n,D,I,Q,U,J]
   ·rcases hf with J|J
    ·linarith only[A,E,F,M,N,S,K,B,d,uv,j,n,m,I,f,P,U,J]
    ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,j,n,D,I,P,U,J]
  ·obtain ⟨f,Q,P⟩:=uet (ucN mix hp) D (by decide)
   rcases hf with J|J
   ·linarith only[A,E,F,M,N,S,K,B,C,uv,j,n,m,D,I,P,U,J]
   ·rcases h.far1 n more D with x|x
    ·rcases ubS h.q.hp (by decide) (140) with s|s
     ·linarith only[A,E,h.q.he.2,O,h.b0,S,K,B,C,o,yn,ya,j,n,D,I,P,U,J,s]
     ·rcases h.bucket n with W|⟨W,l⟩|⟨W,l⟩|⟨W,l⟩
      ·rcases h.cash67 with g|⟨g,YD⟩
       ·rcases step53 k (115) with YA|YA
        ·linarith only[A,h.q.hc,E,O,h.b0,S,K,B,d,m,D,I,P,U,s,W,g,YA]
        ·linarith only[A,h.q.hc,E,F,N,S,K,B,d,m,D,I,P,U,s,W,g,YA]
       ·linarith only[A,h.q.hc,E,R,F,N,S,K,B,o,m,D,I,P,U,J,s,W,g]
      ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,D,I,P,U,J,W,l]
      ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,j,D,I,P,U,J,W]
      ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,D,I,P,U,J,W,l]
    ·linarith only[A,E,R,F,O,N,S,K,B,C,o,yn,ya,j,D,I,P,U,J,x]
  ·rcases umh (ucN mix hp) D (by decide) with ⟨f,Q,P⟩|⟨f,Q⟩
   ·rcases hf with J|J
    ·linarith only[A,F,M,N,S,K,B,d,uv,j,n,m,D,V,Q,P,U,J]
    ·linarith only[A,F,N,K,B,un,d,o,j,n,m,ef,gr,D,V,Q,P,U,J]
   ·linarith only[A,E,F,M,N,K,h.pay.floor,d,uv,o,j,m,hw,gr,her,V,f,Q,U]
  ·obtain ⟨f,Q⟩:=uqh (ucN mix hp) D (by decide)
   rcases hf with J|J
   ·linarith only[A,E,F,M,N,K,h.pay.floor,d,uv,o,j,n,m,hw,D,V,Q,U,J]
   ·linarith only[A,E,F,M,N,K,C,h.pay.floor,un,o,j,m,hw,her,D,V,Q,U,J]
  ·obtain ⟨f,Q⟩:=uqi (ucN mix hp) D (by decide)
   linarith only[A,E,F,M,N,K,h.pay.floor,d,uv,o,j,m,hw,gr,her,D,I,Q,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V f hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,m,n,uk,d,ue,x,j,ay,l,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have S:=h.q.hv.2
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 F
   simp only[urn,dSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75d1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with J|J
    ·linarith only[A,I,K,E,U,P,N,O,B,C,n,x,j,V,hk,hL,wx0,wx1,wx3,Q,J]
    ·linarith only[A,I,E,S,P,N,O,B,C,m,V,f,hk,hL,wx0,wx1,wx3,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,I,K,E,U,P,N,O,B,C,n,x,j,V,hk,wx0,wx1,wx3,wx7,Q,J]
    ·linarith only[A,I,E,S,P,N,O,B,C,m,V,f,hk,wx0,wx1,wx3,wx7,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,I,K,E,U,P,N,O,B,C,n,x,j,V,hk,wx0,wx1,wx3,wx7,Q,J]
    ·linarith only[A,I,E,S,P,N,O,B,C,m,V,f,hk,wx0,wx1,wx3,wx7,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,I,K,E,P,N,O,B,C,un,n,d,hk,rv,lmu,F,wx2,wx5,Q,J]
    ·rcases uca nuq with s|⟨s,YA⟩
     ·linarith only[A,I,E,S,P,N,O,B,C,m,f,hk,F,wx0,wx2,wx5,Q,J,s]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·linarith only[A,I,K,E,h.q.hr,P,N,O,B,g,d,hk,rv,F,wx0,wx2,wx5,Q]
      ·linarith only[A,I,E,P,N,O,B,h.limit,g,d,j,f,hk,rv,F,wx0,wx2,wx5,Q,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,dSpec] at Q
   rcases nu with W|W
   ·linarith only[A,K,E,U,P,N,O,B,C,n,x,j,l,hs,hL,lmu,F,y71,w71,Q,W]
   ·linarith only[A,E,P,N,O,B,g,m,d,l,f,hk,rv,lmu,F,y71,w71,Q,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.hL
  have J:=h.pay.pos
  have K:=h.q.hv.2
  have N:=h.cz
  have O:=h.q.he.2
  have P:=h.q.he.1
  have Q:=h.bi
  have V:=high.w2
  have W:=h.q.hi
  have j:=h.so
  have x:=h.pay.pole.1
  have YC:=h.q.ha
  have YF:=h.b0
  have Ym:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,dSpec] at jm
   rcases one with ⟨D,S,f,YO⟩|⟨D,S,f⟩|⟨D,S,f⟩|⟨D,S⟩|⟨D,S,f,YO⟩|⟨D,S,f⟩|⟨D,S,f,_⟩|⟨D,S⟩
   ·have n:512≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d,YV⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,K,YC,YF,j,hg,hw,B,D]
   ·have n:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,K,YC,YF,j,hg,hw,B,D]
   ·have n:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d⟩:=uqj (extra) D (by decide)
    rcases h.cash67 with U|⟨U,s⟩
    ·rcases ubS h.q.hp (by decide) (127) with M|M
     ·linarith only[A,O,C,K,YC,YF,j,hg,B,D,M]
     ·linarith only[A,C,K,YF,j,ie,hw,D,M]
    ·linarith only[A,E,C,YF,j,N,J,av,yn,ya,hg,ie,hw,B,D,S,f,d,n,U]
   ·have n:1024≤yJ:=by clear * - jm D;omega
    have ineq:=ex rfl rfl I D
    obtain ⟨YA,g⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with U|U
    ·rcases step53 i (0) with M|M
     ·rcases step53 e (0) with R|R
      ·linarith only[A,C,YC,YF,j,hg,B,D,U,M,R]
      ·linarith only[A,E,F,C,YF,Q,N,J,x,ut,av,hg,B,la,D,S,n,ineq,R]
     ·rcases h.cash67 with R|⟨R,YE⟩
      ·rcases ubS h.q.hp (by decide) (114) with m|m
       ·linarith only[A,O,C,K,YC,YF,j,hg,B,D,m]
       ·linarith only[A,E,F,C,Q,j,N,J,ut,ie,I,D,S,n,ineq,M,R,m]
      ·rcases h.uCases with m|⟨m,YH,YR,YQ,Yf⟩
       ·linarith only[A,E,F,K,j,N,J,yn,ya,hg,ie,B,la,D,S,n,ineq,M,R,m]
       ·linarith only[A,O,C,K,YF,j,hg,B,D,U,YR]
    ·rcases h.cash67 with M|⟨M,o⟩
     ·linarith only[A,E,F,P,W,Q,j,N,J,ut,ie,I,D,S,n,ineq,U,M]
     ·linarith only[A,E,F,P,W,Q,j,N,J,av,ie,B,I,D,S,n,ineq,U,M]
   ·have n:512≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d,YV⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with U|U
    ·rcases step53 i (0) with M|M
     ·linarith only[A,E,C,YF,N,J,x,av,yn,ya,hg,B,la,D,S,YO,YV,n,U,M]
     ·linarith only[A,E,C,j,N,J,ut,av,yn,ya,hg,ie,B,la,D,S,YO,YV,n,M]
    ·linarith only[A,E,P,W,Q,j,N,J,ut,av,ie,B,I,D,S,YO,YV,n,U]
   ·have n:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with U|U
    ·rcases step53 i (0) with M|M
     ·linarith only[A,O,C,YC,YF,hg,B,la,D,U,M]
     ·rcases ubS h.q.hp (by decide) (88) with R|R
      ·linarith only[A,O,C,K,YC,YF,j,hg,B,D,R]
      ·rcases h.cash67 with m|⟨m,YH⟩
       ·linarith only[A,E,F,C,j,N,J,ut,ie,B,la,I,D,f,d,n,M,R,m]
       ·linarith only[A,E,F,C,j,N,J,av,hg,ie,B,la,D,f,d,n,M,R,m]
    ·rcases h.cash67 with M|⟨M,o⟩
     ·rcases h.ueM high with ⟨R,YE⟩|R|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ⟩
      ·linarith only[A,M,R]
      ·linarith only[A,E,F,P,W,Q,N,J,ut,ie,B,I,D,f,d,n,U,M,R]
      ·rcases ubS h.q.hp (by decide) (90) with m|m
       ·rcases h.vCases with YG|⟨YG,YK,YS,YP,Yo,Yd⟩
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YN|YN
         ·linarith only[A,ay,YE,YN]
         ·rcases step53 i (0) with Yn|Yn
          ·linarith only[A,E,F,YF,Q,j,N,J,ut,ya,hg,B,D,f,d,n,M,m,YG,YN]
          ·linarith only[A,E,F,C,Q,j,N,J,ut,ie,I,D,f,d,n,U,M,Yn]
        ·linarith only[A,YE,YK]
       ·linarith only[A,E,F,W,C,Q,j,N,J,ut,ie,I,D,f,d,n,M,m]
      ·linarith only[A,E,F,O,C,K,YF,j,N,h.pay.floor,ut,hg,B,D,f,d,n,M,YL]
     ·rcases h.uCases with R|⟨R,YE,YL,YJ,Ys⟩
      ·linarith only[A,E,F,P,W,Q,j,N,J,ie,I,D,f,d,n,U,M,R]
      ·linarith only[A,E,F,P,W,C,Q,j,N,J,uv,hg,B,D,f,d,n,M,YL]
   ·have n:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g,d,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with U|⟨U,s,YU,YM,Yj,Yx⟩
    ·rcases h.ubv high with ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩
     ·rcases h.cash67 with R|⟨R,YE⟩
      ·linarith only[A,M,R]
      ·linarith only[A,E,P,W,Q,N,av,B,V,lm,I,D,S,f,d,n,U,o,YE]
     ·rcases ubS h.q.hp (by decide) (84) with R|R
      ·linarith only[A,O,C,K,YC,hg,lm,R]
      ·rcases ubS h.q.hp (by decide) (85) with m|m
       ·rcases step53 i (0) with YG|YG
        ·linarith only[A,E,C,Q,N,ut,yn,ya,hg,B,D,S,f,d,n,M,YI,l,m,YG]
        ·rcases step53 p (798) with YN|YN
         ·linarith only[A,O,C,K,B,I,D,o,l,m,YN]
         ·linarith only[A,E,K,Q,N,ut,ie,B,I,D,S,f,d,n,M,o,R,YG,YN]
       ·linarith only[A,E,P,W,Q,N,ut,B,I,D,S,f,d,n,U,M,o,l,m]
     ·rcases ubS h.q.hp (by decide) (85) with R|R
      ·rcases ubS h.q.hp (by decide) (84) with m|m
       ·linarith only[A,O,K,YC,hg,lm,o,m]
       ·linarith only[A,E,O,Q,N,ut,B,lm,I,D,S,f,d,n,U,M,o,l,m]
      ·linarith only[A,E,O,Q,N,ut,B,Ym,I,D,S,f,d,n,U,M,o,l,R]
     ·linarith only[A,E,P,C,Q,N,ut,ie,B,lm,I,D,S,f,d,n,M,o,l]
     ·linarith only[A,E,P,C,Q,N,ut,ie,B,lm,I,D,S,f,d,n,M,o,l]
    ·rcases h.ubv high with ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩
     ·linarith only[A,Yj,M]
     ·rcases ubS h.q.hp (by decide) (85) with R|R
      ·linarith only[A,O,K,hg,B,V,U,s,R]
      ·linarith only[A,E,W,Q,N,x,ie,B,I,D,S,f,d,n,U,s,Yx,l,R]
     ·linarith only[A,O,W,V,U,s,YI]
     ·linarith only[A,ie,V,U,s,o]
     ·linarith only[A,ie,V,U,s,o]
   ·have n:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YA,g⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨U,s⟩|U
    ·simp only at s
     rcases ubS h.q.hp (by decide) (85) with M|M
     ·rcases step53 i (0) with R|R
      ·rcases h.vCases with m|⟨m,YH,YR,YQ,Yf,Yg⟩
       ·rcases h.ubv high with ⟨YG,YK⟩|⟨YG,YK,YS,YP⟩|⟨YG,YK,YS,YP⟩|⟨YG,YK,YS,YP,Yo⟩|⟨YG,YK,YS,YP,Yo⟩
        ·linarith only[A,E,F,Q,N,h.pay.floor,av,yn,ya,B,lm,I,D,g,s,n,M,R,m,YK]
        ·linarith only[A,E,F,C,Q,N,ut,yn,ya,hg,B,D,g,s,n,M,R,YG,YS,YP]
        ·linarith only[A,E,F,O,Q,N,ut,yn,ya,B,lm,I,D,g,s,n,R,m,YG,YP]
        ·linarith only[A,YC,hg,B,lm,M,R,YK]
        ·linarith only[A,YC,hg,B,lm,M,R,YK]
       ·linarith only[A,O,hg,B,V,M,R,m,YH]
      ·rcases h.ubv high with ⟨m,YH⟩|⟨m,YH,YR,YQ⟩|⟨m,YH,YR,YQ⟩|⟨m,YH,YR,YQ,Yf⟩|⟨m,YH,YR,YQ,Yf⟩
       ·linarith only[A,E,F,C,K,Q,N,h.pay.floor,av,ie,B,V,lm,I,D,g,s,n,YH]
       ·linarith only[A,E,F,O,K,Q,N,ut,yn,ya,B,I,D,g,s,n,R,m,YH,YQ]
       ·linarith only[A,O,K,R,YH]
       ·linarith only[A,C,K,hg,ie,B,lm,M,YH]
       ·linarith only[A,C,K,hg,ie,B,lm,M,YH]
     ·rcases h.ubv high with ⟨R,YE⟩|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ,Ys⟩|⟨R,YE,YL,YJ,Ys⟩
      ·linarith only[A,E,F,W,Q,N,h.pay.floor,uv,av,ie,B,lm,I,D,g,s,n,M,YE]
      ·linarith only[A,E,F,W,Q,N,ut,ie,B,I,D,g,s,n,M,R,YE,YL,YJ]
      ·linarith only[A,E,F,O,K,Q,N,ut,B,V,Ym,I,D,g,s,n,M,R,YJ]
      ·linarith only[A,E,F,P,C,Q,N,ut,ie,B,lm,I,D,g,s,n,M,R,YJ]
      ·linarith only[A,E,F,P,C,Q,N,ut,ie,B,lm,I,D,g,s,n,M,R,YJ]
    ·rcases h.ubv high with ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩
     ·linarith only[A,E,F,C,K,Q,N,h.pay.floor,av,ie,B,V,lm,I,S,g,U,n,o]
     ·linarith only[A,E,F,O,C,K,Q,N,ut,B,V,I,S,g,U,n,M,o,l]
     ·linarith only[A,E,F,O,K,Q,N,ut,B,V,Ym,lm,I,S,g,U,n,M,l]
     ·linarith only[A,E,F,P,C,Q,N,ut,ie,B,lm,I,S,g,U,n,M,o,l]
     ·linarith only[A,E,F,P,C,Q,N,ut,ie,B,lm,I,S,g,U,n,M,o,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   rcases hb2 I with YD|⟨YD,YW⟩|YD
   ·linarith only[A,F,P,W,C,Q,j,N,J,x,av,yn,ya,B,I,YB,y,y2,n,YD]
   ·rcases ubS h.q.hp (by decide) (179) with YA|YA
    ·linarith only[A,C,YF,j,N,J,x,av,yn,ya,B,la,I,YB,y,y2,n,YD,YW,YA]
    ·linarith only[A,P,W,Q,j,N,J,ut,av,ie,B,I,YB,y,y2,n,YD,YW,YA]
   ·rcases h.cash67 with YA|⟨YA,g⟩
    ·rcases h.ubv high with ⟨U,s⟩|⟨U,s,YU,YM⟩|⟨U,s,YU,YM⟩|⟨U,s,YU,YM,Yj⟩|⟨U,s,YU,YM,Yj⟩
     ·linarith only[A,YA,U]
     ·rcases step53 p (373) with M|M
      ·linarith only[A,F,O,C,K,Q,N,ut,B,I,YB,y,y2,n,YD,YA,s,YM,M]
      ·linarith only[A,F,C,Q,N,ut,B,V,lm,I,YB,y,y2,n,YD,YA,s,YM,M]
     ·linarith only[A,F,O,K,Q,N,ut,B,V,Ym,lm,I,YB,y,y2,n,YD,YA,YM]
     ·linarith only[A,F,P,C,Q,N,ut,ie,B,lm,I,YB,y,y2,n,YD,YA,s,YM]
     ·linarith only[A,F,P,C,Q,N,ut,ie,B,lm,I,YB,y,y2,n,YD,YA,s,YM]
    ·linarith only[A,F,P,W,Q,N,av,ie,B,V,lm,I,YB,y,y2,n,YD,YA,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   rcases hb3 I with YD|⟨YD,YW,Yl⟩|YD
   ·linarith only[A,F,P,W,C,Q,j,N,J,x,av,yn,ya,cm,B,I,y,y2,n,YD]
   ·linarith only[A,P,W,Q,j,N,J,x,un,av,cm,V,lm,I,y,y2,n,YD,YW]
   ·linarith only[A,F,C,K,Q,N,h.pay.floor,ut,av,cm,ie,B,V,lm,I,y,y2,n,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   linarith only[A,F,P,W,C,Q,j,N,J,ut,av,yn,ya,B,V,I,YB,y,y2,n]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6094 (z:Site74) (J:ℚ) (b:J+512≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6094 z:=by
 have h:=pay ⟨35098978,25282812,-31395169,6014521,19396363,-25410744,-3801692,0,661413,25539236,625323,4066198,-11511091,136497,1105146,0,314827⟩ (707987) (4624) ⟨by decide,by decide,by decide,jet76d298k1⟩
 dsimp only [F6094,holds,coords,R6094,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (18496:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb147k8:Rules53 .f 32 ⟨6887959,6007668,-3752825,908864,3529383,-4438107,-118189,0,1566245,4482971,141282,886407,-2600252,0,198296,0,60239⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hL
  have D:=h.q.he.1
  have F:=h.limit
  have G:=h.q.hr
  have I:=h.bi
  have O:=h.q.hv.2
  have Q:=h.q.hi
  have R:=h.pay.pos
  have V:=h.q.he.2
  have YB:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,f,P,kz,YF,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨J,E,YM,d⟩|⟨J,E⟩|⟨tn71,E⟩
  ·rcases h.cash67 with j|⟨j,YI⟩
   ·rcases h.ucJ with ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩
    ·linarith only[j,N]
    ·rcases step53 i (0) with K|K
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·linarith only[A,B,h.q.hs,h.b0,I,R,un,S,f,P,J,E,d]
      ·linarith only[A,B,h.b0,I,R,F,un,S,ya,f,P,J,E,d,M]
     ·linarith only[A,B,G,I,YB,R,S,o,J,E,d,j,K]
    ·linarith only[A,V,Q,I,R,S,o,P,J,E,d,j,U,m]
    ·linarith only[A,V,Q,I,R,S,o,P,J,E,d,j,U,m]
    ·linarith only[A,V,Q,I,R,S,o,P,J,E,d,j,U,m]
    ·linarith only[A,V,Q,B,I,S,P,J,E,d,j,U,m,W]
    ·linarith only[A,V,B,I,S,o,P,J,E,d,j,U,m,W]
   ·linarith only[A,Q,B,I,R,re,uk,f,P,J,E,d,j]
  ·rcases h.noGPay with j|⟨j,YI⟩|j
   ·rcases h.ucJ with ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩
    ·rcases h.cash67 with K|⟨K,n⟩
     ·linarith only[N,K]
     ·linarith only[A,C,B,G,I,f,P,az,hz.hw,J,E,j,N,n]
    ·linarith only[A,C,D,B,YB,R,F,S,o,J,E,j,N,U]
    ·rcases h.ucM with K|K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,B,I,un,S,f,P,hz.hw,J,E,j,W,K]
     ·linarith only[A,C,D,B,O,I,F,S,f,P,J,E,N,K]
     ·linarith only[A,C,B,G,I,F,re,S,P,J,E,N,K,n]
     ·linarith only[A,C,D,I,un,S,o,f,P,hz.hw,J,E,m,K]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
    ·rcases h.zero67 with K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,D,B,I,F,S,f,P,J,E,N,W,K]
     ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,W,n]
     ·linarith only[A,C,D,B,G,I,S,P,J,E,j,N,W,K]
     ·linarith only[A,C,D,B,G,I,F,S,o,P,J,E,N,K]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
    ·linarith only[A,C,B,G,I,re,S,o,P,J,E,N,m,W]
    ·rcases h.zero67 with K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·rcases h.ucM with M|M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,G,I,re,un,S,f,J,E,j,W,K,M]
      ·linarith only[A,C,D,I,F,S,o,f,P,hz.hw,J,E,N,M]
      ·linarith only[A,C,D,B,I,F,un,S,f,P,J,E,M,s]
      ·linarith only[A,C,D,B,G,I,S,P,J,E,j,N,W,M]
      ·linarith only[A,C,D,B,I,F,un,S,o,f,P,J,E,M]
      ·linarith only[A,C,D,B,I,F,un,S,o,f,P,J,E,M]
     ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,K,n]
     ·linarith only[A,C,D,B,G,I,S,P,J,E,j,N,W,K]
     ·linarith only[A,C,B,O,G,I,F,S,P,hz.hw,J,E,N,K]
     ·linarith only[A,C,D,B,G,I,F,S,o,P,J,E,N,K]
    ·rcases h.zero67 with K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,D,O,I,F,S,f,P,hz.hw,J,E,N,K]
     ·rcases h.ucM with M|M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,G,I,re,un,S,f,J,E,j,W,n,M]
      ·linarith only[A,C,D,I,F,S,o,f,P,hz.hw,J,E,N,M]
      ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,M,s]
      ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
     ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,K]
     ·rcases h.ucM with M|M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,G,I,re,un,S,f,J,E,j,W,K,M]
      ·linarith only[A,C,D,B,O,I,F,S,f,P,J,E,N,M]
      ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,M,s]
      ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,M]
      ·linarith only[A,C,B,O,G,I,F,S,P,hz.hw,J,E,N,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
   ·rcases h.cash67 with N|⟨N,U⟩
    ·linarith only[j,N]
    ·linarith only[A,C,Q,G,I,ur,ue,P,az,hz.hw,J,E,YI,U]
   ·rcases h.ucJ with ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩
    ·linarith only[A,C,D,B,G,I,o,f,az,hz.hw,J,E,j,U]
    ·linarith only[A,C,V,B,I,F,un,S,o,f,J,E,j,U]
    ·rcases h.ucM with K|K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,Q,B,I,un,S,f,P,hz.hw,J,E,W,K]
     ·linarith only[A,C,D,I,F,S,o,f,P,hz.hw,J,E,N,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·linarith only[A,C,Q,B,G,I,un,S,ay,f,hz.hw,J,E,n,M]
      ·linarith only[A,C,B,I,F,un,S,ya,f,P,J,E,K,n,M]
     ·linarith only[A,C,D,I,un,S,o,f,P,hz.hw,J,E,m,K]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
    ·rcases h.neg hz with K|⟨K,n⟩
     ·rcases h.zero67 with M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,D,I,F,S,o,f,P,hz.hw,J,E,N,M]
      ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,W,s]
      ·linarith only[A,C,Q,B,G,I,S,yn,ya,P,J,E,N,W,M]
      ·linarith only[A,C,D,B,G,I,F,S,o,P,J,E,N,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
     ·rcases h.zero67 with M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,D,Q,G,I,F,un,S,f,J,E,K,M]
      ·linarith only[A,C,Q,G,I,F,un,S,ue,f,J,E,K,s]
      ·linarith only[A,C,D,Q,G,I,un,S,yn,ya,f,J,E,K,M]
      ·linarith only[A,C,Q,G,I,F,un,S,ue,f,J,E,K,M]
      ·linarith only[A,C,Q,G,I,F,un,S,ue,f,J,E,K,M]
    ·linarith only[A,C,B,G,I,re,S,o,P,J,E,N,m,W]
    ·rcases h.zero67 with K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,D,O,I,F,S,f,P,hz.hw,J,E,N,K]
     ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,K,n]
     ·linarith only[A,C,D,Q,B,G,I,S,P,J,E,N,W,K]
     ·linarith only[A,C,B,O,G,I,F,S,P,hz.hw,J,E,N,K]
     ·linarith only[A,C,D,B,G,I,F,S,o,P,J,E,N,K]
    ·rcases h.zero67 with K|K|K|⟨K,n⟩|K|K|K
     ·linarith only[N,K]
     ·linarith only[U,K]
     ·linarith only[A,C,D,O,I,F,S,f,P,hz.hw,J,E,N,K]
     ·rcases h.ucM with M|M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,D,Q,B,G,I,S,P,J,E,N,n,M]
      ·linarith only[A,C,D,B,G,I,F,S,o,P,J,E,N,M]
      ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,M,s]
      ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
     ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,K]
     ·rcases h.ucM with M|M|M|M|⟨M,s⟩|M|M|M
      ·linarith only[N,M]
      ·linarith only[U,M]
      ·linarith only[A,C,D,Q,B,G,I,S,P,J,E,N,K,M]
      ·linarith only[A,C,D,B,O,I,F,S,f,P,J,E,N,M]
      ·linarith only[A,C,B,G,I,F,S,o,P,J,E,N,M,s]
      ·linarith only[A,C,D,B,O,G,I,S,P,J,E,N,W,M]
      ·linarith only[A,C,B,O,G,I,F,S,P,hz.hw,J,E,N,M]
      ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,M]
     ·linarith only[A,C,D,B,O,G,I,F,S,P,J,E,N,K]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases ubS h.q.hp (by decide) (3) with j|j
   ·linarith only[B,o,YF,tf,j]
   ·rcases ubV hb0 (by decide) (-2) with N|N
    ·linarith only[A,C,V,Q,I,R,um,S,uk,o,YF,E,N]
    ·rcases h.cash67 with K|⟨K,n⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (8) with M|M
      ·rcases h.vCases with g|⟨g,YH,YL,YK,YJ,YE⟩
       ·rcases h.ucJ with ⟨l,x⟩|⟨l,x⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩
        ·linarith only[K,l]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
         ·linarith only[A,C,Q,I,YB,R,S,ay,E,j,N,K,g,x,YG]
         ·rcases step53 k (0) with YD|YD
          ·linarith only[A,C,Q,B,h.b0,YB,R,S,E,j,N,K,YD]
          ·linarith only[A,C,V,Q,I,R,S,E,j,N,K,g,YD]
        ·linarith only[A,C,V,Q,I,YB,R,S,E,tf,K,g,x,YA]
        ·linarith only[A,C,V,Q,I,YB,R,S,E,tf,K,g,x,YA]
        ·linarith only[A,C,V,Q,I,YB,R,S,E,tf,K,g,x,YA]
        ·linarith only[A,C,V,Q,I,YB,S,E,tf,K,g,x,YA,YC]
        ·linarith only[A,C,V,Q,B,h.b0,YB,S,E,tf,K,x,YA,YC]
       ·rcases h.neg hz with l|⟨l,x⟩
        ·linarith only[A,C,Q,I,R,h.pay.pole.1,o,kz,E,tf,g,YE,l]
        ·linarith only[A,C,Q,I,R,h.pay.pole.1,o,E,tf,g,YE,l,x]
      ·rcases h.vCases with g|⟨g,YH,YL,YK,YJ,YE⟩
       ·linarith only[A,C,V,Q,I,YB,R,S,E,j,N,K,g]
       ·linarith only[ya,M,YH]
     ·rcases h.fix with M|⟨M,s,YN⟩
      ·linarith only[K,M]
      ·linarith only[A,C,V,Q,I,R,av,uk,E,j,N,K,n,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,O,N,S,f,U,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,A⟩|⟨D,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with E|E
    ·linarith only[I,h.q.he.1,F,h.q.hv.1,h.b0,h.so,C,B,S,Q,R,K,J,A,M,E]
    ·linarith only[I,F,h.bi,h.so,C,B,O,N,K,J,P,D,A,E]
   ·rcases more (by omega) with E|E
    ·linarith only[I,h.q.he.1,F,h.q.hv.1,h.b0,h.so,C,B,S,Q,R,K,J,D,A,E]
    ·linarith only[I,F,h.bi,h.so,C,B,O,N,K,J,P,D,A,E]
  ·linarith only[I,F,h.bi,h.so,C,O,N,K,J,P,gr,her,D,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j m hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,x,n,uk,d,ue,g,s,ay,l,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.1
  have E:=h.q.hc
  have O:=h.so
  have P:=h.bi
  have S:=h.q.hr
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=S;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step j with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,W,R⟩|⟨I,N,W,R⟩|⟨I,N,W⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (16) with K|K
     ·linarith only[E,h.q.he.2,V,h.b0,O,A,B,n,g,s,j,hk,hL,I,N,F,K]
     ·linarith only[E,D,C,P,O,A,f,n,m,hk,hL,J,I,N,F,K]
    ·rcases ubS h.q.hp (by decide) (31) with K|K
     ·linarith only[E,C,P,O,A,B,f,x,j,m,hk,hL,I,N,F]
     ·linarith only[E,D,C,P,O,A,f,x,m,hk,hL,J,N,K]
   ·rcases nu with F|F
    ·linarith only[E,D,C,V,h.b0,O,A,B,n,g,s,j,hk,I,N,R,F]
    ·linarith only[E,C,P,O,A,B,f,x,j,m,hk,I,N,R,F]
   ·rcases nu with F|F
    ·linarith only[E,D,C,V,h.b0,O,A,B,n,g,s,j,hk,I,N,R,F]
    ·rcases h.cash67 with K|⟨K,o⟩
     ·rcases h.vCases with Q|⟨Q,YE,YD,YC,YB,YA⟩
      ·linarith only[E,D,C,P,O,A,f,j,hk,I,N,R,F,K,Q]
      ·rcases ubS h.q.hp (by decide) (7) with U|U
       ·linarith only[h.q.he.2,h.q.hv.2,j,I,F,Q,U]
       ·linarith only[E,C,P,O,A,B,m,hk,J,N,R,Q,YA,U]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Q|Q
      ·rcases step53 k (5) with U|U
       ·linarith only[E,h.b0,O,A,um,x,j,m,hk,I,N,R,F,K,U]
       ·linarith only[E,C,P,O,un,n,m,hk,J,I,N,R,F,K,o,U]
      ·linarith only[E,D,C,V,h.b0,O,um,s,j,hk,I,N,R,F,K,o,Q]
   ·rcases nu with F|F
    ·linarith only[E,D,C,S,P,O,A,B,n,d,hk,rv,lmu,J,W,F]
    ·rcases h.cash67 with K|⟨K,o⟩
     ·rcases step53 k (0) with Q|Q
      ·linarith only[E,D,C,S,h.q.hs,P,A,f,hk,rv,J,I,W,K]
      ·linarith only[E,D,C,S,P,A,f,hk,rv,J,I,W,K,Q]
     ·linarith only[E,D,C,S,h.q.hs,P,A,d,hk,rv,J,I,W,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[D,C,V,P,O,A,B,n,d,g,s,l,hs,lmu,J,y,I]
   ·rcases uca nuq with F|⟨F,YF⟩
    ·linarith only[C,P,O,A,B,f,x,l,m,hk,lmu,J,y,I,F]
    ·rcases step53 k (0) with K|K
     ·linarith only[D,C,S,h.q.hs,P,A,f,d,l,hk,rv,J,y,I,F]
     ·linarith only[D,C,S,P,A,f,d,l,hk,rv,J,y,I,F,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.he.1
  have J:=h.q.hi
  have M:=h.q.hL
  have R:=h.bi
  have U:=h.q.hv.2
  have V:=h.q.he.2
  have W:=high.w2
  have j:=h.so
  have m:=h.b0
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩
   ·linarith only[C,U,YC,m,j,s,hw,A,D]
   ·linarith only[C,U,YC,m,j,s,hw,A,D]
   ·linarith only[E,C,m,j,B,n,l,yn,ya,s,g,hw,A,D,N,P]
   ·rcases h.cash67 with O|⟨O,d⟩
    ·rcases ubS h.q.hp (by decide) (14) with K|K
     ·linarith only[E,M,J,C,m,B,n,yn,ya,s,A,la,D,N,O,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[E,M,F,J,R,B,n,ay,g,A,I,D,N,O,K,Q]
      ·linarith only[E,M,F,J,C,m,j,B,n,ya,s,A,D,N,O,Q]
    ·rcases ubS h.q.hp (by decide) (14) with K|K
     ·linarith only[E,M,J,C,m,B,l,yn,ya,s,A,la,D,N,O,K]
     ·linarith only[E,M,F,J,C,R,j,B,l,A,I,D,N,O,K]
   ·rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[E,V,C,m,B,n,l,yn,ya,s,A,la,D,N,YA,O]
    ·rcases ubS h.q.hp (by decide) (13) with K|K
     ·linarith only[E,F,J,R,j,B,n,l,g,A,I,D,N,YA,O]
     ·linarith only[E,F,J,R,j,B,n,uv,g,I,D,N,YA,K]
   ·rcases h.cash67 with O|⟨O,d⟩
    ·rcases ubS h.q.hp (by decide) (11) with K|K
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·rcases ubS h.q.hp (by decide) (10) with S|S
       ·linarith only[V,C,U,YC,m,j,s,A,D,S]
       ·rcases step53 e (0) with YE|YE
        ·linarith only[C,YC,m,j,s,g,A,D,K,YE]
        ·rcases step53 i (0) with YJ|YJ
         ·rcases h.vCases with YI|⟨YI,YM,YT,YL,YS,YR⟩
          ·linarith only[E,M,m,R,B,n,ay,A,I,D,P,O,Q,S,YE,YI]
          ·linarith only[V,s,A,D,K,YM,YL]
         ·linarith only[E,M,U,R,B,n,ay,A,I,D,P,O,Q,S,YE,YJ]
      ·linarith only[E,M,V,C,m,j,B,n,ya,s,A,D,P,O,K,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
       ·linarith only[E,M,F,J,R,B,n,ay,g,A,I,D,P,O,K,S]
       ·linarith only[E,M,F,J,R,j,B,n,g,I,D,P,O,K]
      ·linarith only[E,M,F,J,C,m,j,B,n,ya,s,A,D,P,O,Q]
    ·rcases ubS h.modT (by decide) (0) with K|K
     ·rcases ubS h.q.hp (by decide) (11) with Q|Q
      ·linarith only[V,C,U,m,j,l,s,A,D,O,K,Q]
      ·linarith only[E,M,F,J,C,m,j,B,l,s,A,D,P,O,K]
     ·rcases ubS h.q.hp (by decide) (10) with Q|Q
      ·linarith only[V,C,U,YC,m,j,s,A,D,Q]
      ·rcases ubS h.q.hp (by decide) (11) with S|S
       ·linarith only[E,M,J,C,m,B,un,l,s,A,la,D,P,K,S]
       ·linarith only[E,M,F,J,R,j,B,l,g,A,I,D,P,K,S]
   ·rcases h.vCases with O|⟨O,d,YV,YU,YP,YO⟩
    ·rcases h.ubv high with ⟨K,f⟩|⟨K,f,x,o⟩|⟨K,f,x,o⟩|⟨K,f,x,o,YH⟩|⟨K,f,x,o,YH⟩
     ·rcases h.cash67 with Q|⟨Q,YN⟩
      ·linarith only[K,Q]
      ·linarith only[E,F,J,R,l,A,W,lm,I,D,N,P,O,f,YN]
     ·rcases ubS h.q.hp (by decide) (10) with Q|Q
      ·rcases step53 p (53) with S|S
       ·linarith only[V,C,U,A,I,D,f,o,Q,S]
       ·linarith only[E,V,R,n,yn,ya,s,A,lm,D,N,P,O,K,Q,S]
      ·rcases step53 p (79) with S|S
       ·linarith only[E,R,n,g,A,I,D,N,P,O,K,f,o,Q,S]
       ·linarith only[E,F,J,R,n,A,I,D,N,P,O,K,f,Q,S]
     ·rcases ubS h.q.hp (by decide) (10) with Q|Q
      ·linarith only[V,YC,s,lm,O,f,Q]
      ·rcases h.ueM high with ⟨S,YG⟩|S|⟨S,YG,YK,YF⟩|⟨S,YG,YK,YF⟩
       ·linarith only[K,S]
       ·linarith only[J,A,I,O,f,x,Q,S]
       ·linarith only[E,J,R,n,A,I,D,N,P,O,K,f,YG,YK,YF]
       ·linarith only[E,R,n,A,high.w5,lm,I,D,N,P,O,K,f,Q,YF]
     ·linarith only[E,F,C,R,n,g,A,lm,I,D,N,P,K,f,o]
     ·rcases ubS h.q.hp (by decide) (10) with Q|Q
      ·linarith only[C,U,s,g,A,lm,f,Q]
      ·linarith only[E,F,C,R,n,g,A,lm,I,D,N,P,K,f,o]
    ·rcases h.ubv high with ⟨K,f⟩|⟨K,f,x,o⟩|⟨K,f,x,o⟩|⟨K,f,x,o,YH⟩|⟨K,f,x,o,YH⟩
     ·linarith only[YP,K]
     ·linarith only[E,J,R,h.pay.pole.1,g,A,W,I,D,N,P,O,d,YO,o]
     ·linarith only[V,J,W,O,d,x]
     ·linarith only[g,W,O,d,f]
     ·linarith only[g,W,O,d,f]
   ·rcases se I D with ⟨O,d⟩|O
    ·simp only at d
     linarith only[E,M,C,U,R,h.pay.floor,n,l,g,A,W,lm,I,D,d]
    ·linarith only[E,M,C,U,R,h.pay.floor,n,l,g,A,W,lm,I,N,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,F,J,R,j,B,n,l,yn,ya,A,W,lm,I,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YD|⟨YD,YQ,YW⟩|YD
   ·linarith only[M,F,J,C,m,j,B,n,l,yn,ya,cm,A,I,y,YD]
   ·linarith only[F,J,C,R,B,n,l,yn,ya,cm,W,lm,I,y,YD,YQ]
   ·linarith only[M,C,R,B,h.pay.floor,n,l,cm,g,A,W,lm,I,y,YD]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,F,J,C,R,j,B,h.pay.pole.1,l,yn,ya,A,W,I,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6118 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F6118 z:=by
 have h:=pay ⟨6887959,6007668,-3752825,908864,3529383,-4438107,-118189,0,1566245,4482971,141282,886407,-2600252,0,198296,0,60239⟩ ⟨by decide,by decide,by decide,cast76xb147k8⟩
 dsimp only [F6118,holds,coords,R6118,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb30k3:Rules53 .a 64 ⟨26882800,21137048,-26131350,10788974,10799362,-21588196,-4534526,0,4451977,15984771,0,217044,-7589174,1260106,661317,597925,210016⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,l,um,f,uv,av,d,ur,m,yn,ya,ay,cm,rb⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have G:=h.q.he.2
  have J:=h.bi
  have M:=h.q.hi
  have O:=h.cz
  have Q:=h.q.hL
  have S:=h.q.hX
  have V:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,U,N,g,j,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,A,F,K⟩|⟨B,A,F,K,s⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases h.ucJ with ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩
   ·linarith only[D,C,V,J,O,n,m,U,N,B,A,F,K,I]
   ·rcases ubS h.q.hp (by decide) (0) with o|o
    ·linarith only[D,M,C,h.q.hs,J,O,n,f,N,B,A,F,K,I]
    ·linarith only[D,G,M,J,h.so,O,f,N,B,A,F,K,I,o]
   ·linarith only[D,G,M,C,J,O,f,N,B,A,F,K,I,P,R]
   ·linarith only[D,G,M,C,J,O,f,N,B,A,F,K,I,P,R]
   ·linarith only[D,G,M,C,J,O,f,N,B,A,F,K,I,P,R]
   ·linarith only[D,G,M,C,J,O,f,N,B,A,F,K,I,P,R]
   ·linarith only[D,G,M,C,J,O,f,N,B,A,F,K,I,P,R]
  ·linarith only[D,C,V,J,E,n,m,U,N,B,A,F,K,s]
  ·rcases h.noGPay with I|⟨I,P⟩|I
   ·linarith only[D,Q,S,h.q.he.1,C,J,O,um,f,x,N,az,B,A,I]
   ·linarith only[D,Q,S,C,V,J,O,n,m,U,N,B,A,I]
   ·linarith only[D,Q,S,C,V,J,O,E,l,m,U,N,B,A]
  ·linarith only[D,Q,S,C,V,J,E,n,m,U,N,B,A,F]
  ·linarith only[D,Q,S,C,V,J,O,E,n,m,U,N,B,A]
  ·linarith only[D,Q,G,M,J,O,E,d,x,g,j,B,A,F]
  ·linarith only[D,Q,S,G,M,J,E,d,x,g,j,B,A,F]
  ·linarith only[D,Q,S,G,M,J,O,E,d,x,g,j,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,N,K,D,j,O,R,U,P,Q,f,E,W⟩:=h.basics
  have I:=h.q.hi
  have J:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·linarith only[h.q.hL,J,I,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,D,O,E,M,gr,her,A]
  ·linarith only[h.q.hL,J,I,h.bi,h.so,h.cz,N,K,D,E,F,gr,her,B,C]
  ·linarith only[J,I,h.bi,h.cz,K,D,E,F,M,ef,gr,her,B,A,C]
  ·linarith only[h.q.hL,J,h.q.he.2,I,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,D,E,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,g,j,W,V,f,l,x,n,S,U,ay,o,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have F:=h.q.hc
  have K:=h.q.hi
  have N:=h.so
  have O:=h.cz
  have Q:=h.q.hv.1
  have m:=h.bi
  have s:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,E⟩|⟨C,E,J,P⟩|⟨C,E,J,P⟩|⟨C,E,J⟩
   ·rcases nu with D|D
    ·linarith only[F,A,K,Q,h.b0,N,O,B,f,S,U,R,hk,hL,hX,C,E,D]
    ·linarith only[F,A,s,m,N,O,j,W,V,R,hk,hL,hX,C,E,D]
   ·rcases nu with D|D
    ·linarith only[F,A,K,Q,h.b0,N,O,B,f,S,U,R,hk,C,E,J,P,D]
    ·linarith only[F,A,s,m,N,O,j,W,V,R,hk,C,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,A,K,Q,h.b0,N,O,B,f,S,U,R,hk,C,E,J,P,D]
    ·linarith only[F,A,s,m,N,O,j,W,V,R,hk,C,E,J,P,D]
   ·linarith only[F,K,h.q.hs,m,N,O,B,x,n,hk,rv,I,C,E,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,K,Q,m,N,O,B,d,f,S,U,o,hs,lmu,xmu,I,y,C]
   ·linarith only[A,K,m,N,O,W,V,n,o,hk,rv,lmu,xmu,I,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have D:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hX
  have M:=h.q.hv.1
  have N:=high.w2
  have O:=h.so
  have P:=h.cz
  have R:=h.q.hc
  have S:=h.b0
  have W:=h.q.hv.2
  have g:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with K|⟨K,f⟩|⟨K,f⟩|⟨K,f⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,Q,s⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩|⟨C,F,Q,s⟩|⟨C,F,Q⟩|⟨C,F,Q,_⟩|⟨C,F⟩
   ·linarith only[M,W,h.q.ha,S,O,x,hw,A,C]
   ·linarith only[M,W,h.q.ha,S,O,x,hw,A,C]
   ·rcases ubS h.q.hp (by decide) (31) with E|E
    ·linarith only[B,M,W,h.q.ha,S,O,x,A,C,E]
    ·linarith only[M,W,S,O,ie,hw,C,E]
   ·linarith only[R,I,J,B,M,S,O,P,h.pay.pole.1,V,o,x,A,la,C,F]
   ·rcases ubS h.q.hp (by decide) (25) with E|E
    ·linarith only[R,B,M,S,O,P,h.pay.pole.1,V,o,x,A,la,C,F,Q,s]
    ·linarith only[R,h.q.he.1,D,S,O,P,V,o,ie,A,K,C,F,Q,s,E]
   ·rcases ubS h.q.hp (by decide) (21) with E|E
    ·linarith only[B,M,W,h.q.ha,S,O,x,A,C,E]
    ·rcases h.cash67 with d|⟨d,YC⟩
     ·rcases ubS h.q.hp (by decide) (22) with YA|YA
      ·linarith only[R,I,M,S,O,P,V,yn,ya,x,A,la,C,F,Q,E,d]
      ·linarith only[R,I,h.q.he.1,D,g,O,P,V,ie,K,C,F,Q,d,YA]
     ·linarith only[R,I,B,D,M,S,O,P,o,x,A,la,C,F,Q,d]
   ·rcases h.cash67 with E|⟨E,U⟩
    ·linarith only[R,J,B,D,g,P,V,A,N,high.w5,n,K,C,F,Q,E]
    ·linarith only[R,J,B,D,g,P,uv,o,A,N,n,K,C,F,Q,E]
   ·rcases se K C with ⟨E,U⟩|E
    ·simp only at U
     linarith only[R,I,J,B,D,g,P,V,uv,o,A,N,n,K,C,F]
    ·linarith only[R,I,J,B,D,g,P,V,uv,o,A,N,n,K,F,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,J,B,D,S,O,P,V,o,A,N,n,la,K,f,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,J,B,D,S,O,P,V,o,cm,A,N,n,la,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with m|m
   ·linarith only[I,J,B,D,S,O,P,V,o,A,N,n,la,K,f,y]
   ·rcases h.ubv high with ⟨E,U⟩|⟨E,U,j,l⟩|⟨E,U,j,l⟩|⟨E,U,j,l,YB⟩|⟨E,U,j,l,YB⟩
    ·linarith only[I,J,B,D,g,O,P,o,cm,A,N,n,la,y,m,E]
    ·linarith only[I,J,D,S,P,V,o,cm,A,N,n,la,y,m,E,j]
    ·linarith only[I,J,B,D,S,O,P,V,cm,A,N,n,la,y,m,E]
    ·linarith only[I,J,D,g,O,P,V,cm,ie,A,n,y,m,E,U,j]
    ·linarith only[I,J,D,g,O,P,V,cm,ie,A,n,y,m,E,U,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6139 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6139 z:=by
 have h:=pay ⟨26882800,21137048,-26131350,10788974,10799362,-21588196,-4534526,0,4451977,15984771,0,217044,-7589174,1260106,661317,597925,210016⟩ ⟨by decide,by decide,by decide,cast76xb30k3⟩
 dsimp only [F6139,holds,coords,R6139,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa118k2:Rules53 .f 16 ⟨40062352,31731938,-30738390,8990096,16399027,-21379735,-4587564,0,6704861,17660939,511490,5905700,-10895206,0,789741,0,257878⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.limit
  have K:=h.q.hr
  have P:=h.pay.pos
  have Q:=h.q.hi
  have m:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,O,kz,YA,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨G,E,YD,j⟩|⟨G,E⟩|⟨tn71,E⟩
  ·rcases h.ucJ with ⟨R,f⟩|⟨R,f⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩
   ·rcases h.fix with M|⟨M,d,YJ⟩
    ·linarith only[R,M]
    ·linarith only[A,Q,I,P,uk,ue,O,YA,G,E,j,R,d]
   ·rcases ubS h.q.hp (by decide) (0) with M|M
    ·linarith only[A,Q,I,P,re,un,U,s,O,YA,G,E,j]
    ·linarith only[A,Q,I,h.so,P,U,ez,O,kz,E,j,R,M]
   ·rcases h.neg hz with M|⟨M,d⟩
    ·linarith only[A,m,Q,I,P,U,ez,O,G,E,j,R,f,x]
    ·linarith only[A,m,Q,I,un,U,av,ez,G,E,j,f,l,M]
   ·linarith only[A,m,Q,I,P,U,ez,O,G,E,j,R,f,x]
   ·linarith only[A,m,Q,I,P,U,ez,O,G,E,j,R,f,x]
   ·linarith only[A,m,Q,B,I,U,O,G,E,j,R,f,x,l]
   ·linarith only[A,B,I,h.so,U,O,az,G,E,j,R,f,x,l]
  ·rcases h.noGPay with R|⟨R,f⟩|R
   ·rcases h.cash67 with M|⟨M,d⟩
    ·rcases h.ucJ with ⟨W,V⟩|⟨W,V⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩
     ·linarith only[M,W]
     ·linarith only[A,D,B,I,P,J,un,U,ez,s,G,E,R,V]
     ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,S]
     ·linarith only[A,D,Q,B,K,I,J,un,U,s,O,G,E,S]
     ·linarith only[A,D,C,B,K,I,U,ez,O,G,E,M,o,S]
     ·rcases h.vCases with N|⟨N,g,YI,YH,YG,YF⟩
      ·rcases h.neg hz with YB|⟨YB,YE⟩
       ·rcases h.zero67 with n|n|n|⟨n,YC⟩|n|n|n
        ·linarith only[M,n]
        ·linarith only[V,n]
        ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,n]
        ·linarith only[A,D,F,K,I,J,U,O,hz.hw,G,E,M,N,YC]
        ·linarith only[A,D,C,Q,B,K,I,U,O,G,E,M,S,n]
        ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,n]
        ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,n]
       ·linarith only[A,D,K,I,P,re,U,G,E,R,M,S,N,YB]
      ·linarith only[C,F,O,G,R,o,N,g]
     ·rcases h.zero67 with N|N|N|⟨N,g⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[V,N]
      ·linarith only[A,D,C,B,F,I,J,un,U,s,O,G,E,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,g]
      ·linarith only[A,D,C,B,F,K,I,U,O,G,E,M,S,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
    ·linarith only[A,D,C,Q,B,I,un,av,ue,O,G,E,M,d]
   ·linarith only[A,D,C,B,F,K,I,P,av,s,O,G,E,f]
   ·rcases h.cash67 with M|⟨M,d⟩
    ·rcases h.ucJ with ⟨W,V⟩|⟨W,V⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩
     ·linarith only[M,W]
     ·linarith only[A,D,C,Q,I,J,un,U,ez,s,G,E,R,V]
     ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,S]
     ·linarith only[A,D,Q,K,I,J,un,U,ue,s,O,G,E,S]
     ·linarith only[A,D,C,B,K,I,U,ez,O,G,E,M,o,S]
     ·rcases h.zero67 with N|N|N|⟨N,g⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[V,N]
      ·linarith only[A,D,C,B,F,I,J,un,U,s,O,G,E,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,g]
      ·linarith only[A,D,C,Q,B,K,I,U,O,G,E,M,S,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
     ·rcases h.zero67 with N|N|N|⟨N,g⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[V,N]
      ·linarith only[A,D,C,B,F,I,J,un,U,s,O,G,E,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,g]
      ·linarith only[A,D,C,B,F,K,I,U,O,G,E,M,S,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
      ·linarith only[A,D,C,B,F,K,I,J,U,O,G,E,M,N]
    ·linarith only[A,D,C,Q,B,I,un,av,ue,O,G,E,M,d]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases ubS h.q.hp (by decide) (1) with R|R
   ·linarith only[B,ez,YA,tf,R]
   ·rcases h.neg hz with M|⟨M,d⟩
    ·rcases ubV hb0 (by decide) (-2) with W|W
     ·linarith only[A,D,m,Q,I,h.so,P,h.pay.pole.1,U,uk,E,M,W]
     ·linarith only[A,D,Q,I,h.so,P,U,uk,ez,E,R,M,W]
    ·linarith only[A,D,m,Q,I,P,um,U,ez,E,R,M,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J U hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,W,f,O,N,R,j,V,m,P,Q,s,K,o⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have S:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,A⟩|⟨D,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with C|C
    ·linarith only[I,E,F,h.q.hv.1,h.bi,h.so,B,h.pay.pole.1,R,P,Q,K,J,A,M,C]
    ·linarith only[I,E,F,S,h.bi,h.so,B,O,N,K,J,D,A,C]
   ·rcases more (by omega) with C|C
    ·linarith only[I,E,F,h.q.hv.1,h.bi,h.so,B,h.pay.pole.1,R,P,Q,K,J,D,A,C]
    ·linarith only[I,E,F,S,h.bi,h.so,B,O,N,K,J,D,A,C]
  ·linarith only[I,F,S,h.bi,h.so,B,O,N,K,U,ef,gr,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,g,s,uk,ur,l,m,n,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hi
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have E:=h.q.hc
  have K:=h.bi
  have N:=h.so
  have R:=h.q.hv.2
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,Q⟩|⟨J,Q,U,S⟩|⟨J,Q,U,S⟩|⟨J,Q,U⟩
   ·rcases nu with F|F
    ·linarith only[E,C,B,f,K,N,A,D,s,m,n,W,hs,hL,J,Q,F]
    ·linarith only[E,C,B,R,K,N,A,V,g,W,hs,hL,J,Q,F]
   ·rcases nu with F|F
    ·linarith only[E,C,B,f,K,N,A,D,s,m,n,W,hs,J,Q,S,F]
    ·linarith only[E,C,B,R,K,N,A,V,g,W,hs,J,Q,S,F]
   ·rcases nu with F|F
    ·linarith only[E,C,B,f,K,N,A,D,s,m,n,W,hs,J,Q,S,F]
    ·rcases h.vCases with P|⟨P,x,YN,YM,YL,YD⟩
     ·rcases ubS h.q.hp (by decide) (3) with O|O
      ·linarith only[E,C,K,N,A,um,V,W,hk,J,Q,S,F,P,O]
      ·linarith only[E,h.q.he.1,B,K,N,A,um,V,hs,I,Q,S,P,O]
     ·rcases ubS h.q.hp (by decide) (3) with O|O
      ·linarith only[C,R,W,J,F,P,O]
      ·linarith only[E,B,R,K,N,A,D,ie,hs,I,Q,S,YD,O]
   ·rcases nu with F|F
    ·linarith only[E,B,K,N,A,D,un,s,l,m,n,ie,hk,lmu,I,U,F]
    ·rcases uca nuq with P|⟨P,x⟩
     ·linarith only[E,C,B,R,K,N,A,V,g,hs,I,J,U,F,P]
     ·rcases h.cash67 with O|⟨O,YC⟩
      ·rcases h.vCases with j|⟨j,YH,YG,YF,YE,YA⟩
       ·linarith only[E,B,h.q.hr,h.q.hs,K,A,un,V,l,hs,I,J,U,j]
       ·linarith only[E,C,B,K,N,A,D,hs,rv,I,J,U,j,YA]
      ·linarith only[E,h.q.he.1,B,K,N,A,ur,l,hs,rv,I,J,U,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with J|J
   ·linarith only[C,B,f,K,N,A,D,s,l,m,n,o,hs,lmu,I,y,J]
   ·rcases uca nuq with F|⟨F,d⟩
    ·linarith only[C,B,R,K,N,A,V,g,o,hs,lmu,I,y,J,F]
    ·rcases h.cash67 with P|⟨P,x⟩
     ·rcases h.vCases with O|⟨O,YC,YK,YJ,YI,YB⟩
      ·linarith only[B,h.q.hr,h.q.hs,K,A,re,V,o,hs,I,y,J,F,P,O]
      ·linarith only[C,B,K,N,A,D,o,hk,rv,I,y,F,d,O,YB]
     ·linarith only[B,K,N,A,re,ur,o,hs,rv,I,y,J,F,d,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.hi
  have J:=h.q.he.2
  have N:=h.q.hL
  have Q:=h.bi
  have R:=h.pay.pole.1
  have U:=high.w2
  have W:=h.so
  have m:=h.q.hv.2
  have n:=h.b0
  have s:=h.q.ha
  have YC:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,M,O,YD⟩|⟨D,M,O⟩|⟨D,M,O⟩|⟨D,M⟩|⟨D,M,O,YD⟩|⟨D,M,O⟩|⟨D,M,O,_⟩|⟨D,M⟩
   ·linarith only[C,m,s,n,W,hg,hw,A,D]
   ·linarith only[C,m,s,n,W,hg,hw,A,D]
   ·linarith only[E,C,n,W,B,R,av,yn,ya,hg,hw,A,la,D,M,O]
   ·rcases ubS h.q.hp (by decide) (7) with P|P
    ·rcases h.cash67 with K|⟨K,d⟩
     ·rcases ubS h.q.hp (by decide) (6) with S|S
      ·linarith only[J,C,m,s,n,W,hg,A,D,S]
      ·rcases h.vCases with V|⟨V,YE,YG,YF,YU,YT⟩
       ·rcases step53 e (0) with j|j
        ·linarith only[C,s,n,W,hg,ie,A,D,P,j]
        ·linarith only[E,N,F,n,B,x,hg,A,la,D,M,K,S,V,j]
       ·linarith only[J,hg,A,D,P,YE,YF]
     ·linarith only[E,N,F,C,n,B,av,yn,ya,hg,A,la,D,M,P,K]
    ·linarith only[E,N,J,F,Q,W,B,x,uv,ie,I,D,M,P]
   ·rcases h.vCases with P|⟨P,f,YB,o,YK,YS⟩
    ·rcases ubS h.q.hp (by decide) (6) with K|K
     ·linarith only[E,F,C,n,B,x,av,yn,ya,hg,A,la,D,M,YD,K]
     ·linarith only[E,YC,F,Q,W,B,x,av,A,I,D,M,YD,P,K]
    ·linarith only[E,J,F,Q,W,B,R,hg,A,D,M,YD,P,f,YS]
   ·rcases ubS h.q.hp (by decide) (5) with P|P
    ·rcases step53 i (0) with K|K
     ·linarith only[J,C,s,n,hg,A,la,D,P,K]
     ·rcases ubS h.q.hp (by decide) (4) with S|S
      ·linarith only[J,C,m,s,hg,lm,S]
      ·linarith only[E,N,C,W,B,x,av,ie,A,la,I,D,O,K,S]
    ·rcases h.cash67 with K|⟨K,d⟩
     ·rcases h.vCases with S|⟨S,YI,YH,YO,YN,YM⟩
      ·rcases h.ueM high with ⟨V,YE⟩|V|⟨V,YE,YG,YF⟩|⟨V,YE,YG,YF⟩
       ·linarith only[K,V]
       ·linarith only[E,N,YC,F,Q,B,x,A,I,D,O,P,K,S,V]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
        ·linarith only[ay,YE,j]
        ·rcases step53 e (0) with YA|YA
         ·linarith only[E,N,F,C,Q,W,B,x,ya,hg,A,D,O,K,j,YA]
         ·linarith only[E,N,F,Q,W,B,x,I,D,O,P,K,S,YA]
       ·linarith only[E,N,F,Q,W,B,x,A,I,D,O,P,K,S,YG]
      ·linarith only[E,N,F,Q,B,R,ie,A,I,D,O,P,S,YI,YM]
     ·rcases h.uCases with S|⟨S,YI,YH,YO,YN⟩
      ·linarith only[E,N,F,Q,W,B,ie,A,I,D,O,P,K,d,S]
      ·linarith only[E,N,J,F,C,Q,W,B,uv,hg,A,D,O,K,YH]
   ·rcases h.ubv high with ⟨P,f⟩|⟨P,f,YB,o⟩|⟨P,f,YB,o⟩|⟨P,f,YB,o,YK⟩|⟨P,f,YB,o,YK⟩
    ·rcases h.cash67 with K|⟨K,d⟩
     ·linarith only[P,K]
     ·linarith only[E,F,Q,uv,av,ie,A,U,lm,I,D,M,O,P,d]
    ·rcases h.vCases with K|⟨K,d,YR,YQ,YP,YJ⟩
     ·rcases ubS h.q.hp (by decide) (4) with S|S
      ·linarith only[J,C,m,s,hg,lm,S]
      ·rcases step53 i (0) with V|V
       ·rcases ubS h.q.hp (by decide) (5) with j|j
        ·rcases step53 p (34) with YA|YA
         ·linarith only[C,s,D,YB,o,V,j,YA]
         ·linarith only[E,C,Q,x,yn,ya,hg,A,D,M,O,P,YB,V,j,YA]
        ·linarith only[E,YC,n,Q,x,A,I,D,M,O,P,f,o,K,j]
       ·linarith only[E,m,Q,B,x,ie,A,I,D,M,O,P,f,S,V]
     ·linarith only[E,J,F,Q,R,A,U,I,D,M,O,o,K,d,YJ]
    ·rcases h.vCases with K|⟨K,d,YR,YQ,YP,YJ⟩
     ·rcases ubS h.q.hp (by decide) (5) with S|S
      ·rcases step53 i (0) with V|V
       ·rcases step53 k (13) with j|j
        ·linarith only[A,U,lm,I,D,f,S,V,j]
        ·linarith only[E,J,n,Q,x,yn,ya,A,I,D,M,O,P,o,K,j]
       ·linarith only[J,f,K,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
       ·linarith only[E,F,Q,x,ay,A,I,D,M,O,P,f,o,K,S,V]
       ·linarith only[E,F,Q,B,x,ya,A,high.w5,I,D,M,O,P,f,K,V]
     ·linarith only[J,F,U,YB,K,d]
    ·linarith only[E,YC,C,Q,x,ie,A,lm,I,D,M,O,P,f,o]
    ·linarith only[E,YC,C,Q,x,ie,A,lm,I,D,M,O,P,f,o]
   ·rcases se I D with ⟨P,f⟩|P
    ·simp only at f
     rcases h.cash67 with K|⟨K,d⟩
     ·linarith only[E,N,C,Q,B,h.pay.floor,x,yn,ya,A,U,lm,I,D,f,K]
     ·linarith only[E,N,F,Q,uv,av,ie,A,U,lm,I,D,f,K,d]
    ·linarith only[E,N,J,C,m,Q,h.pay.floor,x,av,A,U,lm,I,M,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with l|⟨l,YL⟩|l
   ·linarith only[N,F,C,n,W,B,R,av,yn,ya,A,la,I,g,y,l]
   ·linarith only[F,C,n,W,B,R,av,yn,ya,A,la,I,g,y,l,YL]
   ·linarith only[N,J,F,Q,B,R,x,av,A,U,lm,I,g,y,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.cash67 with l|⟨l,YL⟩
   ·linarith only[N,F,Q,W,B,x,yn,ya,cm,A,U,lm,la,I,y,l]
   ·linarith only[N,F,Q,W,B,av,yn,ya,cm,A,U,lm,la,I,y,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,F,C,Q,W,B,R,av,cm,A,U,lm,la,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6160 (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F6160 z:=by
 have h:=pay ⟨40062352,31731938,-30738390,8990096,16399027,-21379735,-4587564,0,6704861,17660939,511490,5905700,-10895206,0,789741,0,257878⟩ ⟨by decide,by decide,by decide,cast76xa118k2⟩
 dsimp only [F6160,holds,coords,R6160,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt255k2:Rules53 .g 16 ⟨44517449,30821500,-20901552,6490411,15899280,-22389552,-5359933,0,1580297,13958163,526965,4215715,-8275529,0,1075977,0,441304⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.1
  have C:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hi
  have G:=h.q.hr
  have J:=h.limit
  have K:=h.bi
  have O:=h.pay.pos
  have s:=h.q.he.2
  have YA:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,n,N,kz,YB,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨F,I,YH,j⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩
  ·rcases h.ucJ with ⟨R,m⟩|⟨R,m⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩
   ·linarith only[C,E,A,K,h.so,O,un,ue,N,F,I,j,R]
   ·rcases h.vCases with M|⟨M,S,f,W,YJ,YI⟩
    ·rcases h.neg hz with Q|⟨Q,o⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·rcases step53 i (0) with U|U
       ·linarith only[C,A,h.q.hK,h.b0,K,O,V,N,F,I,j,R,Q]
       ·linarith only[C,A,G,K,h.so,O,V,g,F,I,j,R,U]
      ·rcases step53 e (0) with U|U
       ·linarith only[C,E,K,h.so,O,J,V,ya,F,I,j,R,M,P,U]
       ·linarith only[C,E,A,K,O,re,V,N,F,I,j,R,U]
     ·linarith only[C,E,K,O,un,V,ue,YB,F,I,j,M,Q]
    ·linarith only[C,B,E,K,O,YA,un,n,F,I,j,m,M,S]
   ·linarith only[C,s,E,A,K,O,V,N,F,I,j,R,m,x]
   ·linarith only[C,s,E,A,K,O,V,N,F,I,j,R,m,x]
   ·linarith only[C,s,E,A,K,O,V,N,F,I,j,R,m,x]
   ·linarith only[C,E,A,K,V,g,N,F,I,j,R,m,x,l]
   ·linarith only[C,s,E,A,K,V,N,F,I,j,R,m,x,l]
  ·rcases h.noGPay with R|⟨R,m⟩|R
   ·rcases h.ucJ with ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩
    ·linarith only[C,D,E,A,K,O,un,n,N,az,hz.hw,F,I,S]
    ·linarith only[C,D,A,K,O,J,un,V,g,n,F,I,R,S]
    ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,W]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,o⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[S,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,o]
     ·linarith only[C,D,B,A,G,K,V,yn,ya,N,F,I,M,W,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
    ·linarith only[C,D,A,K,re,V,ue,yn,ya,N,F,I,M,f,W]
    ·rcases h.vCases with Q|⟨Q,o,YG,YF,YE,YD⟩
     ·rcases h.zero67 with P|P|P|⟨P,d⟩|P|P|P
      ·linarith only[M,P]
      ·linarith only[S,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·rcases h.ucM with U|U|U|U|⟨U,YC⟩|U|U|U
       ·linarith only[M,U]
       ·linarith only[S,U]
       ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,d,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,YC]
       ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
      ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
     ·linarith only[B,h.q.hv.2,N,F,R,f,Q,o]
    ·rcases h.vCases with Q|⟨Q,o,YG,YF,YE,YD⟩
     ·rcases h.zero67 with P|P|P|⟨P,d⟩|P|P|P
      ·linarith only[M,P]
      ·linarith only[S,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,d]
      ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
     ·linarith only[B,h.q.hv.2,N,F,R,f,Q,o]
   ·linarith only[C,D,B,E,A,G,K,O,ur,yn,ya,N,F,I,m]
   ·rcases h.ucJ with ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩
    ·linarith only[C,D,B,A,G,K,O,av,n,N,F,I,R,S]
    ·linarith only[C,D,E,K,J,re,un,V,g,n,F,I,R,S]
    ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,W]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,o⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[S,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,o]
     ·linarith only[C,D,B,A,G,K,un,V,av,N,F,I,W,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
    ·linarith only[C,D,A,K,re,V,ue,yn,ya,N,F,I,M,f,W]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,o⟩|Q|Q|Q
     ·linarith only[M,Q]
     ·linarith only[S,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·rcases h.ucM with P|P|P|P|⟨P,d⟩|P|P|P
      ·linarith only[M,P]
      ·linarith only[S,P]
      ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,o,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,d]
      ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
     ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
     ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,Q]
    ·rcases h.vCases with Q|⟨Q,o,YG,YF,YE,YD⟩
     ·rcases h.zero67 with P|P|P|⟨P,d⟩|P|P|P
      ·linarith only[M,P]
      ·linarith only[S,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·rcases h.ucM with U|U|U|U|⟨U,YC⟩|U|U|U
       ·linarith only[M,U]
       ·linarith only[S,U]
       ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,d,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,YC]
       ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
       ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,U]
      ·linarith only[C,D,B,E,A,G,K,V,N,F,I,M,W,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
      ·linarith only[C,D,B,E,A,G,K,J,V,N,F,I,M,P]
     ·linarith only[C,D,B,E,K,YA,un,n,F,I,f,W,Q,o]
  ·rcases h.noGPay with R|⟨R,m⟩|R
   ·rcases h.ucJ with ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩
    ·linarith only[C,D,B,A,G,K,O,av,n,N,F,I,R,S]
    ·linarith only[C,D,B,A,h.so,O,J,V,g,F,I,R,M,S]
    ·linarith only[C,D,B,A,G,K,J,V,N,F,I,R,M,W]
    ·linarith only[C,D,K,J,re,V,g,n,N,F,I,R,M,W]
    ·linarith only[C,D,A,G,K,re,V,N,F,I,R,M,f,W]
    ·linarith only[C,D,K,J,re,un,V,g,n,N,F,I,R,W]
    ·linarith only[C,D,K,J,re,V,g,n,N,F,I,R,M,W]
   ·linarith only[C,D,B,A,G,K,O,h.pay.floor,yn,ya,n,N,F,I,m]
   ·linarith only[C,D,B,A,K,YA,V,av,g,n,N,F,I,R]
  ·linarith only[C,D,B,A,K,h.pay.floor,V,rb,g,n,N,az,F,I]
  ·rcases h.neg hz with R|⟨R,m⟩
   ·rcases ubS h.q.hp (by decide) (1) with M|M
    ·linarith only[A,g,YB,F,M]
    ·linarith only[C,D,s,E,K,h.so,O,V,uk,g,kz,I,M]
   ·linarith only[C,D,s,E,K,O,um,V,g,YB,F,I,R]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 Q ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,V,j,S,s,ur,ue,n,o,ay,P,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hL
  have K:=h.q.hv.2
  have M:=h.bi
  have R:=h.so
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨F,I⟩|⟨F,I⟩|⟨F,I,N⟩|⟨F,I,N⟩|⟨F,I⟩
  ·rcases hf with J|J
   ·rcases ubV hb0 (by decide) (-49) with O|O
    ·linarith only[E,A,D,K,M,B,h.pay.floor,m,S,s,P,lf,I,J,O]
    ·linarith only[E,A,D,K,M,R,C,B,m,s,P,Q,I,J]
   ·linarith only[E,A,D,x,M,R,C,B,m,S,P,Q,F,I,J]
  ·rcases hf with J|J
   ·linarith only[E,A,D,K,M,R,C,V,j,P,Q,F,I,J]
   ·rcases h.far1 Q more F with O|O
    ·linarith only[E,A,D,x,M,R,C,B,S,n,o,P,Q,F,I,J]
    ·linarith only[E,A,D,x,M,R,C,B,S,n,o,P,F,I,J,O]
  ·rcases hf with J|J
   ·linarith only[E,A,D,K,M,R,C,V,j,P,Q,F,N,J]
   ·rcases h.vCases with O|⟨O,f,l,g,d,W⟩
    ·linarith only[E,D,M,R,C,m,V,S,P,gr,her,F,N,J,O]
    ·rcases ubV hb0 (by decide) (2) with U|U
     ·linarith only[E,A,D,M,R,C,B,P,Q,N,J,O,f,W,U]
     ·linarith only[E,A,D,K,M,C,B,P,hw,her,N,J,f,W,U]
  ·linarith only[E,A,D,K,M,h.pay.floor,V,j,S,P,hw,gr,her,F,N]
  ·linarith only[E,A,D,K,M,h.pay.floor,V,j,S,P,hw,gr,her,F,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,un,um,f,n,x,uk,ur,s,o,m,ay,g,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.bi
  have N:=h.so
  have O:=h.q.hv.1
  have S:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,Q⟩|⟨I,Q,R,U⟩|⟨I,Q,R,U⟩|⟨I,Q,R⟩
   ·rcases nu with F|F
    ·rcases h.vCases with P|⟨P,YB,YK,YJ,YI,YA⟩
     ·linarith only[E,B,D,O,J,N,A,f,x,o,m,W,hs,hL,I,Q,F]
     ·linarith only[E,B,D,J,N,A,C,W,hk,hL,I,Q,F,P,YB,YA]
    ·linarith only[E,B,D,S,J,N,A,f,n,W,hs,hL,I,Q,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,O,J,N,A,C,x,o,m,W,hs,I,Q,U,F]
    ·linarith only[E,B,D,S,J,N,A,f,n,W,hs,I,Q,U,F]
   ·rcases nu with F|F
    ·linarith only[E,B,D,O,J,N,A,C,x,o,m,W,hs,I,Q,U,F]
    ·rcases step53 k (4) with P|P
     ·linarith only[E,B,D,J,N,A,f,n,W,hk,I,Q,U,F,P]
     ·linarith only[E,B,D,S,J,A,f,n,W,hk,I,Q,U,F,P]
   ·rcases nu with F|F
    ·linarith only[E,B,D,O,J,N,A,C,x,s,o,m,W,hs,lmu,R,F]
    ·rcases step53 k (0) with P|P
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
      ·linarith only[E,O,h.q.hr,N,A,d,un,f,s,hk,K,I,R,P]
      ·linarith only[E,O,J,N,A,h.limit,d,f,s,m,hk,K,I,R,P,V]
     ·rcases uca nuq with V|⟨V,YH⟩
      ·linarith only[E,B,D,S,J,N,A,f,n,hs,K,I,R,F,V]
      ·rcases h.vCases with j|⟨j,YG,YF,YE,YD,l⟩
       ·linarith only[E,D,J,A,C,d,ur,s,hk,K,I,R,P,j]
       ·linarith only[E,B,D,J,N,A,C,hk,rv,K,I,R,j,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I
   ·linarith only[B,D,O,J,N,A,C,x,o,m,g,hs,hL,lmu,K,y,I]
   ·rcases uca nuq with F|⟨F,YC⟩
    ·linarith only[B,D,S,J,N,A,f,n,g,hs,lmu,K,y,I,F]
    ·linarith only[D,J,N,A,C,uk,s,g,hs,rv,K,y,I,F,YC]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.pay.pos
  have D:=h.q.hc
  have E:=h.q.hv.1
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.pay.pole.1
  have P:=h.bi
  have U:=h.q.he.1
  have W:=high.w2
  have x:=h.q.hv.2
  have d:=h.b0
  have YA:=h.so
  have YE:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,Q,S,YL⟩|⟨F,Q,S⟩|⟨F,Q,S⟩|⟨F,Q⟩|⟨F,Q,S,YL⟩|⟨F,Q,S⟩|⟨F,Q,S,_⟩|⟨F,Q⟩
   ·linarith only[E,x,YE,d,YA,hg,hw,A,F]
   ·linarith only[E,x,YE,d,YA,hg,hw,A,F]
   ·linarith only[D,E,d,YA,C,M,s,av,hg,hw,A,la,F,Q,S]
   ·rcases h.cash67 with R|⟨R,g⟩
    ·rcases ubS h.q.hp (by decide) (7) with N|N
     ·rcases step53 i (0) with O|O
      ·rcases step53 e (0) with j|j
       ·linarith only[E,YE,d,hg,A,la,F,N,O,j]
       ·rcases h.vCases with f|⟨f,YW,Ys,YV,Yo,Yn⟩
        ·rcases ubS h.q.hp (by decide) (6) with o|o
         ·linarith only[B,E,YE,d,hg,A,la,F,O,o]
         ·linarith only[D,K,d,P,YA,C,s,I,F,Q,R,j,f,o]
        ·linarith only[B,hg,A,F,N,YW,YV]
      ·linarith only[D,K,B,E,d,C,s,yn,ya,hg,A,la,F,Q,R,O]
     ·linarith only[D,K,U,J,P,YA,C,s,ie,I,F,Q,R,N]
    ·rcases h.fix with N|⟨N,l,YF⟩
     ·linarith only[R,N]
     ·rcases ubS h.q.hp (by decide) (7) with O|O
      ·linarith only[D,K,B,J,E,P,YA,C,av,hg,A,la,F,Q,R]
      ·linarith only[D,K,U,J,E,P,YA,C,av,A,I,F,Q,R,O]
   ·rcases ubS h.q.hp (by decide) (6) with R|R
    ·linarith only[D,B,J,E,d,C,M,s,av,hg,A,la,F,Q,YL]
    ·linarith only[D,U,J,P,YA,C,s,av,ie,A,I,F,Q,YL,R]
   ·rcases ubS h.q.hp (by decide) (5) with R|R
    ·rcases step53 i (0) with N|N
     ·linarith only[B,E,YE,d,hg,A,la,F,R,N]
     ·rcases h.cash67 with O|⟨O,V⟩
      ·linarith only[D,K,B,E,d,C,s,yn,ya,hg,A,la,F,S,N,O]
      ·linarith only[D,K,B,E,YA,C,av,hg,A,la,F,S,R,N,O]
    ·rcases h.cash67 with N|⟨N,l⟩
     ·rcases h.ueM high with ⟨O,V⟩|O|⟨O,V,n,m⟩|⟨O,V,n,m⟩
      ·linarith only[N,O]
      ·rcases h.vCases with j|⟨j,YC,YK,YJ,Yf,YT⟩
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
        ·linarith only[D,K,U,J,P,C,s,A,I,F,S,R,N,O,j]
        ·linarith only[ya,O,f]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
        ·linarith only[D,K,J,P,C,M,ie,A,I,F,S,R,O,j,YT]
        ·linarith only[ya,O,f]
      ·rcases h.vCases with j|⟨j,YC,YK,YJ,Yf,YT⟩
       ·rcases ubS h.q.hp (by decide) (6) with f|f
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
         ·linarith only[ay,V,o]
         ·rcases step53 e (0) with YG|YG
          ·linarith only[E,d,YA,hg,ie,A,F,V,f,YG]
          ·linarith only[D,K,J,P,C,s,A,I,F,S,R,N,n,j,YG]
        ·linarith only[D,K,U,J,P,YA,C,s,I,F,S,N,j,f]
       ·linarith only[V,YC]
      ·linarith only[D,K,B,J,P,YA,C,s,A,I,F,S,R,N,n]
     ·rcases h.uCases with O|⟨O,V,n,m,YH⟩
      ·rcases h.fix with j|⟨j,YC,YK⟩
       ·linarith only[N,j]
       ·rcases ubS h.modT (by decide) (0) with f|f
        ·linarith only[N,O,f]
        ·linarith only[D,K,U,J,P,YA,C,I,F,S,R,O,YC,f]
      ·linarith only[D,K,B,J,E,P,YA,C,uv,hg,A,F,S,N,n]
   ·rcases h.vCases with R|⟨R,g,Ym,Yj,YU,YS⟩
    ·rcases h.cash67 with N|⟨N,l⟩
     ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩
      ·linarith only[N,O]
      ·rcases ubS h.q.hp (by decide) (4) with j|j
       ·linarith only[B,E,x,YE,hg,lm,j]
       ·rcases step53 i (0) with f|f
        ·rcases ubS h.q.hp (by decide) (5) with o|o
         ·linarith only[D,E,P,s,yn,ya,hg,A,F,Q,S,N,n,m,f,o]
         ·linarith only[D,d,P,s,A,I,F,Q,S,R,N,V,n,m,o]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
         ·linarith only[D,E,P,C,s,ay,ie,A,I,F,Q,S,N,j,f,o]
         ·linarith only[D,B,x,P,C,s,ya,A,I,F,Q,S,N,V,f,o]
      ·rcases h.ueM high with ⟨j,YC⟩|j|⟨j,YC,YK,YJ⟩|⟨j,YC,YK,YJ⟩
       ·linarith only[N,j]
       ·rcases ubS h.q.hp (by decide) (5) with f|f
        ·rcases ubS h.q.hp (by decide) (4) with o|o
         ·linarith only[B,x,YE,hg,lm,V,o]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
          ·rcases step53 i (0) with YP|YP
           ·rcases step53 e (0) with YN|YN
            ·linarith only[J,hg,W,lm,V,n,f,YN]
            ·rcases step53 k (13) with YM|YM
             ·linarith only[A,lm,I,F,YP,YN,YM]
             ·linarith only[D,B,d,P,s,A,I,F,Q,S,R,N,m,o,YM]
           ·linarith only[B,R,V,YP]
          ·linarith only[ya,j,YG]
        ·linarith only[J,A,I,R,V,n,j,f]
       ·linarith only[D,J,P,s,A,I,F,Q,S,R,N,V,YC,YK,YJ]
       ·rcases ubS h.q.hp (by decide) (5) with f|f
        ·linarith only[B,hg,lm,R,V,YC,f]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
         ·linarith only[D,J,P,s,ay,A,I,F,Q,S,R,N,V,YJ,f,o]
         ·linarith only[D,J,P,C,s,ya,A,high.w5,I,F,Q,S,R,N,f,o]
      ·linarith only[D,U,E,P,s,ie,A,lm,I,F,Q,S,N,V,m]
      ·linarith only[D,U,E,P,s,ie,A,lm,I,F,Q,S,N,V,m]
     ·rcases ubS h.q.hp (by decide) (5) with O|O
      ·linarith only[D,J,P,av,yn,ya,A,lm,I,F,Q,S,R,N,l,O]
      ·linarith only[D,U,J,P,av,A,lm,I,F,Q,S,R,N,l,O]
    ·rcases h.ubv high with ⟨N,l⟩|⟨N,l,YF,YI⟩|⟨N,l,YF,YI⟩|⟨N,l,YF,YI,YR⟩|⟨N,l,YF,YI,YR⟩
     ·linarith only[YU,N]
     ·linarith only[D,B,J,P,M,A,W,I,F,Q,S,R,g,YS,YI]
     ·linarith only[B,J,W,R,g,YF]
     ·linarith only[ie,W,R,g,l]
     ·linarith only[ie,W,R,g,l]
   ·rcases se I F with ⟨R,g⟩|R
    ·simp only at g
     rcases h.vCases with N|⟨N,l,YF,YI,YR,YQ⟩
     ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩
      ·rcases h.cash67 with j|⟨j,YC⟩
       ·linarith only[O,j]
       ·linarith only[D,K,U,J,P,av,A,W,lm,I,F,g,N,O,YC]
      ·linarith only[D,K,E,P,s,yn,ya,A,W,lm,I,F,g,O,n,m]
      ·linarith only[D,K,B,J,P,s,yn,ya,A,lm,I,F,g,N,O,m]
      ·linarith only[D,K,U,E,P,s,ie,A,lm,I,F,g,O,V,m]
      ·linarith only[D,K,U,E,P,s,ie,A,lm,I,F,g,O,V,m]
     ·linarith only[D,K,B,x,P,M,h.pay.floor,A,W,I,F,g,N,l,YQ]
    ·rcases h.vCases with N|⟨N,l,YF,YI,YR,YQ⟩
     ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩
      ·linarith only[D,K,B,P,h.pay.floor,av,ie,A,W,lm,I,Q,R,N,V]
      ·linarith only[D,K,E,P,s,yn,ya,A,W,lm,I,Q,R,O,n,m]
      ·linarith only[D,K,B,J,P,s,yn,ya,A,lm,I,Q,R,N,O,m]
      ·linarith only[D,K,U,E,P,s,ie,A,lm,I,Q,R,O,V,m]
      ·linarith only[D,K,U,E,P,s,ie,A,lm,I,Q,R,O,V,m]
     ·linarith only[D,K,B,x,P,M,h.pay.floor,A,W,I,Q,R,N,l,YQ]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with YB|⟨YB,YO⟩|YB
   ·linarith only[K,B,J,E,d,C,M,s,av,A,la,I,YD,y,YB]
   ·linarith only[B,J,E,d,C,M,s,av,A,la,I,YD,y,YB,YO]
   ·linarith only[K,B,J,P,C,M,s,av,A,W,lm,I,YD,y,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YB|⟨YB,YO,Yx⟩|YB
   ·linarith only[K,B,J,E,d,C,M,s,av,cm,A,la,I,y,YB]
   ·rcases h.vCases with R|⟨R,g,Ym,Yj,YU,YS⟩
    ·linarith only[B,J,E,d,C,s,av,yn,ya,cm,A,la,I,y,YB,YO]
    ·rcases ubS h.q.hp (by decide) (16) with N|N
     ·linarith only[B,x,A,W,I,R,g,N]
     ·linarith only[J,P,M,h.pay.floor,cm,ie,A,I,y,YB,YO,R,g,YS,N]
   ·linarith only[K,B,P,C,M,h.pay.floor,s,av,cm,A,W,lm,I,y,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,B,J,P,C,M,s,av,cm,A,W,lm,la,YD,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6177 (z:Site74) (pay:∀ (d:Line53),ub6 .g 16 d → 0≤T0 16 z d):F6177 z:=by
 have h:=pay ⟨44517449,30821500,-20901552,6490411,15899280,-22389552,-5359933,0,1580297,13958163,526965,4215715,-8275529,0,1075977,0,441304⟩ ⟨by decide,by decide,by decide,cast76xt255k2⟩
 dsimp only [F6177,holds,coords,R6177,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt620k2:EvenRules53 256 ⟨109120218,73977008,-113890472,32413799,24531562,-56945221,-32669252,8461782,8393264,87425394,0,3744860,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,R,um,P,l,av,d,ur,ue,U,ya,Q,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.2
  have C:=h.q.hi
  have E:=h.bi
  have F:=h.q.hv.1
  have K:=h.q.he.1
  have V:=h.so
  have n:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,j,M,g,YA,S,ar⟩:=h.noG hz
  rcases cost with I|I|I
  ·rcases h.vCases with G|⟨G,N,f,W,YB,x⟩
   ·rcases h.ucJ with ⟨O,J⟩|⟨O,J⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩
    ·linarith only[A,C,E,d,U,Q,j,M,S,I,G,O]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·rcases step53 i (0) with o|o
      ·linarith only[A,F,h.q.hr,h.b0,E,R,P,U,M,I,D]
      ·linarith only[A,F,h.q.hr,E,V,n,U,s,j,I,o]
     ·linarith only[A,B,C,E,V,R,P,Q,I,G,J,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,I,J,L,D]
     ·linarith only[A,B,C,E,V,R,P,Q,S,I,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,I,J,L,D]
     ·linarith only[A,B,C,E,V,R,P,Q,S,I,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,I,J,L,D]
     ·linarith only[A,B,C,E,V,R,P,Q,S,I,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,I,J,L,D]
     ·linarith only[A,B,C,E,V,R,P,Q,S,I,G,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[B,I,J,L,D]
     ·linarith only[A,B,C,E,V,R,P,Q,S,I,G,D]
   ·linarith only[A,C,E,V,n,U,s,g,I,G,x]
  ·rcases h.ucJ with ⟨G,N⟩|⟨G,N⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩
   ·linarith only[A,K,C,F,E,U,Q,j,M,S,I,G]
   ·linarith only[A,C,E,h.limit,R,P,l,Q,s,j,I,N]
   ·linarith only[A,K,C,F,E,R,P,U,Q,M,S,I]
   ·linarith only[A,K,C,F,E,R,P,U,Q,M,S,I]
   ·linarith only[A,K,C,F,E,R,P,U,Q,M,S,I]
   ·linarith only[A,K,C,F,E,R,P,U,Q,M,S,I]
   ·linarith only[A,K,C,F,E,R,P,U,Q,M,S,I]
  ·linarith only[A,B,C,E,V,n,P,d,U,g,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 E F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,R,s,W,S,f,D,Q,o,n,m⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.hi
  have K:=h.q.hc
  have M:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with L|⟨L,d,P,O,x,I⟩
  ·linarith only[K,h.q.he.1,J,h.q.hs,h.bi,h.so,A,N,D,E,hw,L]
  ·rcases ubV hb0 (by decide) (0) with C|C
   ·rcases step53 k (1) with B|B
    ·linarith only[K,J,M,h.bi,A,D,E,F,P,O,I,B]
    ·linarith only[K,J,M,h.bi,h.so,A,D,E,F,I,C,B]
   ·linarith only[K,J,M,h.bi,h.so,A,D,E,F,hw,I,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,S,uv,av,uk,ur,ue,V,ya,s,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.bi
  have O:=h.so
  have P:=h.q.ha
  have U:=high.w2
  have W:=h.q.hv.2
  have f:=h.q.hv.1
  have o:=h.b0
  have YB:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have m:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with Q|⟨Q,x,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases ubS h.q.hp (by decide) (102) with E|E
    ·linarith only[f,P,o,O,A,S,V,cm,n,B,la,K,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
     ·rcases h.bucket n with L|⟨L,YA⟩|⟨L,YA⟩|⟨L,YA⟩
      ·rcases ubV hb0 (by decide) (1) with J|J
       ·linarith only[D,f,P,o,O,A,S,V,n,m,hw,B,J]
       ·linarith only[D,C,F,I,A,S,s,B,Q,E,M,L,J]
      ·linarith only[f,P,o,O,A,S,V,m,hw,B,K,L,YA]
      ·linarith only[f,W,P,o,O,hw,B,K,L]
      ·linarith only[f,W,P,o,O,hw,B,K,L]
     ·linarith only[C,F,I,O,A,S,cm,n,Q,K,E,M]
   ·rcases h.bucket n with E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩
    ·rcases high.step66 (0) F C A with M|M|M
     ·rcases ubS h.q.hp (by decide) (85) with L|L
      ·rcases step53 i (0) with J|J
       ·rcases step53 e (0) with N|N
        ·linarith only[P,n,j,L,J,N]
        ·linarith only[D,o,I,A,S,V,B,j,Q,K,E,L,N]
       ·linarith only[D,W,I,A,S,V,s,m,B,j,K,E,J]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
       ·linarith only[D,C,F,I,A,S,s,B,Q,K,E,L,J]
       ·rcases step53 i (0) with N|N
        ·rcases step53 k (213) with d|d
         ·linarith only[C,B,j,K,E,N,d]
         ·rcases ubV hb0 (by decide) (3) with l|l
          ·rcases ubS h.q.hp (by decide) (86) with g|g
           ·linarith only[D,C,o,I,A,S,n,Q,J,d,l,g]
           ·linarith only[D,C,o,I,A,S,s,B,Q,E,M,d,g]
          ·linarith only[D,C,I,S,B,j,Q,E,M,L,J,N,l]
        ·linarith only[D,W,I,un,S,s,m,B,YB,K,E,L,N]
     ·rcases ubS h.q.hp (by decide) (85) with L|L
      ·rcases step53 i (0) with J|J
       ·rcases step53 e (0) with N|N
        ·linarith only[P,n,j,L,J,N]
        ·linarith only[D,o,I,A,un,av,V,B,j,K,E,M,N]
       ·linarith only[D,W,I,A,av,V,m,B,j,K,E,M,J]
      ·linarith only[D,C,F,I,A,un,av,V,B,K,E,M,L]
     ·rcases ubS h.q.hp (by decide) (86) with L|L
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with J|J
       ·linarith only[s,M,J]
       ·linarith only[D,I,A,S,m,YB,j,Q,K,E,M,L,J]
      ·rcases high.step66 (1) F C A with J|J|J
       ·linarith only[D,C,F,I,S,s,B,YB,Q,K,E,L,J]
       ·linarith only[D,C,F,I,A,S,s,B,Q,K,E,L,J]
       ·linarith only[D,C,F,I,A,S,s,B,YB,Q,K,E,J]
    ·linarith only[C,F,I,O,A,S,V,B,U,j,Q,E,R]
    ·linarith only[C,F,I,O,A,S,V,cm,B,U,j,Q,E]
    ·linarith only[C,F,P,I,O,A,av,V,cm,B,j,Q,R]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases ubS h.q.hp (by decide) (102) with E|E
    ·linarith only[h.q.he.2,n,B,x,Z3,K,E]
    ·rcases h.bucket n with M|⟨M,YC⟩|⟨M,YC⟩|⟨M,YC⟩
     ·linarith only[D,F,I,O,A,V,m,B,Q,x,Z5,E,M]
     ·linarith only[hw,B,x,Z3,K,M]
     ·linarith only[hw,B,x,Z3,K,M]
     ·linarith only[hw,B,x,Z3,K,M]
   ·rcases h.bucket n with E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩
    ·linarith only[D,F,I,A,V,m,B,U,Q,x,Z5,K,E]
    ·linarith only[F,I,O,A,V,m,B,U,Q,x,Z5,E,R]
    ·linarith only[F,I,O,A,V,cm,m,B,U,Q,x,Z5,E]
    ·linarith only[F,I,O,A,V,cm,m,B,U,Q,x,Z5,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6212 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6212 z:=by
 have h:=pay ⟨109120218,73977008,-113890472,32413799,24531562,-56945221,-32669252,8461782,8393264,87425394,0,3744860,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt620k2⟩⟩
 dsimp only [F6212,holds,coords,R6212,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa201k0:MixRules62 .aux 128 ⟨25130425,25130425,-31749692,7538100,18122912,-21120727,392724,0,11810091,38301231,640366,4597157,-15936169,4162284,875073,0,225587⟩ 693713:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.hv.2
  have F:=h.q.hL
  have G:=h.q.he.1
  have I:=h.pay.pos
  have M:=h.limit
  have N:=h.cz
  have Q:=h.q.hi
  have S:=h.q.hr
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,R,P,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,D,YE,j⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·rcases uqn (mix) B (by decide) with ⟨g,J,f,x⟩|⟨g,J,f,x,YD⟩
   ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩
    ·linarith only[A,Q,N,I,re,uk,R,P,kz,B,D,j,x,O]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·linarith only[A,Q,h.q.hs,N,I,re,un,m,R,P,B,D,j,x]
     ·linarith only[A,Q,N,I,un,m,l,R,kz,B,D,j,x,K]
    ·linarith only[A,Q,N,I,m,l,R,P,B,D,j,x,O,W,d]
    ·linarith only[A,Q,N,I,m,l,R,P,B,D,j,x,O,W,d]
    ·linarith only[A,Q,N,I,m,l,R,P,B,D,j,x,O,W,d]
    ·rcases ubS h.q.hp (by decide) (0) with K|K
     ·linarith only[s,B,W,d,K]
     ·linarith only[A,G,E,N,m,uv,P,B,D,j,x,O,W,YA,K]
    ·linarith only[A,C,N,I,m,l,P,B,D,j,x,O,W,d,YA]
   ·linarith only[A,Q,I,h.pay.pole.1,un,ue,R,P,kz,B,D,j,x,YD]
  ·rcases uhz (mix) B (by decide) with ⟨g,J⟩|⟨g,J,f⟩
   ·rcases h.noGPay with O|⟨O,W⟩|O
    ·linarith only[G,C,E,h.b0,h.so,az,hz.hw,B,O]
    ·linarith only[A,F,G,C,E,S,N,h.pay.floor,av,R,P,B,D,J,W]
    ·rcases h.ucJ with ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩
     ·linarith only[A,F,G,C,E,S,N,av,R,P,B,D,J,O,V]
     ·linarith only[A,F,C,E,N,M,un,m,l,R,B,D,J,O,V]
     ·linarith only[A,F,G,C,E,S,N,M,m,P,B,D,J,K,U]
     ·linarith only[A,F,s,C,N,M,un,m,ue,R,P,B,D,J,U]
     ·linarith only[A,F,C,E,S,N,re,m,P,B,D,J,K,o,U]
     ·rcases h.zero67 with n|n|n|⟨n,YC⟩|n|n|n
      ·linarith only[K,n]
      ·linarith only[V,n]
      ·linarith only[A,F,G,C,N,M,un,m,l,R,P,B,D,J,n]
      ·linarith only[A,F,G,C,E,S,N,M,m,P,B,D,J,K,YC]
      ·linarith only[A,F,G,C,E,S,N,m,P,B,D,J,K,U,n]
      ·linarith only[A,F,G,C,E,S,N,M,m,P,B,D,J,K,n]
      ·linarith only[A,F,G,C,E,S,N,M,m,P,B,D,J,K,n]
     ·linarith only[A,F,s,Q,N,M,un,m,l,R,B,D,J,O,U]
   ·rcases h.noGPay with O|⟨O,W⟩|O
    ·linarith only[G,C,E,h.b0,h.so,az,hz.hw,B,O]
    ·linarith only[A,F,G,C,E,S,h.pay.floor,av,R,P,B,D,J,f,W]
    ·rcases h.ucJ with ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩
     ·linarith only[A,F,G,C,E,S,av,R,P,B,D,J,f,O,V]
     ·linarith only[A,F,C,E,M,un,m,l,R,B,D,J,f,O,V]
     ·linarith only[A,F,G,C,E,S,M,m,P,B,D,J,f,K,U]
     ·linarith only[A,F,s,C,M,un,m,ue,R,P,B,D,J,f,U]
     ·linarith only[A,F,C,E,S,re,m,P,B,D,J,f,K,o,U]
     ·linarith only[A,F,s,Q,M,un,m,l,R,B,D,J,f,O,U]
     ·linarith only[A,F,s,Q,M,un,m,l,R,B,D,J,f,O,U]
  ·obtain ⟨g,J⟩:=ugc (mix) B (by decide)
   linarith only[A,F,G,C,E,N,h.pay.floor,um,rb,R,P,az,B,D,J]
  ·obtain ⟨g,J⟩:=ugT (mix) B (by decide)
   linarith only[A,F,G,C,E,N,h.pay.floor,um,rb,R,P,az,B,D,J]
  ·rcases uqo (mix) B (by decide) with ⟨g,J,f⟩|⟨g,J,f⟩|⟨g,J⟩
   ·linarith only[A,F,Q,N,I,m,uv,uk,l,kz,YB,B,D,f]
   ·linarith only[A,F,Q,I,m,uv,uk,l,kz,YB,B,D,J,f]
   ·linarith only[A,F,Q,N,I,m,uv,uk,l,kz,YB,D,g,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 O R hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,x,n,Q,V,U,o,s,d,W,f,ay,P,l⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hL
  have E:=h.pay.pos
  have M:=h.cz
  have S:=h.q.he.1
  have j:=h.so
  have m:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,N⟩|⟨A,B,N⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨J,F⟩|⟨J,F,K⟩
   ·rcases hf with I|I
    ·linarith only[D,h.q.he.2,C,h.q.hK,M,h.pay.floor,Q,U,o,P,O,R,lf,B,F,I]
    ·linarith only[D,S,C,m,j,M,E,Q,U,W,f,P,O,R,A,B,F,I]
   ·rcases hf with I|I
    ·linarith only[D,C,m,j,M,E,n,Q,V,P,O,R,B,J,K,I]
    ·linarith only[D,S,C,m,j,M,E,Q,U,W,f,P,O,R,A,B,K,I]
  ·obtain ⟨J,F,K⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with I|I
   ·linarith only[D,S,C,m,j,M,E,Q,V,P,O,R,A,B,K,I]
   ·linarith only[D,S,C,h.q.hv.1,m,j,M,E,h.pay.pole.1,U,W,f,P,O,A,B,K,I]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨J,F,K⟩|⟨J,F⟩
   ·linarith only[C,m,j,M,E,n,Q,V,P,O,R,gr,A,N,F,K]
   ·linarith only[D,C,M,h.pay.floor,Q,V,U,P,O,R,hw,gr,her,N,J,F]
  ·obtain ⟨J,F⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[D,C,M,h.pay.floor,Q,V,U,P,O,R,hw,gr,her,A,N,F]
  ·obtain ⟨J,F⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[D,C,M,h.pay.floor,Q,V,U,P,O,R,hw,gr,her,A,B,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U S hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,x,Q,W,f,d,o,ue,m,n,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.cz
  have N:=h.so
  have O:=h.b0
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (66) with K|K
     ·linarith only[h.q.he.2,V,h.q.hv.2,h.q.ha,U,hs,wx0,E,K]
     ·rcases ubS h.q.hp (by decide) (68) with j|j
      ·linarith only[I,B,C,V,O,N,J,A,D,f,m,n,U,hs,hL,wx0,wx1,wx3,E]
      ·linarith only[I,B,C,O,N,J,A,x,Q,S,hk,hL,F,wx1,wx3,j]
    ·linarith only[I,B,C,O,N,J,A,Q,W,U,S,hk,hL,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,V,O,N,J,A,D,f,m,n,U,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[I,B,C,O,N,J,A,Q,W,U,S,hk,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,V,O,N,J,A,D,f,m,n,U,hs,wx0,wx1,wx3,wx7,E]
    ·rcases ubS h.q.hp (by decide) (31) with K|K
     ·linarith only[I,h.q.hv.2,O,N,J,A,Q,W,U,S,hk,wx0,wx1,wx3,wx7,E,K]
     ·linarith only[I,B,C,O,N,J,A,Q,W,S,hk,F,wx1,wx3,wx7,K]
   ·rcases nu with E|E
    ·linarith only[I,B,C,h.q.hK,J,A,D,Q,f,o,hs,rv,lmu,F,wx2,wx5,E]
    ·linarith only[I,B,C,h.q.hK,O,N,J,A,Q,o,hk,rv,F,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[B,C,O,N,J,A,D,f,o,m,n,s,hs,rv,lmu,F,y71,w71,P]
   ·rcases uca nuq with E|⟨E,l⟩
    ·rcases h.cash67 with K|⟨K,g⟩
     ·linarith only[C,O,N,J,A,Q,W,s,S,hk,lmu,F,y71,w71,P,E,K]
     ·linarith only[C,J,A,x,W,s,S,hk,hs,lmu,F,y71,w71,P,E,K]
    ·linarith only[B,C,J,A,D,d,o,s,S,hk,rv,F,y71,w71,P,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hc
  have E:=h.q.hv.1
  have I:=h.q.hL
  have J:=h.pay.pos
  have K:=h.cz
  have P:=h.q.hi
  have Q:=high.w2
  have R:=h.pay.pole.1
  have j:=h.b0
  have l:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨C,M,O,YH⟩|⟨C,M,O⟩|⟨C,M,O⟩|⟨C,M⟩|⟨C,M,O,YH⟩|⟨C,M,O⟩|⟨C,M,O,_⟩|⟨C,M⟩
   ·obtain ⟨YE,W,U,YK⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[E,h.q.hv.2,h.q.ha,j,l,hg,hw,A,C]
   ·obtain ⟨YE,W,U⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[E,h.q.hv.2,h.q.ha,j,l,hg,hw,A,C]
   ·obtain ⟨YE,W,U⟩:=uqj (extra) C (by decide)
    linarith only[D,E,j,l,K,J,o,av,hg,n,hw,A,la,C,M,O,U]
   ·obtain ⟨YE,W⟩:=uqk (extra) C (by decide)
    linarith only[D,I,B,E,j,K,J,R,o,av,hg,n,A,la,C,M,W]
   ·obtain ⟨YE,W,U,YK⟩:=uql (extra) C (by decide)
    linarith only[D,B,E,j,K,J,R,o,av,hg,n,A,la,C,M,YH,YK]
   ·obtain ⟨YE,W,U⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (44) with S|S
    ·linarith only[D,I,E,j,K,J,R,av,yn,ya,hg,n,A,la,C,O,U,S]
    ·rcases step53 k (83) with N|N
     ·linarith only[D,I,E,j,l,K,J,o,av,n,A,F,C,O,U,S,N]
     ·rcases ubS h.q.hp (by decide) (45) with YA|YA
      ·rcases h.cash67 with x|⟨x,YI⟩
       ·linarith only[D,I,B,P,K,J,o,n,F,C,O,U,S,N,x]
       ·linarith only[D,I,P,j,l,K,av,n,A,F,C,O,U,S,N,x,YI]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with x|x
       ·rcases h.cash67 with YD|⟨YD,YJ⟩
        ·linarith only[D,I,B,P,j,l,K,J,o,n,F,C,O,U,YA,YD]
        ·linarith only[D,I,B,P,j,l,K,J,um,n,F,C,O,U,YA,YD]
       ·rcases h.cash67 with YD|⟨YD,YJ⟩
        ·linarith only[D,I,B,P,j,l,K,J,o,ya,hg,n,A,C,O,U,x,YD]
        ·linarith only[D,I,B,E,j,l,K,um,ya,hg,n,A,C,O,U,x,YD,YJ]
   ·obtain ⟨YE,W,U,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨S,f⟩|⟨S,f,YG,d⟩|⟨S,f,YG,d⟩|⟨S,f,YG,d,YM⟩|⟨S,f,YG,d,YM⟩
    ·linarith only[D,B,K,h.pay.floor,un,av,n,A,Q,g,F,C,M,O,U,f]
    ·rcases ubS h.q.hp (by decide) (42) with N|N
     ·linarith only[D,E,K,o,yn,ya,n,A,Q,F,C,M,O,U,S,d,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
      ·linarith only[D,P,K,o,ay,n,A,F,C,M,O,U,S,f,d,N,YA]
      ·rcases h.vCases with x|⟨x,YI,YQ,YP,YO,YN⟩
       ·linarith only[D,B,P,K,o,ya,A,F,C,M,O,U,S,f,d,YA,x]
       ·linarith only[ya,YA,YI]
    ·rcases h.vCases with N|⟨N,V,YB,m,YF,YR⟩
     ·linarith only[D,P,K,o,yn,ya,A,g,F,C,M,O,U,S,f,d,N]
     ·linarith only[h.q.he.2,P,Q,YG,N,V]
    ·linarith only[D,B,E,K,o,n,A,g,F,C,M,O,U,S,f,d]
    ·rcases ubS h.q.hp (by decide) (43) with N|N
     ·linarith only[D,E,K,o,n,A,g,F,C,M,O,U,S,f,d,N]
     ·linarith only[D,B,P,K,o,n,A,high.w5,F,C,M,O,U,S,d,N]
   ·obtain ⟨YE,W⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨S,f⟩|S
    ·simp only at f
     rcases h.ubv high with ⟨N,V⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m,YF⟩|⟨N,V,YB,m,YF⟩
     ·linarith only[D,I,B,K,h.pay.floor,un,av,n,A,Q,g,F,C,W,f,V]
     ·linarith only[D,I,B,E,K,o,n,A,Q,F,C,W,f,N,V,m]
     ·linarith only[D,I,P,K,o,n,Q,high.w5,g,F,C,W,f,N,V,m]
     ·linarith only[D,I,B,E,K,o,n,A,g,F,C,W,f,N,V,m]
     ·linarith only[D,I,B,E,K,o,n,A,g,F,C,W,f,N,V,m]
    ·rcases h.ubv high with ⟨N,V⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m,YF⟩|⟨N,V,YB,m,YF⟩
     ·linarith only[D,I,B,K,h.pay.floor,un,av,n,A,Q,g,F,M,W,S,V]
     ·linarith only[D,I,B,E,K,o,n,A,Q,F,M,W,S,N,V,m]
     ·linarith only[D,I,P,K,o,n,Q,high.w5,g,F,M,W,S,N,V,m]
     ·linarith only[D,I,B,E,K,o,n,A,g,F,M,W,S,N,V,m]
     ·linarith only[D,I,B,E,K,o,n,A,g,F,M,W,S,N,V,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases h.cash67 with s|⟨s,YL⟩
   ·linarith only[I,B,P,j,l,K,J,o,yn,ya,A,Q,g,F,YC,y,y2,s]
   ·linarith only[I,B,P,j,l,K,J,av,A,Q,g,la,F,YC,y,y2,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb3 F with s|⟨s,YL,YS⟩|s
   ·linarith only[I,B,E,j,K,J,R,o,av,cm,n,A,la,F,y,y2,s]
   ·linarith only[B,P,j,K,J,R,un,av,cm,n,g,la,F,y,y2,s,YL]
   ·linarith only[I,B,K,R,h.pay.floor,av,yn,ya,cm,n,A,Q,g,F,y,y2,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases ubV hb0 (by decide) (26) with s|s
   ·linarith only[I,B,P,j,K,J,R,o,av,A,Q,g,la,F,YC,y,y2]
   ·linarith only[I,B,P,E,K,J,R,h.pay.floor,o,av,cm,Q,g,y,y2,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6227 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F6227 z:=by
 have h:=pay ⟨25130425,25130425,-31749692,7538100,18122912,-21120727,392724,0,11810091,38301231,640366,4597157,-15936169,4162284,875073,0,225587⟩ (693713) ⟨by decide,by decide,by decide,cast76xa201k0⟩
 dsimp only [F6227,holds,coords,R6227,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa12k1:Rules53 .a 2048 ⟨2102838,2102838,-8856638,1757307,4198730,-5955898,-345077,0,2795861,10711400,113775,1486434,-3104119,4000000002,245459,0,141493⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  obtain ⟨d,j,um,W,g,av,l,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have D:=h.q.hc
  have G:=h.cz
  have N:=h.pay.pole.1
  have P:=h.q.hi
  have Q:=h.q.hL
  have S:=h.q.hv.1
  have U:=h.q.he.1
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,J,K,o,n,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,M,E⟩|⟨B,C,M,E,x⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩
  ·rcases h.ucJ with ⟨F,I⟩|⟨F,I⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩
   ·linarith only[lev,D,G,A,d,j,ue,J,K,o,B,C,E,F]
   ·rcases ubS h.q.hp (by omega) (0) with f|f
    ·rcases step53 i (0) with s|s
     ·linarith only[lev,D,h.q.hr,h.b0,h.bi,G,A,d,j,W,J,K,B,C,E]
     ·linarith only[lev,D,m,h.q.hr,G,A,N,V,J,hz.hw,B,C,E,s]
    ·linarith only[lev,D,P,G,A,j,W,V,J,K,o,C,E,f]
   ·linarith only[lev,D,P,G,A,j,W,V,J,K,B,C,E,I,O]
   ·linarith only[lev,D,P,G,A,j,W,V,J,K,B,C,E,I,O]
   ·linarith only[lev,D,P,G,A,j,W,V,J,K,B,C,E,I,O]
   ·rcases ubS h.q.hp (by omega) (23) with f|f
    ·linarith only[lev,D,h.b0,h.so,G,A,W,V,K,B,C,E,F,I,O,R]
    ·linarith only[lev,D,m,h.b0,h.so,G,A,h.pay.floor,W,V,B,C,E,F,R,f]
   ·linarith only[lev,D,S,G,A,W,V,K,B,C,E,F,I,O,R]
  ·linarith only[lev,D,A,N,d,j,ue,J,K,o,B,C,E,x,lev]
  ·linarith only[lev,D,Q,U,S,G,N,W,rb,V,J,K,B,C,lev]
  ·linarith only[lev,D,Q,U,S,d,W,rb,V,J,K,B,C,M,lev]
  ·rcases h.noGPay with F|⟨F,I⟩|F
   ·linarith only[lev,U,S,m,h.b0,h.so,az,hz.hw,B,lev,F]
   ·linarith only[lev,D,Q,U,S,m,h.q.hr,G,h.pay.floor,yn,ya,J,K,B,C,lev,I]
   ·linarith only[lev,D,Q,U,h.q.hr,G,N,j,av,V,J,hz.hw,B,C,lev,F]
  ·linarith only[lev,D,Q,P,G,A,W,g,l,V,o,n,B,M,lev]
  ·linarith only[lev,D,Q,P,A,W,g,l,V,o,n,B,C,M,lev]
  ·linarith only[lev,D,Q,P,G,A,W,g,l,V,o,n,B,C,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N E hw hf hp cost
  norm_num[ubJ] at lev
  obtain ⟨W,S,U,D,F,O,M,R,V,P,Q,j,K,f⟩:=h.basics
  have I:=h.pay.pos
  have J:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·linarith only[lev,h.q.hc,h.q.hL,J,h.b0,h.so,h.cz,I,h.pay.pole.1,D,M,K,E,gr,her,A,lev]
  ·linarith only[lev,h.q.hc,h.q.hL,h.q.he.1,J,h.b0,h.so,h.cz,I,D,F,E,gr,her,B,C,lev]
  ·linarith only[lev,h.q.hc,h.q.he.1,J,h.b0,h.cz,I,D,F,E,ef,gr,her,B,A,C,lev]
  ·linarith only[lev,h.q.hL,J,h.q.hv.2,h.cz,h.pay.floor,D,F,O,K,E,hw,gr,her,B,A,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R N hk hs hv hL hX cost
  norm_num[ubJ] at lev
  obtain ⟨re,s,g,V,m,W,l,o,ue,f,j,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have J:=h.cz
  have O:=h.so
  have P:=h.b0
  have Q:=h.q.he.1
  have S:=h.q.hi
  have n:=h.q.hr
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,U,K⟩|⟨C,I,U,K⟩|⟨C,I,U⟩
   ·rcases nu with D|D
    ·linarith only[lev,E,Q,d,P,O,J,A,B,W,f,j,R,N,hk,lmu,C,I,lev,D]
    ·linarith only[lev,E,S,h.q.hv.2,P,O,J,A,V,m,R,N,hk,hL,C,I,lev,D]
   ·rcases nu with D|D
    ·linarith only[lev,E,S,d,P,O,J,A,B,W,f,j,R,N,hk,C,I,K,lev,D]
    ·linarith only[lev,E,S,P,O,J,A,B,V,m,R,N,hk,C,I,K,lev,D]
   ·rcases nu with D|D
    ·linarith only[lev,E,Q,d,P,O,J,A,B,W,f,j,R,N,hk,lmu,C,K,lev,D]
    ·linarith only[lev,E,S,P,O,J,A,s,V,m,R,N,hk,lmu,C,K,lev,D]
   ·linarith only[lev,E,S,n,h.q.hs,J,A,B,o,N,hk,rv,F,C,U,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[lev,Q,n,h.q.hs,P,O,J,A,B,s,W,x,N,hs,lmu,F,y,lev,C]
   ·linarith only[lev,Q,n,P,O,J,A,V,o,x,N,hk,rv,lmu,F,y,lev,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,o,uv,n,uk,ur,ue,g,l,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.q.hL
  have N:=h.cz
  have P:=h.pay.pos
  have R:=high.w2
  have m:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have U:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with I|⟨I,W⟩|⟨I,W⟩|⟨I,W⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,D,S,s⟩|⟨F,D,S⟩|⟨F,D,S⟩|⟨F,D⟩|⟨F,D,S,s⟩|⟨F,D,S⟩|⟨F,D,S,_⟩|⟨F,D⟩
   ·linarith only[lev,B,h.q.hv.2,h.q.ha,m,h.so,x,hw,A,F,lev]
   ·linarith only[lev,B,h.q.hv.2,h.q.ha,m,h.so,x,hw,A,F,lev]
   ·linarith only[lev,J,B,m,N,P,E,o,n,x,U,hw,A,la,F,D,S,lev]
   ·linarith only[lev,J,K,h.q.hi,B,m,h.so,N,P,E,n,g,l,x,U,A,F,D,lev]
   ·linarith only[lev,J,C,B,m,h.so,N,P,E,n,g,l,x,U,A,F,D,s,lev]
   ·linarith only[lev,J,K,C,B,m,h.so,N,P,E,n,g,l,x,U,A,F,S,lev]
   ·linarith only[lev,J,C,N,E,h.pay.floor,un,n,U,A,R,j,I,F,D,S,lev]
   ·rcases se I F with ⟨f,YA⟩|f
    ·simp only at YA
     rcases h.ubv high with ⟨O,M⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q,d⟩|⟨O,M,V,Q,d⟩
     ·linarith only[lev,J,K,C,B,N,h.pay.floor,n,U,A,R,j,I,F,D,lev,M]
     ·linarith only[lev,J,K,C,B,N,o,U,A,R,I,F,D,lev,O,M,Q]
     ·linarith only[lev,J,K,h.q.he.2,N,o,U,A,R,j,I,F,D,lev,O,M,Q]
     ·linarith only[lev,J,K,C,B,N,o,U,A,j,I,F,D,lev,O,M,Q]
     ·linarith only[lev,J,K,C,B,N,o,U,A,j,I,F,D,lev,O,M,Q]
    ·rcases h.ubv high with ⟨O,M⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q,d⟩|⟨O,M,V,Q,d⟩
     ·linarith only[lev,J,K,C,B,N,h.pay.floor,n,U,A,R,j,I,D,f,lev,M]
     ·linarith only[lev,J,K,C,B,N,o,U,A,R,I,D,f,lev,O,M,Q]
     ·linarith only[lev,J,K,h.q.hv.2,N,o,U,A,R,j,I,D,f,lev,O,M,Q]
     ·linarith only[lev,J,K,C,B,N,o,U,A,j,I,D,f,lev,O,M,Q]
     ·linarith only[lev,J,K,C,B,N,o,U,A,j,I,D,f,lev,O,M,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,K,C,h.q.hi,m,h.so,N,P,E,un,n,U,A,j,I,W,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,K,C,m,N,P,E,un,n,cm,U,A,R,j,la,I,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,K,C,h.q.hi,m,N,P,E,n,g,l,U,A,j,la,I,W,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6250 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F6250 z:=by
 have h:=pay ⟨2102838,2102838,-8856638,1757307,4198730,-5955898,-345077,0,2795861,10711400,113775,1486434,-3104119,4000000002,245459,0,141493⟩ ⟨by decide,by decide,by decide,cast76xa12k1⟩
 dsimp only [F6250,holds,coords,R6250,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt587k0:EvenRules53 1024 ⟨84918714,74033449,-113937346,32512675,24456123,-56968658,-32560352,8104299,8095067,10,0,-12156442,55753,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,g,K,x,av,S,V,l,P,s,M,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have I:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,Q,G,U,f,N,ar⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases h.vCases with F|⟨F,o,n,m,j,R⟩
   ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩
    ·linarith only[B,A,I,S,P,M,Q,G,N,J,F,C]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·linarith only[B,A,h.q.hv.1,h.q.hs,I,K,P,G,J,C,O]
     ·linarith only[B,h.q.he.2,A,h.b0,h.so,K,M,J,F,C,D,O]
    ·linarith only[B,A,I,K,M,G,N,J,F,C,D,E]
    ·linarith only[B,A,I,K,M,G,N,J,F,C,D,E]
    ·linarith only[B,A,I,K,M,G,N,J,F,C,D,E]
    ·linarith only[B,A,I,K,M,G,N,J,F,C,D,E]
    ·linarith only[B,A,I,K,M,G,N,J,F,C,D,E]
   ·linarith only[B,A,I,h.so,h.pay.pole.1,P,W,U,J,F,R]
  ·linarith only[B,h.q.he.1,A,h.q.hv.1,I,K,V,P,M,G,N,J]
  ·linarith only[B,h.q.he.2,A,I,h.so,h.pay.pole.1,K,S,P,U,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 F O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,Q,n,j,P,U,o,m,R,E,f,S,d,x⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have M:=h.q.hi
  have N:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with I|I
  ·rcases step53 k (1) with C|C
   ·rcases h.vCases with D|⟨D,W,L,K,V,J⟩
    ·linarith only[N,B,M,h.b0,h.so,A,Q,R,E,F,I,D]
    ·linarith only[N,B,M,h.q.hv.2,h.bi,A,E,F,C,L,K,J]
   ·linarith only[N,B,M,h.bi,h.so,A,P,E,F,O,I,C]
  ·linarith only[N,B,M,h.bi,h.so,A,U,E,S,F,O,hw,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,R,o,N,g,s,l,L,n,j,M,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hi
  have F:=h.pay.pole.1
  have P:=h.so
  have Q:=h.b0
  have S:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have m:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with O|O
  ·rcases ubS h.q.hp (by decide) (409) with C|C
   ·linarith only[A,h.q.hv.2,Q,P,F,N,L,M,m,B,la,O,C]
   ·rcases h.vCases with E|⟨E,J,W,V,U,I⟩
    ·linarith only[A,D,Q,P,R,N,L,j,M,B,O,C,E]
    ·linarith only[A,D,h.q.hv.2,Q,P,F,L,M,B,O,C,J,I]
  ·rcases h.bucket m with C|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩
   ·rcases h.vCases with E|⟨E,J,W,V,U,I⟩
    ·linarith only[h.q.hc,A,D,h.bi,R,N,L,j,B,f,O,C,E]
    ·linarith only[h.q.hc,A,D,h.bi,F,L,B,S,O,C,E,J,I]
   ·linarith only[A,D,Q,P,R,N,j,B,S,f,la,C,K]
   ·rcases h.vCases with E|⟨E,J,W,V,U,I⟩
    ·linarith only[A,D,Q,P,R,N,L,M,B,f,la,C,E]
    ·linarith only[A,D,Q,P,F,L,M,B,S,C,E,J,I]
   ·linarith only[A,D,Q,P,R,N,L,j,M,B,S,f,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6269 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F6269 z:=by
 have h:=pay ⟨84918714,74033449,-113937346,32512675,24456123,-56968658,-32560352,8104299,8095067,10,0,-12156442,55753,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt587k0⟩⟩
 dsimp only [F6269,holds,coords,R6269,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
