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
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower
open W75
open Lean (RArray)
noncomputable section
namespace uga.Frame
open FQ RationalRows
open ube.ubf
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem xx3 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.VLI hc ha h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem qMO {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FMm hc ha h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem Xdp (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F511 z:=
 let d:Line53:=⟨100000000,44647,-100000000,25312481,25022375,-50290209,-5914414,0,14259779,-7377442,0,100000000,-22445314,7344250,1333037,0,1186003⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEi⟩)
theorem uCJK (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F512 z:=le_refl (0:ℚ)
theorem uAwe (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):F513 z:=le_refl (0:ℚ)
theorem uCJL (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F514 z:=le_refl (0:ℚ)
theorem Fe6 (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):FeQ z:=le_refl (0:ℚ)
theorem uAwf (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F516 z:=le_refl (0:ℚ)
theorem uCJN (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F517 z:=le_refl (0:ℚ)
theorem uAwg (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=T0 1024 z d+C*z.mix):F518 z:=le_refl (0:ℚ)
theorem uCJO (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F519 z:=le_refl (0:ℚ)
theorem uCJP (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=T0 512 z d+C*z.mix):F520 z:=le_refl (0:ℚ)
theorem uCJQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F521 z:=le_refl (0:ℚ)
theorem uAwh (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F522 z:=le_refl (0:ℚ)
theorem uCJR (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):Fgt z:=le_refl (0:ℚ)
theorem uAfl (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):F524 z:=le_refl (0:ℚ)
theorem uCJS (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F525 z:=le_refl (0:ℚ)
theorem uAwi (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C -> 0<=T0 1024 z d+C*z.mix):F526 z:=
 let d:Line53:=⟨100000000,65489195,-100000000,22356241,27643812,-50000000,-18099079,0,40305178,0,0,100000000,-10322122,172,70,1501567,646402⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEe⟩)
theorem uAwj (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):F527 z:=le_refl (0:ℚ)
theorem uAwk (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F528 z:=
 let d:Line53:=⟨100000000,65631913,-100000000,24724354,25392410,-50102753,-15858627,0,2172001,0,0,100000000,-12574688,17064054,582264,935951,1240394⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDER⟩)
theorem uCJT (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F529 z:=le_refl (0:ℚ)
theorem uCJU (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F530 z:=le_refl (0:ℚ)
theorem uCJV (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F531 z:=le_refl (0:ℚ)
theorem uCJW (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F532 z:=le_refl (0:ℚ)
theorem uCJX (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F533 z:=le_refl (0:ℚ)
theorem uCJY (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F534 z:=le_refl (0:ℚ)
theorem uCJZ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F535 z:=le_refl (0:ℚ)
theorem uCJa (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F536 z:=le_refl (0:ℚ)
theorem uCJb (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F537 z:=le_refl (0:ℚ)
theorem uAwl (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F538 z:=le_refl (0:ℚ)
theorem uAwm (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):F539 z:=le_refl (0:ℚ)
theorem uCJc (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=T0 512 z d+C*z.mix):F540 z:=
 let d:Line53:=⟨100000000,63765313,-100000000,25641287,24370723,-49987990,-6279844,0,11186665,0,0,100000000,-22201646,100000000,1342328,37381,266808⟩
 _lC 1 d 966605 (by decide +kernel) (pay d 966605 ⟨by decide,by decide,by decide,uDD3⟩)
theorem uCJd (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F541 z:=le_refl (0:ℚ)
theorem VBM (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):Fgn z:=le_refl (0:ℚ)
theorem uCJf (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F543 z:=le_refl (0:ℚ)
theorem ja4 (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):jph z:=le_refl (0:ℚ)
theorem uAfm (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F545 z:=
 let d:Line53:=⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEp⟩)
theorem uCJh (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F546 z:=le_refl (0:ℚ)
theorem uCJi (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F547 z:=le_refl (0:ℚ)
theorem uCJj (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):F548 z:=
 let d:Line53:=⟨100000000,63750044,-100000000,24449033,25551001,-11308724,-13786817,0,2190331,0,0,100000000,-14764819,0,1163900,1684870,168521⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEO⟩)
theorem uAwn (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F549 z:=
 let d:Line53:=⟨100000000,65586253,-100000000,25338800,24740625,-34792541,-6191317,0,11365501,0,0,100000000,-22371119,5871113,1335907,0,270534⟩
 _lC 1 d 975682 (by decide +kernel) (pay d 975682 ⟨by decide,by decide,by decide,uDDV⟩)
theorem uCJk (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F550 z:=
 let d:Line53:=⟨100000000,63541274,-100000000,28635045,21410577,-7177912,-28630165,3592280,7237519,0,0,100000000,45622,0,0,0,0⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDt⟩⟩)
theorem XmF (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=T0 64 z d+C*z.mix):F551 z:=
 let d:Line53:=⟨100000000,847455,-100000000,23236759,26800499,-49254850,-18804510,0,4046270,100000000,0,100000000,-9806463,3001320,0,784726,865289⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFf⟩)
theorem uCJl (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F552 z:=le_refl (0:ℚ)
theorem uAfn (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F553 z:=le_refl (0:ℚ)
theorem uCJm (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F554 z:=le_refl (0:ℚ)
theorem uCJn (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F555 z:=le_refl (0:ℚ)
theorem uAwp (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):VJy z:=le_refl (0:ℚ)
theorem XjC (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):xNt z:=
 let d:Line53:=⟨100000000,63751310,-100000000,22540872,27460426,-50000927,-18349692,4634,3870753,99999629,0,100000000,-10302822,365,0,1579422,618655⟩
 xx3 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDC7⟩)
theorem uAwq (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=T0 64 z d+C*z.mix):F558 z:=le_refl (0:ℚ)
theorem uCJp (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F559 z:=le_refl (0:ℚ)
theorem uAfo (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F560 z:=
 let d:Line53:=⟨100000000,25948,-100000000,23430194,27659621,-49818364,-9586565,0,8106462,-25462333,0,100000000,-19177178,0,1423412,0,474037⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEo⟩)
theorem uCJq (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .p 128 d E -> 0<=T0 128 z d+E*z.x23):F561 z:=le_refl (0:ℚ)
theorem uCJr (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 128 d C E -> 0<=T0 128 z d+C*z.mix+E*z.x23):F562 z:=le_refl (0:ℚ)
theorem uCJs (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F563 z:=le_refl (0:ℚ)
theorem uCJt (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F564 z:=le_refl (0:ℚ)
theorem uCJu (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 32 d C E -> 0<=T0 32 z d+C*z.mix+E*z.x23):F565 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qqS:JRulesB72 .e .psi 256 ⟨32076817,21976707,-28216444,5094367,17536483,-22630710,-3861925,0,1443235,-3073847,493128,5121451,-9602313,53011,924625,0,519837⟩ 5915 300475:=by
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
  obtain ⟨D,F,YN,YA⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have j:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YF,N,x,YC⟩|⟨YF,N,x,YC,YL⟩:=uqn (mix) D (by decide)
   ·obtain ⟨U,g⟩|⟨U,g⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩|⟨U,g,YE,YH⟩:=h.ucJ
    ·exact Zks 24 G D S n ue YC M W YA j F B I R un U A
    ·obtain O|O:=step53 i (0)
     ·exact Zks 19 YG D S n YC M W YA j F B s A I h.b0 C un
     ·exact Zks 17 D YG YC M j W YA F B s U l C I A K O
    ·exact Zkt 23 YE g D S YC M W YA j F B s U l Q A I R
    ·obtain O|O:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 Q YE O D g
     ·exact Zks 25 G D S O YC M W YA j F B s uv un A I R
    ·exact Zkt 23 YE g D S YC M W YA j F B s U l Q A I R
    ·exact Zkt 24 YE YH g D S YC M YA j F B I l C s U Q A
    ·exact Zkt 25 YE YH g D S YC M I l Q YA j F B s U A C
   ·obtain U|U:=step53 i (0)
    ·exact Zks 20 YG D S n YL YC W YA j F B YD A I h.b0 un C
    ·exact Zks 18 D YG YL YC j W YA F B YD I n l A un U C
  ·have j:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YF,N⟩|⟨YF,N,x⟩:=uhz (mix) D (by decide)
   ·obtain U|⟨U,g⟩|U:=h.noGPay
    ·exact Zae 9 G D U az YG hz.hw h.b0 P C
    ·exact Zku 8 N M g h.pay.floor j E F B av n D S K A I l G C
    ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩:=h.ucJ
     ·exact Zku 9 N M m U j F E B av n D S K A I l G C
     ·exact Zkt 20 D U m N M F j E B I J n l R Q s A un
     ·exact Zku 16 N M f F j E B s O D S G J K I P A C
     ·exact Zku 17 N M f D S J I R F j E B n Q C s A un
     ·exact Zku 15 N M f D d I S l n F j E B s O K A C
     ·obtain o|⟨o,YJ⟩:=h.neg hz
      ·obtain V|V|V|⟨V,YI⟩|V|V|V:=h.zero67
       ·exact yk 8 O V
       ·exact gk 0 m V
       ·exact Zkt 26 S V J D hz.hw n l I N M F j E B s un A G
       ·exact Zkt 27 V YI J D S l I N M j F E G B s O K A
       ·exact ZhZ 3 f V N M j F B E D S G s O I P C K A
       ·exact Zku 13 N M V F j E D S l B J s O I P C A K
       ·exact Zku 6 N V M F j E J B D S G s O I P C A K
      ·obtain V|⟨V,YI,YR,YQ,YP,YO⟩:=h.vCases
       ·obtain YB|YB|YB|⟨YB,YM⟩|YB|YB|YB:=h.zero67
        ·exact yk 8 O YB
        ·exact gk 0 m YB
        ·exact Zku 12 N M YB F j E B s O J D A I re R K o V
        ·exact Zku 11 N M YM F j E B J D I ue re K s un A o V
        ·exact Zqq 19 N M YB F j E B I ue R D K s un yn ya A o V
        ·exact Zku 14 N M YB F j E B J D I ue re K s un A o V
        ·exact Zku 7 N YB M F j E J B I ue re D s un A K o V
       ·exact Zku 26 U f D N M j F B E YD A I R n G YI V un
     ·obtain o|o|o|⟨o,YJ⟩|o|o|o:=h.zero67
      ·exact yk 8 O o
      ·exact gk 0 m o
      ·exact Zkt 26 S o J D hz.hw n l I N M F j E B s un A G
      ·exact Zku 10 N M YJ F j E B D S l s O J I P C A K
      ·exact ZhZ 5 f o N M j F B E D S G s O I P A C K
      ·exact Zku 13 N M o F j E D S l B J s O I P C A K
      ·exact Zku 6 N o M F j E J B D S G s O I P C A K
   ·obtain U|⟨U,g⟩|U:=h.noGPay
    ·exact Zae 9 G D U az YG hz.hw h.b0 P C
    ·exact Zku 19 x N g h.pay.floor j E F B av n D S K A I l G C
    ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩:=h.ucJ
     ·exact Zku 20 x N m U j F E B av n D S K A I l G C
     ·exact Zkt 21 D U m x N F j E B I J n l R Q s A un
     ·exact Zku 24 x N f F j E B s O D S G J K I P A C
     ·exact Zku 25 x N f D S J I R F j E B n Q C s A un
     ·exact Zku 23 x N f D d I S l n F j E B s O K A C
     ·obtain o|⟨o,YJ,YV,YU,YT,YS⟩:=h.vCases
      ·obtain V|V|V|⟨V,YI⟩|V|V|V:=h.zero67
       ·exact yk 8 O V
       ·exact gk 0 m V
       ·exact Zku 21 x N V F j E B s O J D S K I P A G C
       ·exact Zku 0 V YI J D S l I x N j F E o B s O K A
       ·exact ZhZ 4 f V x N j F B E D S G s O I P C K A
       ·exact Zku 22 x N V F j E D S l B J s O I P C A K
       ·exact Zku 18 x V N F j E J B D S G s O I P C A K
      ·exact Zku 27 U f D x N j F B E YD A I R n G YJ o un
     ·exact ZhZ 1 U f D x N F j E B J n l Q I R s A un
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YF,N⟩:=ugc (mix) D (by decide)
   obtain U|⟨U,g⟩|U:=h.noGPay
   ·exact Zae 14 G D U az YG hz.hw h.b0 P C
   ·exact Zku 1 N M g h.pay.floor j E F B av n D S K A I l G C
   ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩|⟨O,m,d,f⟩:=h.ucJ
    ·exact Zku 2 N M m U j F E B av n D S K A I l G C
    ·exact Zkt 22 D U m N M F j E B I J n l R Q s A un
    ·exact Zku 4 N M f F j E B s O D S G J K I P A C
    ·exact Zku 5 N M f D S J I R F j E B n Q C s A un
    ·exact Zku 3 N M f D d I S l re F j E B s O K A C
    ·exact ZhZ 0 U f D N M j F B E J n l Q I R s A un
    ·exact ZhZ 2 U f D N M F j E B J n l Q I R s A un
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YF,N⟩:=ugT (mix) D (by decide)
   exact Zks 26 N M rb F j E B s D S n um A I l G C
  ·have j:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YF,N,x⟩|⟨YF,N,x⟩|⟨YF,N⟩:=uqo (mix) D (by decide)
   ·exact Zks 22 YG F s uk D YK x M j W E B l Q I A R
   ·exact Zks 23 YG F s uk D YK x N j W E B l Q I A R
   ·exact Zks 21 YG N F s uk YF YK M j W E B l Q I A R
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
  have R:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩:=cost
  obtain ⟨P,K⟩|⟨P,K,O⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZmO 4 lf K h.pay.floor D M W R I U S d h.q.hK N J m E A V B;exact Zqr 19 C K D j J M R F I U W S h.pay.pole.1 N A E o s V B;obtain J|J:=hf;exact Zqs 2 P D j O M R F I U S f N A h.q.hv.2 J E B V;exact Zqr 18 C D j J O M R F I U W S h.pay.pole.1 N A E o s V B
  obtain ⟨P,K,O⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact Zia 24 C j O M R F D I U S f N A m J E B V;obtain n|n:=h.far1 V more C;exact Zqr 5 C j J O M R F D I U W N S x A E o s V B;exact Zqr 6 C j J O M R F D I U W N S x A E o s n B;obtain ⟨P,K,O⟩|⟨P,K⟩:=umh (ucN mix hp) C (by decide);exact Zqs 3 C Q j O M R F K U S f N gr her A m B E;exact ZmO 10 K M h.pay.floor W Q R I S f U P gr hw her A N m E B
  obtain ⟨P,K⟩:=uqh (ucN mix hp) C (by decide);exact ZmO 9 K M h.pay.floor W Q R I S f U C gr hw her A N m E B
  obtain ⟨P,K⟩:=uqi (ucN mix hp) C (by decide);exact ZmO 8 K M h.pay.floor W D R I S f U C gr hw her A N B h.q.hv.2 E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step m
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,S⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,S⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain K|K:=nu;exact Zqt 19 K O hs wx3 N S B wx1 J x U hL wx0 P F C yn ya A m E;exact ZmO 11 wx3 N S B O hs wx1 hL J d g P K F C wx0 A E m;obtain K|K:=nu;exact Zqt 20 K O hs wx7 N S B wx3 J x U wx1 wx0 P F C yn ya A m E
  exact ZmO 14 wx7 N S B O hs wx3 wx1 J d g P K F C wx0 A E m;obtain K|K:=nu;exact Zqt 21 K O hs wx7 N S B wx3 J x U wx1 wx0 P F C yn ya A m E;exact ZmO 15 wx7 N S B O hs wx3 wx1 J d g P K F C wx0 A E m;obtain K|K:=nu;exact Zqr 20 wx5 N B wx2 S lmu K J O hs x rv o un I P F C A E;obtain f|⟨f,l⟩:=uca nuq;exact ZmO 18 wx5 N S B O hs wx2 wx0 J d g P K F C f I A E;obtain W|W:=step53 k (0);obtain Q|⟨Q,YC⟩:=h.cash67;obtain V|V:=step53 i (0);exact Zqs 4 wx5 N B wx2 S wx0 J re hk O h.b0 C A uk I U V W
  exact Zia 27 hk O wx5 N S B wx2 wx0 J ut Q re E P I A h.q.hv.2 V;obtain V|⟨V,YA,YE⟩:=h.fix;exact yk 6 Q V;exact Zqs 1 O P o wx5 N B hk wx2 S wx0 J re W E Q A I YA;obtain Q|⟨Q,YC,YH,YG,YF,YB⟩:=h.vCases;exact Zqs 0 hk o wx5 N B wx2 S wx0 J P F C A E I W Q;obtain V|V:=ubS h.q.hp (by decide) (0);exact gk 12 E V rv Q;exact Zqs 5 wx5 N S B O hs wx2 wx0 J C V E P I A h.q.hv.2 YB F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have S:=rest3 (by omega);norm_num[urn,eSpec] at S;obtain n|n:=nu;exact Zqt 18 w71 lmu y71 O n hs o N S B x U s P F C yn ya A I E;obtain K|⟨K,j⟩:=uca nuq;exact Zqu 27 w71 N S B O hs y71 lmu s n K I ut d P A g F E;obtain f|⟨f,l⟩:=h.cash67;obtain W|⟨W,YL,YK,YJ,YI,YD⟩:=h.vCases;obtain Q|Q:=step53 k (0);exact Zqu 25 w71 N S O h.b0 B y71 hk re E K s j I ut f A U Q;exact ZmO 0 w71 N B y71 S K s j I hk P o F ut A E un Q W;exact Zqu 26 w71 N S B O hs y71 K s j I C P A F rv W YD E
  exact Zqr 21 l O hs x w71 N P o F B y71 S K s j I E un f A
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,U,o,YL⟩|⟨D,U,o⟩|⟨D,U,o⟩|⟨D,U⟩|⟨D,U,o,YL⟩|⟨D,U,o⟩|⟨D,U,o,_⟩|⟨D,U⟩:=one
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x,YD⟩:=wcn (extra) D (by decide)
    exact Zaa 9 F YG D C YB E hw YC hg
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x⟩:=wco (extra) D (by decide)
    exact Zaa 16 F YG D C YB E hw YC hg
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x⟩:=uqj (extra) D (by decide)
    exact ZmO 6 hw la D C x N M o j U J av ut V F YC A hg B
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f⟩:=uqk (extra) D (by decide)
    obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·obtain O|O:=ubS h.q.hp (by decide) (115)
     ·obtain Q|⟨Q,m,YF,YA,YM,YQ⟩:=h.vCases
      ·obtain YE|YE:=ubS h.q.hp (by decide) (114)
       ·exact Zah 15 B D YB YC C YE E YG F hg
       ·exact Zqr 9 D YB f N j M U K ut av R ay J YE B S I A P Q
      ·exact Zai 23 B D YA C O m hg
     ·exact Zqr 14 f N h.pay.floor U j K J D av C O ie E V A S P R ay I
    ·obtain O|⟨O,s⟩:=h.cash67
     ·obtain Q|⟨Q,m,YF,YA,YM,YQ⟩:=h.vCases
      ·exact Zqr 8 D YB C f N j M U J K ut O Q S A P R ya hg B
      ·exact Zac 3 ya R m
     ·exact Zqr 7 D YB C f N j M U J K av F S R ya O A P hg B
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x,YD⟩:=uql (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (101)
    ·exact Zah 20 B D YB YC C R E YG F hg
    ·obtain O|⟨O,s,YI,YH,YP,YO⟩:=h.vCases
     ·obtain Q|⟨Q,m⟩:=h.cash67
      ·obtain YE|YE:=ubS h.q.hp (by decide) (102)
       ·obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zqu 16 D la C YD N M YL j I U J S ut Q A R B P O
        ·exact ZaH 19 B D YB YC C YE E YN ya F hg
       ·exact Zia 25 D YB YD N j M YL U J ut Q YE B S I A P O
      ·exact ZmO 1 YB D la C av YD N j M YL J F YC U Q A P hg B
     ·exact Zqu 15 D YB C YD N j M YL J U E S V A P hg s B YO
   ·have j:0<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x⟩:=uqm (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (89)
    ·obtain O|O:=step53 i (0)
     ·exact Zar 7 B D la C R YG YC F hg O
     ·obtain Q|Q:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 B D YB YC C Q E YG F hg
      ·exact ZmO 3 YB ut av la D C x N j M o K J hg E Q A B O
    ·obtain O|⟨O,s⟩:=h.cash67
     ·obtain Q|⟨Q,m,YF,YA,YM,YQ⟩:=h.vCases
      ·exact Zia 26 D YB x N j M o K J ut O R B S I A P Q
      ·exact ZmO 13 x N M o j K J D V C R ie A S m YQ E I P
     ·exact Zqu 17 D s C YB uv x N j M o J K S O A R B I P
   ·have j:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f,x,_⟩:=uiO (extra) D (by decide)
    obtain ⟨R,d⟩|⟨R,d,YK,YJ⟩|⟨R,d,YK,YJ⟩|⟨R,d,YK,YJ,YT⟩|⟨R,d,YK,YJ,YT⟩:=h.ubv high
    ·obtain O|⟨O,s,YI⟩:=h.fix
     ·exact yk 6 R O
     ·obtain Q|⟨Q,m⟩:=h.cash67
      ·exact yk 6 O Q
      ·exact Zqr 15 x N j o m U J av D C lm yn ya S P R B A I s
    ·obtain O|O:=ubS h.q.hp (by decide) (85)
     ·obtain Q|Q:=ubS h.q.hp (by decide) (84)
      ·exact Zaj 7 B lm Q E F YG hg
      ·obtain YE|⟨YE,YU,Ym,Yj,Yf,YW⟩:=h.vCases
       ·exact Zqu 23 lm d YJ D S YK C Q x N o j U J ut R A I YE
       ·exact Zch 13 B E W C O YU hg YE
     ·exact ZmO 25 YK YJ D C x N o j U J O ie S P ut A uv un I
    ·obtain O|⟨O,s,YI,YH,YP,YO⟩:=h.vCases
     ·obtain Q|Q:=ubS h.q.hp (by decide) (84)
      ·exact Zaj 26 B E d lm Q YG hg
      ·obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·obtain YN|YN:=step53 i (0)
        ·obtain YS|YS:=step53 k (213)
         ·exact Zae 0 C lm D d O I YN YS
         ·exact ZmO 12 x N YJ o j U J ut R C D Q I A B S YC O YS
        ·exact gk 8 B d O YN
       ·exact Zqr 16 x N j YJ o U J D C lm YE ya ut R S d A I B O
     ·exact Zag 9 B YK W P s O
    ·exact ZmO 19 d YJ D C lm x N j o U J ut R S A ie E F I
    ·obtain O|O:=ubS h.q.hp (by decide) (85)
     ·exact Zak 24 F C d lm O ie E hg
     ·exact Zqu 24 lm YK YJ S C D high.w5 ie O x N j o U J ut R A I
   ·have j:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨n,f⟩:=ued (extra) D (by decide)
    obtain ⟨R,d⟩|R:=se I D
    ·simp only at d
     obtain ⟨O,s⟩|⟨O,s,YI,YH⟩|⟨O,s,YI,YH⟩|⟨O,s,YI,YH,YP⟩|⟨O,s,YI,YH,YP⟩:=h.ubv high
     ·exact Zqv 0 W s h.pay.floor av D C lm f N j d K J S E F A B I
     ·exact ZmO 26 YI YH C D W f N j d K J ut O S E A B I F
     ·obtain Q|⟨Q,m,YF,YA,YM,YQ⟩:=h.vCases
      ·exact Zqr 13 f N j YH d K J D C lm yn ya ut O S s A I B Q
      ·exact Zag 9 B YI W P m Q
     ·exact ZmO 20 s YH D C lm f N j d K J ut O S A ie E F I
     ·exact ZmO 21 s YH D C lm f N j d K J ut O S A ie B F I
    ·obtain O|⟨O,s,YI,YH,YP,YO⟩:=h.vCases
     ·obtain ⟨Q,m⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA,YM⟩|⟨Q,m,YF,YA,YM⟩:=h.ubv high
      ·exact Zqv 1 W m h.pay.floor av R C lm f N j U K J S E F A B I
      ·exact ZmO 27 YF YA C R W f N j U K J ut Q S E A B I F
      ·exact Zqr 12 f N j YA U K J R C lm yn ya ut Q S m A I B O
      ·exact ZmO 22 m YA R C lm f N j U K J ut Q S A ie E F I
      ·exact ZmO 22 m YA R C lm f N j U K J ut Q S A ie E F I
     ·obtain ⟨Q,m⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA⟩|⟨Q,m,YF,YA,YM⟩|⟨Q,m,YF,YA,YM⟩:=h.ubv high
      ·exact yk 8 YP Q
      ·exact Zqu 20 C YA R W f N j U K J S E s V A I YO B O
      ·exact Zag 9 B YF W P s O
      ·exact Zad 0 ie W m s O
      ·exact Zad 0 ie W m s O
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain g|⟨g,YR⟩|g:=hb2 I
   ·obtain n|n:=ubS h.q.hp (by decide) (191)
    ·exact Zar 27 B g YB YC C n E YG F I
    ·exact ZmO 16 g la av C y2 N M y j K n ut l YC V P A I B
   ·exact Zqu 18 g la C y2 N j av F M y ut l YR YC V A P I B
   ·obtain ⟨n,f⟩|⟨n,f,x,YD⟩|⟨n,f,x,YD⟩|⟨n,f,x,YD,YV⟩|⟨n,f,x,YD,YV⟩:=h.ubv high
    ·obtain R|⟨R,d⟩:=h.cash67
     ·exact yk 6 n R
     ·exact ZmO 5 av f d uv W g C lm S y2 N y j K n l A B I
    ·obtain R|R:=step53 p (373)
     ·exact ZmO 7 f YD g x C y2 N j y K l ut n A S R E F I
     ·obtain O|⟨O,s,YI,YH,YP,YO⟩:=h.vCases
      ·exact Zqr 11 C YD g x S y2 N j y R K l ut n B I A yn ya O
      ·exact Zqu 21 C YD g W y2 N j y K S E l s V A I YO B O
    ·obtain R|⟨R,d,YK,YJ,YT,Yn⟩:=h.vCases
     ·exact Zqr 17 y2 N j YD y K g C lm yn ya l ut n S f A I B R
     ·exact Zag 9 B x W P d R
    ·exact ZmO 23 f YD g C lm y2 N j y K l ut n S A ie E F I
    ·exact ZmO 24 f YD g C lm y2 N j y K l ut n S A ie B F I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   obtain g|⟨g,YR,Yo⟩|g:=hb3 I
   ·exact ZmO 17 g la C y2 N j av F M y K ut cm YC V A P I B
   ·obtain n|⟨n,f⟩:=h.cash67
    ·exact Zqr 10 g la C y2 N j M av yn ya y cm YR YC ut un A P I B
    ·exact ZmO 2 YB av la g C lm y2 N j M y YC YR cm n P I A B
   ·exact Zqu 22 lm h.pay.floor ut av g C W y2 N j y K cm S E I A B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   exact Zqu 19 C la W lm av y2 N M I y j K ut l V S P A B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qaS (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):ja7 z:=by
 have h:=pay ⟨32076817,21976707,-28216444,5094367,17536483,-22630710,-3861925,0,1443235,-3073847,493128,5121451,-9602313,53011,924625,0,519837⟩ (5915) (300475) ⟨by decide,by decide,by decide,qqS⟩
 dsimp only [ja7,holds,coords,qQP,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1201900:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qgv:JRulesB72 .d .psi 256 ⟨32578190,23818325,-26689640,4911416,18233518,-23144794,-3172843,0,607061,26203571,628590,4197088,-10850956,68820,1046048,1671,284117⟩ 684135 0:=by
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
  obtain ⟨D,E,n,m⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩|⟨D,E⟩:=cost
  obtain ⟨YA,V,YD,g⟩|⟨YA,V,YD,g,YC⟩:=uqn (mix) D (by decide);obtain ⟨f,l⟩|⟨f,l⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩|⟨f,l,YB,YG⟩:=h.ucJ;exact Zqw 3 G n D S s ue N m B M E g J W un f A;obtain O|O:=ubS h.q.hp (by decide) (0);obtain U|⟨U,YF⟩:=h.neg hz;obtain YI|YI:=step53 i (0);exact Zqw 2 P n D S s re N m B M E g d un A J h.b0;obtain YH|YH:=step53 k (-1);exact Zqw 7 n N m B M E g h.pay.pole.1 h.so YA A uk ez YI C P YH;exact Zqw 5 n N m B M E g s ez C D P h.pay.pole.1 YH A J YI
  exact Zqw 0 YE n D s re N m B M E g d U A J W un;exact Zqw 6 n N m B M E g S O ez kz uv d f A J W;exact ZcZ 10 YB l D S n N m B M E g d f ez R A J W;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZcZ 10 YB l D S n N m B M E g d f ez R A J W;exact Zqq 24 D n l S N m B M E g d f R J W C O ya A;exact ZcZ 10 YB l D S n N m B M E g d f ez R A J W;exact ZcZ 12 YB n YG l D S N m B E g J ez R d f C A;exact ZcZ 8 h.so YB YG l D S J ez n N m B E g d f A C
  obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩:=h.ucJ;exact Zqw 4 G n D S s ue g m B M E YC J W un O A;exact Zqw 1 YE n D S s g m B M E YC d A J W C un;exact ZcZ 11 x j D S n g m B M E YC d O ez R A J W;exact ZcZ 11 x j D S n g m B M E YC d O ez R A J W;exact ZcZ 11 x j D S n g m B M E YC d O ez R A J W;exact ZcZ 13 x n o j D S g m B E YC J ez R d O C A;exact ZcZ 9 h.so x o j D S J ez n g m B E YC d O A C
  exact Zqq 25 n g m B M E YC d s D S ez R Q f ya A J W;obtain ⟨YA,V⟩|⟨YA,V,YD⟩:=uhz (mix) D (by decide);obtain f|⟨f,l⟩|f:=h.noGPay;exact Zae 9 G D f az h.so hz.hw h.b0 K C;obtain O|⟨O,j,x,o,YJ⟩:=h.uCases;exact ZcZ 14 S I l h.pay.floor az D J ez hz.hw N E B V F C P O A;exact ZcZ 23 I N l h.pay.floor E B V F az D S s G J O A K C;obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩:=h.ucJ;exact ZcZ 25 I N j f E B F av s D S P V J A G K C;exact ZcZ 6 D I f j N J Q ez s R E B F V C d A un
  exact Zib 4 I N E o B F V Q D S P d O G J K A C;obtain U|U|U|U|⟨U,YF⟩|U|U|U:=h.ucM;exact yk 8 O U;exact gk 0 j U;exact Zib 5 I N E o B F V D S d A J W s C P U un;exact ZcZ 15 S I U Q D hz.hw s ez J N E B F V d O A G;exact Zib 1 I N E YF B F D S G V Q d O J K A C P;exact Zib 13 o U I N D S ez E B F V J K d O C A P;exact ZcZ 18 I U N E B F V D S G Q d O J K A C P;exact ZcZ 20 I U N E B F Q V D S G d O J K A C P;exact Zib 3 I N E o B F V D x S ez J K P d O A C;obtain U|U|U|⟨U,YF⟩|U|U|U:=h.zero67;exact yk 8 O U
  exact gk 0 j U;exact ZcZ 16 S I U Q D hz.hw s ez J N E B F V d O A G;exact ZcZ 17 U YF D S I N E B F V Q d O J K C A P;exact Zib 11 o U I N E B V F D S G J K d O P A C;exact ZcZ 19 I U N E B F V D S G Q d O J K A C P;exact ZcZ 21 I U N E B F Q V D S G d O J K A C P;obtain U|U|U|⟨U,YF⟩|U|U|U:=h.zero67;exact yk 8 O U;exact gk 0 j U;exact ZcZ 16 S I U Q D hz.hw s ez J N E B F V d O A G;exact Zib 2 I N E YF B F D S G V Q d O J K A C P;exact Zib 12 o U I N E B F V d O D S G J K A C P
  exact ZcZ 19 I U N E B F V D S G Q d O J K A C P;exact ZcZ 21 I U N E B F Q V D S G d O J K A C P;exact Zib 7 I V rb h.pay.floor az E B YD F D S s G J um A K C
  obtain ⟨YA,V⟩:=ugc (mix) D (by decide);obtain f|⟨f,l⟩|f:=h.noGPay;exact Zae 14 G D f az h.so hz.hw h.b0 K C;exact ZcZ 22 I N l h.pay.floor E B V F av s D S P J A ez G C;obtain ⟨O,j⟩|⟨O,j⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩|⟨O,j,x,o⟩:=h.ucJ;exact ZcZ 24 I N j f E B F av s D S P V J A G K C;exact ZcZ 7 D I f j N J Q ez s R E B F V C d A un;exact ZcZ 27 I N E o B F V Q D S P d O G J K A C;exact Zib 0 I N E o B F D S J Q ez V s R C d A un;exact ZcZ 26 I N E o B F V D x S ez J K P d O A C
  exact Zib 9 f o D I N E B F V J Q s ez W R d A un;exact Zib 10 f o D I N E B V F J Q s ez W R d un A
  obtain ⟨YA,V⟩:=ugT (mix) D (by decide);exact Zib 6 I N rb h.pay.floor az E B V F D S s G J um A K C;obtain ⟨YA,V,YD⟩|⟨YA,V,YD⟩|⟨YA,V⟩:=uqo (mix) D (by decide);obtain f|⟨f,l⟩:=h.cash67;exact Zic 27 V N E B F M YD D d f YE kz A ez R J W;exact Zib 8 l E av ez kz D uk YE V N B M YD F f J A W;exact Zic 26 uv I E D d uk YE kz ez V B F M YD A J W;exact Zic 25 uv I E V YA d uk YE kz ez N B F M A J W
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
  obtain ⟨B,E⟩|⟨B,E⟩|⟨B,E,S⟩|⟨B,E,S⟩|⟨B,E⟩:=cost
  obtain ⟨R,N⟩|⟨R,N,Q⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zgm 1 lf h.pay.floor E N F O W uk h.q.hK f P I M D J U K A V;exact Zqx 5 B E N j I F O C U J n W m P K d g D V A;obtain I|I:=hf;exact Zqs 21 R E j F O J C U Q f o x M P A I D V;exact Zqx 6 B E j I F O C U Q J n W m P K d g D V A
  obtain ⟨R,N,Q⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zqs 18 B j F O E J C U Q f o x M P A I D V;obtain s|s:=h.far1 V more B;exact Zqy 15 B j I s O E C U Q J n W m P K d g D V A;exact Zqy 16 B j I F O E C U Q J n W m P K d g D s A;obtain ⟨R,N,Q⟩|⟨R,N⟩:=umh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zqs 22 B S j F O C U N Q f o x M P A I D V;exact Zfa 18 R S j f W I F O C U N Q P o gr V A D l;exact Zgm 16 F O S J h.pay.floor W U N R hw gr her o x f A M P D
  obtain ⟨R,N⟩:=uqh (ucN mix hp) B (by decide);exact Zgm 14 F O S J h.pay.floor W U N B hw gr her o x f A M P D
  obtain ⟨R,N⟩:=uqi (ucN mix hp) B (by decide);exact Zgm 13 F O E J h.pay.floor W U N B hw gr her o x f A M P D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain O|O:=ubS h.q.hp (by decide) (134);exact Zqz 1 E P O hs hX K wx1 F B hL wx3 wx0 N D f W C n j A V;exact Zqx 1 hX K wx1 F B S f E wx0 wx3 P hs hL U O I N J A D
  exact Zgm 2 hX K wx1 F U hk hs N E D B hL wx3 m S C A wx0 V;obtain E|E:=nu;exact Zqt 27 E P hs wx2 K wx3 F B wx7 wx1 I f W wx0 N C n j D V A;exact Zgm 9 wx2 K wx3 F U hk hs N E D B wx1 wx7 m S C A wx0 V;obtain E|E:=nu;exact Zqz 0 E P hs wx2 K wx3 F B wx7 wx1 I f W wx0 N C n j D V A;obtain O|⟨O,g⟩:=h.cash67;exact Zgm 12 wx2 K P hs wx3 F B wx1 wx7 U E N h.b0 S m x A wx0 V;exact Zgm 11 wx2 K P hs wx3 F B m U wx1 wx7 N E D I O A wx0 V;obtain E|E:=nu
  exact Zqy 23 P xmu lmu E hk K wx2 F B wx5 J I N C f rv o D A x;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqs 23 wx1 K hs d rv o S wx2 F B wx5 wx0 I C N D J A;exact Zqx 4 wx1 K P hs wx2 F B wx0 wx5 S o U rv h.limit O j N A D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact Zqt 26 Q P hs hX K y71 B s w71 lmu hL I f W N C n j D J A;obtain E|⟨E,l⟩:=uca nuq;exact Zgm 23 xmu K P hs y71 B s lmu w71 U m S N Q D C E J A;exact Zgm 22 xmu K y71 B s w71 S d o hs Q rv U E I J N A D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,l⟩|⟨M,l⟩|⟨M,l⟩:=h.bucket hg
  specialize one M;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY M;simp only[Main,ubq,psiSpec] at extra;obtain ⟨F,P,S,YF⟩|⟨F,P,S⟩|⟨F,P,S⟩|⟨F,P⟩|⟨F,P,S,YF⟩|⟨F,P,S⟩|⟨F,P,S,_⟩|⟨F,P⟩:=one
  obtain ⟨YA,m,f,YD⟩:=wcn (extra) F (by decide);exact Zaa 9 C YJ F B s j hw YI hg
  obtain ⟨YA,m,f⟩:=wco (extra) F (by decide);exact Zaa 16 C YJ F B s j hw YI hg
  obtain ⟨YA,m,f⟩:=uqj (extra) F (by decide);exact Zqx 0 hw E ie s F B N S D J P f YI R av A yn ya hg C
  have ineq:=ex rfl rfl M F
  obtain ⟨YA,m⟩:=uqk (extra) F (by decide);obtain V|V:=ubS h.q.hp (by decide) (115);obtain O|O:=step53 i (0);obtain o|o:=step53 e (0);exact Zan 3 C s F YI B YJ O hg V o;exact Zfa 20 F la B E N P D J ineq K av ut C R Q YI hg o A;exact Zqy 20 s la F B E N P D K J ineq ut av ie C yn ya A hg O;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqx 3 E N P D J ineq K F ut av B ie V I Q O ay A M U;exact Zfa 19 F s B av ut E N P D J ineq K ie V I Q M A U
  obtain ⟨YA,m,f,YD⟩:=uql (extra) F (by decide);obtain V|V:=ubS h.q.hp (by decide) (102);obtain O|O:=step53 i (0);exact Zqy 17 F S la V B N YF D J P YD O av yn ya YI R A C hg;exact Zqy 21 s la F B S N YF D J P YD ut av ie C yn ya A hg O;exact Zfa 21 F s B av ut S N YF D J YD P ie V I Q M A U
  obtain ⟨YA,m,f⟩:=uqm (extra) F (by decide);obtain V|V:=ubS h.q.hp (by decide) (89);obtain O|O:=step53 i (0);exact Zar 7 YB F la B V YJ YI C hg O;exact Zqy 22 s la F B P N S D K J f ut av ie C yn ya A hg O;obtain ⟨O,n⟩|O|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩:=h.ueM high;obtain o|⟨o,YL,YO,YQ,YP⟩:=h.uCases;exact Zqs 19 F s P N S D K J f ie V I Q O A M o U;exact Zfa 22 F s B P N S D J f K I Q O U uv C hg YO A;obtain o|⟨o,YL⟩:=h.cash67;exact Zgm 8 P N S D K J f F ut o B ie V I O A Q M U
  exact Zgm 7 P N S D K J f F av B o A ie V I Q O M U;obtain o|o:=ubS h.q.hp (by decide) (90);exact Zfa 23 F P o s B N S D K C J f Q ut O A U hg n;exact Zqs 20 F s P N S D K J f ut O ie o I Q A M U;exact Zfa 24 B P h.pay.floor YC F s N S D K f ie ut O A YI YB C hg
  obtain ⟨YA,m,f,_⟩:=uiO (extra) F (by decide);obtain ⟨V,g⟩|⟨V,g,YG,YE⟩|⟨V,g,YG,YE⟩|⟨V,g,YG,YE,YR⟩|⟨V,g,YG,YE,YR⟩:=h.ubv high;obtain O|⟨O,n⟩:=h.cash67;exact yk 6 V O;exact Zgm 24 W E n av F B lm N S D P f V ie I A Q U M;obtain O|O:=ubS h.q.hp (by decide) (85);obtain o|o:=step53 i (0);exact Zqy 19 B E YE F YG O N S D P f ut V A Q C hg yn ya o;obtain YK|YK:=ubS h.q.hp (by decide) (84);exact Zaj 7 YB lm YK j C YJ hg;exact Zfa 25 B E YE F g N S D P f ut V A YK ie j Q M o
  exact Zgm 3 g YG E YE F B ie O N S D P f ut V A Q U M;obtain O|O:=ubS h.q.hp (by decide) (85);exact Zgm 10 g YE F Q W lm B E N S D f P ut V O A YB M;obtain o|⟨o,YL,YO,YQ,YP,YU⟩:=h.vCases;exact Zgm 17 E N YE B F YH O g Q U S D P f ut V A M o;exact ZaB 2 U W YG o B O M YL;exact Zgm 18 g E YE F B lm N S D P f ut V Q ie I A C M;obtain O|O:=ubS h.q.hp (by decide) (86);exact Zgm 18 g E YE F B lm N S D P f ut V Q ie I A C M;exact Zgm 15 E N S D f YE P B ut V Q F YH ie C A O I M
  obtain ⟨YA,m⟩:=ued (extra) F (by decide);obtain ⟨V,g⟩|V:=se M F;simp only at g;obtain ⟨O,n⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d,YM⟩|⟨O,n,YC,d,YM⟩:=h.ubv high;exact Zqy 24 j W n h.pay.floor av Q ie lm F B E N g D K m yn ya A M;exact Zgm 4 n YC E d B F W ie Q N g D K m ut O A C M;exact Zfa 26 B YH E d lm F W j Q N YB g D K m ut O A M;exact Zgm 19 n E d F B lm N g D K m ut O Q ie I A C M;exact Zgm 19 n E d F B lm N g D K m ut O Q ie I A C M
  obtain ⟨O,n⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d⟩|⟨O,n,YC,d,YM⟩|⟨O,n,YC,d,YM⟩:=h.ubv high;exact Zqy 25 j W n h.pay.floor av Q ie lm V B E N P D K m yn ya A M;exact Zgm 5 n YC E d B V W ie Q N P D K m ut O A C M;exact Zfa 27 B YH E d lm V W j Q N YB P D K m ut O A M;exact Zgm 20 n E d V B lm N P D K m ut O Q ie I A C M;exact Zgm 20 n E d V B lm N P D K m ut O Q ie I A C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain x|⟨x,YN⟩|x:=hb2 M;exact Zqx 7 x s B E N y J l y2 K I av C Q R yn ya U M A;exact Zqy 18 x s B E N y J l y2 YN I av C Q R yn ya U M A;obtain ⟨YA,m⟩|⟨YA,m,f,YD⟩|⟨YA,m,f,YD⟩|⟨YA,m,f,YD,YS⟩|⟨YA,m,f,YD,YS⟩:=h.ubv high;exact Zqy 26 j W m h.pay.floor av Q ie lm x B E N y l K y2 yn ya A M;exact Zgm 6 m f E YD B x W ie Q N y K l y2 ut YA A C M;exact Zgm 0 B YH E YD lm x W j Q N YB y K l y2 ut YA A M;exact Zgm 21 m E YD x B lm N y K l y2 ut YA Q ie I A C M
  exact Zgm 21 m E YD x B lm N y K l y2 ut YA Q ie I A C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain x|⟨x,YN,YT⟩|x:=hb3 M;exact Zqx 8 x s B E N y J cm y2 K I av C Q R yn ya U M A;exact Zqx 2 YT N y J cm y2 s av W B lm M YN yn ya I R Q U A;exact Zqy 27 j W E h.pay.floor av ie lm Q x B N y K cm y2 yn ya R A M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain x|x:=ubV hb0 (by decide) (21);exact Zqx 9 x s B E N y J l y2 K I av C Q R yn ya U M A;exact Zqx 10 x s B W E N av yn ya y K J l y2 I Q R A U C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qbd (z:wb9) (J:ℚ) (b:J+512<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jkR z:=by
 have h:=pay ⟨32578190,23818325,-26689640,4911416,18233518,-23144794,-3172843,0,607061,26203571,628590,4197088,-10850956,68820,1046048,1671,284117⟩ (684135) (0) ⟨by decide,by decide,by decide,qgv⟩
 dsimp only [jkR,holds,coords,qMH,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zYu:MixRules62 .psi 512 ⟨17505231,13842536,-21136984,2449190,14447912,-16896962,-2495634,0,4000000010,45138451,480934,5976108,-7745937,44731,763997,0,297821⟩ 334945:=by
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
  obtain ⟨C,E,YK,S⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  obtain ⟨x,O,YD,n⟩|⟨x,O,YD,n,YJ⟩:=uqn (mix) C (by decide);obtain ⟨M,m⟩|⟨M,m⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩|⟨M,m,YC,YE⟩:=h.ucJ;exact Zid 16 kz C P V ue J I S n E G U un M A;obtain f|f:=ubS h.q.hp (by decide) (0);obtain s|s:=step53 i (0);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zid 10 N C P V re J I S n E j G h.b0 un A;exact ZeE 4 K Q ya C P V re J I S n E j G h.b0 un A;obtain Q|Q:=step53 k (-1);exact Zid 12 J I S n E h.so x d o B N uk s Q A
  exact Zid 11 J I S n E V o B G C N d Q s A;exact Zid 13 J I S n E G C j f o kz uv un U A;exact Zgn 5 M YC j m C P J I S n o W E G U A;exact Zgn 5 M YC j m C P J I S n o W E G U A;exact Zgn 5 M YC j m C P J I S n o W E G U A;exact Zgn 6 M YC YE j m C P G o I J S n E B A;exact ZmA 24 h.so M YC j YE m C P G o J S n E B A;obtain M|⟨M,m⟩|M:=h.noGPay;exact Zid 18 kz C P V ue n I S YJ E G U d un A;exact Zid 17 kz C P V ue n I S YJ E G U un M A;exact Zid 18 kz C P V ue n I S YJ E G U d un A
  obtain ⟨x,O⟩|⟨x,O,YD⟩:=uhz (mix) C (by decide);obtain M|⟨M,m⟩:=h.cash67;obtain f|⟨f,YB⟩|f:=h.noGPay;exact Zae 10 D C f az h.so hz.hw h.b0 R B;exact yk 8 M f;obtain ⟨s,l⟩|⟨s,l⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩|⟨s,l,YF,g⟩:=h.ucJ;exact yk 8 M s;exact ZmA 22 C f l J E O F G K o V D N j un A;exact Zgn 13 M j J g E O F K C P N G o D B A;exact Zgn 3 W g C P G K o V J E O F B j un A;exact Zgn 11 M j J g E O F C YF P N G o D B A;obtain Q|Q|Q|⟨Q,YI⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 l Q
  exact Zgn 9 M j J Q E O F K C P N G o D B A;exact Zgn 8 M j J YI C P D E O F G K R B N A;exact Zgn 14 M g Q j J E O F C P D G R B N A;exact Zgn 7 M j Q J E O F C P D K G R B N A;exact ZmA 25 Q J E O F K G C P V D R j un B A;obtain Q|Q|Q|⟨Q,YI⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 l Q;exact Zgn 0 J Q E O F G K C P V j un o D B A;exact Zgn 8 M j J YI C P D E O F G K R B N A;exact Zgn 15 M g Q j J E O F C P D G R B N A;exact Zgn 7 M j Q J E O F C P D K G R B N A;exact ZmA 25 Q J E O F K G C P V D R j un B A
  exact ZeE 3 m av yn ya J E O F C P N G U M D B A;exact Zid 15 O rb E YD F j C P V G um o D B A
  obtain ⟨x,O⟩:=ugc (mix) C (by decide);obtain M|⟨M,m⟩|M:=h.noGPay;exact Zae 15 D C M az h.so hz.hw h.b0 R B;exact ZmA 26 J m h.pay.floor E O F av V C P N G o D B A;obtain ⟨f,YB⟩|⟨f,YB⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩|⟨f,YB,YG,YA⟩:=h.ucJ;exact ZmA 27 J YB M E O F av V C P N G o D B A;exact ZmA 23 C M YB J E O F G K o V D N j un A;exact Zgn 12 f j J YA E O F K C P N G o D B A;exact Zgn 4 W YA C P G K o V J E O F B j un A;exact Zgn 10 f j J YA E O F C YG P N G o D B A
  exact Zgn 1 M YA C J G K V o R E O F B j un A;exact Zgn 2 M YA C J E O F G K V o R B j un A
  obtain ⟨x,O⟩:=ugT (mix) C (by decide);exact Zid 14 J rb E O F j C P V G um o D B A;obtain ⟨x,O,YD⟩|⟨x,O,YD⟩|⟨x,O⟩:=uqo (mix) C (by decide);exact Zid 19 uk j J I E YD F G C YH kz o W U A;exact Zid 20 uk j O I E YD F G C YH kz o W U A;exact Zid 9 h.so uk j E O x YH J I F G o W U A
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
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,Q⟩|⟨C,D,Q⟩|⟨C,D⟩:=cost
  obtain ⟨N,F⟩|⟨N,F,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;obtain j|j:=ubV hb0 (by decide) (-49);exact Zqn 19 M lf D F j W K s h.q.hK V U A E P S R;exact Zqp 2 M h.pay.floor D F j s f m n E V K U P A B S R;exact Zqp 4 C D F h.so K M f P J E h.b0 I m n B A S R;obtain K|K:=hf;exact Zqn 21 x N D h.so W M O J E V U A K I S R;exact Zqp 5 C D h.so K M f P J O E h.b0 I m n B A S R
  obtain ⟨N,F,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zqn 16 o C h.so W M D O J E V U A K I S R;exact Zka 21 C h.so K M f P J D O E h.b0 I m n B A S R;obtain ⟨N,F,O⟩|⟨N,F⟩:=umh (ucN mix hp) C (by decide);exact Zqn 18 o C Q ef W M J O F V U A gr I S R;exact Zpz 15 M h.pay.floor f Q F E W B V N U A hw gr I S R
  obtain ⟨N,F⟩:=uqh (ucN mix hp) C (by decide);exact Zpz 14 M h.pay.floor f Q F E W B C V U A hw gr I S R
  obtain ⟨N,F⟩:=uqi (ucN mix hp) C (by decide);exact Zpz 13 M h.pay.floor f D F E W B C V U A hw gr I S R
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step P
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact Zpy 24 E N hs J V O A wx1 wx3 hL K D wx0 S U C P B I;exact Zpz 18 m W J wx1 wx3 A N hs hL K E f D wx0 B P I;obtain E|E:=nu;exact Zpy 25 E N hs J V O A wx3 wx7 wx1 K D wx0 S U C P B I
  exact Zpz 19 m W J wx3 wx7 A N hs wx1 K E f D wx0 B P I;obtain E|E:=nu;exact Zpy 26 E N hs J V O A wx3 wx7 wx1 K D wx0 S U C P B I;exact Zpz 20 m W J wx3 wx7 A N hs wx1 K E f D wx0 B P I;obtain E|E:=nu;exact Zpy 22 j h.q.hs lmu E hs V rv J S U wx2 wx5 A F K D C B I;exact Zqn 20 J wx2 wx5 h.q.hs A hs wx0 K f B j h.q.hr C F D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain Q|Q:=nu;exact Zpy 23 Q N hs J V O A y71 w71 lmu hL K D S U C B n F;exact Zpz 17 h.q.hs j W N hs y71 w71 lmu Q rv J A K D B n F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YE⟩|⟨J,YE⟩|⟨J,YE⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,O,P,YD⟩|⟨D,O,P⟩|⟨D,O,P⟩|⟨D,O⟩|⟨D,O,P,YD⟩|⟨D,O,P⟩|⟨D,O,P,_⟩|⟨D,O⟩:=one
  obtain ⟨YC,f,S,YH⟩:=wcn (extra) D (by decide);exact Zaa 10 B h.q.ha D A V h.q.hv.2 hw s hg
  obtain ⟨YC,f,S⟩:=wco (extra) D (by decide);exact Zaa 17 B h.q.ha D A V h.q.hv.2 hw s hg
  obtain ⟨YC,f,S⟩:=uqj (extra) D (by decide);exact Zka 25 A m V D hw K P S E O av R yn ya s hg B C
  obtain ⟨YC,f⟩:=uqk (extra) D (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (230);exact Zka 22 D V m A Q K O f E I s av R yn ya B hg C;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqp 0 av g K O f E D I N A M ay m J Q F W C;exact Zpz 10 av D A V g K O f I E N m J Q F W C
  obtain ⟨YC,f,S,YH⟩:=uql (extra) D (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (204);exact Zka 23 D V m A Q K YD YH E O s av R yn ya B hg C;obtain M|M:=step53 k (307);exact Zpz 11 av D A g V Q m K YD YH E O J s M B C;exact Zpz 1 D A K E YD YH O N R av un hg m F M W C
  obtain ⟨YC,f,S⟩:=uqm (extra) D (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (179);obtain M|M:=step53 i (0);obtain n|n:=step53 e (0);exact Zan 5 B V D s A h.q.ha M hg Q n;exact Zpz 4 D la A N K av B g P S I E s R hg n C;obtain n|n:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 D V s A n h.q.hv.2 h.q.ha B hg;obtain ⟨x,YJ⟩|x|⟨x,YJ,YM,YP⟩|⟨x,YJ,YM,YP⟩:=h.ueM high;exact Zpz 3 D V av A K hg P S I N E n x m B M C;exact Zpz 12 av g K P S E D I N A x J n m B M C
  exact ZeZ 0 x g K E P S I V D A n hg YJ m B M C;exact Zay 24 h.q.he.2 D Q V YM A s B hg;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqp 1 av g K P S E D I N A M ay m J Q F W C;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain x|x:=step53 i (0);obtain YF|⟨YF,YO⟩:=h.cash67;obtain YA|YA:=step53 k (333);exact Zak 14 B D V m Q s x YA;exact Zka 24 D YF g A K E P S I m F M ya hg YA N s C;obtain YA|⟨YA,YT,YN,YS,YR⟩:=h.uCases
  exact Zqn 15 D V K P S E I J YF m Q YA F N s C;obtain YI|YI:=ubS h.q.hp (by decide) (180);exact Zpz 2 D V A YI K E P S I s YF uv x B YN hg C;exact Zqp 3 K P S YO I YF D uv YA A n ay N s YI F J C;exact Zqp 7 um g K E P S I D N A n ay Q m B J x C;obtain x|x:=ubS h.q.hp (by decide) (180);exact Zqp 6 um D g V m A x K E P S I s B n ya hg C;exact Zqn 17 uv D V g K P S E I N J m x F W C
  obtain ⟨YC,f,S,_⟩:=uiO (extra) D (by decide);obtain ⟨Q,o⟩|⟨Q,o,YL,l⟩|⟨Q,o,YL,l⟩|⟨Q,o,YL,l,YQ⟩|⟨Q,o,YL,l,YQ⟩:=h.ubv high;obtain M|M:=ubS h.q.hp (by decide) (170);exact Zpz 9 lm o h.pay.floor N av D A U M m K P S O J B C;exact Zpz 16 K o h.pay.floor N av D A lm m B P S O M F J C;obtain M|M:=ubS h.q.hp (by decide) (170);exact Zka 26 A Q g l N D U m M K P S O yn ya J B C;obtain n|n:=step53 p (1679);exact Zpz 27 Q o l g D A N M m K P S O B n J C;exact Zpz 8 A Q D o g K P S n O N J M m F W C
  exact Zpz 23 U Q o l lm D YG g m K P S O N W J C;obtain M|M:=ubS h.q.hp (by decide) (171);exact ZeZ 4 Q o g l N D A lm M m K P S O J B C;exact ZeZ 1 Q g K P S O l A N D YG m B M F J C;obtain M|M:=ubS h.q.hp (by decide) (171);exact ZeZ 4 Q o g l N D A lm M m K P S O J B C;exact ZeZ 1 Q g K P S O l A N D YG m B M F J C
  obtain ⟨YC,f⟩:=ued (extra) D (by decide);obtain ⟨Q,o⟩|Q:=se J D;simp only at o;obtain ⟨M,j⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d,YK⟩|⟨M,j,YB,d,YK⟩:=h.ubv high;exact Zpz 21 U j h.pay.floor av D A lm K f o I N m B F J C;exact Zpz 26 M j g d A D U K f o I N m F B J C;exact Zpz 24 U M j d lm D YG g m K f o I N W J C;exact ZeZ 2 M j g d D A lm K f o I N m B F J C;exact ZeZ 2 M j g d D A lm K f o I N m B F J C;obtain ⟨M,j⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d⟩|⟨M,j,YB,d,YK⟩|⟨M,j,YB,d,YK⟩:=h.ubv high
  exact Zpz 22 U j h.pay.floor av Q A lm K O f I N m B F J C;exact Zka 27 m A M g d N U Q j K O f I yn ya J F C;exact Zpz 25 U M j d lm Q YG g m K O f I N W J C;exact ZeZ 3 M j g d Q A lm K O f I N m B F J C;exact ZeZ 3 M j g d Q A lm K O f I N m B F J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpz 5 A V U lm av K y y2 I E N W R un F YE J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpz 6 A V U lm av K y y2 I E N W R un F cm J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpz 7 A V U lm av K J y y2 I E N W R un F YE
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xRF (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):xAE z:=by
 have h:=pay ⟨17505231,13842536,-21136984,2449190,14447912,-16896962,-2495634,0,4000000010,45138451,480934,5976108,-7745937,44731,763997,0,297821⟩ (334945) ⟨by decide,by decide,by decide,zYu⟩
 dsimp only [xAE,holds,coords,xGq,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zNx:Rules53 .p 256 ⟨90503508,90503508,-102147363,19187823,48953485,-68141168,-17787670,0,4000000010,190200714,1409826,15582877,-22974919,469600,824494,1892470,2333276⟩:=by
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
  obtain ⟨D,E,Q,U⟩|⟨D,E,Q,U,YE⟩|⟨D,E⟩|⟨D,E,Q⟩|⟨D,E⟩|⟨D,E,Q⟩|⟨D,E,Q⟩|⟨D,E⟩:=cost
  obtain ⟨S,j⟩|⟨S,j⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩|⟨S,j,s,g⟩:=h.ucJ;exact ZqA 0 d D O f ue J E N Q U un S F B;obtain o|⟨o,YD⟩:=h.neg hz;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqA 3 h.b0 h.so D O f J E N Q U V F A un B;exact ZjF 12 M S R ya V D O J E N Q U F o A B;exact ZqA 2 d f ue D J E N Q U V o F un B;exact ZcU 22 S s V j D O J E N Q l YC U F B;exact ZcU 22 S s V j D O J E N Q l YC U F B;exact ZcU 22 S s V j D O J E N Q l YC U F B
  exact ZcU 15 A S s g O D j V J E Q U YC F B;exact ZcU 23 S s V g j D O J E Q U l F A B;exact ZqA 1 d D O f ue U E N Q YE W un F B;obtain S|S:=ubS h.q.hp (by decide) (18);obtain o|⟨o,YD⟩|o:=h.noGPay;exact Zap 15 A l az o D S hz.hw x;exact ZcU 13 G J YD h.pay.floor I E av f D O P x C A B;obtain ⟨R,m⟩|⟨R,m⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩|⟨R,m,YB,n⟩:=h.ucJ;exact ZcU 11 m o J G av f I D O P E C x A B;exact ZcU 10 D o m J G I E V M f l uv F un B;exact ZcU 26 R V J G n I M D O F P E C A B
  obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67;exact yk 8 R K;exact gk 0 m K;exact ZcU 25 R V J G K I M D O F P E C A B;exact ZcU 16 A R V YA D O J G I C M F E P B;exact ZcU 21 hz.hw R n K V D O J G I C E F P B;exact ZcU 17 A R V K D O J G I M F E C P B;exact ZcU 24 R V K J G I M D O F E C A P B;exact ZjF 11 yn ya n D YB O ue f J G I E V un A B;obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67;exact yk 8 R K;exact gk 0 m K;exact ZcU 25 R V J G K I M D O F P E C A B;exact ZcU 16 A R V YA D O J G I C M F E P B
  exact ZcU 27 R n K V J G I E D O F C A P B;exact ZcU 17 A R V K D O J G I M F E C P B;exact ZcU 14 K J G I M D O F E V f C A un B;obtain K|K|K|⟨K,YA⟩|K|K|K:=h.zero67;exact yk 8 R K;exact gk 0 m K;exact ZcU 18 J G K I M D O F f E V un C A B;exact ZcU 16 A R V YA D O J G I C M F E P B;exact ZdQ 0 R n K V G J I D O F E C A P B;exact ZcU 17 A R V K D O J G I M F E C P B;exact ZcU 14 K J G I M D O F E V f C A un B;exact ZcU 20 um V J G I h.pay.floor az E D O x A S C B;exact ZqA 7 rb E G I D O f Q V um l C A B
  obtain S|⟨S,j⟩|S:=h.noGPay;exact Zaq 10 C D S az h.so hz.hw h.b0 x A;exact ZcU 12 G J j h.pay.floor I E av f D O P l C A B;exact ZcU 19 J S G I D O f av V E W l C A B;exact ZqA 4 J G N E Q l h.so D d uk V W h.b0 F B;exact ZqA 6 E G I N Q l h.so D d uk V W h.b0 F B;exact ZqA 5 J G I N E l h.so D d uk V W h.b0 F B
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
  obtain ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact ZqB 5 R S K E A h.so f P D h.b0 N C F J O M;exact ZqC 5 B A h.so F S R E K Q N h.b0 D V W J C O M;exact ZqB 4 U A h.so P R S K E I h.b0 gr N C J O M;obtain F|F:=hf;exact ZqB 3 U B h.so P R A K E I h.b0 F N C J O M;exact ZmP 13 B Q ef F R A K E I h.b0 D gr N C J O M;exact Zkv 1 R S K h.pay.floor Q P D A B N C hw gr J O M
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,R⟩|⟨F,J,N,R⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact ZqD 13 E O hs P hL A hX J F Q j S B V W D U C I;exact ZmP 25 m f P hL A O hs hX J Q E F S C D U I;obtain E|E:=nu;exact ZqD 14 E O hs P J A N R F Q j S B V W D U C I;exact ZmP 26 m f P J A O hs N R Q E F S C D U I;obtain E|E:=nu;exact ZqD 15 E O hs P J A N R F Q j S B V W D U C I;exact ZmP 27 m f P J A O hs N R Q E F S C D U I;obtain E|E:=nu
  exact ZqD 12 P lmu A xmu E K N O hs Q B V W n s S D C I;exact ZqB 6 P F A O hs J N Q B n h.q.hr K S C D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZqD 16 F O hs P lmu A y xmu hX Q j S B V W D C o K;exact Zkv 2 hs lmu xmu y F O rv P A x f B Q D C o K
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
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YC⟩|⟨K,YC⟩|⟨K,YC⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,E,Q,YB⟩|⟨I,E,Q⟩|⟨I,E,Q⟩|⟨I,E⟩|⟨I,E,Q,YB⟩|⟨I,E,Q⟩|⟨I,E,Q,_⟩|⟨I,E⟩:=one;exact Zaa 9 O h.q.ha I A n YE hw o hg;exact Zaa 16 O h.q.ha I A n YE hw o hg;exact ZqC 0 A m n I hw M E J N Q av R yn ya o hg O B;exact ZqE 24 I n A F M N J E av m o R yn ya C hg D B;obtain V|V:=ubS h.q.hp (by decide) (102);exact ZqE 25 I n m A V M E N Q YB R av o O yn ya hg B;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZqC 4 av x M E N Q YB I A P ay m V D K C B;exact ZqC 3 av I x n A M E N Q YB o P ya hg m C D B;obtain V|V:=ubS h.q.hp (by decide) (89);exact ZqE 26 I n m A V M F N E Q R av o O yn ya hg B;obtain ⟨P,S⟩|P|⟨P,S,s,f⟩|⟨P,S,s,f⟩:=h.ueM high;exact ZmP 14 I av A n M F N K E Q o P m V C D B;obtain W|W:=step53 e (0);obtain j|j:=ubS h.q.hp (by decide) (90);exact ZmP 24 av x M F N E Q I A P V m O K C B;exact ZmP 23 av x M F h.pay.floor E Q I A P j m O K C B;exact Zkv 0 M F N E Q I R A C av K V P W un B
  obtain W|W:=ubS h.q.hp (by decide) (90);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay j S;exact ZqE 27 I P x n m A W M F N E Q o O j ya hg B;exact ZqB 2 I P n x M F N E Q o K W m D C B;exact ZmP 18 A P x h.pay.floor s I n M F E Q YE o h.q.he.2 O hg B;obtain ⟨V,d⟩|⟨V,d,YI,YA⟩|⟨V,d,YI,YA⟩|⟨V,d,YI,YA,YL⟩|⟨V,d,YI,YA,YL⟩:=h.ubv high;exact Zkv 3 U d h.pay.floor av I A l M E J Q m C K D B;exact ZmP 19 A V x YA I d U M E J Q O C K D B
  exact Zkv 6 U V d x YA l I high.w5 m M E J Q K C B;exact Zkv 10 V d x YA I A l M E J Q m C D K B;exact Zkv 10 V d x YA I A l M E J Q m C D K B;obtain ⟨V,d⟩|V:=se K I;simp only at d;obtain ⟨P,S⟩|⟨P,S,s,f⟩|⟨P,S,s,f⟩|⟨P,S,s,f,YH⟩|⟨P,S,s,f,YH⟩:=h.ubv high;exact Zkv 4 U S h.pay.floor av I A l M F J E m C K D B;obtain W|W:=ubS h.q.hp (by decide) (85);exact ZqC 2 A P x f I U m W M F J E hg yn ya O B;obtain ⟨j,YD⟩|j|⟨j,YD,YJ,YG⟩|⟨j,YD,YJ,YG⟩:=h.ueM high;exact yk 8 P j;obtain g|g:=step53 p (2119)
  exact Zkv 13 P f x I m A W M F J E g B O j K;exact Zkv 8 P x M F J g E I A j m W D K C B;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay g YD;obtain YF|YF:=step53 p (2109);exact ZmP 22 A P YG x I S W m F M J E YF C K B;exact ZqC 1 A P x I S W m M F J YF E g ya K C B;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay g YD;exact ZmP 21 A P s x YG I S W m M F J E K C B;obtain W|⟨W,YK,YP,YO,YN,YM⟩:=h.vCases;exact ZqC 6 P x F M f I A l yn ya J E S C K W B
  exact Zag 9 h.q.he.2 s U C YK W;obtain W|W:=ubS h.q.hp (by decide) (85);exact Zak 24 O A S l W m YE hg;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 14 D A S W j ay K;exact Zkv 9 P x M F J E f I A l W m C D K B;exact Zkv 11 P S x f I A l M F J E m C D K B;obtain ⟨P,S⟩|⟨P,S,s,f⟩|⟨P,S,s,f⟩|⟨P,S,s,f,YH⟩|⟨P,S,s,f,YH⟩:=h.ubv high;exact Zkv 5 U S h.pay.floor av V A l M F J E m C K D B;exact ZmP 20 A P x f V S U M F J E O C K D B;exact Zkv 7 U P S x f l V high.w5 m M F J E K C B
  exact Zkv 12 P S x f V A l M F J E m C D K B;exact Zkv 12 P S x f V A l M F J E m C D K B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmP 15 A n U l av M F J N y o R un C D YC K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmP 16 A n U l av M F J N y o R un C D cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmP 17 A n U l av M F cm J N y o R un C D YC
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDI (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):qHp z:=by
 have h:=pay ⟨90503508,90503508,-102147363,19187823,48953485,-68141168,-17787670,0,4000000010,190200714,1409826,15582877,-22974919,469600,824494,1892470,2333276⟩ ⟨by decide,by decide,by decide,zNx⟩
 dsimp only [qHp,holds,coords,qOj,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qrV:JRulesB72 .z .skip 256 ⟨30206426,26974993,-32963738,7420610,19283731,-26704200,2035835,0,12295649,36269223,648160,3312333,-18486334,0,2542174,662578,138408⟩ 0 0:=by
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
  obtain ⟨C,D,K,J⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain O|⟨O,f⟩|O:=h.noGPay;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨U,V⟩|⟨U,V⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩|⟨U,V,n,l⟩:=h.ucJ;exact Zdz 21 h.so C M N ue J E K G D U A B F un;exact Zdz 22 YD C M N J E K G m D A B F I un;exact Zff 4 C V n M N d J E K G D m U A B F;exact Zff 4 C V n M N d J E K G D m U A B F;exact Zff 4 C V n M N d J E K G D m U A B F;exact ZmQ 24 M n l d C V J K G R ay D m U A B F;exact ZmQ 25 M n l d C V J K G D R ay m U A B F
  exact ZmQ 26 x R ya C M N ue J E K G h.pay.pole.1 D A B F un;exact Zdz 21 h.so C M N ue J E K G D O A B F un;obtain ⟨R,W⟩|⟨R,W⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩|⟨R,W,o,YA⟩:=h.ucJ;exact Zdz 21 h.so C M N ue J E K G D R A B F un;exact Zdz 22 YD C M N J E K G m D A B F I un;exact Zff 4 C W o M N d J E K G D m R A B F;exact Zff 6 o W C M J d g E K G D m R A B F;exact Zff 4 C W o M N d J E K G D m R A B F;exact Zff 7 o YA W C M J K d j G D m R A B F;exact Zff 8 o YA W C M J G d F K D j m R A B
  obtain ⟨O,f⟩|⟨O,f⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩|⟨O,f,YC,s⟩:=h.ucJ;exact Zff 11 D f h.pay.floor P av Q G N C M g YB A B S I;exact Zff 5 C rb f D P Q G x N m O d S I A B;exact Zff 17 s C M N D P G x S Q YB m O A B I;exact Zff 16 rb s C D P Q G x F m N j B I A un;exact Zff 12 D s G C YC M d N P re YB Q m O A B;exact Zff 14 rb s C D P G x d N I m Q j un A B;exact Zff 15 rb s C D P Q G x d N I m j un A B;obtain O|⟨O,f⟩|O:=h.noGPay;exact Zae 14 g C O az h.so hz.hw h.b0 S I
  exact Zff 9 D f h.pay.floor P av Q G N C M g YB A B S I;exact Zff 10 D O P C M N YB Q G h.pay.pole.1 av un A B S I;exact Zff 13 rb h.pay.floor av D P C N M YB g Q G A B S I;exact Zdz 23 D P E Q m C YD uk uv d j G A B F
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
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩:=cost
  obtain K|K:=hf;exact ZmR 13 O lf h.pay.floor C Q D E h.bi f P K h.q.hv.2 N W A M I;exact ZqF 13 B C h.so K D R Q V E h.b0 h.pay.pole.1 S U h.q.he.1 J M A I;exact ZqG 4 B h.so C D R h.bi O N P her E A M gr I J;exact ZqG 7 ef F B D R h.bi O N P her E A M gr I J;exact ZmR 10 F D h.pay.floor Q E h.bi O B N M hw P her gr I A J;exact ZmR 8 C D h.pay.floor Q E h.bi O B N M hw P her gr I A J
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step Q
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N⟩:=eqn
  have lh:=(logs rfl I).1 hL;obtain F|F:=nu;exact ZqH 26 hs h.so F J h.b0 C f V hX B lh S U D K O E Q A;exact ZmR 9 J C hk hs W j R B hX h.bi lh F E A K D Q;obtain F|F:=nu;exact ZqH 27 hs h.so F P h.b0 C f V N B J S U D K O E Q A;exact ZmR 12 P C hk hs W j R B N h.bi J F E A K D Q;obtain F|F:=nu;exact Zqq 0 hs h.so F P h.b0 C f V N B J S U D K O E Q A;exact ZmR 15 P C hk hs W j R B N h.bi J F E A K D Q
  have lz:=(logs rfl I).2 D;exact ZqG 6 N hk hs rv m R C J h.bi B lz A K O E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZqH 25 hs h.so D y xmu lmu hL h.b0 C f V B S U O E n A I;exact ZmR 6 y xmu hk hs lmu D W rv m R B C h.bi n I A E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,n⟩|⟨F,n⟩|⟨F,n⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,N,M,YB⟩|⟨I,N,M⟩|⟨I,N,M⟩|⟨I,N⟩|⟨I,N,M,YB⟩|⟨I,N,M⟩|⟨I,N,M,_⟩|⟨I,N⟩:=one
  have lz:=(logs rfl F).1 N;exact Zaa 9 K h.q.ha I B U h.q.hv.2 hw V hg;exact Zaa 16 K h.q.ha I B U h.q.hv.2 hw V hg
  have lz:=(logs rfl F).1 N;exact ZqF 9 hw s U I B M O E lz D V o g l A J hg K;exact ZqF 7 I U B N O E o un P V D g l J C Q hg A
  have lz:=(logs rfl F).1 N;obtain R|R:=ubS h.q.hp (by decide) (102);exact ZqF 10 la U I R B YB E M D lz o A J K V g l hg;exact ZmR 0 I U ut o B YB V E M lz s R C F A J Q;obtain R|R:=ubS h.q.hp (by decide) (89);exact ZqF 11 la U I R B M E N P D o A J K V g l hg;obtain ⟨f,YA⟩|f|⟨f,YA,YE,YF⟩|⟨f,YA,YE,YF⟩:=h.ueM high;obtain x|x:=ubS h.modT (by decide) (0);exact ZmR 2 I U B M E N P V o K J C Q hg x A f;exact ZmR 1 I U B o x M V E N P s R C F A J Q;exact ZmR 11 M E N I P j ut o B A J s R C f F Q
  obtain x|x:=ubS h.q.hp (by decide) (90);exact ZmR 3 I U x B M K E N P Q V J ut f A hg YA;exact ZqG 5 I U M E N j P s x C ut f A J F Q;exact ZmR 5 B h.pay.floor YE I U M N P s ut f A J V K hg h.q.he.2
  have lz:=(logs rfl F).1 N;obtain ⟨R,W⟩|⟨R,W,YC,d⟩|⟨R,W,YC,d⟩|⟨R,W,YC,d,YG⟩|⟨R,W,YC,d,YG⟩:=h.ubv high;exact ZqF 20 S W h.pay.floor j I o s lm B M O g l lz C J A F;exact ZmR 7 W d B I S M O j s lz C ut R A J K F;exact ZmR 14 high.w5 lm d B I S W M j Q O lz ut R J A F;exact ZmR 16 W d I B lm M O lz j ut R A J s C K F;exact ZmR 16 W d I B lm M O lz j ut R A J s C K F;obtain ⟨R,W⟩|R:=se F I;simp only at W;obtain f|⟨f,YA⟩:=h.cash67;exact ZqF 12 W O h.pay.floor I S lm P j s C g l ut f A J F K
  exact ZmR 17 S YA o I B lm W O f P j s A J C Q F;exact ZqF 16 S h.pay.floor j R o B lm s N O P C g l D A J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YD⟩|m:=hb2 F;exact ZqF 14 m U B y O E o un P V D g l C Q n A F;exact ZqF 8 m U B y O E o un V D YD g l C Q n A F;exact ZqF 17 S h.pay.floor j m o B lm s y O P C g l n F D A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|⟨m,YD,YH⟩|m:=hb3 F;exact ZqF 15 m U B y O E o un P V D g l C Q cm A F;exact ZmR 4 B m S lm o y E un YH j D cm F YD A C Q;exact ZqF 18 S h.pay.floor j m o B lm s y O P C g l cm F D A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqF 19 S U B y O V E P F D o g l C K A Q n
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qbT (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jrw z:=by
 have h:=pay ⟨30206426,26974993,-32963738,7420610,19283731,-26704200,2035835,0,12295649,36269223,648160,3312333,-18486334,0,2542174,662578,138408⟩ (0) (0) ⟨by decide,by decide,by decide,qrV⟩
 dsimp only [jrw,holds,coords,qLg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDR (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):xcb z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zX2:EvenRules53 256 ⟨130334780,74017540,-113924133,32567590,24394602,-56962052,-32599598,8205066,8041552,10,0,-12307592,190577,0,0,0,0⟩:=by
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
  obtain K|K|K:=cost
  obtain J|⟨J,x,s,o,n,U⟩:=h.vCases;obtain ⟨E,F⟩|⟨E,F⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩|⟨E,F,G,N⟩:=h.ucJ;exact ZcD 10 h.q.hv.1 Q S L K P R E B O I A;obtain D|D:=ubS h.q.hp (by decide) (0);exact ZcD 14 h.q.hs E M R K L D B I A h.q.hv.1;exact ZcD 8 K E M F Q B O D C I A J;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C G D K F;exact ZcD 7 K E M P Q B O D C I A J;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C G D K F;exact ZcD 7 K E M P Q B O D C I A J
  exact ZcD 13 P J E F L G K M B O I A;exact ZcD 13 P J E F L G K M B O I A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C G D K F;exact ZcD 7 K E M P Q B O D C I A J;exact ZcD 9 R h.pay.pole.1 B K Q U I j V J A;exact ZcD 11 h.q.he.1 W hz.hw M L K P R O B I A;exact ZcD 12 h.pay.pole.1 f M R K Q V B I A C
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
  obtain M|M:=ubV hb0 (by decide) (0)
  obtain N|⟨N,W,P,O,V,J⟩:=h.vCases;exact ZqI 9 M K h.so L A F R Q h.bi E N C;obtain I|I:=step53 k (1);obtain B|B:=ubV hb0 (by decide) (-1);exact ZqI 4 K L A F B h.so J C h.q.hK h.bi D E;exact gk 6 P B O I;obtain B|B:=ubS h.q.hp (by decide) (0);exact ZqI 5 K L A F J M B C h.bi I D E;exact ZqI 10 M K h.so L A F J B D C h.bi E;exact Zgo 26 h.so M hw L U K S A F C D h.bi E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  obtain R|R:=ubV hb0 (by decide) (2)
  obtain I|I:=ubS h.q.hp (by decide) (102);exact ZqI 6 C j f O la R B U W h.b0 I A n;obtain F|⟨F,K,YB,m,YA,x⟩:=h.vCases;exact ZqI 2 j R f U B V O g I A J E F;obtain D|⟨D,M⟩|⟨D,M⟩|⟨D,M⟩:=h.bucket n;exact ZqI 8 C d O x V B I A K D N J E;exact Zab 0 hw B K R m D;exact Zab 1 hw B K R m D;exact Zab 2 hw B K R m D;obtain I|⟨I,Q,YE,YD,YC,P⟩:=h.vCases;obtain F|F:=ubS h.q.hp (by decide) (85);obtain D|D:=step53 k (213);obtain L|⟨L,s⟩|⟨L,s⟩|⟨L,s⟩:=h.bucket n;exact ZqI 3 j f d O J S B R F D A L I
  exact Zal 27 A S F N W h.q.ha L;exact Zaj 0 A S F N W h.q.ha L;exact Zaj 1 A S F N W h.q.ha L;exact ZqI 7 C O U B S j J E l F D A I;obtain D|⟨D,M⟩|⟨D,M⟩|⟨D,M⟩:=h.bucket n;exact ZqI 11 um f d g B R high.w5 F A J E D I;exact Zgo 27 j S f O B la V M D J E A I;exact ZqI 0 j S f O B la V U D J E A I;exact ZqI 1 j S f O B la V U M J E A I;obtain F|⟨F,K⟩|⟨F,K⟩|⟨F,K⟩:=h.bucket n;exact Zgo 24 B R o C d O P J E Q A I F;exact Zgo 21 B V o C O Q K F I P J E A;obtain D|D:=ubV hb0 (by decide) (7)
  exact Zgo 23 B D V C O U Q P N J F A E;exact Zgo 25 B D o C O U P J E Q F A I;exact Zgo 22 B V o C O Q U K I P J E A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDa (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):qSh z:=by
 have h:=pay ⟨130334780,74017540,-113924133,32567590,24394602,-56962052,-32599598,8205066,8041552,10,0,-12307592,190577,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zX2⟩⟩
 dsimp only [qSh,holds,coords,qJf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qnY:EvenRules53 128 ⟨50785492,50704089,-53299880,25676542,18162140,-29945693,-25108497,4471405,10731377,67475035,0,-8942803,120,0,0,0,0⟩:=by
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
  obtain I|I|I:=cost
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩:=h.ucJ;obtain G|⟨G,g,d,x,s⟩:=h.uCases;exact Zda 20 n C F I N S P G O B A;exact Zda 17 C Q M I m V U K B o f G;obtain G|G:=ubS h.q.hp (by decide) (0);exact Zda 19 n F I N S P L C O B A;exact Zda 13 N D I F G L C S K B O A;obtain G|G:=ubS h.q.hp (by decide) (0);exact Zab 21 o E G I D;exact Zda 16 S N M I F G L C O K B A;exact Zda 12 N I F M E D L C O K B A;exact Zda 12 N I F M E D L C O K B A;exact Zda 12 N I F M E D L C O K B A
  exact Zda 12 N I F M E D L C O K B A;obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩|⟨C,D,E,J⟩:=h.ucJ;exact Zda 11 V C Q U I F hz.hw M P K A B;exact Zda 18 I L D Q h.limit U K B V S f j;exact Zda 14 E Q I F M L P C K B R A;exact Zda 14 E Q I F M L P C K B R A;exact Zda 14 E Q I F M L P C K B R A;exact Zda 15 E Q I F hz.hw M L P C K A B;exact Zda 14 E Q I F M L P C K B R A;exact Zda 10 V h.pay.pole.1 P N I W m B O j o
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,M,N,C,L,J,O,F,P,B,K,I,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact Zie 17 A C E B F h.so D hw h.q.hr h.q.hc h.b0 h.q.he.1;exact Zie 9 h.so C E A hw J B I h.q.hc h.b0 D h.q.he.1 h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨R,la,lb⟩:=h.peak high.toHigh53
  obtain N|⟨N,o,n,Z3,Z4⟩:=h.uCases
  obtain F|F:=ubV hb0 (by decide) (2);obtain E|E:=ubS h.q.hp (by decide) (51);obtain I|I:=step53 i (0);exact Zie 10 la A F B E N V h.q.ha U L D j I;exact Zie 4 B A V la F O N U L j P I D;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zie 18 F A O B U I N J D S L E C;exact Zie 11 J A O F I N U j E D L C;obtain E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩:=h.bucket j;obtain ⟨I,M⟩|⟨I,M,f,W⟩|⟨I,M,f,W⟩|⟨I,M,f,W,s⟩|⟨I,M,f,W,s⟩:=h.ubv high.toHigh53;exact Zie 12 C I P R F B x V N S Q E J
  exact Zie 20 high.w2 A P F M B x N V h.q.ha Q E J;exact Zie 21 high.w2 M A B F high.w5 P x N S Q E J;exact Zie 19 M A F B R x N P C S Q E J;exact Zie 19 M A F B R x N P C S Q E J;exact Zie 6 R A V B la O N P D K E L C;exact Zie 7 R A V B la O N P D U E L C;exact Zie 8 R A V B la O N P D U K L C;obtain F|F:=ubV hb0 (by decide) (2);exact Zie 5 B o F O m S P U n L j C D;obtain E|⟨E,K⟩|⟨E,K⟩|⟨E,K⟩:=h.bucket j;exact Zie 16 o x F B R n J S Q E C m N;exact Zie 13 o m O B R P D S n K E L C
  exact Zie 14 o m O B R P D S n U E L C;exact Zie 15 o m O B R P D S U n K L C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xPU (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):xvi z:=by
 have h:=pay ⟨50785492,50704089,-53299880,25676542,18162140,-29945693,-25108497,4471405,10731377,67475035,0,-8942803,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qnY⟩⟩
 dsimp only [xvi,holds,coords,xJc,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zW3:EvenRules53 1024 ⟨516438813,379576397,-481187240,238977681,178091595,-61590421,-238275577,-19592549,358272384,344039411,0,39185106,19253,0,0,0,0⟩:=by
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
  obtain K|K|K:=cost
  obtain D|D:=ubS h.q.hp (by decide) (1);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcj 4 K E Q j F hz.hw A M V L C;exact Zcj 8 V K E G F B h.b0 Q N L A C;exact Zcj 3 K E F B D h.q.he.2 V h.b0 N A L C;obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩|⟨D,I,P,O⟩:=h.ucJ;exact Zcj 6 G K D B F hz.hw S M A N L C;exact Zcj 5 F K R I B S W N M V L C;exact Zcj 9 K R B G F hz.hw M J N A L C;exact Zcj 9 K R B G F hz.hw M J N A L C;exact Zcj 9 K R B G F hz.hw M J N A L C
  exact Zcj 9 K R B G F hz.hw M J N A L C;exact Zcj 9 K R B G F hz.hw M J N A L C;exact Zcj 7 U E B K F M S f N h.q.he.2 L C
 ·intro k r e w a H G c b v i p T u h lev hb0 D E hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,L,J,I,S,M,K,N,F,B,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact ZmS 24 h.pay.pole.1 D h.so A h.bi h.limit hw h.q.hi h.q.hr B C h.q.hc h.q.he.1;exact ZmS 26 A h.pay.pole.1 h.limit h.so hw D B h.bi E h.q.hi C h.q.he.1 h.q.hc
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨S,E,P,N,M,W,Q,O,R,L,D,V,I,U⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have F:=high.hi
  have J:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨K,la,lb⟩:=h.peak high.toHigh53
  obtain C|C:=ubV hb0 (by decide) (2)
  obtain B|B:=ubS h.q.hp (by decide) (409);exact ZmS 22 h.so C A la high.eq J B D E h.b0 I h.q.hv.1 F;exact ZmS 25 C A high.eq h.so h.q.hi h.b0 D B E h.q.hv.1 h.q.he.1 I F;obtain B|B:=ubS h.q.hp (by decide) (342);exact ZmS 27 high.w2 A K C high.w5 B J I F D E h.bi h.q.hi;exact ZmS 23 h.q.he.1 F B A high.eq C high.w5 I J D E h.bi h.q.hi
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zEh (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):zRB z:=by
 have h:=pay ⟨516438813,379576397,-481187240,238977681,178091595,-61590421,-238275577,-19592549,358272384,344039411,0,39185106,19253,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zW3⟩⟩
 dsimp only [zRB,holds,coords,zOx,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qui:uAos .skip 16 ⟨4000000500,2000000500,-2666666647,1301587347,1396825467,-1746031721,-698412700,0,705937891,-6581194,0,349206352,-821017126,182539685,142857144,0,0⟩ 0 91269840:=by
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
  obtain ⟨B,I,l,g⟩|⟨B,I⟩|⟨B,I⟩|⟨B,I⟩|⟨B,I⟩:=cost
  ·have P:0<=yJ+2*z:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨D,F⟩|⟨D,F⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩:=h.ucJ
   ·exact Zcg 25 V E o P U B K G I D C M A
   ·obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
    ·exact ZdR 0 E n o B P S K s x G I C A
    ·exact Zcz 20 V E D P S B K s h.limit G j ya I C A
   ·exact ZbR 14 V E B D K O F W P S G I C A
   ·exact ZbR 14 V E B D K O F W P S G I C A
   ·exact ZbR 14 V E B D K O F W P S G I C A
   ·exact ZbR 14 V E B D K O F W P S G I C A
   ·exact ZbR 14 V E B D K O F W P S G I C A
  ·have P:-32<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨D,F⟩|⟨D,F⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩|⟨D,F,O,Q⟩:=h.ucJ
   ·exact ZdR 1 m B G K P N E U M D C J A
   ·exact ZbR 13 B F P N h.limit U d J E S C G R n
   ·exact Zcg 27 R D S B G K P N J E C M A
   ·exact Zcg 27 R D S B G K P N J E C M A
   ·exact Zcg 27 R D S B G K P N J E C M A
   ·exact Zcg 26 R D S B K hz.hw G P N E C A M
   ·exact Zcg 26 R D S B K hz.hw G P N E C A M
  ·have P:-32<=yJ:=by clear*-jet B h;have:=h.cz;omega
   exact ZdR 2 m B G K P N E U M h.pay.pole.1 C J A
  ·have P:-32<=yJ:=by clear*-jet B h;have:=h.cz;omega
   exact ZdR 3 m B G K P N E U M h.pay.pole.1 C J A
  ·have P:-32<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain D|D:=ubS h.q.hp (by decide) (1)
   ·exact Zai 4 A B f d D
   ·exact ZdR 4 um uk V B S P N E D h.q.he.2 C G R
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
  have J:-32<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,C⟩|⟨A,C⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩:=cost
  obtain I|I:=hf;exact Zpb 4 S A M h.so D J Q R I E U K B P;exact ZfK 13 A I h.so J D R F Q h.pay.pole.1 W K P B U V;exact Zpb 3 U S h.so A M D K gr J Q her B R F;exact Zmj 27 O ef M h.so E K gr J D Q her B R F;exact Zmj 25 O M K gr J D Q A hw her B R E F;exact Zmj 26 O M K gr J D Q A hw her B R E F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step R
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 I;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨F,Q⟩,P⟩|⟨⟨F,Q,j,d⟩,P⟩|⟨⟨F,Q,j,d⟩,P⟩|⟨⟨F,Q,j⟩,P⟩:=wms eqn lo eqn3 ud (by decide);obtain E|E:=nu;exact ZqJ 27 hs E hk K O hL P N f F C J V W R B A;exact ZfK 14 n hk U K hL P N J E O s A F B R;obtain E|E:=nu;exact Zpc 0 hs E hk K O Q P N f F C J V W R B A;exact ZfK 15 n hk U K Q P N J E O s A F B R;obtain E|E:=nu;exact Zpc 1 hs E hk K O Q P N f F C J V W R B A;obtain S|S:=step53 k (1)
  exact ZbE 6 A F E hk K h.q.hv.2 h.b0 R S;exact ZfK 9 g hk U K s E O Q P N S J F B R;obtain E|E:=nu;exact Zpc 2 lmu E K hs O o P N C m f R J V W B A;exact Zpb 1 A K hk O o U F P N C J m B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have P:=rest3 (by omega);norm_num[urn,urj] at P;obtain F|F:=nu;exact Zpc 3 lmu F K hs O h.b0 P N C f V W m x B A I;obtain E|⟨E,l⟩:=uca nuq;exact ZfK 16 n hk U K lmu P N F O h.q.hv.2 A x E I B;exact Zpb 2 A K hs O o U P E N C m B x I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   obtain ⟨C,O,m,YG⟩|⟨C,O,m⟩|⟨C,O,m⟩|⟨C,O⟩|⟨C,O,m,YG⟩|⟨C,O,m⟩|⟨C,O,m,_⟩|⟨C,O⟩:=one
   ·have R:-32<=yJ:=by clear*-jm C;omega
    exact Zaa 5 E YC C A d D hw h.b0 hg
   ·have R:-32<=yJ:=by clear*-jm C;omega
    exact Zaa 12 E YC C A d D hw h.b0 hg
   ·have R:-32<=yJ:=by clear*-jm C;omega
    exact ZfK 5 d x U la C A hw O R D K I B hg E
   ·have R:-32<=yJ:=by clear*-jm C;omega
    exact ZfK 7 x C A la d U R J M h.b0 K I hg B E
   ·have R:-16<=yJ:=by clear*-jm C;omega
    obtain Q|Q:=ubS h.q.hp (by decide) (5)
    ·exact Zah 17 B C d h.b0 A Q D YC E hg
    ·exact ZfK 8 x C A la d U R M h.b0 K O I hg B E
   ·have R:16<=yJ:=by clear*-jm C;omega
    obtain Q|Q:=ubS h.q.hp (by decide) (5)
    ·exact ZfK 11 h.b0 f x U la C A R J K Q I B E hg
    ·exact ZfK 12 E x A d C U J R K I Q B M YB F
   ·have R:-32<=yJ:=by clear*-jm C;omega
    obtain ⟨Q,W⟩|⟨Q,W,l,YE⟩|⟨Q,W,l,YE⟩|⟨Q,W,l,YE,YI⟩|⟨Q,W,l,YE,YI⟩:=h.ubv high
    ·exact ZfK 17 N C A V x uv D M O R K Q I B F
    ·obtain P|P:=ubS h.q.hp (by decide) (4)
     ·exact Zaj 5 B V P D E YC hg
     ·obtain n|n:=step53 i (0)
      ·exact ZfK 18 N V C l A x R K O U I M n un F
      ·exact ZfK 3 A Q U C W R K O I P B M D F n
    ·obtain P|P:=ubS h.q.hp (by decide) (5)
     ·obtain n|n:=ubS h.q.hp (by decide) (4)
      ·exact Zaj 24 B D W V n YC hg
      ·exact ZfK 10 YB Q U N M V C A n R K O I B F
     ·exact Zpb 0 YB Q U C N high.w5 M R K O P I B F
    ·obtain P|P:=ubS h.q.hp (by decide) (5)
     ·exact Zak 20 E A W V P ie D hg
     ·exact ZfK 26 Q l U C A V P ie O R K I M YB F
    ·obtain P|P:=ubS h.q.hp (by decide) (5)
     ·exact Zak 20 E A W V P ie D hg
     ·exact ZfK 26 Q l U C A V P ie O R K I M YB F
   ·have R:-32<=yJ:=by clear*-jm C;omega
    obtain ⟨Q,W⟩|Q:=se F C
    ·simp only at W
     obtain ⟨P,o⟩|⟨P,o,g,YD⟩|⟨P,o,g,YD⟩|⟨P,o,g,YD,YH⟩|⟨P,o,g,YD,YH⟩:=h.ubv high
     ·exact ZfK 22 N C A V x uv D M J R K P I B F
     ·exact Zpd 19 yn A P ya U C g N M J R K I B E F
     ·exact ZfK 23 N C A V x o M U un J R K I B F
     ·exact ZfK 25 P o g U C A V ie D M J R K I F
     ·exact ZfK 25 P o g U C A V ie D M J R K I F
    ·exact ZfK 24 N Q A V x ie M U f J R K I B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   exact ZfK 19 N la A V x D M U f J R K S B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   exact ZfK 20 N la A V x D M U f J R K cm B F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have R:=jr (by omega)
   norm_num[urn,urj] at R
   obtain ⟨j,s⟩|⟨j,s,YA,YF⟩|⟨j,s,YA,YF⟩|⟨j,s,YA,YF,YJ⟩|⟨j,s,YA,YF,YJ⟩:=h.ubv high
   ·exact ZfK 6 d la A x V M D F J R E K j S B
   ·exact Zpd 20 yn j YA ya U la N V M F J E R K S B
   ·exact ZfK 21 N la A V x s M U un F J R K S B
   ·exact ZfK 4 A j U d s V F J R K ie S M D E
   ·exact ZfK 4 A j U d s V F J R K ie S M D E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDl (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 16 d C E -> 0<=T0 16 z d+C*z.mix+E*J):jCY z:=by
 have h:=pay ⟨4000000500,2000000500,-2666666647,1301587347,1396825467,-1746031721,-698412700,0,705937891,-6581194,0,349206352,-821017126,182539685,142857144,0,0⟩ (0) (91269840) ⟨by decide,by decide,by decide,qui⟩
 dsimp only [jCY,holds,coords,qMj,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (91269840:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zOE:Rules53 .f 128 ⟨32229359,6250500,-99999980,23001404,26998711,-49999975,-9227503,0,12189141,100000010,0,9452546,-19376523,0,1328066,0,468812⟩:=by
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
  obtain ⟨C,B,YB,M⟩|⟨C,B⟩|⟨tn71,B⟩:=cost
  obtain K|⟨K,YA,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩:=h.ucJ;exact ZdS 15 V C N E R s M B G A Q S;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain f|f:=step53 i (0);exact ZdS 27 h.q.hK C N re M W S B A E f K;obtain o|o:=step53 k (-1);exact ZdS 21 M B A V uk R F m C O o Q;exact ZdS 22 M W S B A C O E o R F f;obtain f|f:=step53 i (0);exact Zdb 27 h.limit P ya C N re M W S B A E f K;obtain o|o:=step53 k (-1)
  exact ZdS 21 M B A V uk R F m C O o Q;exact ZdS 22 M W S B A C O E o R F f;exact Zca 7 V C I J N E R M W S B A K;exact Zca 7 V C I J N E R M W S B A K;exact Zca 7 V C I J N E R M W S B A K;exact Zca 7 V C I J N E R M W S B A K;exact Zca 7 V C I J N E R M W S B A K;obtain G|G:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdS 20 M B C E s R kz U A m S K;exact Zac 3 ya G YA;obtain K|⟨K,YA⟩|K:=h.noGPay;exact Zaq 4 h.q.he.1 C K az V hz.hw h.b0 F Q;exact Zbj 0 hz.hw B C s N R F E D A O K
  obtain G|⟨G,I,J,j,YD,YC⟩:=h.vCases;obtain ⟨P,n⟩|⟨P,n⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩|⟨P,n,d,x⟩:=h.ucJ;exact ZdS 18 O B C N s D A P E F Q S;exact Zca 8 ue C B n h.limit re E R D W S A G;exact ZdS 17 N B C E hz.hw re R D W S A G;exact ZdS 23 B D W S C E N R F A G O;exact ZdS 23 B D W S C E N R F A G O;exact ZdS 23 B D W S C E N R F A G O;exact ZdS 23 B D W S C E N R F A G O;exact ZdS 19 h.q.he.1 B C N s D A m E F S G
  have tf:4*(k-r+w)<= -128:=(by omega);obtain K|K:=ubS h.q.hp (by decide) (15);exact Zai 1 Q tf l R K;obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩|⟨G,I,J,j⟩:=h.ucJ;exact ZdS 16 g B uk K l R kz D E U G A;obtain P|⟨P,n⟩:=h.neg hz;obtain f|f:=ubV hb0 (by decide) (-2);exact ZdS 25 B D W S f E kz R h.q.he.2 A P Q;exact ZdS 26 f B K R kz D W S P E U A;exact ZdS 24 K B tf R n D W S A E P U;exact Zca 9 tf B J I V D R g W S A E U;exact Zca 9 tf B J I V D R g W S A E U
  exact Zca 9 tf B J I V D R g W S A E U;exact Zca 9 tf B J I V D R g W S A E U;exact Zca 9 tf B J I V D R g W S A E U
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,P,U,M,R,Q,V,S,W,N,O,m,J,j⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,B⟩|⟨C,B⟩:=cost
  obtain K|K:=hf;obtain D|D:=more (by omega);exact Zgp 27 D B h.so E K h.bi I Q N O A P J h.q.he.1 F;exact Zif 4 C B D h.so M A E I h.q.hv.2 h.bi h.q.hi J F;obtain D|D:=more (by omega);exact Zgp 24 h.so B C D E h.bi I Q P A N O J h.q.he.1 F;exact Zif 4 C B D h.so M A E I h.q.hv.2 h.bi h.q.hi J F;exact Zif 3 C h.so B M A E I her h.bi J gr F h.q.hi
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain E|E:=h.step S
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,N⟩|⟨D,N,R,Q⟩|⟨D,N,R,Q⟩|⟨D,N,R⟩:=eqn;obtain C|C:=nu;exact Zfg 22 C hk K N n I O B hL D F A U V J S;exact ZmT 6 hk K N hL O W f A I C B F D S;obtain C|C:=nu;exact Zfg 23 C hk K Q n I O B N D F A U V J S;exact ZmT 7 hk K Q N O W f A I C B F D S;obtain C|C:=nu;exact Zfg 24 C hk K Q n I O B N D F A U V J S;exact ZmT 8 hk K Q N O W f A I C B F D S;obtain C|C:=nu;exact Zfg 21 hk lmu C K O J R U V A E F I j B d;obtain P|⟨P,s⟩:=uca nuq
  exact ZmT 9 hk K R D O W f A I C B F P E;exact Zif 2 hk K R D O g j F h.q.hr I A B E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zfg 20 hk y lmu D K j n I O B A J U V m E;obtain C|⟨C,x⟩:=uca nuq;exact ZmT 5 hk K y lmu O W f A I D B m C E;obtain P|⟨P,s,YB,YA,l,o⟩:=h.vCases;exact ZmT 10 hk h.q.hs y C D m E j I O J h.q.hr A P;exact ZmT 4 hk K y C x m E I A rv o O B P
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
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,o⟩|⟨E,o⟩|⟨E,o⟩:=h.bucket g
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,j⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,j⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 8 J h.q.ha C B R h.q.hv.2 hw h.b0 g;exact Zaa 15 J h.q.ha C B R h.q.hv.2 hw h.b0 g;exact Zgp 25 hw C R B W K h.b0 I av F A l d g J;exact Zgp 20 C R B I P av N W M F A l d D g;obtain Q|Q:=ubS h.q.hp (by decide) (51);obtain O|O:=step53 i (0);obtain S|S:=ubS h.q.hp (by decide) (50);exact Zar 3 h.q.he.2 C la B S h.q.ha h.b0 J g O
  exact ZmT 1 C la B Q j I F A av J h.b0 un g O;exact Zgp 23 R la C B n A j I F l d W J g O;obtain O|⟨O,U,YA,x,YD,YE⟩:=h.vCases;exact Zif 0 C R j n A I F N W E Q D O;exact ZmT 17 j I C F A N B Q W O U YE E M;obtain Q|⟨Q,m,YH,YG,YF,YB⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (44);exact Zgp 26 la R C B O W K n A P F J l d g;obtain S|S:=step53 k (83);exact Zif 1 C R W O K P n un F h.b0 E S J;exact Zgp 21 C B K n A P E N M F l d D S Q;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZmT 2 C R B K P F N A W M g Q m YB;exact Zac 3 d O m;obtain Q|⟨Q,m,YH,YG,YF,YB⟩:=h.vCases;obtain ⟨O,U⟩|⟨O,U,YA,x⟩|⟨O,U,YA,x⟩|⟨O,U,YA,x,YD⟩|⟨O,U,YA,x,YD⟩:=h.ubv high;exact ZmT 20 V av C B s K I F O N W D E Q;obtain S|S:=ubS h.q.hp (by decide) (42);obtain YC|YC:=step53 p (373);exact ZbP 8 h.q.he.2 x S C U B YC h.q.hv.2 J E;exact Zgp 22 s C N V W S K n un I l d F E J;exact ZmT 11 B C U K n un I N M F E S D Q;exact Zkw 0 K n un I C B s U N M l d F E Q;exact ZmT 19 U C B s K n un I F N W D E Q
  exact ZmT 19 U C B s K n un I F N W D E Q;exact ZmT 12 B C V K I m F A N W M E YB Q;obtain ⟨Q,m⟩|Q:=se E C;simp only at m;exact ZmT 13 s C B V m n A P N W M F D E;exact ZmT 14 s Q B V I n A P N W M F D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZmT 16 y P R B s N av W M A D o E un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain f|⟨f,YI,YJ⟩|f:=hb3 E;exact Zkw 2 f R B y P av N W M A l d cm D E;exact ZmT 3 f R y YI s A av W D N M cm E un;exact ZmT 15 s f B V y n A P N W M cm D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain f|f:=ubV hb0 (by decide) (26);exact Zkw 1 y P R B s E av W D A l d N M o;exact ZmT 18 f cm B R V y P av n A N W D J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wtQ (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):zdE z:=by
 have h:=pay ⟨32229359,6250500,-99999980,23001404,26998711,-49999975,-9227503,0,12189141,100000010,0,9452546,-19376523,0,1328066,0,468812⟩ ⟨by decide,by decide,by decide,zOE⟩
 dsimp only [zdE,holds,coords,zdB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zLN:JRulesB72 .d .psi 128 ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ 605970 0:=by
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
  obtain ⟨D,F,V,U⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  obtain ⟨YG,W,YH,YB⟩|⟨YG,W,YH,YB,YA⟩:=uqn (mix) D (by decide);obtain ⟨f,l⟩|⟨f,l⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩|⟨f,l,YF,YK⟩:=h.ucJ;obtain M|M:=ubS h.modT (by decide) (0);exact Zfh 4 V K U B E D m uv YB F A Q uk S M f;exact Zfh 6 kz D P m ue V K U B E YB F M S A un;obtain M|M:=step53 i (0);obtain g|g:=ubS h.q.hp (by decide) (0);obtain N|⟨N,YI⟩:=h.neg hz;exact Zfh 1 R D P m re V U B E YB F n un A K YL;exact Zfh 0 R D m re V U B E YB F n A N K YL un
  exact Zkx 23 s YC P m g V U B E YB F n un A K YL;obtain g|g:=step53 k (-1);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZoP 7 V YC U B E YB l N ay F YM s o uk g A R M;exact Zfh 3 V U B E YB F YC YL YM A s C uk R M g;exact Zfh 5 V K U B E YB F D n f s o A R g M;exact Zcb 20 YF l D P V K U B E YB F n f s Q A S;exact Zcb 20 YF l D P V K U B E YB F n f s Q A S;exact Zcb 20 YF l D P V K U B E YB F n f s Q A S;exact Zcb 22 YF YK l D P V K U B YB F s Q n f C A
  obtain M|M:=ubS h.q.hp (by decide) (5);exact Zcb 24 YF YK YC l D P s V E U YB B F n f A C;exact Zkx 21 D YC V E U YB B F YL n M s uv un A S;obtain f|⟨f,l⟩|f:=h.noGPay;obtain ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩:=h.ucJ;exact Zfh 7 kz D P m ue V K U B E YA F M S un A;obtain g|g:=step53 k (-1);exact Zfh 2 V YC U B E YA h.q.hs F n M A R s kz g C;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zfh 8 kz D P m V K U B E YA F n A S C un
  exact ZoP 11 O N ya D P m V K U B E YA F n A S C un;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 23 x d j D P V K U B YA F s Q n M C A;exact Zcb 25 x d YC j D P s V E U YA B F n M A C;exact Zfh 7 kz D P m ue V K U B E YA F f S un A;obtain ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩:=h.ucJ;exact Zfh 7 kz D P m ue V K U B E YA F M S un A;obtain g|g:=step53 i (0)
  exact Zkx 24 YC D P m V U B E YA F n A K YL C un;exact Zkx 22 D YC h.q.hs V E U YA B F s o n M A R g;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 21 x j D P V K U B E YA F n M s Q A S;exact Zcb 23 x d j D P V K U B YA F s Q n M C A;exact Zcb 25 x d YC j D P s V E U YA B F n M A C;obtain ⟨YG,W⟩|⟨YG,W,YH⟩:=uhz (mix) D (by decide);obtain f|⟨f,l⟩|f:=h.noGPay;exact Zae 8 G D f az YC hz.hw YL o C;obtain M|⟨M,j⟩:=h.cash67;exact yk 6 f M
  exact ZoP 6 l j J av yn ya K F B I W D P S R A G C;obtain M|⟨M,j⟩:=h.cash67;obtain ⟨g,YD⟩|⟨g,YD⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩|⟨g,YD,YJ,YE⟩:=h.ucJ;exact yk 8 M g;exact Zcb 18 D f YD J K O m s C F W B I Q n un A;obtain N|N|N|N|⟨N,YI⟩|N|N|N:=h.ucM;exact yk 8 M N;exact gk 0 YD N;exact Zky 20 J K F YE B P G W I n M D YJ N A C R;exact Zky 15 J K F N B W I O D P R n M s A G C;exact Zky 14 J K F N B W I D P O o m C R n A un;exact Zky 13 J K F N B W I n M D YJ P o R A G C
  exact Zky 4 J N K F W B I D P G O n M o C R A;exact Zky 6 J N K F W B I O D P G n M o R A C;obtain N|N|N|⟨N,YI⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 YD N;exact Zky 17 J K F N B W I O D P R n M s A G C;exact Zky 16 J K F YI B W I O n M D P s G A C R;exact Zky 24 YE N J K F B W I D P s G n M C A R;exact Zky 5 J N K F W B I O D n M P s G C R A;exact Zky 7 J N K F W B I O D n M P s G R A C;exact Zky 19 J K F YE B W I D YJ P s G n M R A C;obtain N|N|N|⟨N,YI⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 YD N
  exact Zky 17 J K F N B W I O D P R n M s A G C;exact Zky 2 P K YI O D hz.hw s m J F B W I G n A un;exact Zky 0 P YE N K D hz.hw s m J F B W I n G A un;exact Zcb 26 P N K O D hz.hw s m J F W B I G n un A;exact Zcb 27 P N K O D hz.hw s m J F W B I G n un A;obtain N|N|N|⟨N,YI⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 YD N;exact Zky 18 J K F N B W O D P m n M I s A G C;exact Zky 2 P K YI O D hz.hw s m J F B W I G n A un;exact Zky 1 P YE N K D hz.hw s m J F B W I G n un A
  exact Zcb 26 P N K O D hz.hw s m J F W B I G n un A;exact Zcb 27 P N K O D hz.hw s m J F W B I G n un A;exact ZoP 10 J K F W j B I D P m av yn ya M S A G C;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (63);exact Zky 8 J rb h.pay.floor az K F B YH I D P m um A s G C;obtain M|M:=ubS h.q.hp (by decide) (31);exact Zag 3 Q C s O f ya M;exact ZoP 8 J YC F B h.pay.floor f ya YH I n D um A P s M G C
  obtain ⟨YG,W⟩:=ugc (mix) D (by decide);obtain f|⟨f,l⟩|f:=h.noGPay;exact Zae 13 G D f az YC hz.hw YL o C;exact Zky 9 J K l h.pay.floor F W B I av m D P R A s G C;obtain ⟨M,j⟩|⟨M,j⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩|⟨M,j,x,d⟩:=h.ucJ;exact Zky 3 J j f K F B av m D P R W I A s G C;exact Zcb 19 D f j J K O m s C F W B I Q n un A;exact Zky 11 J K F d B W I O D P R n M G o A C;exact Zky 12 J K F d B W I D P O s m Q n C A un;exact Zky 10 J K F d B W I D x P s G n M R A C
  exact Zky 22 f d D J K F B W I O m s Q S n un A;exact Zky 23 f d D J K F B I W O m s Q n S A un
  obtain ⟨YG,W⟩:=ugT (mix) D (by decide);obtain f|⟨f,l⟩|f:=h.noGPay;exact Zaq 14 G D f az YC hz.hw YL o C;exact ZoP 9 J K l h.pay.floor F W B I D m P R yn ya A s G C;exact Zky 21 J K f D P m av n F W B I YM A s G C;obtain ⟨YG,W,YH⟩|⟨YG,W,YH⟩|⟨YG,W⟩:=uqo (mix) D (by decide);exact Zkx 26 uv F n D uk YN kz s W K E YH B I A S;exact Zkx 27 uv F n D uk YN kz s J K E YH B I A S;exact Zkx 25 uv F W n YG uk YN kz s J K E B I A S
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
  obtain ⟨C,J⟩|⟨C,J⟩|⟨C,J,W⟩|⟨C,J,W⟩|⟨C,J⟩:=cost
  obtain ⟨V,P⟩|⟨V,P,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zkz 25 lf h.pay.floor J P N h.bi j f F o n g uk h.q.hK K E A m;exact Zpu 6 C J P R K N F B f j M E D Q x d A I m;obtain K|K:=hf;exact Zig 23 V J R N B O F f Q o uv n I K E A m;exact Zpu 7 C J R K N F B f O j M E D Q x d A I m
  obtain ⟨V,P,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zig 21 C R N B J O F f Q o uv n I K E A m;obtain U|U:=h.far1 m more C;obtain YA|YA:=ubS h.q.hp (by decide) (70);obtain S|S:=step53 i (0);obtain l|l:=step53 e (0);exact Zan 1 M R C Q K h.q.ha S m YA l;exact ZqK 23 C R K U J F B f O j M h.bi D x d A Q m l;exact ZqK 24 C R K U J F B f O o j Q x d A n M m S;obtain S|⟨S,s⟩|⟨S,s⟩|⟨S,s⟩:=h.bucket m;exact Zkz 11 C R K j o U J h.q.hc B O F Q S n YA A I E
  exact ZqK 20 C R K U J F B O s j M E D Q x d A I S;exact ZqK 22 C R K U J F B f O j M E D Q x d A I S;exact ZqK 21 C R K U J F B O s j M E D Q x d A I S;exact ZqK 25 C R K N J F B f O j M E D Q x d A I U;obtain ⟨V,P,O⟩|⟨V,P⟩:=umh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zig 24 C W R N B O f P Q o uv n I K E A m;exact Zgq 12 C W ef K N B f j n P O D E Q A un m I;exact Zgq 11 N h.bi W h.pay.floor j f P F o V gr hw her uv n g A E
  obtain ⟨V,P⟩:=uqh (ucN mix hp) C (by decide);exact Zgq 9 N h.bi W h.pay.floor j f P F o C gr hw her uv n g A E
  obtain ⟨V,P⟩:=uqi (ucN mix hp) C (by decide);exact Zgq 7 N h.bi J h.pay.floor j f P F o C gr hw her uv n g A E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;obtain N|N:=ubS h.q.hp (by decide) (67);exact ZoT 27 Q h.so hk hs F N hX B wx1 wx3 I hL E V wx0 A U f j S;exact Zpu 0 hX K wx1 I B P V F wx0 wx3 hL hk hs J Q N A C D
  exact Zkz 27 hX K B wx1 wx3 I hL P hk hs W Q C F D wx0 A S;obtain F|F:=nu;exact Zpv 1 F hk hs wx2 K wx3 I B wx1 wx7 V U D E wx0 f j A C S;exact Zgq 3 wx2 K B wx3 wx7 I wx1 P hk hs W Q C F D wx0 A S;obtain F|F:=nu;exact Zpv 2 F hk hs wx2 K wx3 I B wx1 wx7 V U D E wx0 f j A C S;obtain N|N:=step53 k (24);exact Zgq 5 wx2 K B wx3 wx7 I wx1 P hk hs W Q C F D wx0 A S;exact Zpu 1 wx2 K wx3 I h.pay.floor V wx7 wx1 P W hk F wx0 A Q h.q.hv.2 S D N;obtain F|F:=nu
  exact Zpu 5 m xmu lmu F V n h.q.hs hs rv K wx2 I B wx5 E J A C D;exact Zig 25 wx1 K B wx2 wx5 I hs rv m n P wx0 E A C D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain O|O:=nu;exact Zpv 0 O hk hs hX K y71 w71 lmu B o hL V U D E f j A C J;obtain F|⟨F,x⟩:=uca nuq;exact Zgq 23 xmu h.so hs B y71 w71 o lmu h.b0 Q W P O F J s A D;exact Zgq 24 xmu K B P n m y71 w71 o hs F O rv Q J A C D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨F,N,V,YM⟩|⟨F,N,V⟩|⟨F,N,V⟩|⟨F,N⟩|⟨F,N,V,YM⟩|⟨F,N,V⟩|⟨F,N,V,_⟩|⟨F,N⟩:=one
  obtain ⟨YA,f,m,YE⟩:=wcn (extra) F (by decide);exact Zaa 8 C h.q.ha F B YF YH hw n hg
  obtain ⟨YA,f,m⟩:=wco (extra) F (by decide);exact Zaa 15 C h.q.ha F B YF YH hw n hg
  obtain ⟨YA,f,m⟩:=uqj (extra) F (by decide);exact Zkz 24 YF F g av la B hw s E M V m I N A hg n C
  have ineq:=ex rfl rfl J F
  obtain ⟨YA,f⟩:=uqk (extra) F (by decide);obtain U|U:=ubS h.q.hp (by decide) (57);obtain O|O:=step53 i (0);exact Zar 0 l F la B U h.q.ha n C hg O;obtain j|j:=ubS h.q.hp (by decide) (56);exact Zah 14 l F YF n B j YH h.q.ha C hg;exact Zkz 12 F YF B av g E N I M ineq K n J j A s C O;obtain ⟨O,W⟩|O|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩:=h.ueM high;obtain j|⟨j,YP⟩:=h.cash67;exact yk 6 O j;obtain YC|⟨YC,YI,YO,YK,YV⟩:=h.uCases;exact Zig 22 F YF E M N ineq I K n O A s U D J YC R
  exact Zkz 14 F YF B E N I M ineq K R O uv C n hg YO A D;obtain j|⟨j,YP⟩:=h.cash67;exact Zgq 8 E S N I M ineq K F g j A B O s U D J R;exact Zgq 6 E S M N ineq I K F av j B A O s U D J R;exact Zkz 13 F YF B E N I M ineq K s g O R n hg W A D;exact Zay 6 l F YF YD B hw YH n hg C
  obtain ⟨YA,f,m,YE⟩:=uql (extra) F (by decide);exact Zkz 15 F B la V YM I M YE av g N P s C hg A D n
  obtain ⟨YA,f,m⟩:=uqm (extra) F (by decide);obtain U|U:=ubS h.q.hp (by decide) (44);exact Zkz 16 F la s U B N V I M m K P A av un C n hg;obtain O|O:=step53 k (83);obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zkz 17 F g av B YF U s N M V m I K J A n O C;exact ZqK 27 F s YF B N M V m I K g um A n j ya hg O C;obtain j|⟨j,YP,Yj,Yf,YW,YR⟩:=h.vCases;exact ZqK 26 F B N S M V m I K g av yn ya hg A D O R j;exact Zgq 4 N S V I M m K F P A B YP YR J U s j R
  obtain ⟨YA,f,m,_⟩:=uiO (extra) F (by decide);obtain ⟨U,o⟩|⟨U,o,YJ,YG⟩|⟨U,o,YJ,YG⟩|⟨U,o,YJ,YG,YS⟩|⟨U,o,YJ,YG,YS⟩:=h.ubv high;obtain O|⟨O,W⟩:=h.cash67;exact yk 6 U O;exact Zgq 27 Q W av F B lm E S V m I N U A s D R J;obtain O|O:=ubS h.q.hp (by decide) (42);obtain j|j:=step53 p (373);exact ZbP 8 l YG O F o B j YH C J;obtain YC|YC:=step53 b (0);exact Zpu 2 E V YC I m j F N g U Q lm O l A C yn ya hg;exact Zpu 3 E S V I m j F N Q lm O l g U A C yn ya hg;obtain j|j:=step53 p (414)
  obtain ⟨YC,YI⟩|YC|⟨YC,YI,YO,YK⟩|⟨YC,YI,YO,YK⟩:=h.ueM high;exact Zar 14 l o j YI F B O un U J;obtain YN|YN:=step53 p (399);exact Zgq 22 YG E S F s B O V I m N g U A YN C YC J;exact Zgq 10 E S V I m YN F N g U A B YC s O D J R;exact Zkz 21 B o YK F YJ s E S V m I N g U A R YI J;exact Zkz 22 B o YK F YJ s E S V m I N g U A R YI J;exact Zkz 19 B F o E s O D S V I m j N g U A J R;obtain O|⟨O,W,YD,x,YL,Ym⟩:=h.vCases;exact Zpu 4 E S V YG I m F B lm o R yn ya N g U A J O;exact Zag 9 l YJ Q R W O
  exact Zgq 18 o YG F B lm E S V m I N g U A s D C J;exact Zgq 18 o YG F B lm E S V m I N g U A s D C J
  obtain ⟨YA,f⟩:=ued (extra) F (by decide);obtain ⟨U,o⟩|U:=se J F;simp only at o;obtain ⟨O,W⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x,YL⟩|⟨O,W,YD,x,YL⟩:=h.ubv high;exact Zpu 8 Q W S h.pay.floor av F s lm B E o I K yn ya f A D J;exact Zgq 0 W x F B Q E S s f o I K g O A D C J;exact Zgq 15 high.w5 W x lm F Q s E S f o I K R g O A J;exact Zgq 19 W x F B lm E S f o I K g O A s D C J;exact Zgq 19 W x F B lm E S f o I K g O A s D C J;obtain ⟨O,W⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x⟩|⟨O,W,YD,x,YL⟩|⟨O,W,YD,x,YL⟩:=h.ubv high
  exact Zgq 25 Q W h.pay.floor av U B lm E S N I f K s C D A J;exact Zgq 1 W x U B Q E S s N f I K g O A D C J;exact Zgq 16 high.w5 W x lm U Q s E S N f I K R g O A J;exact Zgq 20 W x U B lm E S N f I K g O A s D C J;exact Zgq 20 W x U B lm E S N f I K g O A s D C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YQ⟩|d:=hb2 J;exact Zgq 13 d B la E y M YB y2 K av g P s C J A D n;exact Zkz 18 d B la E y M YB y2 av g YQ P s C J A D n;obtain ⟨YA,f⟩|⟨YA,f,m,YE⟩|⟨YA,f,m,YE⟩|⟨YA,f,m,YE,YT⟩|⟨YA,f,m,YE,YT⟩:=h.ubv high;exact Zgq 26 Q f h.pay.floor av d B lm E S y YB y2 K s C D A J;exact Zgq 2 f YE d B Q E S s y y2 K YB g YA A D C J;exact Zgq 17 high.w5 f YE lm d Q s E S y y2 K YB R g YA A J;exact Zgq 21 f YE d B lm E S y y2 K YB g YA A s D C J
  exact Zgq 21 f YE d B lm E S y y2 K YB g YA A s D C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YQ,YU⟩|d:=hb3 J;exact Zgq 14 d B la E y M cm y2 K av g P s C J A D n;exact Zkz 26 av la d Q B lm YU y M cm y2 YQ g P J A D R;exact Zpu 9 Q S h.pay.floor d av s lm B E y yn ya cm y2 K P D A J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|d:=ubV hb0 (by decide) (26);exact Zkz 20 B la Q E J M av g P y y2 K YB R C n A D;exact Zkz 23 B d cm lm Q la av E y K M y2 g P R n A D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qX7 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):qsv z:=by
 have h:=pay ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ (605970) (0) ⟨by decide,by decide,by decide,zLN⟩
 dsimp only [qsv,holds,coords,qxI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
theorem xPG (z:wb9) (J:ℚ) (b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):qsv z:=by
 have h:=pay ⟨25910161,25595842,-31659010,6188390,19442301,-25630551,-4124108,0,789722,42010416,628639,3962055,-11325905,0,1056947,11968,380723⟩ (605970) (0) ⟨by decide,by decide,by decide,zLN⟩
 dsimp only [qsv,holds,coords,qxI,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qnk:JRulesB72 .e .psi 2048 ⟨26465156,25582684,-31646562,5255554,20364893,-25620308,-4500319,0,2293710,29211130,628453,4270074,-10855333,714713,965594,0,618506⟩ 23176 321863:=by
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
  obtain ⟨D,F,YM,s⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=cost
  ·have f:0<=yJ:=by clear*-lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O,YF,YD⟩|⟨YB,O,YF,YD,YL⟩:=uqn (mix) D (by omega)
   ·obtain I|⟨I,W,g,m,YS,YR⟩:=h.vCases
    ·obtain ⟨K,j⟩|⟨K,j⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩:=h.ucJ
     ·obtain YE|YE:=ubS h.modT (by omega) (0)
      ·exact ZmU 2 YD f J G Q F s B U o S uk A V C YE K
      ·exact ZmU 6 re YI D U ue J YD f G Q F s B YE A un I
     ·obtain YE|YE:=step53 i (0)
      ·exact ZmU 5 h.q.hK D U re YD f G Q F s B n K A J YH I
      ·obtain x|x:=step53 k (-1)
       ·exact ZmU 1 YD f G Q F s B YG YH YC A l C uk R YE x
       ·exact ZmU 4 YD f J G Q F s B n K l M D A R x YE
     ·exact Zgr 9 YA j D U YD f J G Q F s B n K A S V I
     ·exact Zgr 9 YA j D U YD f J G Q F s B n K A S V I
     ·exact Zgr 9 YA j D U YD f J G Q F s B n K A S V I
     ·exact Zgr 10 YA d j D U YD f J G F s B n K l V A C
     ·exact Zgr 6 YG YA d j D U J l YD f G F s B n K A C
    ·exact ZmU 3 YD f J G Q F s B YC D A o un l kz V I
   ·exact Zgr 11 YI D U o ue YL f J Q F s YD lev B V YC un A
  ·have f:-(2*H)<=yJ:=by clear*-lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O⟩|⟨YB,O,YF⟩:=uhz (mix) D (by omega)
   ·obtain ⟨I,W⟩|⟨I,W⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩:=h.ucJ
    ·obtain K|⟨K,j⟩:=h.cash67
     ·exact yk 6 I K
     ·exact ZtU 20 W j J U ue ur D hz.hw az O f F E G yn ya B I lev A
    ·exact ZdV 8 D rb W O f F E J G P l o B R N lev n I A
    ·exact ZdV 25 O f m E F D lev P U o n I J G B N M A C
    ·obtain K|K|K|⟨K,j⟩|K|K|K:=h.zero67
     ·exact yk 8 I K
     ·exact gk 0 W K
     ·exact ZdV 14 K m J D P U l o O F f E lev G B n A C un
     ·exact ZdV 9 l m j J P U D O f F E lev N G B n I A R
     ·exact ZqH 6 m K O f E F D lev J G U l B M C n I A R
     ·exact ZdV 21 O K f F E D lev U N J G B P n I M C R A
     ·exact ZdV 22 O K f F E D lev J G P B U N n I M R A C
    ·exact ZqH 7 hz.hw m J D g U l o O f E F lev G B n un A C
    ·obtain K|⟨K,j⟩|K:=h.noGPay
     ·exact Zam 11 N D K az lev YG hz.hw YH M C
     ·exact yk 8 I K
     ·obtain YE|⟨YE,YK,YQ,YP,YO,YN⟩:=h.vCases
      ·obtain x|x|x|⟨x,YJ⟩|x|x|x:=h.zero67
       ·exact yk 8 I x
       ·exact gk 0 W x
       ·exact ZdV 24 O f x E F D lev J G B P U R n I M A N C
       ·exact ZdV 20 O YJ D U l f E F lev J G B P n I M C A R
       ·exact ZqH 4 m x O f F E D lev G J B U N M n I C R A
       ·exact ZdV 21 O x f F E D lev U N J G B P n I M C R A
       ·exact ZdV 22 O x f F E D lev J G P B U N n I M R A C
      ·exact ZdV 16 lev K m D O f F E J G B YC V A o N YK YE un
    ·obtain K|K|K|⟨K,j⟩|K|K|K:=h.zero67
     ·exact yk 8 I K
     ·exact gk 0 W K
     ·exact ZdV 23 O f K E F D lev J G B P U R n I l A N C
     ·exact ZdV 20 O j D U l f E F lev J G B P n I M C A R
     ·exact ZqH 5 m K O f F E D lev G J B U N n I M R A C
     ·exact ZdV 21 O K f F E D lev U N J G B P n I M C R A
     ·exact ZdV 22 O K f F E D lev J G P B U N n I M R A C
   ·obtain I|⟨I,W⟩|I:=h.noGPay
    ·exact Zam 11 N D I az lev YG hz.hw YH M C
    ·exact ZdV 12 U W h.pay.floor J av o D l hz.hw YF f F E O lev B C R A
    ·exact ZtU 21 U I J D hz.hw o l YF f F E O lev av yn ya B C YC A
  ·have f:-(4*H)<=yJ:=by clear*-lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O⟩:=ugc (mix) D (by omega)
   obtain I|⟨I,W⟩|I:=h.noGPay
   ·exact Zam 10 N D I az YG hz.hw YH lev M C
   ·exact ZdV 11 U W h.pay.floor J av o D l hz.hw O f F E G B C lev R A
   ·obtain ⟨K,j⟩|⟨K,j⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩|⟨K,j,YA,d⟩:=h.ucJ
    ·exact ZdV 13 U j I J av o D l hz.hw O f C G F E R lev B A
    ·exact ZdV 7 D I j O f J P o l C F E G B S n lev A un
    ·exact ZdV 17 O f d P D U o n K E J G F lev B N M A C
    ·exact ZdV 19 O d J D U P l f E G F lev B o S C n A un
    ·exact ZdV 15 R d D YA U o O f E J G F lev B n un M A C
    ·exact ZqH 2 I d D O f J G F E lev B P o l S V n un A
    ·exact ZqH 3 I d D O f G F E lev J B P o l S V n un A
  ·have f:-(4*H)<=yJ:=by clear*-lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O⟩:=ugT (mix) D (by omega)
   exact ZdV 18 O rb h.pay.floor f E F D lev az J G B U o um A l N C
  ·have f:-(4*H)<=yJ:=by clear*-lev jet D h;have:=h.cz;omega
   obtain ⟨YB,O,YF⟩|⟨YB,O,YF⟩|⟨YB,O⟩:=uqo (mix) D (by omega)
   ·exact Zgr 7 uv F n D uk YI kz l YF f Q E J G lev B A V
   ·exact Zgr 8 uv F n D uk YI kz l YF f Q E J O lev B A V
   ·obtain ⟨I,W⟩|⟨I,W⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩|⟨I,W,g,m⟩:=h.ucJ
    ·exact ZdV 10 W O av F l kz YB uk YI f G Q E J B I lev A V
    ·exact Zgr 5 O f E J G Q F YB lev B n I A YI kz l S V
    ·exact ZdV 26 YB O h.pay.floor F g W YG l C f E G B YH n I lev A S
    ·exact ZqH 1 YB O m F g W YG f E G B YH n I l S lev A V
    ·exact ZdV 26 YB O h.pay.floor F g W YG l C f E G B YH n I lev A S
    ·exact ZdV 27 YB O m F g W YG f E G B n I l V YH A S lev
    ·exact ZqH 0 YB O m F g W YG l V f E G B YH n I lev A S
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
  have S:-(4*H)<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,R⟩|⟨B,C,R⟩|⟨B,C⟩:=cost
  obtain ⟨N,I⟩|⟨N,I,P⟩:=ulh (ucN mix hp) B (by omega);obtain J|J:=hf;exact Zih 7 lf I h.pay.floor C S E J V lev W h.bi Q O M l g U K D A;exact Zqt 2 B I C h.so J S F E Q V lev O W x d D M s n o A;obtain J|J:=hf;exact ZmV 2 N C h.so P S F E Q O s j U f K J D A V lev;exact Zqt 1 B C h.so J P S F E Q V lev O W x d D M s n o A
  obtain ⟨N,I,P⟩:=uet (ucN mix hp) B (by omega);obtain J|J:=hf;exact ZmV 1 B h.so P S F C E Q O s j U f K J D A V lev;exact ZhS 21 B h.so J P S C E V lev F Q O W x d D M s n o A;obtain ⟨N,I,P⟩|⟨N,I⟩:=umh (ucN mix hp) B (by omega);exact ZmV 4 B R ef P S Q F I j f U her gr m lev O s A D;exact Zih 13 I S E h.bi Q h.pay.floor W R m N gr hw her lev j f A U K D
  obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by omega);exact Zih 12 I S E h.bi Q h.pay.floor W R m B j f gr hw her lev A U K D
  obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by omega);exact Zih 11 I S E h.bi Q h.pay.floor W C m B j f gr hw her lev A U K D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega);obtain F|F:=nu;linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,lmu,wx0,wx1,wx3,lev,N,F];exact Zih 14 wx3 N B P hs wx1 O hL J W V n o h.q.hv.2 F E wx0 A S lev;obtain F|F:=nu
  linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,wx0,wx1,wx3,wx7,lev,N,F];exact Zih 15 wx7 N B P hs n o V wx3 F E O wx1 J W C wx0 S lev A;obtain F|F:=nu;linarith only[lev,A,J,K,E,Q,W,P,O,B,C,f,j,m,S,hs,lmu,wx0,wx3,wx7,lev,N,F];exact Zih 16 wx7 N B P hs wx3 O lmu J W F wx0 S lev V n o h.q.hv.2 E A;obtain F|F:=nu;exact Zqt 3 wx5 N B wx2 h.q.hs lmu F hs f rv h.q.hr h.bi O J V C K I lev A E;exact ZmV 3 lev wx5 N wx2 wx0 I B h.bi O hs x rv s V J K C A E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,eSpec] at N;obtain U|U:=nu;linarith only[lev,A,K,E,Q,h.q.hs,W,P,O,B,C,f,j,m,d,hs,lmu,I,y71,w71,lev,N,U];exact Zih 6 P w71 y71 hs lmu V x s n U rv N d I lev h.bi B O A E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YE⟩|⟨I,YE⟩|⟨I,YE⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,J,R,YH⟩|⟨C,J,R⟩|⟨C,J,R⟩|⟨C,J⟩|⟨C,J,R,YH⟩|⟨C,J,R⟩|⟨C,J,R,_⟩|⟨C,J⟩:=one
   ·have U:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n,YJ⟩:=wcn (extra) C (by omega)
    exact Zay 1 lev h.q.ha C B hg l hw YA YG D
   ·have U:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n⟩:=wco (extra) C (by omega)
    exact Zay 2 lev h.q.ha B hg C l hw YA YG D
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n⟩:=uqj (extra) C (by omega)
    exact ZhS 25 hw g l C B n U Q R O J hg lev E M av YA yn ya A D
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W⟩:=uqk (extra) C (by omega)
    exact ZhS 19 C lev l B W U J K hg Q O E av D F f M YA yn ya A
   ·have U:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n,YJ⟩:=uql (extra) C (by omega)
    exact ZhS 20 C lev l B YJ U YH hg Q O J E av D F f M YA yn ya A
   ·have U:0<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n⟩:=uqm (extra) C (by omega)
    obtain S|S:=ubS h.q.hp (by omega) (716)
    ·exact Zqt 0 n U Q R K O E l C B S x M av D YA hg lev A yn ya
    ·obtain N|N:=step53 k (1331)
     ·exact Zih 4 C ut av B l g S n U Q R K O E I lev A YA D N
     ·exact ZhS 26 lev C l B K hg n U Q R O E av D F f M YA yn ya A
   ·have U:-(2*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W,n,_⟩:=uiO (extra) C (by omega)
    obtain ⟨S,j⟩|⟨S,j,YF,d⟩|⟨S,j,YF,d⟩|⟨S,j,YF,d,YK⟩|⟨S,j,YF,d,YK⟩:=h.ubv high
    ·obtain N|⟨N,YC⟩:=h.cash67
     ·exact yk 6 S N
     ·exact Zih 22 P YC av C B lm n U m O J R S I lev E g F A f
    ·obtain N|N:=ubS h.q.hp (by omega) (682)
     ·obtain V|V:=step53 p (6773)
      ·exact Zug 1 x d N C j B V I lev YG D
      ·exact Zqt 4 YF m C P B N n U O J R V E ut S hg lev A yn ya D
     ·obtain V|V:=step53 k (1707)
      ·exact Zih 5 B YF d j C g N n U R I m O J E ut S A f V
      ·exact Zih 10 lev g d m j B P C n U R I V O J E ut S A D
    ·obtain N|⟨N,YC,YO,YN,YM,YL⟩:=h.vCases
     ·exact ZhS 27 n U d R C B lm I lev m O J E yn ya ut S j x A N
     ·exact Zag 9 x YF P f YC N
    ·exact Zih 19 j d C B lm n U m O J R I lev E ut S g F A D
    ·exact Zih 19 j d C B lm n U m O J R I lev E ut S g F A D
   ·have U:-(4*H)<=yJ:=by clear*-lev jm C;omega
    obtain ⟨YD,W⟩:=ued (extra) C (by omega)
    obtain ⟨S,j⟩|S:=se I C
    ·simp only at j
     obtain N|⟨N,YC⟩:=h.cash67
     ·obtain ⟨V,s⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o,YI⟩|⟨V,s,YB,o,YI⟩:=h.ubv high
      ·exact yk 8 N V
      ·exact Zih 8 s YB o C B P g m W U j K I lev O E ut N A D
      ·exact Zih 17 high.w5 lm o B C P m g W U j K I lev O E ut N x A
      ·exact Zih 20 s o C B lm W U K m O j E ut N I lev g F A D
      ·exact Zih 20 s o C B lm W U K m O j E ut N I lev g F A D
     ·exact Zih 23 P YC av C B lm W U K m O j N E g F I lev A f
    ·obtain N|⟨N,YC⟩:=h.cash67
     ·obtain ⟨V,s⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o⟩|⟨V,s,YB,o,YI⟩|⟨V,s,YB,o,YI⟩:=h.ubv high
      ·exact yk 8 N V
      ·exact Zih 9 s o S B P g m YG W U J K O I lev E ut N A D
      ·exact Zih 18 high.w5 lm o B S P m g W U J K O E I lev ut N x A
      ·exact Zih 21 s o S B lm W U K m O J E ut N g F I lev A D
      ·exact Zih 21 s o S B lm W U K m O J E ut N g F I lev A D
     ·exact Zih 24 P YC av S B lm W U K m O J N E g F I lev A f
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   exact ZhS 23 B l P y2 av yn ya U Q y K O YA YE I lev F M f A D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   exact ZhS 24 B l P y2 av yn ya U Q y K O YA cm I lev F M f A D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   exact ZhS 22 B l P y2 av yn ya I U Q y K O YA YE F M lev f A D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qi5 (z:wb9) (J:ℚ) (b:J+8192<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jg6 z:=by
 have h:=pay ⟨26465156,25582684,-31646562,5255554,20364893,-25620308,-4500319,0,2293710,29211130,628453,4270074,-10855333,714713,965594,0,618506⟩ (23176) (321863) ⟨by decide,by decide,by decide,qnk⟩
 dsimp only [jg6,holds,coords,qvu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1287452:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zQp:MixRules62 .psi 256 ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,1214907,4432790,0,0⟩ 0:=by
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
  obtain ⟨C,K,l,g⟩|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩:=cost
  obtain ⟨R,P,V,n⟩|⟨R,P,V,n,YI⟩:=uqn (mix) C (by decide);obtain J|⟨J,m,YH,YG,YF,YE⟩:=h.vCases;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqL 15 h.q.hs C N Q K ue D B M G A h.q.hr J;obtain j|j:=ubS h.q.hp (by decide) (0);exact ZqL 17 M S h.so C O j F Q K D A N U J;exact ZqL 4 h.b0 h.so C Q ut K D F G A U j B J;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqL 16 N Q K D M A C o G O B J W;exact Zac 3 U N m;exact ZqL 5 h.b0 h.so C n K D A F U O B E W G
  obtain ⟨R,P⟩|⟨R,P,V⟩:=uhz (mix) C (by decide);obtain J|⟨J,m⟩|J:=h.noGPay;exact Zae 9 B C J d h.so hz.hw h.b0 E h.q.hv.1;exact ZqL 7 Q I C F S O W D M J E G U B;obtain N|⟨N,x,YD,YC,YB,YA⟩:=h.vCases;exact ZqL 3 C M F S ur O Q I h.q.hr D A U B N;exact ZqL 6 Q I C D M A S G U x O N B W;exact ZqL 13 P I C F S O W D M A E G U B
  obtain ⟨R,P⟩:=ugc (mix) C (by decide);obtain J|⟨J,m⟩|J:=h.noGPay;exact Zae 14 B C J d h.so hz.hw h.b0 E h.q.hv.1;exact ZqL 9 Q I C F S O W D M J E G U B;exact ZqL 8 Q I C F S O W D M A E G U B
  obtain ⟨R,P⟩:=ugT (mix) C (by decide);exact ZqL 12 Q I C F S O W D M A E G U B;obtain ⟨R,P,V⟩|⟨R,P,V⟩|⟨R,P⟩:=uqo (mix) C (by decide);exact ZqL 10 Q I s F C f D B M A o E G U;exact ZqL 14 P I s F C f D B M A o E G U;exact ZqL 11 Q I s F R f D B M A o E G U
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
  obtain ⟨B,K⟩|⟨B,K⟩|⟨B,K,U⟩|⟨B,K,U⟩|⟨B,K⟩:=cost
  obtain ⟨E,I⟩|⟨E,I,S⟩:=ulh (ucN mix hp) B (by decide);obtain R|R:=hf;exact ZqM 21 h.b0 h.so B Q F V P A C N R O J M D;exact ZqN 3 B h.so R Q F j P h.q.ha h.b0 A N O D M J;exact ZqM 22 h.b0 h.so B Q F V P A C N gr M O J D
  obtain ⟨E,I,S⟩:=uet (ucN mix hp) B (by decide);exact ZqM 19 h.b0 h.so B Q F V P A C N gr M O J D;obtain ⟨E,I,S⟩|⟨E,I⟩:=umh (ucN mix hp) B (by decide);exact ZqM 20 h.b0 h.so E Q V I P A C N gr M O J D;exact ZqN 0 M P Q F E W C hw her O f h.bi A N D
  obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide);exact ZqN 1 M P Q F B W C hw her O f h.bi A N D
  obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide);exact ZqN 2 M P Q F B W C hw her O f h.bi A N D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain D|D:=h.step P
  specialize eqn D;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 D;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact ZqO 27 C I hs J W hL E wx0 h.q.ha O K S A N P B;exact ZqO 24 J U hL I E hs F C wx0 A N O B P K S;obtain C|C:=nu;exact ZhM 0 C I hs J W wx1 E wx0 h.q.ha O K S A N P B
  exact ZqO 25 J U wx1 I E hs F C wx0 A N O B P K S;obtain C|C:=nu;exact ZhM 1 C I hs J W wx1 E wx0 h.q.ha O K S A N P B;exact ZqO 26 J U wx1 I E hs F C wx0 A N O B P K S;exact ZqM 26 J wx0 I E hs D A F V N O B j K S
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain Q|Q:=nu;exact ZqO 22 J V lmu Q I K F f hs h.q.hr A N D O B h.q.hi;exact ZqO 23 J V lmu Q I K f hs D F h.q.hr A N O B h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,x⟩|⟨K,x⟩|⟨K,x⟩:=h.bucket n
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY K;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,I,m,YG⟩|⟨B,I,m⟩|⟨B,I,m⟩|⟨B,I⟩|⟨B,I,m,YG⟩|⟨B,I,m⟩|⟨B,I,m,_⟩|⟨B,I⟩:=one
  obtain ⟨s,o,YA,YI⟩:=wcn (extra) B (by decide);exact Zaa 9 O W B A S h.q.hv.2 hw j n
  obtain ⟨s,o,YA⟩:=wco (extra) B (by decide);exact Zaa 16 O W B A S h.q.hv.2 hw j n
  obtain ⟨s,o,YA⟩:=uqj (extra) B (by decide);exact ZqM 15 A f S B hw J g I D C V W j n O
  obtain ⟨s,o⟩:=uqk (extra) B (by decide);exact ZqM 8 B S A J N g D W j C V f F n E
  obtain ⟨s,o,YA,YI⟩:=uql (extra) B (by decide);obtain P|⟨P,R,d,YB,YF,YH⟩:=h.vCases;obtain M|M:=ubS h.q.hp (by decide) (102);exact ZqM 11 B S f A M J g I D C V j O W n;exact ZqM 10 B S A J ut I j D C F V n M P E;exact ZqM 9 B S A J I YH D j C V R n f P F
  obtain ⟨s,o,YA⟩:=uqm (extra) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (89);exact ZqM 13 B S f A P J N g D C V j O W n;obtain ⟨M,l⟩|M|⟨M,l,YD,YE⟩|⟨M,l,YD,YE⟩:=h.ueM high;exact ZqM 14 B g S A J N j D M V n P f F E;exact ZqM 24 J N ut B D U C V A M f P E K F;exact ZqM 12 B S A J N D j f F ut un V l E n;exact ZqM 16 A YD B S J N D ut U un V h.q.he.2 O j n
  obtain ⟨s,o,YA,_⟩:=uiO (extra) B (by decide);obtain ⟨P,R⟩|⟨P,R,d,YB⟩|⟨P,R,d,YB⟩|⟨P,R,d,YB,YF⟩|⟨P,R,d,YB,YF⟩:=h.ubv high;exact ZqN 5 Q g B A lm J I D f E U V K P F;obtain M|M:=ubS h.q.hp (by decide) (85);exact ZqM 18 f B U Q A M J I D W ut un V n O;exact ZqM 17 A d B R M f J I D U ut un V K F;obtain M|⟨M,l,YD,YE,YK,YJ⟩:=h.vCases;obtain YC|YC:=ubS h.q.hp (by decide) (85);exact ZqM 27 R B U A lm YC J I D ut un V W n M;exact ZqM 25 J I B D U ut V A high.w5 YC un K R F M;exact Zag 9 h.q.he.2 d Q F l M
  exact ZqN 4 R B A lm J I D f E U ut V K un F;obtain M|M:=ubS h.q.hp (by decide) (85);exact Zak 24 O A R lm M f h.q.hv.2 n;exact ZqM 23 J B A lm M f E I D U ut K un V F
  obtain ⟨s,o⟩:=ued (extra) B (by decide);obtain ⟨P,R⟩|P:=se K B;simp only at R;exact ZqN 9 Q g B A lm J N D f E U C V K F;exact ZqN 10 Q g P A lm J N D f E U C V K F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZqN 7 Q g S A lm J N U x K C V f E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZqN 8 Q g S A lm J N U cm K C V f E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZqN 6 Q g S A lm J N cm U x C V f E F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xRO (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):xHJ z:=by
 have h:=pay ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,1214907,4432790,0,0⟩ (0) ⟨by decide,by decide,by decide,zQp⟩
 dsimp only [xHJ,holds,coords,xGT,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYY:uAos .skip 2048 ⟨58245905,38129746,-130779626,36291321,38457813,-36619748,-20902595,0,25552281,57540111,0,10995244,-22515688,5495295,3568218,0,0⟩ 0 2747646:=by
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
  obtain ⟨A,D,g,d⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩:=cost
  ·have N:0<=yJ+2*z:=by clear*-lev jet A h;have:=h.cz;omega
   obtain E|⟨E,s,YD,YC,YB,YA⟩:=h.vCases
   ·obtain ⟨O,I⟩|⟨O,I⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩|⟨O,I,M,U⟩:=h.ucJ
    ·exact ZfQ 18 j h.q.hs G C Q A N R D O f B S
    ·obtain o|o:=ubS h.q.hp (by omega) (0)
     ·exact ZfQ 16 j h.q.hr G C Q A N l V S D B E
     ·exact ZfQ 19 J j G C Q A N o V S D B E
    ·exact Zcc 12 Q C M N I A K G W D V S B E
    ·exact Zcc 12 Q C M N I A K G W D V S B E
    ·exact Zcc 12 Q C M N I A K G W D V S B E
    ·exact Zcc 12 Q C M N I A K G W D V S B E
    ·exact Zcc 12 Q C M N I A K G W D V S B E
   ·exact ZfQ 17 j C N G A R W x D F B S E
  ·have N:-(2*H)<=yJ:=by clear*-lev jet A h;have:=h.cz;omega
   obtain E|⟨E,s⟩|E:=h.noGPay
   ·exact Zan 27 lev J E az A Q hz.hw h.b0 P f
   ·exact Zcc 16 hz.hw A G K P R m N lev C E B J S
   ·exact Zcc 15 hz.hw A G K P R m N lev C F B J S
  ·have N:-(2*H)<=yJ:=by clear*-lev jet A h;have:=h.cz;omega
   exact Zcc 14 m N C A lev R K h.q.hr F B J G P f
  ·have N:-(2*H)<=yJ:=by clear*-lev jet A h;have:=h.cz;omega
   exact Zcc 17 hz.hw A G K P R m N C F lev B J S
  ·have N:-(2*H)<=yJ:=by clear*-lev jet A h;have:=h.cz;omega
   obtain E|E:=ubS h.q.hp (by omega) (255)
   ·exact ZaB 6 lev A n W E f
   ·exact Zcc 13 j Q m N A E n x W G V F C B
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
  have J:-(2*H)<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain I|I:=hf;exact ZmC 20 B h.so h.bi O K h.q.hv.2 I F J E Q A P lev D;exact ZhJ 21 h.q.he.1 K h.so B I W h.q.hv.1 J E Q h.b0 A S U P lev D;exact ZmC 18 B h.so h.bi R A J E K her gr N lev Q D F;exact ZmC 23 ef B h.so K her E J N lev D h.bi R A Q F;exact ZmC 21 N D E J Q A B hw her lev h.bi O K h.q.hv.2 F;exact ZmC 22 N D E J Q A B h.bi hw her lev K F O V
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 E;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,O⟩,I⟩|⟨⟨B,O,R,f⟩,I⟩|⟨⟨B,O,R,f⟩,I⟩|⟨⟨B,O,R⟩,I⟩:=wms eqn lo eqn3 ud (by omega);obtain C|C:=nu;exact ZdB 17 N C J hk hs P V n lmu B I K Q lev A S U F;exact ZpB 25 hk J N W C P h.q.hi I K hL A h.q.he.2 B Q lev F;obtain C|C:=nu;exact ZdB 15 N C J hk hs P V n I K B O A Q lev S U F;exact ZpB 24 hk J N W P h.q.hv.2 C h.q.hi I K O A B Q lev F;obtain C|C:=nu;exact ZdB 16 N C J hk hs P V n lmu B I K A Q lev S U F
  exact ZpB 26 hk J N W C P h.q.hi I lmu B Q lev K A h.q.he.2 F;exact ZmC 19 lev hk J I B E N j P rv h.q.hr K A h.q.he.1 F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have I:=rest3 (by omega);norm_num[urn,urj] at I;obtain B|B:=nu;exact ZdB 18 x J N lmu B hs P j V rv I K A S U m E lev;exact Zdw 1 s hk J N lmu B P rv I m E lev K o A h.q.he.1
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
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,W⟩|⟨D,W⟩|⟨D,W⟩:=h.bucket o
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   obtain ⟨A,E,S,YA⟩|⟨A,E,S⟩|⟨A,E,S⟩|⟨A,E⟩|⟨A,E,S,YA⟩|⟨A,E,S⟩|⟨A,E,S,_⟩|⟨A,E⟩:=one
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    exact Zay 1 lev h.q.ha A C o V hw l h.q.hv.2 I
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    exact Zan 16 I h.q.ha A C o lev V h.q.hv.2 hw l
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    exact ZhJ 20 hw U V A C s I N J E o lev l B yn ya F
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    exact Zdw 4 lev M A V C Q N o U l J B F s I m
   ·have N:-(1*H)<=yJ:=by clear*-lev jm A;omega
    exact Zdw 3 M U V A C N o lev E l J B F s I m
   ·have N:(1*H)<=yJ:=by clear*-lev jm A;omega
    obtain P|P:=ubS h.q.hp (by omega) (745)
    ·exact ZhJ 22 lev M A N Q o C V U s I J l B yn ya F
    ·exact Zdw 2 M A P V C Q N o U l J B F s I m
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    obtain ⟨P,R⟩|⟨P,R,f,d⟩|⟨P,R,f,d⟩|⟨P,R,f,d,YC⟩|⟨P,R,f,d,YC⟩:=h.ubv high
    ·exact Zdw 6 lev high.w5 n A C K uv U N D J E P j O F
    ·exact Zdw 5 lev M C A R K U N D J g m E j O F
    ·obtain x|⟨x,YB,YG,YF,YE,YD⟩:=h.vCases
     ·exact ZhJ 23 lev N A C n D R j O E J g m yn ya F x
     ·exact Zag 9 h.q.he.2 f K O YB x
    ·exact Zdw 7 lev R f A C n N D U J g m E j F O
    ·exact Zdw 7 lev R f A C n N D U J g m E j F O
   ·have N:-(2*H)<=yJ:=by clear*-lev jm A;omega
    obtain ⟨P,R⟩|P:=se D A
    ·simp only at R
     exact Zdw 8 high.w5 n C A K U g B N Q D lev J j O F
    ·exact Zdw 9 high.w5 n C P K U g B N Q J D lev j O F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   exact Zdw 0 C la V K n s U Q N J O B m W D lev
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   exact ZhJ 19 C V K j N Q J s yn ya U M B I cm D lev
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   exact ZpB 27 C V j K n s U cm N Q J M B m W lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zEa (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 2048 d C E -> 0<=T0 2048 z d+C*z.mix+E*J):jv8 z:=by
 have h:=pay ⟨58245905,38129746,-130779626,36291321,38457813,-36619748,-20902595,0,25552281,57540111,0,10995244,-22515688,5495295,3568218,0,0⟩ (0) (2747646) ⟨by decide,by decide,by decide,zYY⟩
 dsimp only [jv8,holds,coords,qNP,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (2747646:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qtY:JRulesB72 .d .psi 256 ⟨35098978,25282812,-31395169,6014521,19396363,-25410744,-3801692,0,661413,25539236,625323,4066198,-11511091,136497,1105146,0,314827⟩ 707987 4624:=by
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
  obtain ⟨E,G,YJ,d⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have W:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YA,Q,YC,l⟩|⟨YA,Q,YC,l,YI⟩:=uqn (mix) E (by decide)
   ·obtain j|⟨j,YG,YR,YQ,YP,YO⟩:=h.vCases
    ·obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩:=h.ucJ
     ·obtain P|P:=ubS h.modT (by decide) (0)
      ·exact ZmI 27 W I d B S l G R o s C uk A K m P N
      ·obtain U|U:=step53 k (-1)
       ·exact ZqP 2 W I d B S l G P uk h.so YA A J ez kz U C
       ·obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact ZmI 20 o U E R ue K W I d B S l G P un A j
        ·exact ZqQ 14 O o g ya E R ue K W I d B S l G P un A j
     ·obtain P|P:=ubS h.q.hp (by decide) (0)
      ·obtain U|U:=step53 i (0)
       ·exact ZmI 24 J E R re W I d B S l G n N A K h.b0 j
       ·obtain g|g:=step53 k (-1)
        ·exact ZqP 1 W I d B S l G YB h.so YA A uk ez U C J g
        ·exact ZmI 26 W I d B S l o ez C G YB E J A K g U
      ·exact ZmI 25 W I d B S h.so R l G n N P s K A m j
     ·exact Zck 2 x V E R W I d B S l G n N A s K m j
     ·exact Zck 2 x V E R W I d B S l G n N A s K m j
     ·exact Zck 2 x V E R W I d B S l G n N A s K m j
     ·exact Zck 3 x f V E R W I d B l G ez K m n N A C
     ·exact Zck 1 h.so x f V E R ez K W I d B l G n N A C
    ·exact ZqP 0 W I d B S l G YB E A K o un ez kz m j
   ·exact ZmI 23 YD E R o ue W l d B S YI G YB K m un A
  ·have W:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YA,Q⟩|⟨YA,Q,YC⟩:=uhz (mix) E (by decide)
   ·obtain j|⟨j,YG⟩|j:=h.noGPay
    ·exact Zae 9 F E j az h.so hz.hw h.b0 M C
    ·obtain N|⟨N,V⟩:=h.cash67
     ·exact yk 6 j N
     ·exact ZqQ 5 W V av yn ya I G B D Q j E R J K m A F C
    ·obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩:=h.ucJ
     ·exact Zck 13 W I V j G B D av o E R J Q K A ez F C
     ·exact ZeV 27 E j V W I G B K O ez o C Q D s n A un
     ·obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
      ·exact yk 8 N P
      ·exact gk 0 V P
      ·exact Zck 21 W I G f B K R F Q D E x n N P A C J
      ·exact Zck 18 W I G P B Q D O E R J n N K ez A F C
      ·exact Zck 6 W YF E R F I G B Q D O n N K M C A J
      ·exact Zck 17 W I G P B Q D n N E x K R M J A F C
      ·exact Zck 7 W P I G B Q D E R F O n N K M C A J
      ·exact Zck 9 W P I G B O Q D E R F n N K M A C J
     ·obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
      ·exact yk 8 N P
      ·exact gk 0 V P
      ·exact Zck 22 W I G f B Q D n E R A K m o C J P un
      ·exact Zck 4 R P O E hz.hw o ez K W I G B Q n N D A F
      ·exact Zck 6 W YF E R F I G B Q D O n N K M C A J
      ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact ZqQ 13 f P E K R W I o n N G B Q D re U ay J A
       ·exact ZqQ 12 f P E R W I G B Q D n N U ya F K M A C
      ·exact Zck 7 W P I G B Q D E R F O n N K M C A J
      ·exact Zck 9 W P I G B O Q D E R F n N K M A C J
     ·exact Zck 20 W I G f B Q D E x R ez K M n N J A C
     ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain U|U|U|⟨U,YE⟩|U|U|U:=h.zero67
       ·exact yk 8 N U
       ·exact gk 0 V U
       ·exact ZqQ 10 f U E K R W I G B Q D P ay n N F C A J
       ·exact ZqQ 6 U YE E K R W I o n N re G B Q D P ay A J
       ·exact ZqQ 9 f U E K R W I o n N re G B Q D P ay A J
       ·exact ZqQ 11 f U E K R W I G B o re Q D n un P ay A J
       ·exact ZqQ 7 U f E K R W I o n N G B Q D re P ay A J
      ·obtain U|⟨U,YE,YN,YM,YL,YK⟩:=h.vCases
       ·obtain g|g|g|⟨g,YH⟩|g|g|g:=h.zero67
        ·exact yk 8 N g
        ·exact gk 0 V g
        ·exact Zck 19 W I G g B Q D O E R J n N K M A F C
        ·exact Zck 25 g YH O E R ez K W I G B Q D n N U J A
        ·exact ZqQ 8 f g E R W I G B D Q P ya n N A F K M C
        ·exact Zck 8 W g I G B Q D E R F O n N K M C A J
        ·exact Zck 10 W g I G B O Q D E R F n N K M A C J
       ·exact Zac 3 ya P YE
     ·obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67
      ·exact yk 8 N P
      ·exact gk 0 V P
      ·exact Zck 5 R P O E hz.hw o ez K W I G B Q n N D A F
      ·obtain U|U|U|U|⟨U,YE⟩|U|U|U:=h.ucM
       ·exact yk 8 N U
       ·exact gk 0 V U
       ·exact Zfi 2 f YF E K R W I o n N G B Q D re U A J
       ·exact Zck 18 W I G U B Q D O E R J n N K ez A F C
       ·exact Zck 6 W YE E R F I G B Q D O n N K M C A J
       ·exact Zfi 0 f U W I G B Q D E R F n N K M J A C
       ·exact Zck 7 W U I G B Q D E R F O n N K M C A J
       ·exact Zck 9 W U I G B O Q D E R F n N K M A C J
      ·exact Zfi 1 f P W I G B Q D E R F n N K M J A C
      ·exact Zck 8 W P I G B Q D E R F O n N K M C A J
      ·exact Zck 10 W P I G B O Q D E R F n N K M A C J
   ·exact Zck 24 W rb h.pay.floor az Q G B D E R o F YC K um A M C
  ·have W:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YA,Q⟩:=ugc (mix) E (by decide)
   obtain j|⟨j,YG⟩|j:=h.noGPay
   ·exact Zae 14 F E j az h.so hz.hw h.b0 M C
   ·exact Zck 11 W I YG h.pay.floor G B Q D av o E R J K A ez F C
   ·obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩|⟨N,V,x,f⟩:=h.ucJ
    ·exact Zck 12 W I V j G B D av o E R J Q K A ez F C
    ·exact Zck 0 E j V W I G B K O ez o C Q D s n A un
    ·exact Zck 15 W I G f B Q D O E R J n N F K M A C
    ·exact Zck 16 W I G f B E R K O ez Q D o s n C A un
    ·exact Zck 14 W I G f B Q D E x R ez K M n N J A C
    ·exact Zck 26 j f E W I G B D Q O o ez s n K m A un
    ·exact Zck 27 j f E W I G B Q D O o ez s K m n un A
  ·have W:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YA,Q⟩:=ugT (mix) E (by decide)
   exact Zck 23 W I rb h.pay.floor az G B D E R o F Q K um A M C
  ·have W:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YA,Q,YC⟩|⟨YA,Q,YC⟩|⟨YA,Q⟩:=uqo (mix) E (by decide)
   ·exact ZmI 21 uv G n E uk YD kz ez W I B S D YC K A m
   ·exact ZmI 22 uv G n E uk YD kz ez W Q B S D YC K A m
   ·obtain j|j:=ubS h.q.hp (by decide) (63)
    ·exact Zai 9 C YA YD ez j
    ·exact ZqP 3 uk G Q n YD uv kz ez j W I B S D A K m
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
  have U:-512<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨D,I⟩|⟨D,I⟩|⟨D,I,V⟩|⟨D,I,V⟩|⟨D,I⟩:=cost
  obtain ⟨f,Q⟩|⟨f,Q,P⟩:=ulh (ucN mix hp) D (by decide);obtain J|J:=hf;obtain x|⟨x,YC,YG,YF,YE,YB⟩:=h.vCases;exact ZqR 7 lf h.pay.floor I Q U K yn ya j m E d uk h.q.hK N J M x A n;exact ZkA 8 lf h.pay.floor I Q U K YC j m E C N J M h.q.hK F A n YB;exact ZqR 13 D I Q S J U R K E B j o O N C yn ya A F n;obtain J|J:=hf;exact ZqS 26 f I S U m K B j P E d N uv A M J F n;exact ZqR 14 D I S J U R K E B j P o O N C yn ya A F n
  obtain ⟨f,Q,P⟩:=uet (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZqS 19 D S U m K I B j P E uv M N J F C A n;obtain x|x:=h.far1 n more D;obtain s|s:=ubS h.q.hp (by decide) (140);exact ZqR 11 U K I B j E P S h.b0 C o D A O J yn ya s h.q.he.2 n;obtain W|⟨W,l⟩|⟨W,l⟩|⟨W,l⟩:=h.bucket n;obtain g|⟨g,YD⟩:=h.cash67;obtain YA|YA:=step53 k (115);exact ZqS 18 D S m s U K I h.q.hc B P E d g A h.b0 W YA O;exact ZqS 17 D S m s U K I YA h.q.hc B P E N d g W A F
  exact Zii 18 D S o J U K I h.q.hc B P E W m s R N g A F;exact ZqT 21 D S J U R K I E B P l o O N C yn ya A F W;exact ZqT 23 D S J U R K I E B j P o O N C yn ya A F W;exact ZqT 22 D S J U R K I E B P l o O N C yn ya A F W;exact ZqT 24 D S J U R K I E B j P o O N C yn ya A F x;obtain ⟨f,Q,P⟩|⟨f,Q⟩:=umh (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZqS 27 D V S U m K B j P Q d N uv A M J F n;exact ZkA 23 D V ef m o J U K B j P Q gr N d n A F un;exact ZkA 18 U K V h.pay.floor o j Q E d f gr hw her m uv A N M F
  obtain ⟨f,Q⟩:=uqh (ucN mix hp) D (by decide);obtain J|J:=hf;exact ZkA 13 U K V h.pay.floor o j m Q E d D uv A N hw J n M F;exact ZkA 14 U K V h.pay.floor j Q E C J o un D hw her m A N M F
  obtain ⟨f,Q⟩:=uqi (ucN mix hp) D (by decide);exact ZkA 11 U K I h.pay.floor o j Q E d D gr hw her m uv A N M F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step V
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;specialize eqn3 F;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;exact Zqz 12 J hk N Q K O wx1 I B hL wx3 n U P C wx0 x j A E V;exact Zii 25 hk N Q f O wx1 I B wx3 hL m S P J E C A wx0 V;obtain J|J:=nu;exact Zqz 13 J hk N Q K O wx3 I B wx1 wx7 n U P C wx0 x j A E V
  exact Zii 26 hk N Q f O wx3 I B wx7 wx1 m S P J E C A wx0 V;obtain J|J:=nu;exact Zqz 14 J hk N Q K O wx3 I B wx1 wx7 n U P C wx0 x j A E V;exact Zii 27 hk N Q f O wx3 I B wx7 wx1 m S P J E C A wx0 V;obtain J|J:=nu;exact ZqR 0 hk lmu J N Q K O wx2 I B wx5 C n rv F P d E A un;obtain s|⟨s,YA⟩:=uca nuq;exact ZkA 0 hk N Q f O wx2 I B wx5 wx0 m S P J E C A s F;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqS 25 hk N Q K O wx2 I B wx5 wx0 g d rv h.q.hr P A E F
  exact ZqT 27 hk N Q f O wx2 I B wx5 wx0 g d rv h.limit o j P A E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,dSpec] at Q;obtain W|W:=nu;exact Zqz 11 hs N W Q K O y71 w71 lmu B l hL n U C P E x j A F;exact ZkA 10 m hk N f y71 w71 lmu g d W rv Q O B l F P A E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,dSpec] at jm
   obtain ⟨D,S,f,YO⟩|⟨D,S,f⟩|⟨D,S,f⟩|⟨D,S⟩|⟨D,S,f,YO⟩|⟨D,S,f⟩|⟨D,S,f,_⟩|⟨D,S⟩:=one
   ·have n:512<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d,YV⟩:=wcn (extra) D (by decide)
    exact Zaa 9 C YC D B j K hw YF hg
   ·have n:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d⟩:=wco (extra) D (by decide)
    exact Zaa 16 C YC D B j K hw YF hg
   ·have n:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d⟩:=uqj (extra) D (by decide)
    obtain U|⟨U,s⟩:=h.cash67
    ·obtain M|M:=ubS h.q.hp (by decide) (127)
     ·exact Zah 9 O D j YF B M K YC C hg
     ·exact Zap 27 C ie D j K M hw YF
    ·exact ZqR 8 hw ie j D B n N f E J S d YF av U yn ya A C hg
   ·have n:1024<=yJ:=by clear*-jm D;omega
    have ineq:=ex rfl rfl I D
    obtain ⟨YA,g⟩:=uqk (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (115)
    ·obtain M|M:=step53 i (0)
     ·obtain R|R:=step53 e (0)
      ·exact Zan 3 C j D YF B YC M hg U R
      ·exact Zii 19 D B la n N S E J ineq F av C ut x Q YF hg R A
     ·obtain R|⟨R,YE⟩:=h.cash67
      ·obtain m|m:=ubS h.q.hp (by decide) (114)
       ·exact Zah 15 O D j YF B m K YC C hg
       ·exact ZqS 21 D j n N S E m ie C J ineq F ut R Q A I M
      ·obtain m|⟨m,YH,YR,YQ,Yf⟩:=h.uCases
       ·exact ZqR 9 la j D B n N ie K S E J ineq F R yn ya hg A M m
       ·exact Zay 13 O D j YF B U K YR C hg
    ·obtain M|⟨M,o⟩:=h.cash67
     ·exact ZqS 20 D j n N S E ie U P J ineq F ut M Q A I W
     ·exact Zii 20 D j av B n N S E J ineq F I ie U P Q M A W
   ·have n:512<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d,YV⟩:=uql (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (102)
    ·obtain M|M:=step53 i (0)
     ·exact ZqT 25 D la U B n N YO M E J S YV av yn ya x C YF A hg
     ·exact ZqR 10 la j D B n N YO E J YV S ut av ie C yn ya hg A M
    ·exact Zii 21 D j B av ut n N YO E J S YV ie U P Q I A W
   ·have n:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d⟩:=uqm (extra) D (by decide)
    obtain U|U:=ubS h.q.hp (by decide) (89)
    ·obtain M|M:=step53 i (0)
     ·exact Zar 7 O D la B U YC YF C hg M
     ·obtain R|R:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 O D j YF B R K YC C hg
      ·obtain m|⟨m,YH⟩:=h.cash67
       ·exact ZkA 6 j la D B n N f E J d F I R ie C ut m A M
       ·exact ZkA 7 j la D av B n N f E J F d R m ie C hg A M
    ·obtain M|⟨M,o⟩:=h.cash67
     ·obtain ⟨R,YE⟩|R|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ⟩:=h.ueM high
      ·exact yk 8 M R
      ·exact ZkA 22 n N f E J d F D B ie U P ut M A Q R I W
      ·obtain m|m:=ubS h.q.hp (by decide) (90)
       ·obtain YG|⟨YG,YK,YS,YP,Yo,Yd⟩:=h.vCases
        ·obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
         ·exact Zac 13 ay YN YE
         ·obtain Yn|Yn:=step53 i (0)
          ·exact ZqT 26 D m j B n N f E J d F YG ut M Q YF YN ya hg A
          ·exact ZqS 23 D j n N f E U ie C J d F ut M Q A I Yn
        ·exact yk 5 YE YK
       ·exact ZqS 24 D j n N f E m ie C J d F ut M Q A I W
      ·exact ZkA 2 B h.pay.floor YL D j n N f E K d F ut M A YF O C hg
     ·obtain R|⟨R,YE,YL,YJ,Ys⟩:=h.uCases
      ·exact ZqS 22 D j n N f E ie U P J d F M Q A I R W
      ·exact Zii 22 D j B n P N f E J d F Q M W uv C hg YL A
   ·have n:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g,d,_⟩:=uiO (extra) D (by decide)
    obtain U|⟨U,s,YU,YM,Yj,Yx⟩:=h.vCases
    ·obtain ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩:=h.ubv high
     ·obtain R|⟨R,YE⟩:=h.cash67
      ·exact yk 6 M R
      ·exact ZkB 4 V o YE av D B lm n N f E S d Q W A P U I
     ·obtain R|R:=ubS h.q.hp (by decide) (84)
      ·exact Zaj 7 O lm R K C YC hg
      ·obtain m|m:=ubS h.q.hp (by decide) (85)
       ·obtain YG|YG:=step53 i (0)
        ·exact ZqR 2 B l D YI m n N f E d S ut M A C Q hg yn ya YG
        ·obtain YN|YN:=step53 p (798)
         ·exact ZbP 11 O l m D o B YN K C I
         ·exact ZkA 1 B D o n N f E d YN S ut M A R ie K Q I YG
       ·exact ZkA 3 B l D o n N f E d S ut M A m P Q W U I
     ·obtain R|R:=ubS h.q.hp (by decide) (85)
      ·obtain m|m:=ubS h.q.hp (by decide) (84)
       ·exact Zaj 26 O K o lm m YC hg
       ·exact ZkA 17 n N f l E d S ut M D Q B lm o m A O I U
      ·exact ZkA 16 n N f l E B D Ym Q o R O d S ut M A I U
     ·exact ZkA 27 o l D B lm n N f E S d Q ie P ut M A C I
     ·exact ZkA 27 o l D B lm n N f E S d Q ie P ut M A C I
    ·obtain ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩:=h.ubv high
     ·exact yk 8 Yj M
     ·obtain R|R:=ubS h.q.hp (by decide) (85)
      ·exact Zch 10 O K V B s R hg U
      ·exact ZkA 15 n N f l E d S x D A Q B R ie U Yx s W I
     ·exact Zag 9 O YI V W s U
     ·exact Zad 0 ie V o s U
     ·exact Zad 0 ie V o s U
   ·have n:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YA,g⟩:=ued (extra) D (by decide)
    obtain ⟨U,s⟩|U:=se I D
    ·simp only at s
     obtain M|M:=ubS h.q.hp (by decide) (85)
     ·obtain R|R:=step53 i (0)
      ·obtain m|⟨m,YH,YR,YQ,Yf,Yg⟩:=h.vCases
       ·obtain ⟨YG,YK⟩|⟨YG,YK,YS,YP⟩|⟨YG,YK,YS,YP⟩|⟨YG,YK,YS,YP,Yo⟩|⟨YG,YK,YS,YP,Yo⟩:=h.ubv high
        ·exact ZqR 5 lm YK h.pay.floor D M B n N s E g F av A Q yn ya I R m
        ·exact ZqR 4 B YP D YS M n N s E g F ut YG A C Q hg yn ya R
        ·exact ZqR 12 n N s YP E F D B lm O g yn ya ut YG Q R A I m
        ·exact Zad 10 YC B YK lm M hg R
        ·exact Zad 10 YC B YK lm M hg R
       ·exact ZaB 11 O B V M R YH hg m
      ·obtain ⟨m,YH⟩|⟨m,YH,YR,YQ⟩|⟨m,YH,YR,YQ⟩|⟨m,YH,YR,YQ,Yf⟩|⟨m,YH,YR,YQ,Yf⟩:=h.ubv high
       ·exact ZkB 2 V YH h.pay.floor av D B lm n N s E F g Q ie K C A I
       ·exact ZqR 3 B YQ D YH n N s E F g ut m Q A O yn ya K I R
       ·exact gk 9 O YH K R
       ·exact Zak 24 C B YH lm M ie K hg
       ·exact Zak 24 C B YH lm M ie K hg
     ·obtain ⟨R,YE⟩|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ⟩|⟨R,YE,YL,YJ,Ys⟩|⟨R,YE,YL,YJ,Ys⟩:=h.ubv high
      ·exact ZkA 9 av YE h.pay.floor D uv B lm M ie n N s E F g Q W A I
      ·exact ZkA 19 YE YL YJ D B ie M n N s E g F ut R A Q W I
      ·exact ZkA 26 Ym YJ B D V K Q n N s M E g F O ut R A I
      ·exact ZkA 12 n N s E YJ D Q B lm ie C g F ut R A M P I
      ·exact ZkA 12 n N s E YJ D Q B lm ie C g F ut R A M P I
    ·obtain ⟨M,o⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l⟩|⟨M,o,YI,l,YT⟩|⟨M,o,YI,l,YT⟩:=h.ubv high
     ·exact ZkB 3 V o h.pay.floor av U B lm n N S E F g Q ie K C A I
     ·exact ZkA 20 o l U B V n N S E Q K F g O ut M A C I
     ·exact ZkA 24 Ym lm l B U V K Q n N S E F g O ut M A I
     ·exact ZkB 0 o l U B lm n N S E F g Q ie P ut M A C I
     ·exact ZkB 0 o l U B lm n N S E F g Q ie P ut M A C I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   obtain YD|⟨YD,YW⟩|YD:=hb2 I
   ·exact ZqR 15 YD j B n P N y F J YB y2 av C Q x yn ya A W I
   ·obtain YA|YA:=ubS h.q.hp (by decide) (179)
    ·exact ZqR 6 j la YD YA B n N y J YB y2 YW av yn ya x C YF A I
    ·exact Zii 23 YD j B av ut n N y J YB y2 YW ie YA P Q I A W
   ·obtain YA|⟨YA,g⟩:=h.cash67
    ·obtain ⟨U,s⟩|⟨U,s,YU,YM⟩|⟨U,s,YU,YM⟩|⟨U,s,YU,YM,Yj⟩|⟨U,s,YU,YM,Yj⟩:=h.ubv high
     ·exact yk 8 YA U
     ·obtain M|M:=step53 p (373)
      ·exact ZkA 21 s YM YD B n N y YB y2 F ut YA M A Q O K C I
      ·exact ZkA 5 lm YM s YD B V Q n N M y YB y2 F ut YA A C I
     ·exact ZkA 25 Ym lm YM B YD V K Q n N y YB F y2 O ut YA A I
     ·exact ZkB 1 s YM YD B lm n N y YB F y2 Q ie P ut YA A C I
     ·exact ZkB 1 s YM YD B lm n N y YB F y2 Q ie P ut YA A C I
    ·exact ZkB 5 V g av YD B lm n N y YB F y2 ie P YA Q A W I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   obtain YD|⟨YD,YW,Yl⟩|YD:=hb3 I
   ·exact ZqR 16 YD j B n P N y F J cm y2 av C Q x yn ya A W I
   ·exact Zii 24 YD j V lm av n N y J cm y2 YW P x un I Q A W
   ·exact ZkA 4 lm h.pay.floor ut av YD B V n N y cm F y2 ie Q K A C I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have n:=jr (by omega)
   norm_num[urn,dSpec] at n
   exact ZqR 1 B j V n P N y J I YB F y2 ut av yn ya C Q A W
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qCd (z:wb9) (J:ℚ) (b:J+512<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jtX z:=by
 have h:=pay ⟨35098978,25282812,-31395169,6014521,19396363,-25410744,-3801692,0,661413,25539236,625323,4066198,-11511091,136497,1105146,0,314827⟩ (707987) (4624) ⟨by decide,by decide,by decide,qtY⟩
 dsimp only [jtX,holds,coords,qGb,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (18496:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qdi:Rules53 .f 32 ⟨6887959,6007668,-3752825,908864,3529383,-4438107,-118189,0,1566245,4482971,141282,886407,-2600252,0,198296,0,60239⟩:=by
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
  obtain ⟨J,E,YM,d⟩|⟨J,E⟩|⟨tn71,E⟩:=cost
  obtain j|⟨j,YI⟩:=h.cash67;obtain ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩:=h.ucJ;exact yk 8 j N;obtain K|K:=step53 i (0);obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zij 26 h.q.hs J P f d R E S A B I h.b0 un;exact Zpf 23 F M ya J P f d R E S A B I h.b0 un;exact Zij 19 J YB d R E I S j A o B G K;exact ZaV 11 m U J P d R E I S j A o V Q;exact ZaV 11 m U J P d R E I S j A o V Q;exact ZaV 11 m U J P d R E I S j A o V Q;exact ZaV 12 m W U J P d E I Q S j A V B
  exact ZaV 13 m W U J P d I o E V S j A B;exact Zij 27 uk J P f re d R E I j A B Q;obtain j|⟨j,YI⟩|j:=h.noGPay;obtain ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩:=h.ucJ;obtain K|⟨K,n⟩:=h.cash67;exact yk 6 N K;exact ZaV 7 j E n I f az J P hz.hw C N G A B;exact Zba 9 J j E YB U F C R S N A o D B;obtain K|K|K|K|⟨K,n⟩|K|K|K:=h.ucM;exact yk 8 N K;exact gk 0 U K;exact ZaV 14 P j E W J I hz.hw f C K S A B un;exact Zba 12 E K J I F P O C f S N A D B;exact ZaV 21 K E n J F I P re C B S N A G
  exact ZaV 15 P E K J I m hz.hw o f C S un D A;exact ZaV 27 K E F J I P O C D S N A B G;exact Zba 5 K E F J I P O C D S N A G B;obtain K|K|K|⟨K,n⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K;exact Zcd 0 W E K J F I P f S N C A D B;exact Zba 27 W E n J P o F I C A B S N G;exact Zba 26 W K j E J I P D C S N A B G;exact Zba 3 K E F J I P o C D S N A B G;exact Zba 8 K E F J I P O C D S N A G B;exact Zba 16 E W J I m P o re G C S N A B;obtain K|K|K|⟨K,n⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K
  obtain M|M|M|M|⟨M,s⟩|M|M|M:=h.ucM;exact yk 8 N M;exact gk 0 U M;exact ZaV 24 K W E I j J C S A f re un G M;exact ZaV 16 P E M J I F hz.hw o f C S N A D;exact ZaV 20 M E s J F I P C A S f D un B;exact Zba 21 W M j E J I P C S N A D B G;exact ZaV 26 M E F J I P o C S A f D un B;exact Zba 4 M E F J I P o C S A f D un B;exact ZaV 23 K E n J P o F I C S N A B G;exact Zba 22 W K j E J I P C S N A D B G;exact Zba 2 K E F J P hz.hw I O C B S N A G;exact Zba 7 K E F J I P o C D S N A G B
  obtain K|K|K|⟨K,n⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K;exact ZaV 18 P E K J I F hz.hw O f C S N A D;obtain M|M|M|M|⟨M,s⟩|M|M|M:=h.ucM;exact yk 8 N M;exact gk 0 U M;exact ZaV 22 n E W I j J C S A f re un M G;exact ZaV 16 P E M J I F hz.hw o f C S N A D;exact ZaV 19 M E s J P o F I C S N A B G;exact Zba 24 W M E C J I P O S N A D B G;exact ZaV 27 M E F J I P O C D S N A B G;exact Zba 5 M E F J I P O C D S N A G B;exact Zba 25 W K E C J I P O S N A D B G;obtain M|M|M|M|⟨M,s⟩|M|M|M:=h.ucM
  exact yk 8 N M;exact gk 0 U M;exact ZaV 6 j K E W J I C S A f re un M G;exact Zba 12 E M J I F P O C f S N A D B;exact ZaV 19 M E s J P o F I C S N A B G;exact Zba 24 W M E C J I P O S N A D B G;exact ZaV 25 M E F J P hz.hw I O C B S N A G;exact Zba 5 M E F J I P O C D S N A G B;exact Zba 8 K E F J I P O C D S N A G B;obtain N|⟨N,U⟩:=h.cash67;exact yk 6 j N;exact ZaV 9 YI U E P ue ur az J hz.hw G C I Q A;obtain ⟨N,U⟩|⟨N,U⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩|⟨N,U,m,W⟩:=h.ucJ
  exact ZaV 10 U j E I az J f hz.hw o D C G A B;exact Zba 10 J E j U C I F o f V S A B un;obtain K|K|K|K|⟨K,n⟩|K|K|K:=h.ucM;exact yk 8 N K;exact gk 0 U K;exact ZaV 8 f E W J P hz.hw C I Q S K A B un;exact ZaV 16 P E K J I F hz.hw o f C S N A D;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpf 20 E n C J I hz.hw Q f B S M ay A G un;exact Zpf 19 n E K J I P F f C B S M ya A un;exact ZaV 15 P E K J I m hz.hw o f C S un D A;exact ZaV 27 K E F J I P O C D S N A B G
  exact Zba 5 K E F J I P O C D S N A G B;obtain K|⟨K,n⟩:=h.neg hz;obtain M|M|M|⟨M,s⟩|M|M|M:=h.zero67;exact yk 8 N M;exact gk 0 U M;exact ZaV 17 P E M J I F hz.hw o f C S N A D;exact Zba 27 W E s J P o F I C A B S N G;exact Zpf 22 W E M J P yn ya C I Q S N A B G;exact Zba 3 M E F J I P o C D S N A B G;exact Zba 8 M E F J I P O C D S N A G B;obtain M|M|M|⟨M,s⟩|M|M|M:=h.zero67;exact yk 8 N M;exact gk 0 U M;exact Zba 15 E M C J I F S A f D G un Q K;exact Zba 13 E s C f ue J I F S A Q G un K
  exact Zpf 21 E M C J f D I S A G Q un yn ya K;exact Zba 0 M E C f ue F J I S A Q G un K;exact Zba 6 M E C F f ue J I S A Q G un K;exact Zba 16 E W J I m P o re G C S N A B;obtain K|K|K|⟨K,n⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K;exact ZaV 18 P E K J I F hz.hw O f C S N A D;exact ZaV 23 K E n J P o F I C S N A B G;exact Zba 23 W K E J I P Q C D S N A B G;exact Zba 2 K E F J P hz.hw I O C B S N A G;exact Zba 7 K E F J I P o C D S N A G B;obtain K|K|K|⟨K,n⟩|K|K|K:=h.zero67;exact yk 8 N K;exact gk 0 U K
  exact ZaV 18 P E K J I F hz.hw O f C S N A D;obtain M|M|M|M|⟨M,s⟩|M|M|M:=h.ucM;exact yk 8 N M;exact gk 0 U M;exact Zba 14 E n J P D C I Q S N M A B G;exact Zba 11 E M J I F P o C G S N A D B;exact ZaV 19 M E s J P o F I C S N A B G;exact Zba 24 W M E C J I P O S N A D B G;exact ZaV 27 M E F J I P O C D S N A B G;exact Zba 5 M E F J I P O C D S N A G B;exact Zba 25 W K E C J I P O S N A D B G;obtain M|M|M|M|⟨M,s⟩|M|M|M:=h.ucM;exact yk 8 N M;exact gk 0 U M;exact Zba 1 K E C J P D I Q M S N A B G
  exact Zba 12 E M J I F P O C f S N A D B;exact ZaV 19 M E s J P o F I C S N A B G;exact Zba 24 W M E C J I P O S N A D B G;exact ZaV 25 M E F J P hz.hw I O C B S N A G;exact Zba 5 M E F J I P O C D S N A G B;exact Zba 8 K E F J I P O C D S N A G B
  have tf:4*(k-r+w)<= -32:=(by omega);obtain j|j:=ubS h.q.hp (by decide) (3);exact Zai 3 B tf YF o j;obtain N|N:=ubV hb0 (by decide) (-2);exact Zij 23 E C R N o V I S YF uk um A Q;obtain K|⟨K,n⟩:=h.cash67;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (8);obtain g|⟨g,YH,YL,YK,YJ,YE⟩:=h.vCases;obtain ⟨l,x⟩|⟨l,x⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩|⟨l,x,YA,YC⟩:=h.ucJ;exact yk 8 K l;obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zpf 18 YB x E N j C R YG ay I S K A g Q;obtain YD|YD:=step53 k (0);exact Zij 25 E C j N YB h.b0 R B S K A YD Q;exact Zij 24 E C R N j V I S K YD A g Q;exact Zba 17 tf E YA x YB C R I S K A g V Q;exact Zba 17 tf E YA x YB C R I S K A g V Q;exact Zba 17 tf E YA x YB C R I S K A g V Q;exact Zba 18 tf E YC YA x YB I C g S K A Q V;exact Zba 19 tf E YC YA x YB C h.b0 B Q S K A V;obtain l|⟨l,x⟩:=h.neg hz;exact Zij 21 E C R tf I h.pay.pole.1 A YE l o kz Q g;exact Zij 22 E C R tf I h.pay.pole.1 x l A YE o g Q
  obtain g|⟨g,YH,YL,YK,YJ,YE⟩:=h.vCases;exact Zij 20 YB E N C R j V I S K A g Q;exact Zac 9 ya M YH;obtain M|⟨M,s,YN⟩:=h.fix;exact yk 6 K M;exact Zba 20 n E av N uk R C K A j V I Q s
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
  obtain ⟨D,A⟩|⟨D,A⟩:=cost
  obtain M|M:=hf;obtain E|E:=more (by omega);exact Zik 22 h.so A E h.q.he.1 h.b0 I C S h.q.hv.1 B Q R M K F J;exact ZjL 27 D A E h.so P I C N O B h.bi F K J;obtain E|E:=more (by omega);exact Zik 23 h.so A D E h.q.he.1 C I h.b0 B S Q R h.q.hv.1 K F J;exact ZjL 27 D A E h.so P I C N O B h.bi F K J;exact ZjL 24 D h.so A I C h.bi O N P her K gr J F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=S;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step j
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,N⟩|⟨I,N,W,R⟩|⟨I,N,W,R⟩|⟨I,N,W⟩:=eqn;obtain F|F:=nu;obtain K|K:=ubS h.q.hp (by decide) (16);exact Zmo 24 N A hL B n E O h.b0 hk F I g s K h.q.he.2 V j;exact Zik 20 hk O F f n N A hL I P E m K D J C;obtain K|K:=ubS h.q.hp (by decide) (31);exact ZmW 8 hk O m N A hL x f B P E F C I j;exact ZjL 22 hk O N A hL P f x m E K D J C;obtain F|F:=nu;exact Zmo 25 F hk O D R A h.b0 N I B n g s E V j C;exact ZmW 9 hk O m R A N x f B P E F C I j
  obtain F|F:=nu;exact Zmo 26 F hk O D R A h.b0 N I B n g s E V j C;obtain K|⟨K,o⟩:=h.cash67;obtain Q|⟨Q,YE,YD,YC,YB,YA⟩:=h.vCases;exact ZmW 10 hk O D R A N P f K E F C I Q j;obtain U|U:=ubS h.q.hp (by decide) (7);exact Zag 12 h.q.he.2 I F U h.q.hv.2 Q j;exact ZjL 23 hk O R A N P B E U m Q J YA C;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain U|U:=step53 k (5);exact ZmW 18 h.b0 m O hk F R A x N K E U um I j;exact ZqU 7 R o n un N m O P hk F J K I E U C
  exact Zmo 22 hk o O R N F C K D Q s E um I h.b0 j V;obtain F|F:=nu;exact Zik 21 hk lmu F O D W A P n rv d B J E S C;obtain K|⟨K,o⟩:=h.cash67;obtain Q|Q:=step53 k (0);exact ZkC 0 h.q.hs hk D W A I P f K E rv S J C;exact ZjL 26 D W hk A I P f K Q E rv S J C;exact ZjL 25 S h.q.hs hk d rv D W A I P K E C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact Zmo 23 D y A lmu O P I hs d n V B g s l C J;obtain F|⟨F,YF⟩:=uca nuq;exact ZmW 7 hk O m y A lmu x f B P l I F J C;obtain K|K:=step53 k (0);exact ZmW 22 h.q.hs hk D y A F I f d rv S P l J C;exact ZmW 19 D y hk I f d rv S A F P l J K C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket s
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P⟩|⟨D,N⟩|⟨D,N,P,YA⟩|⟨D,N,P⟩|⟨D,N,P,_⟩|⟨D,N⟩:=one;exact Zaa 6 C YC D A j U hw m s;exact Zaa 13 C YC D A j U hw m s;exact Zik 24 hw g j D A P B N n l E m yn ya s C;obtain O|⟨O,d⟩:=h.cash67;obtain K|K:=ubS h.q.hp (by decide) (14);exact Zik 17 D la K A N M B n O E J C m yn ya s;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zik 25 N M B D R A Q ay n O E g K F I J
  exact Zik 16 D j A F N M m B C n O E s J Q ya;obtain K|K:=ubS h.q.hp (by decide) (14);exact Zik 18 D la K A N B M l yn ya J O E m C s;exact ZmW 2 D j l A N M R B C I O E K F J;obtain O|O:=ubS h.q.hp (by decide) (12);exact ZqU 5 YA B N n l la D A O V E m yn ya C s;obtain K|K:=ubS h.q.hp (by decide) (13);exact ZmW 3 D j n l A YA B N R E g O F I J;exact ZjL 20 D j YA B N R n uv g E K F I J;obtain O|⟨O,d⟩:=h.cash67;obtain K|K:=ubS h.q.hp (by decide) (11)
  obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|S:=ubS h.q.hp (by decide) (10);exact Zah 22 V D j m A S U YC C s;obtain YE|YE:=step53 e (0);exact Zam 17 C D j g m A YC s K YE;obtain YJ|YJ:=step53 i (0);obtain YI|⟨YI,YM,YT,YL,YS,YR⟩:=h.vCases;exact ZqU 1 P M B D A Q ay n O E YI R m I S YE;exact Zal 1 V D YL A K YM s;exact ZqU 2 P M B D R A Q ay n O E U I S YE YJ;exact ZqU 4 P B M j D n O E m C A K V Q ya s;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqU 3 P M B D R A S ay n O E g K F I J;exact ZjL 21 D j P M B R n O E g K F I J;exact Zik 19 D j A F P M m B C n O E s J Q ya;obtain K|K:=ubS h.modT (by decide) (0);obtain Q|Q:=ubS h.q.hp (by decide) (11);exact Zue 0 V D j m A Q U l s K O C;exact ZmW 5 D j A F P M m B E s l K J C O;obtain Q|Q:=ubS h.q.hp (by decide) (10);exact Zah 22 V D j m A Q U YC C s;obtain S|S:=ubS h.q.hp (by decide) (11)
  exact ZmW 6 D la S A P M B K E J m l C un s;exact ZmW 4 D j A l K P M B R E g S F I J;obtain O|⟨O,d,YV,YU,YP,YO⟩:=h.vCases;obtain ⟨K,f⟩|⟨K,f,x,o⟩|⟨K,f,x,o⟩|⟨K,f,x,o,YH⟩|⟨K,f,x,o,YH⟩:=h.ubv high;obtain Q|⟨Q,YN⟩:=h.cash67;exact yk 6 K Q;exact ZmW 23 W f YN l D A lm P N O R E J F I;obtain Q|Q:=ubS h.q.hp (by decide) (10);obtain S|S:=step53 p (53);exact ZbP 4 V o Q D f A S U C I;exact Zik 26 P D N S R A n K E lm s O Q V yn ya;obtain S|S:=step53 p (79);exact ZmW 15 A o D f R g Q P N S n K E O I
  exact ZmW 11 A D f P N S R n K E Q F I O J;obtain Q|Q:=ubS h.q.hp (by decide) (10);exact Zal 12 V lm f O Q YC s;obtain ⟨S,YG⟩|S|⟨S,YG,YK,YF⟩|⟨S,YG,YK,YF⟩:=h.ueM high;exact yk 8 K S;exact ZaC 11 J f x A Q I O S;exact ZmW 14 A YF D YK P N R n K E f J O YG I;exact ZmW 20 high.w5 YF R D A lm f Q P N n K E I O;exact ZmW 21 f o D A lm P N R n K E g F C I;obtain Q|Q:=ubS h.q.hp (by decide) (10);exact Zak 21 C A f lm Q g U s;exact ZmW 21 f o D A lm P N R n K E g F C I
  obtain ⟨K,f⟩|⟨K,f,x,o⟩|⟨K,f,x,o⟩|⟨K,f,x,o,YH⟩|⟨K,f,x,o,YH⟩:=h.ubv high;exact yk 8 YP K;exact ZmW 16 A o D W g P R J N d h.pay.pole.1 E I YO O;exact Zag 9 V x W J d O;exact Zad 0 g W f d O;exact Zad 0 g W f d O;obtain ⟨O,d⟩|O:=se I D;simp only at d;exact ZmW 12 A h.pay.floor n l lm D W d M g R U E I C;exact ZmW 13 A h.pay.floor n l lm O W N M g R U E I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqU 0 y B M j n l W A lm F R yn ya YB I J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YD|⟨YD,YQ,YW⟩|YD:=hb3 I;exact ZqU 6 YD j A F y B M m n l C yn ya cm J I;exact Zik 27 y B YD YQ W lm F n l yn ya cm I C R J;exact ZmW 17 h.pay.floor A YD W lm g R l n B y M cm I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqU 8 W j A F y B M l yn ya I R h.pay.pole.1 YB J C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDj (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):qP8 z:=by
 have h:=pay ⟨6887959,6007668,-3752825,908864,3529383,-4438107,-118189,0,1566245,4482971,141282,886407,-2600252,0,198296,0,60239⟩ ⟨by decide,by decide,by decide,qdi⟩
 dsimp only [qP8,holds,coords,qIg,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qh1:Rules53 .a 64 ⟨26882800,21137048,-26131350,10788974,10799362,-21588196,-4534526,0,4451977,15984771,0,217044,-7589174,1260106,661317,597925,210016⟩:=by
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
  obtain ⟨B,A,F,K⟩|⟨B,A,F,K,s⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=cost
  obtain ⟨I,P⟩|⟨I,P⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩|⟨I,P,R,W⟩:=h.ucJ;exact ZkD 6 V U m B N n J K I A F O D C;obtain o|o:=ubS h.q.hp (by decide) (0);exact ZkD 11 h.q.hs B N n K A F O f I D J M C;exact ZkD 1 h.so B N K A F O J f I D o G M;exact Zfj 14 B P R N K A F O f I D G J M C;exact Zfj 14 B P R N K A F O f I D G J M C;exact Zfj 14 B P R N K A F O f I D G J M C;exact Zfj 14 B P R N K A F O f I D G J M C;exact Zfj 14 B P R N K A F O f I D G J M C;exact ZkD 5 V U m B N n J E s A F K D C
  obtain I|⟨I,P⟩|I:=h.noGPay;exact Zfj 15 az I B N f A Q S O D J um x h.q.he.1 C;exact ZkD 4 V U B m N n J A I Q S O D C;exact ZkD 2 V U B N m J E A l Q S O D C;exact ZkD 3 V U B m N n J E F Q S A D C;exact ZkD 7 V U B m N n J E A Q S O D C;exact ZkD 10 E F Q A O B D J d j g x M G;exact ZkD 9 E F Q S A B D J d j g x M G;exact ZkD 8 E A Q S O B D J d j g x M G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,N,K,D,j,O,R,U,P,Q,f,E,W⟩:=h.basics
  have I:=h.q.hi
  have J:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  exact ZqV 7 h.pay.pole.1 A h.q.hL J h.so O E gr her M D h.q.hv.2 h.bi h.cz I;exact ZqV 6 B h.so K D N C h.q.hL J h.bi h.cz E her gr F I;exact ZqV 4 B ef K D M her gr E F C J A h.bi h.cz I;exact ZqV 8 h.pay.pole.1 A h.q.hL J h.cz E gr B hw her h.q.he.2 h.bi D h.q.hv.2 I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step R
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,E⟩|⟨C,E,J,P⟩|⟨C,E,J,P⟩|⟨C,E,J⟩:=eqn;obtain D|D:=nu;exact Zgr 22 D hk N B E hL hX h.b0 O f C F A K Q S U R;exact ZmX 24 hk N W E m D s V j hL hX O F A C R;obtain D|D:=nu;exact Zgr 23 D hk N B P E J h.b0 O f C F A K Q S U R;exact ZmX 25 hk N W P m D s V j E J O F A C R;obtain D|D:=nu;exact Zgr 24 D hk N B P E J h.b0 O f C F A K Q S U R;exact ZmX 26 hk N W P m D s V j E J O F A C R;exact ZqV 9 h.q.hs hk N n x rv B J C E m O F K I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zgr 21 B y lmu xmu C N hs d m O f A K Q S U o I;exact ZqW 11 V hk N W y lmu xmu rv C n A m O K o I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,f⟩|⟨K,f⟩|⟨K,f⟩:=h.bucket x
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,F,Q,s⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩|⟨C,F,Q,s⟩|⟨C,F,Q⟩|⟨C,F,Q,_⟩|⟨C,F⟩:=one;exact Zaa 7 M h.q.ha C A O W hw S x;exact Zaa 14 M h.q.ha C A O W hw S x;obtain E|E:=ubS h.q.hp (by decide) (31);exact Zah 7 B C O S A E W h.q.ha M x;exact Zap 25 M ie C O W E hw S;exact ZqW 1 O la C A o V h.pay.pole.1 F I J B P R M S x;obtain E|E:=ubS h.q.hp (by decide) (25);exact ZqW 2 O la C A o V h.pay.pole.1 s F Q B P R M S x
  exact ZmX 22 C V o A O S s F Q ie E h.q.he.1 P K R D;obtain E|E:=ubS h.q.hp (by decide) (21);exact Zah 23 B C O S A E W h.q.ha M x;obtain d|⟨d,YC⟩:=h.cash67;obtain YA|YA:=ubS h.q.hp (by decide) (22);exact ZmU 26 O la C E A Q I F P yn ya M V d R S x;exact ZqV 5 C O ie YA h.q.he.1 Q I g F P R V d K D;exact ZmX 23 C o A la O D Q d I B F P R M S x;obtain E|⟨E,U⟩:=h.cash67;exact ZqW 12 high.w5 C N A n Q J F P B R V E g D K;exact ZqW 8 o C uv N A n Q E J F P B R g D K;obtain ⟨E,U⟩|E:=se K C
  simp only at U;exact ZqW 9 o V uv C N A n F I J B P R g D K;exact ZqW 10 o V uv E N A n F I J B P R g D K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqW 3 O V o la N A n y I J B P D S f K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqW 4 O V o la N A n y I J B P D S cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain m|m:=ubV hb0 (by decide) (26);exact ZqW 5 O V o la N A n y I J B P K D S f;obtain ⟨E,U⟩|⟨E,U,j,l⟩|⟨E,U,j,l⟩|⟨E,U,j,l,YB⟩|⟨E,U,j,l,YB⟩:=h.ubv high;exact ZqW 6 O m o la N A n cm y E I J g P B D;exact ZqW 0 A m j la n N o cm y I J S P V E D;exact ZqW 7 O m la N A n cm y I J B S P V E D;exact ZmX 27 A m j O U n cm ie y I J P g D V E;exact ZmX 27 A m j O U n cm ie y I J P g D V E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vtx (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):jyO z:=by
 have h:=pay ⟨26882800,21137048,-26131350,10788974,10799362,-21588196,-4534526,0,4451977,15984771,0,217044,-7589174,1260106,661317,597925,210016⟩ ⟨by decide,by decide,by decide,qh1⟩
 dsimp only [jyO,holds,coords,jxR,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qbh:Rules53 .f 16 ⟨40062352,31731938,-30738390,8990096,16399027,-21379735,-4587564,0,6704861,17660939,511490,5905700,-10895206,0,789741,0,257878⟩:=by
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
  obtain ⟨G,E,YD,j⟩|⟨G,E⟩|⟨tn71,E⟩:=cost
  obtain ⟨R,f⟩|⟨R,f⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩|⟨R,f,x,l⟩:=h.ucJ;obtain M|⟨M,d,YJ⟩:=h.fix;exact yk 6 R M;exact ZcA 20 uk ue O G YA j P E A I Q R d;obtain M|M:=ubS h.q.hp (by decide) (0);exact ZcA 18 YA G O s re j P E U un A I Q;exact ZcA 17 h.so R U O kz ez M j P E A I Q;obtain M|⟨M,d⟩:=h.neg hz;exact ZaW 4 G R U f x O j P E ez A m I Q;exact ZaW 6 j l E G f av ez A I U m Q M un;exact ZaW 4 G R U f x O j P E ez A m I Q;exact ZaW 4 G R U f x O j P E ez A m I Q
  exact ZaW 15 R x U l f G O j E m I Q A B;exact ZaW 13 az R x l O G f h.so I U j E A B;obtain R|⟨R,f⟩|R:=h.noGPay;obtain M|⟨M,d⟩:=h.cash67;obtain ⟨W,V⟩|⟨W,V⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩:=h.ucJ;exact yk 8 M W;exact ZaW 7 G R E V I J ez s D B P U A un;exact ZaW 22 M U E S J G I O F D K A C B;exact ZaW 12 E S G J O s K D A I Q U B un;exact ZaW 21 M U E S G o I O ez D C K A B;obtain N|⟨N,g,YI,YH,YG,YF⟩:=h.vCases;obtain YB|⟨YB,YE⟩:=h.neg hz;obtain n|n|n|⟨n,YC⟩|n|n|n:=h.zero67
  exact yk 8 M n;exact gk 0 V n;exact ZaW 20 M U E n J G I O F D K A C B;exact ZaW 19 M U E YC J G I O hz.hw F D N A K;exact ZaW 23 M S n U E G I O Q D A C B K;exact ZaW 16 M U n E J G I O F D A C B K;exact ZaW 17 M U n E J G I O F D A C B K;exact ZaW 14 S U M R I E D P G A re K YB N;exact Zap 9 C R o G O g F N;obtain N|N|N|⟨N,g⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 V N;exact ZaW 9 E N J G I O F D s U un A C B;exact ZaW 18 M U E g J G I O F D A C B K;exact ZaW 24 M S N U E G I O F D A K C B
  exact ZaW 16 M U N E J G I O F D A C B K;exact ZaW 17 M U N E J G I O F D A C B K;exact ZaW 10 E d D G O ue av un M A I Q C B;exact ZaW 5 f P E D G I O F av s K A C B;obtain M|⟨M,d⟩:=h.cash67;obtain ⟨W,V⟩|⟨W,V⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩|⟨W,V,o,S⟩:=h.ucJ;exact yk 8 M W;exact ZaW 8 G R E V D J s ez C A I U Q un;exact ZaW 22 M U E S J G I O F D K A C B;exact ZaW 11 E S G I J O s ue Q K D A U un;exact ZaW 21 M U E S G o I O ez D C K A B;obtain N|N|N|⟨N,g⟩|N|N|N:=h.zero67;exact yk 8 M N
  exact gk 0 V N;exact ZaW 9 E N J G I O F D s U un A C B;exact ZaW 18 M U E g J G I O F D A C B K;exact ZaW 23 M S N U E G I O Q D A C B K;exact ZaW 16 M U N E J G I O F D A C B K;exact ZaW 17 M U N E J G I O F D A C B K;obtain N|N|N|⟨N,g⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 V N;exact ZaW 9 E N J G I O F D s U un A C B;exact ZaW 18 M U E g J G I O F D A C B K;exact ZaW 24 M S N U E G I O F D A K C B;exact ZaW 16 M U N E J G I O F D A C B K;exact ZaW 17 M U N E J G I O F D A C B K
  exact ZaW 10 E d D G O ue av un M A I Q C B
  have tf:4*(k-r+w)<= -16:=(by omega);obtain R|R:=ubS h.q.hp (by decide) (1);exact Zai 4 B tf YA ez R;obtain M|⟨M,d⟩:=h.neg hz;obtain W|W:=ubV hb0 (by decide) (-2);exact ZcA 19 E P D h.so I W uk U A Q h.pay.pole.1 m M;exact ZcA 21 uk W U E h.so ez R P D I M A Q;exact ZcA 22 um U E P D A R d ez m I M Q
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
  obtain ⟨D,A⟩|⟨D,A⟩:=cost
  obtain M|M:=hf;obtain C|C:=more (by omega);exact ZcY 16 h.so A C R h.q.hv.1 B I h.bi E P Q h.pay.pole.1 K M F J;exact ZkE 1 N D A C h.so O B I E h.bi K S F J;obtain C|C:=more (by omega);exact ZcY 17 h.so A D C h.bi B I E R h.q.hv.1 h.pay.pole.1 P Q K F J;exact ZkE 1 N D A C h.so O B I E h.bi K S F J;exact ZkE 2 N ef h.so O A B I h.bi K gr her U S F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨J,Q⟩|⟨J,Q,U,S⟩|⟨J,Q,U,S⟩|⟨J,Q,U⟩:=eqn;obtain F|F:=nu;exact ZpS 14 hs F N Q A hL C s f K J E D m n W B;exact ZmY 3 g V N hs Q A hL C K E F J R B W;obtain F|F:=nu;exact ZpS 15 hs F N S A Q C s f K J E D m n W B;exact ZmY 4 g V N hs S A Q C K E F J R B W;obtain F|F:=nu;exact ZpS 16 hs F N S A Q C s f K J E D m n W B;obtain P|⟨P,x,YN,YM,YL,YD⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (3);exact ZmY 7 um hk N V S A Q K E F O C J P W
  exact ZkE 5 um V N hs S A Q K E I O h.q.he.1 P B;obtain O|O:=ubS h.q.hp (by decide) (3);exact Zag 11 C J F O R P W;exact Zki 26 N hs O ie R S A Q K E D I YD B;obtain F|F:=nu;exact ZpS 12 hk lmu F N U A l ie s K un m n I E D B;obtain P|⟨P,x⟩:=uca nuq;exact ZmY 5 g V N hs U A J C K E F P I R B;obtain O|⟨O,YC⟩:=h.cash67;obtain j|⟨j,YH,YG,YF,YE,YA⟩:=h.vCases;exact ZkE 4 h.q.hs hs U A J l V un E h.q.hr K I B j;exact Zki 27 N hs U A J C K E D I rv j YA B;exact ZkE 3 ur N hs l rv U A J h.q.he.1 K E I O B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain J|J:=nu;exact ZpS 13 y A lmu J N hs l C s f K D m n o B I;obtain F|⟨F,d⟩:=uca nuq;exact ZmY 2 g V N hs y A lmu C K o J F I R B;obtain P|⟨P,x⟩:=h.cash67;obtain O|⟨O,YC,YK,YJ,YI,YB⟩:=h.vCases;exact ZmY 11 P V h.q.hs hs y A J F re o I h.q.hr K B O;exact ZpT 19 hk N y A F d C K o I D rv O YB B;exact ZpT 26 N hs y re ur rv J A F d K o I P B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,M,O,YD⟩|⟨D,M,O⟩|⟨D,M,O⟩|⟨D,M⟩|⟨D,M,O,YD⟩|⟨D,M,O⟩|⟨D,M,O,_⟩|⟨D,M⟩:=one;exact Zaa 5 C s D A W m hw n hg;exact Zaa 12 C s D A W m hw n hg;exact ZcY 20 hw la W D A O B M av yn ya E n R C hg;obtain P|P:=ubS h.q.hp (by decide) (7);obtain K|⟨K,d⟩:=h.cash67;obtain S|S:=ubS h.q.hp (by decide) (6);exact Zah 12 J D W n A S m s C hg;obtain V|⟨V,YE,YG,YF,YU,YT⟩:=h.vCases;obtain j|j:=step53 e (0);exact Zam 14 C D W ie n A s hg P j
  exact ZpT 15 D K x la A M B N hg V E n S j F;exact Zai 21 J D YF A P YE hg;exact ZcY 9 D la P A av yn ya M B N F E C n K hg;exact ZkE 0 uv D W x ie P J M B N Q E I F;obtain P|⟨P,f,YB,o,YK,YS⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (6);exact ZcY 19 av D x la K A YD B M yn ya E F C n hg;exact ZpT 27 av D A W x YD B M Q E I K YC P F;exact ZpT 16 D W A YD Q B M P E J R hg f YS F;obtain P|P:=ubS h.q.hp (by decide) (5);obtain K|K:=step53 i (0);exact Zar 5 J D la A P s n C hg K
  obtain S|S:=ubS h.q.hp (by decide) (4);exact Zaj 5 J lm S m C s hg;exact ZpT 25 W av la D A x O B N S ie C E I K;obtain K|⟨K,d⟩:=h.cash67;obtain S|⟨S,YI,YH,YO,YN,YM⟩:=h.vCases;obtain ⟨V,YE⟩|V|⟨V,YE,YG,YF⟩|⟨V,YE,YG,YF⟩:=h.ueM high;exact yk 8 K V;exact ZmY 10 K x O B N D E Q A V F S P YC I;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay j YE;obtain YA|YA:=step53 e (0);exact ZcY 10 D K x W A O N C Q B E YA j ya hg F;exact Zki 25 D K W x O B N Q E I P S YA F
  exact ZpT 20 A D K x W YG P I Q O B N S E F;exact ZmY 6 O B N D E Q R A P ie S YI YM F I;obtain S|⟨S,YI,YH,YO,YN⟩:=h.uCases;exact ZpT 18 D d A W ie P O B N Q E K I S F;exact ZpT 17 D W A O N Q B E J K uv C hg YH F;obtain ⟨P,f⟩|⟨P,f,YB,o⟩|⟨P,f,YB,o⟩|⟨P,f,YB,o,YK⟩|⟨P,f,YB,o,YK⟩:=h.ubv high;obtain K|⟨K,d⟩:=h.cash67;exact yk 6 P K;exact ZmY 8 U d D A lm av uv ie O M P E Q F I;obtain K|⟨K,d,YR,YQ,YP,YJ⟩:=h.vCases;obtain S|S:=ubS h.q.hp (by decide) (4);exact Zaj 5 J lm S m C s hg
  obtain V|V:=step53 i (0);obtain j|j:=ubS h.q.hp (by decide) (5);obtain YA|YA:=step53 p (34);exact Zaq 20 C o YA D YB j s V;exact ZcY 12 A P x D YB j O YA M E C Q hg yn ya V;exact ZpT 23 A P x o D f O M j YC E Q n K I;exact ZpT 22 A P x D f O B M E Q S ie m I V;exact ZpT 21 A o D U O M J E Q F R d YJ I K;obtain K|⟨K,d,YR,YQ,YP,YJ⟩:=h.vCases;obtain S|S:=ubS h.q.hp (by decide) (5);obtain V|V:=step53 i (0);obtain j|j:=step53 k (13);exact Zae 3 A U S f lm D I V j
  exact ZcY 13 A P o D x O yn ya M E I J Q n j K;exact gk 8 J f K V;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZcY 23 P x O o M E Q D A V ay S f F K I;exact ZcY 22 high.w5 P x D A O B M f E Q V ya F I K;exact Zag 9 J YB U F d K;exact ZmY 12 P f x o D A lm O M Q ie C E YC I;exact ZmY 12 P f x o D A lm O M Q ie C E YC I;obtain ⟨P,f⟩|P:=se I D;simp only at f;obtain K|⟨K,d⟩:=h.cash67;exact ZcY 14 h.pay.floor K x lm D Q U A B f N yn ya E C I;exact ZmY 9 U d D A lm av uv ie f N K E Q F I
  exact ZmY 0 av lm x h.pay.floor P A U M J N Q m E C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain l|⟨l,YL⟩|l:=hb2 I;exact ZcY 21 l la W A y B N av yn ya C n R g F I;exact ZcY 11 l la W A y B YL av yn ya C n R g F I;exact ZmY 1 av l U A lm y N J B x R g I Q F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain l|⟨l,YL⟩:=h.cash67;exact ZcY 18 W l la lm U A x y B N Q yn ya cm I F;exact ZcY 15 W A la U lm av y B N yn ya Q cm I l F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZpT 24 lm la W av A U cm y B N Q C R g F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSZ (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):xEw z:=by
 have h:=pay ⟨40062352,31731938,-30738390,8990096,16399027,-21379735,-4587564,0,6704861,17660939,511490,5905700,-10895206,0,789741,0,257878⟩ ⟨by decide,by decide,by decide,qbh⟩
 dsimp only [xEw,holds,coords,xzK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qaL:Rules53 .g 16 ⟨44517449,30821500,-20901552,6490411,15899280,-22389552,-5359933,0,1580297,13958163,526965,4215715,-8275529,0,1075977,0,441304⟩:=by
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
  obtain ⟨F,I,YH,j⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩:=cost
  obtain ⟨R,m⟩|⟨R,m⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩|⟨R,m,x,l⟩:=h.ucJ;exact Zfk 6 h.so un F ue N j O C I A R K E;obtain M|⟨M,S,f,W,YJ,YI⟩:=h.vCases;obtain Q|⟨Q,o⟩:=h.neg hz;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain U|U:=step53 i (0);exact Zfk 10 h.q.hK F N j O C I V R K h.b0 Q A;exact Zfk 4 F h.so O j I V R C K g A G U;obtain U|U:=step53 e (0);exact ZeT 21 F h.so O j I V R C M K J P ya E U;exact Zfk 5 U F N re j O C I V R A K E
  exact Zfk 7 YB F ue j O C I V K E Q un M;exact Zcl 2 m F j O C I YA n B K S E un M;exact ZaW 26 F m x N j O C I V R A s K E;exact ZaW 26 F m x N j O C I V R A s K E;exact ZaW 26 F m x N j O C I V R A s K E;exact ZaI 9 x l m F N j C I V R g K E A;exact ZaI 10 E x l m F N K j C s I V R A;obtain R|⟨R,m⟩|R:=h.noGPay;obtain ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩:=h.ucJ;exact ZaI 7 n S az F N hz.hw O I C D K E un A;exact ZaW 27 F R S J n g K O I C D V A un
  exact ZaI 19 E G W J F N K I C D V M B A;obtain Q|Q|Q|⟨Q,o⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 S Q;exact ZaI 18 E G Q J F N K I C D V M B A;exact ZaI 12 E o J F K N I C D V M B G A;exact ZeT 25 W Q F K N I C D V M G yn ya B A;exact ZaI 14 E Q J F K N I C D V M B G A;exact ZaI 16 E Q J F K N I C D V M B G A;exact ZeT 24 ue yn ya W f F N re K I C D V M A;obtain Q|⟨Q,o,YG,YF,YE,YD⟩:=h.vCases;obtain P|P|P|⟨P,d⟩|P|P|P:=h.zero67;exact yk 8 M P;exact gk 0 S P;exact ZaI 18 E G P J F N K I C D V M B A
  obtain U|U|U|U|⟨U,YC⟩|U|U|U:=h.ucM;exact yk 8 M U;exact gk 0 S U;exact ZaI 23 I d C D V M F N B K E U A G;exact ZaI 17 E G U J F N K I C D V M B A;exact ZaI 11 E YC J F K N I C D V M B G A;exact ZaI 27 W U F K N E I D V M C G B A;exact ZaI 13 E U J F K N I C D V M B G A;exact ZaI 15 E U J F K N I C D V M B G A;exact Zcl 0 W P F K N E I D V M C G B A;exact ZaI 14 E P J F K N I C D V M B G A;exact ZaI 16 E P J F K N I C D V M B G A;exact Zap 7 B R f F N o h.q.hv.2 Q;obtain Q|⟨Q,o,YG,YF,YE,YD⟩:=h.vCases
  obtain P|P|P|⟨P,d⟩|P|P|P:=h.zero67;exact yk 8 M P;exact gk 0 S P;exact ZaI 18 E G P J F N K I C D V M B A;exact ZaI 12 E d J F K N I C D V M B G A;exact ZaI 21 E W P F K N I C D V M B G A;exact ZaI 14 E P J F K N I C D V M B G A;exact ZaI 16 E P J F K N I C D V M B G A;exact Zap 7 B R f F N o h.q.hv.2 Q;exact ZeT 23 m O I ur F K N E C D G yn ya B A;obtain ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩:=h.ucJ;exact ZaI 25 R S F K N O I D C av n G B A;exact ZaI 3 n F R S g re J I C D V un K E
  exact ZaI 19 E G W J F N K I C D V M B A;obtain Q|Q|Q|⟨Q,o⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 S Q;exact ZaI 18 E G Q J F N K I C D V M B A;exact ZaI 12 E o J F K N I C D V M B G A;exact Zcl 1 W Q F K N I C D G av B V un A;exact ZaI 14 E Q J F K N I C D V M B G A;exact ZaI 16 E Q J F K N I C D V M B G A;exact ZeT 24 ue yn ya W f F N re K I C D V M A;obtain Q|Q|Q|⟨Q,o⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 S Q;exact ZaI 18 E G Q J F N K I C D V M B A;obtain P|P|P|P|⟨P,d⟩|P|P|P:=h.ucM
  exact yk 8 M P;exact gk 0 S P;exact ZaI 23 I o C D V M F N B K E P A G;exact ZaI 17 E G P J F N K I C D V M B A;exact ZaI 11 E d J F K N I C D V M B G A;exact ZaI 27 W P F K N E I D V M C G B A;exact ZaI 13 E P J F K N I C D V M B G A;exact ZaI 15 E P J F K N I C D V M B G A;exact Zcl 0 W Q F K N E I D V M C G B A;exact ZaI 14 E Q J F K N I C D V M B G A;exact ZaI 16 E Q J F K N I C D V M B G A;obtain Q|⟨Q,o,YG,YF,YE,YD⟩:=h.vCases;obtain P|P|P|⟨P,d⟩|P|P|P:=h.zero67;exact yk 8 M P;exact gk 0 S P
  exact ZaI 18 E G P J F N K I C D V M B A;obtain U|U|U|U|⟨U,YC⟩|U|U|U:=h.ucM;exact yk 8 M U;exact gk 0 S U;exact ZaI 23 I d C D V M F N B K E U A G;exact ZaI 17 E G U J F N K I C D V M B A;exact ZaI 11 E YC J F K N I C D V M B G A;exact ZaI 20 E W U F K N I C D V M B G A;exact ZaI 13 E U J F K N I C D V M B G A;exact ZaI 15 E U J F K N I C D V M B G A;exact ZaI 21 E W P F K N I C D V M B G A;exact ZaI 14 E P J F K N I C D V M B G A;exact ZaI 16 E P J F K N I C D V M B G A
  exact ZaI 24 I W F f C D YA K n B E o un Q;obtain R|⟨R,m⟩|R:=h.noGPay;obtain ⟨M,S⟩|⟨M,S⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩|⟨M,S,f,W⟩:=h.ucJ;exact ZaI 1 R S F K N O I D av C n G B A;exact ZaI 0 F R h.so S J I O C D V M g B A;exact ZaI 22 G R W J F N K I C D V M B A;exact ZaI 6 n R W F N g J re K V M I D C;exact ZaI 2 R W F f N re G K I C D V M A;exact ZaI 4 n R W F N g re J K I C D V un;exact ZaI 5 n R W F N J re g K I D V M C;exact ZeT 22 h.pay.floor m F K N O I D n G yn ya C B A
  exact ZaI 8 n R F N I C D av V YA K g B A;exact ZaI 26 rb h.pay.floor az V F n N I C D K g B A;obtain R|⟨R,m⟩:=h.neg hz;obtain M|M:=ubS h.q.hp (by decide) (1);exact Zai 4 A F YB g M;exact Zfk 8 I h.so O C D V uk kz g M s K E;exact Zfk 9 I O C D g s V um F K YB R E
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
  obtain ⟨F,I⟩|⟨F,I⟩|⟨F,I,N⟩|⟨F,I,N⟩|⟨F,I⟩:=cost
  obtain J|J:=hf;obtain O|O:=ubV hb0 (by decide) (-49);exact ZqX 16 lf h.pay.floor I O P J S E B K M s D A m;exact ZkE 17 I R C E s m P B A M J Q K D;exact Zil 8 F I R J C E P M B A S x m Q D;obtain J|J:=hf;exact ZkE 11 F R C I E V j P K A M J D Q;obtain O|O:=h.far1 Q more F;exact Zgs 12 F R J C I E P B S n o A x M Q D;exact Zgs 13 F R J C I E P B S n o A x M O D;obtain J|J:=hf;exact ZkE 18 F N R C E V j P K A M J D Q;obtain O|⟨O,f,l,g,d,W⟩:=h.vCases;exact Zil 7 F N P R J gr her C S O E V m M D
  obtain U|U:=ubV hb0 (by decide) (2);exact Zil 9 U N R J C E P M B O A Q f W D;exact Zil 15 N C E P J U hw her f A B M W K D;exact Zil 1 N h.pay.floor S V j E P F gr hw her A M K D;exact Zil 0 I h.pay.floor S V j E P F gr hw her A M K D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step W
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨I,Q⟩|⟨I,Q,R,U⟩|⟨I,Q,R,U⟩|⟨I,Q,R⟩:=eqn;obtain F|F:=nu;obtain P|⟨P,YB,YK,YJ,YI,YA⟩:=h.vCases;exact ZpS 21 hs N F Q A f x E hL I O o m B J D W;exact Zgs 27 F hk N Q A E hL I J C P B W YB YA D;exact ZqX 25 A Q N hs hL E f n S B J F D I W;obtain F|F:=nu;exact ZpS 23 F N hs A U Q E I C x o m B O J W D;exact ZqX 26 A U N hs Q E f n S B J F D I W;obtain F|F:=nu;exact ZpS 24 F N hs A U Q E I C x o m B O J W D;obtain P|P:=step53 k (4)
  exact Zil 11 U A f n N hk E Q P F J D I B W;exact Zil 10 U A E Q f n hk F I B J W P S D;obtain F|F:=nu;exact ZpS 25 lmu F W R A E N hs s B x O o m C J D;obtain P|P:=step53 k (0);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkE 19 R A E N s f un I d hk K h.q.hr P O;exact ZqY 0 J f s N h.limit d hk A R E I V m K O P;obtain V|⟨V,YH⟩:=uca nuq;exact ZqX 27 A R N hs I E f n S B J F D V K;obtain j|⟨j,YG,YF,YE,YD,l⟩:=h.vCases;exact ZkE 20 d s ur hk R A E I C K J P D j
  exact ZkE 16 hk N A R I E C B J K l rv D j
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain I|I:=nu;exact ZpS 22 I N hs y lmu hL A g C x o m B O J K D;obtain F|⟨F,YC⟩:=uca nuq;exact ZqX 24 A y N hs lmu f n g S I F K B J D;exact ZqX 13 y A s uk N hs rv I YC g F K C J D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,Q,S,YL⟩|⟨F,Q,S⟩|⟨F,Q,S⟩|⟨F,Q⟩|⟨F,Q,S,YL⟩|⟨F,Q,S⟩|⟨F,Q,S,_⟩|⟨F,Q⟩:=one;exact Zaa 5 E YE F A YA x hw d hg;exact Zaa 12 E YE F A YA x hw d hg;exact ZqX 18 hw la YA F A C S av s Q D M d hg E;obtain R|⟨R,g⟩:=h.cash67;obtain N|N:=ubS h.q.hp (by decide) (7);obtain O|O:=step53 i (0);obtain j|j:=step53 e (0);exact Zan 8 E la F A YE d hg N O j;obtain f|⟨f,YW,Ys,YV,Yo,Yn⟩:=h.vCases;obtain o|o:=ubS h.q.hp (by decide) (6)
  exact Zah 27 B F la A o YE d E hg O;exact ZkE 13 F YA C Q K s R D f I o j P d;exact Zai 21 B F YV A N YW hg;exact Zgs 21 d la F A Q C D K B yn ya s R E hg O;exact ZkE 12 F YA C Q K ie N U s R D P I J;obtain N|⟨N,l,YF⟩:=h.fix;exact yk 6 R N;obtain O|O:=ubS h.q.hp (by decide) (7);exact ZqX 14 YA F la A av C Q K D P B R E hg J;exact ZqX 2 F av A YA O U Q C D K I E R P J;obtain R|R:=ubS h.q.hp (by decide) (6);exact ZqX 20 d la F A YL C D B av s M Q E hg J;exact ZqX 3 F YA A av s C YL Q D ie R U P I J
  obtain R|R:=ubS h.q.hp (by decide) (5);obtain N|N:=step53 i (0);exact Zar 5 B F la A R YE d E hg N;obtain O|⟨O,V⟩:=h.cash67;exact Zgs 22 d la F A S C D K B yn ya s O E hg N;exact ZqX 15 YA la F av A C S K D R B O E hg N;obtain N|⟨N,l⟩:=h.cash67;obtain ⟨O,V⟩|O|⟨O,V,n,m⟩|⟨O,V,n,m⟩:=h.ueM high;exact yk 8 N O;obtain j|⟨j,YC,YK,YJ,Yf,YT⟩:=h.vCases;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zil 5 S C D K F s N P A O R U J I j;exact Zac 4 ya f O
  obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zil 4 S C D K F M A R ie j P O YT I J;exact Zac 4 ya f O;obtain j|⟨j,YC,YK,YJ,Yf,YT⟩:=h.vCases;obtain f|f:=ubS h.q.hp (by decide) (6);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay o V;obtain YG|YG:=step53 e (0);exact Zam 7 E F YA ie d A V hg f YG;exact ZqX 6 A F n S C D K s N P R j J I YG;exact ZkE 15 F YA C S K s N D j f U P I J;exact yk 5 V YC;exact ZqX 5 F YA n A S C D K R B s N I P J
  obtain O|⟨O,V,n,m,YH⟩:=h.uCases;obtain j|⟨j,YC,YK⟩:=h.fix;exact yk 6 N j;obtain f|f:=ubS h.modT (by decide) (0);exact Zac 2 N f O;exact ZkE 14 F YA C S K D f O YC R U P I J;exact ZqX 4 F YA A S C D K P N B uv hg n J E;obtain R|⟨R,g,Ym,Yj,YU,YS⟩:=h.vCases;obtain N|⟨N,l⟩:=h.cash67;obtain ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩:=h.ubv high;exact yk 8 N O;obtain j|j:=ubS h.q.hp (by decide) (4);exact Zaj 5 B lm j x E YE hg;obtain f|f:=step53 i (0)
  obtain o|o:=ubS h.q.hp (by decide) (5);exact Zgs 15 A m F n o S D Q s N E P hg yn ya f;exact ZqX 19 V n m F A o S Q s N D P d R I;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zgs 24 S C D F Q s N A j ie E P o ay I f;exact Zgs 14 A F V S C D Q s N P o ya I B x f;obtain ⟨j,YC⟩|j|⟨j,YC,YK,YJ⟩|⟨j,YC,YK,YJ⟩:=h.ueM high;exact yk 8 N j;obtain f|f:=ubS h.q.hp (by decide) (5);obtain o|o:=ubS h.q.hp (by decide) (4);exact Zaj 24 B x V lm o YE hg
  obtain YG|YG:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YP|YP:=step53 i (0);obtain YN|YN:=step53 e (0);exact Zak 27 J lm n W V hg f YN;obtain YM|YM:=step53 k (13);exact Zak 0 A F lm YN I YP YM;exact Zil 6 o m A F S D Q s N I B P d R YM;exact gk 8 B V R YP;exact Zac 4 ya YG j;exact ZaC 10 J V n A f I R j;exact ZqX 10 A YJ F YK S Q s N D V P J YC R I;obtain f|f:=ubS h.q.hp (by decide) (5);exact Zal 8 B lm V R f YC hg;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
  exact Zgs 25 S YJ D Q s N F P A f V o ay J I R;exact Zgs 26 f F high.w5 A C S Q s N D o ya P J I R;exact Zil 12 V m F A lm S D Q s N P ie U E I;exact Zil 12 V m F A lm S D Q s N P ie U E I;obtain O|O:=ubS h.q.hp (by decide) (5);exact Zgs 16 lm l F O A S Q D av N P J yn ya I R;exact Zil 2 S l D av Q F A lm O N U P J R I;obtain ⟨N,l⟩|⟨N,l,YF,YI⟩|⟨N,l,YF,YI⟩|⟨N,l,YF,YI,YR⟩|⟨N,l,YF,YI,YR⟩:=h.ubv high;exact yk 8 YU N;exact ZqX 11 A YI F W S D Q P J M g B YS I R;exact Zag 9 B YF W J g R;exact Zad 0 ie W l g R
  exact Zad 0 ie W l g R;obtain ⟨R,g⟩|R:=se I F;simp only at g;obtain N|⟨N,l,YF,YI,YR,YQ⟩:=h.vCases;obtain ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩:=h.ubv high;obtain j|⟨j,YC⟩:=h.cash67;exact yk 6 O j;exact Zil 17 W YC av F A lm g K D O U P J N I;exact Zgs 17 yn lm ya m n F A W P g D K s O E I;exact Zgs 19 J yn ya m F A lm P g D K s O B I N;exact Zil 13 V m F A lm g D K s O P ie U E I;exact Zil 13 V m F A lm g D K s O P ie U E I;exact ZqX 7 A h.pay.floor F W P x g D K l B M I YQ N
  obtain N|⟨N,l,YF,YI,YR,YQ⟩:=h.vCases;obtain ⟨O,V⟩|⟨O,V,n,m⟩|⟨O,V,n,m⟩|⟨O,V,n,m,YH⟩|⟨O,V,n,m,YH⟩:=h.ubv high;exact Zil 16 W V h.pay.floor av R A lm Q K P ie N D B I;exact Zgs 18 yn lm ya m n R A W P Q D K s O E I;exact Zgs 20 J yn ya m R A lm P Q D K s O B I N;exact Zil 14 V m R A lm Q D K s O P ie U E I;exact Zil 14 V m R A lm Q D K s O P ie U E I;exact ZqX 8 A h.pay.floor R W P x Q D K l B M I YQ N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YB|⟨YB,YO⟩|YB:=hb2 I;exact ZqX 22 d la YB A y C K B av s M YD E I J;exact ZqX 21 d la YB A y C B av s M YD YO E I J;exact ZqX 17 av YB W A lm y C s K YD M B I P J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YB|⟨YB,YO,Yx⟩|YB:=hb3 I;exact ZqX 23 d la YB A y C K B av s M cm E I J;obtain R|⟨R,g,Ym,Yj,YU,YS⟩:=h.vCases;exact Zgs 23 d la YB A y C s av B yn ya cm YO E I J;obtain N|N:=ubS h.q.hp (by decide) (16);exact Zch 3 B x W A g N I R;exact Zil 3 y h.pay.floor cm YO YB M P A N ie R YS g J I;exact ZqX 12 h.pay.floor av YB W A lm P C y K s cm B M I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZqX 9 A la W lm av C cm y K s YD B M P J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xc8 (z:wb9) (pay:∀ (d:Line53),ub6 .g 16 d -> 0<=T0 16 z d):qYH z:=by
 have h:=pay ⟨44517449,30821500,-20901552,6490411,15899280,-22389552,-5359933,0,1580297,13958163,526965,4215715,-8275529,0,1075977,0,441304⟩ ⟨by decide,by decide,by decide,qaL⟩
 dsimp only [qYH,holds,coords,xaM,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zYC:EvenRules53 256 ⟨109120218,73977008,-113890472,32413799,24531562,-56945221,-32669252,8461782,8393264,87425394,0,3744860,120,0,0,0,0⟩:=by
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
  obtain I|I|I:=cost
  obtain G|⟨G,N,f,W,YB,x⟩:=h.vCases;obtain ⟨O,J⟩|⟨O,J⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩|⟨O,J,L,m⟩:=h.ucJ;exact Zbr 6 d G j M I S U Q A E C O;obtain D|D:=ubS h.q.hp (by decide) (0);obtain o|o:=step53 i (0);exact Zbr 1 h.q.hr I M D U A F E h.b0 P R;exact ZaZ 25 I U V j A h.q.hr E n s F o;exact ZaZ 27 I J V A Q E P D B C R G;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D I J;exact ZaZ 26 I S V A Q E P D B C R G;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D I J
  exact ZaZ 26 I S V A Q E P D B C R G;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D I J;exact ZaZ 26 I S V A Q E P D B C R G;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D I J;exact ZaZ 26 I S V A Q E P D B C R G;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 B L D I J;exact ZaZ 26 I S V A Q E P D B C R G;exact Zbr 0 U I V A x E n s g G C;obtain ⟨G,N⟩|⟨G,N⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩|⟨G,N,f,W⟩:=h.ucJ;exact Zbr 2 K F j M I S U Q A E C G
  exact Zbr 4 I N A Q h.limit j P E s C l R;exact Zbr 3 K F M I S U Q A E C P R;exact Zbr 3 K F M I S U Q A E C P R;exact Zbr 3 K F M I S U Q A E C P R;exact Zbr 3 K F M I S U Q A E C P R;exact Zbr 3 K F M I S U Q A E C P R;exact Zbr 5 d U I V g P A n E C B
 ·intro k r e w a H G c b v i p T u h lev hb0 E F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,R,s,W,S,f,D,Q,o,n,m⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.hi
  have K:=h.q.hc
  have M:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain L|⟨L,d,P,O,x,I⟩:=h.vCases
  exact ZqZ 0 h.so E D h.q.hs hw N K h.bi J A h.q.he.1 L;obtain C|C:=ubV hb0 (by decide) (0);obtain B|B:=step53 k (1);exact ZqZ 8 E D K I A F P O B h.bi M J;exact ZqZ 9 E D C h.so K I h.bi A F M B J;exact ZfR 27 h.so E D C hw K I h.bi A F M J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  obtain Q|⟨Q,x,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain K|K:=ubV hb0 (by decide) (2);obtain E|E:=ubS h.q.hp (by decide) (102);exact ZqZ 3 la O K B E S o A V cm f P n;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain L|⟨L,YA⟩|⟨L,YA⟩|⟨L,YA⟩:=h.bucket n;obtain J|J:=ubV hb0 (by decide) (1);exact ZfR 20 B m O J hw S D V P o A n f;exact ZqZ 16 S D A J I B M s F Q E L C;exact ZfR 21 B m O K hw S V YA P o A L f;exact Zaa 26 f P O B W K hw o L;exact Zaa 27 f P O B W K hw o L;exact ZqZ 12 K M O S cm n I A E C F Q
  obtain E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩:=h.bucket n;obtain M|M|M:=high.step66 (0) F C A;obtain L|L:=ubS h.q.hp (by decide) (85);obtain J|J:=step53 i (0);obtain N|N:=step53 e (0);exact Zab 6 P j J n L N;exact ZqZ 15 S D V K B j I o L A E N Q;exact ZqZ 19 S K B j V s D A I m W E J;obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqZ 17 S D A K I B J s F Q E L C;obtain N|N:=step53 i (0);obtain d|d:=step53 k (213);exact Zap 5 C j B K E N d;obtain l|l:=ubV hb0 (by decide) (3)
  obtain g|g:=ubS h.q.hp (by decide) (86);exact ZqZ 10 n J S l g D A C d I o Q;exact ZqZ 13 S B M A D s g d C I o E Q;exact ZqZ 11 L S M l B j J I N D C E Q;exact ZqZ 7 D s B K YB S L m W I un E N;obtain L|L:=ubS h.q.hp (by decide) (85);obtain J|J:=step53 i (0);obtain N|N:=step53 e (0);exact Zab 6 P j J n L N;exact ZqZ 5 D V K B j I o A E N av M un;exact ZqZ 2 av D V K B j M A I m W E J;exact ZqZ 6 D V K A I B F av E L C M un;obtain L|L:=ubS h.q.hp (by decide) (86)
  obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zac 14 s J M;exact ZfR 26 j K YB I m L S D J A E M Q;obtain J|J|J:=high.step66 (1) F C A;exact ZqZ 14 S B J K YB I F D s L C E Q;exact ZqZ 18 S D A s K I B J F Q E L C;exact ZfR 22 B K YB I F S D s J A C E Q;exact ZfR 24 j V B U O S R E I A Q C F;exact ZfR 25 j V B U O S cm E I A Q C F;exact ZqZ 1 av V O B j P cm R I F A C Q;obtain K|K:=ubV hb0 (by decide) (2);obtain E|E:=ubS h.q.hp (by decide) (102);exact Zag 5 h.q.he.2 Z3 K B E x n
  obtain M|⟨M,YC⟩|⟨M,YC⟩|⟨M,YC⟩:=h.bucket n;exact ZqZ 4 D O V B x Z5 I A E m Q M F;exact Zab 0 hw B x K Z3 M;exact Zab 1 hw B x K Z3 M;exact Zab 2 hw B x K Z3 M;obtain E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩:=h.bucket n;exact ZfR 23 B K U D V Z5 A I m x F Q E;exact ZfR 17 B O U V x R E Z5 I A m Q F;exact ZfR 18 B O U V x cm E Z5 I A m Q F;exact ZfR 19 B O U V x cm R Z5 I A m Q F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fhk (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):jAD z:=by
 have h:=pay ⟨109120218,73977008,-113890472,32413799,24531562,-56945221,-32669252,8461782,8393264,87425394,0,3744860,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYC⟩⟩
 dsimp only [jAD,holds,coords,jje,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbE:MixRules62 .aux 128 ⟨25130425,25130425,-31749692,7538100,18122912,-21120727,392724,0,11810091,38301231,640366,4597157,-15936169,4162284,875073,0,225587⟩ 693713:=by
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
  obtain ⟨B,D,YE,j⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  obtain ⟨g,J,f,x⟩|⟨g,J,f,x,YD⟩:=uqn (mix) B (by decide);obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩|⟨O,W,d,YA⟩:=h.ucJ;exact Zra 5 uk P B kz R re j I D x N O A Q;obtain K|K:=ubS h.q.hp (by decide) (0);exact Zra 4 h.q.hs B P R re j I D x N m A Q un;exact Zmg 27 l B kz R K j I D x N m un A Q;exact ZjE 18 d W B P R l j I D x m O N A Q;exact ZjE 18 d W B P R l j I D x m O N A Q;exact ZjE 18 d W B P R l j I D x m O N A Q;obtain K|K:=ubS h.q.hp (by decide) (0);exact Zab 21 s d K B W
  exact ZjE 22 j YA D x W B P E N uv m O K G A;exact ZjE 19 d YA W B P l I j D x C N m O A;exact Zra 0 P B kz R ue j I D YD x Q h.pay.pole.1 A un;obtain ⟨g,J⟩|⟨g,J,f⟩:=uhz (mix) B (by decide);obtain O|⟨O,W⟩|O:=h.noGPay;exact Zae 8 G B O az h.so hz.hw h.b0 E C;exact ZjE 24 D W h.pay.floor F J av R B P S N A G E C;obtain ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩:=h.ucJ;exact ZjE 17 V O D F J av R B P S N A G E C;exact ZjE 15 B O V D J F M R l E C N m A un
  exact ZkF 2 D U F J N M B P G E S m K A C;exact ZkF 4 D U B P M ue R s F J C N m A un;exact ZkF 0 D U F J N B o P re E C S m K A;obtain n|n|n|⟨n,YC⟩|n|n|n:=h.zero67;exact yk 8 K n;exact gk 0 V n;exact ZjE 26 D n F J M m B P R un N l A G C;exact ZjE 25 D YC M B P E C F J G N m K A S;exact ZkF 8 U n D J F B P E C N m K A G S;exact ZjE 20 n D M B P E C J F G N m K A S;exact ZjE 21 n D J F M B P G E C N m K A S;exact ZkF 10 s l O U B R M D F Q J N m A un;obtain O|⟨O,W⟩|O:=h.noGPay
  exact Zae 8 G B O az h.so hz.hw h.b0 E C;exact ZjE 23 D W h.pay.floor F f av R B P S J A G E C;obtain ⟨K,V⟩|⟨K,V⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩|⟨K,V,o,U⟩:=h.ucJ;exact ZjE 16 V O D F f av R B P S J A G E C;exact ZjE 14 B O V D f F M R l E C m J A un;exact ZkF 1 D U F f M J B P G E S m K A C;exact ZkF 3 D U B P M ue R s F f C J m A un;exact ZjE 27 D U F f B o P re J E C S m K A;exact ZkF 5 O U B M R l s D F f Q m J A un;exact ZkF 9 s l O U B R M D F Q f J m A un
  obtain ⟨g,J⟩:=ugc (mix) B (by decide);exact ZkF 7 rb h.pay.floor az D J F B P R G N um A E C
  obtain ⟨g,J⟩:=ugT (mix) B (by decide);exact ZkF 6 rb h.pay.floor az D J F B P R G N um A E C;obtain ⟨g,J,f⟩|⟨g,J,f⟩|⟨g,J⟩:=uqo (mix) B (by decide);exact Zra 2 kz D B m l uv uk YB F I f N A Q;exact Zra 1 kz D B m l uv uk YB F I f J A Q;exact Zra 3 kz D g m l uv uk YB F I J N A Q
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
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,N⟩|⟨A,B,N⟩|⟨A,B⟩:=cost
  obtain ⟨J,F⟩|⟨J,F,K⟩:=ulh (ucN mix hp) A (by decide);obtain I|I:=hf;exact ZkG 11 lf B h.pay.floor U D F Q o h.q.hK I R C M h.q.he.2 P O;exact Zmh 22 A B j I D E F M Q U R C m S W f P O;obtain I|I:=hf;exact Zrb 4 J B j D E K m M Q R V n I C P O;exact Zmh 23 A B j I D E K M Q U R C m S W f P O
  obtain ⟨J,F,K⟩:=uet (ucN mix hp) A (by decide);obtain I|I:=hf;exact ZoV 25 A j B D E K m M Q V R S I C P O;exact Zmh 13 A j I B D U h.q.hv.1 E K M C m h.pay.pole.1 W f S P O;obtain ⟨J,F,K⟩|⟨J,F⟩:=umh (ucN mix hp) A (by decide);exact Zrb 5 A N j E F K m M Q R V n P gr O C;exact ZkG 25 N D h.pay.floor U F M J Q V R her P hw gr O C
  obtain ⟨J,F⟩:=uqh (ucN mix hp) A (by decide);exact ZkG 16 N D h.pay.floor U F M A Q V R her P hw gr O C
  obtain ⟨J,F⟩:=uqi (ucN mix hp) A (by decide);exact ZkG 15 B D h.pay.floor U F M A Q V R her P hw gr O C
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step U
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain K|K:=ubS h.q.hp (by decide) (66);exact Zud 2 h.q.he.2 wx0 E hs K h.q.hv.2 h.q.ha V U;obtain j|j:=ubS h.q.hp (by decide) (68);exact ZoX 17 hs N E wx1 f V A hL wx3 O J wx0 C D m n I B U
  exact Zrb 1 N hk wx1 A hL wx3 O J Q I S j B x F C;exact ZkG 7 N hk wx1 A hL wx3 O J Q W S B I E C wx0 U;obtain E|E:=nu;exact ZoX 18 hs N E wx3 f V A wx1 wx7 O J wx0 C D m n I B U;exact ZkG 8 N hk wx3 A wx1 wx7 O J Q W S B I E C wx0 U;obtain E|E:=nu;exact ZoX 19 hs N E wx3 f V A wx1 wx7 O J wx0 C D m n I B U;obtain K|K:=ubS h.q.hp (by decide) (31);exact ZkG 12 h.q.hv.2 N hk Q W S E K wx3 A wx1 wx7 O J I wx0 U;exact Zrb 3 N hk wx3 A wx1 wx7 O J Q I W S F K B C;obtain E|E:=nu
  exact Zmh 24 wx2 lmu E hs f rv o A wx5 Q D J h.q.hK I C F B;exact Zrb 2 N hk Q o rv wx2 O A wx5 wx0 h.q.hK J I B C F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-512+2*U67<=yW:=Zaf 8 y2 ur67;obtain P|P:=nu;exact ZoX 16 rv y71 w71 lmu N P hs o f A C O J D m n B s F;obtain E|⟨E,l⟩:=uca nuq;obtain K|⟨K,g⟩:=h.cash67;exact ZkG 6 N hk y71 A lmu w71 O J S W Q K P E s F C;exact ZkG 4 y71 A lmu w71 J hk hs S W P E s F K C x;exact ZkG 3 y71 hk A w71 E P d o rv S B J D s F C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YC⟩|⟨F,YC⟩|⟨F,YC⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,auxSpec] at extra;obtain ⟨C,M,O,YH⟩|⟨C,M,O⟩|⟨C,M,O⟩|⟨C,M⟩|⟨C,M,O,YH⟩|⟨C,M,O⟩|⟨C,M,O,_⟩|⟨C,M⟩:=one
  obtain ⟨YE,W,U,YK⟩:=wcn (extra) C (by decide);exact Zaa 8 E h.q.ha C A l h.q.hv.2 hw j hg
  obtain ⟨YE,W,U⟩:=wco (extra) C (by decide);exact Zaa 15 E h.q.ha C A l h.q.hv.2 hw j hg
  obtain ⟨YE,W,U⟩:=uqj (extra) C (by decide);exact ZkG 5 l C o av la A hw n O J U M K D hg j E
  obtain ⟨YE,W⟩:=uqk (extra) C (by decide);exact ZhC 26 C la A av o M J W I n E K R D j hg B
  obtain ⟨YE,W,U,YK⟩:=uql (extra) C (by decide);exact ZhC 27 C la A av o YH J YK n E M K R D j hg B
  obtain ⟨YE,W,U⟩:=uqm (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (44);exact Zmh 15 C la n A S O J U I K R av yn ya D j E hg;obtain N|N:=step53 k (83);exact ZkG 0 C o av A l S n O J U I K F D j N E;obtain YA|YA:=ubS h.q.hp (by decide) (45);obtain x|⟨x,YI⟩:=h.cash67;exact Zrb 0 C O I J U n S B K N o x D F P;exact ZkG 10 l YI av A C S n O I j U x K D F N P;obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain YD|⟨YD,YJ⟩:=h.cash67
  exact ZoV 27 C l O I J U j K o YD D n YA B F P;exact ZoV 26 C l O I J U j K YD D n YA B F um P;obtain YD|⟨YD,YJ⟩:=h.cash67;exact Zmh 14 C l A O J U I j K n o YD D B P x ya hg;exact Zmh 16 C YJ A l O U I n YD K D um hg B j x ya E
  obtain ⟨YE,W,U,_⟩:=uiO (extra) C (by decide);obtain ⟨S,f⟩|⟨S,f,YG,d⟩|⟨S,f,YG,d⟩|⟨S,f,YG,d,YM⟩|⟨S,f,YG,d,YM⟩:=h.ubv high;exact ZkG 26 Q f h.pay.floor C A g av n O M U K un D B F;obtain N|N:=ubS h.q.hp (by decide) (42);exact Zmh 18 A d C Q n N O M U yn ya K o S D F E;obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zmh 20 f d C A n N O M U YA ay K o S D P F;obtain x|⟨x,YI,YQ,YP,YO,YN⟩:=h.vCases;exact Zmh 17 A d C f O U M B K o S D P YA ya F x;exact Zac 3 ya YA YI
  obtain N|⟨N,V,YB,m,YF,YR⟩:=h.vCases;exact Zmh 21 O d M U C A g f P yn ya K o S D F N;exact Zag 9 h.q.he.2 YG Q P V N;exact ZkG 21 f d C A g O M U K o S D n B E F;obtain N|N:=ubS h.q.hp (by decide) (43);exact ZkG 22 f d C A g N n O M U K o S D F E;exact ZkG 17 O U d A C high.w5 n P M K o S D N B F
  obtain ⟨YE,W⟩:=ued (extra) C (by decide);obtain ⟨S,f⟩|S:=se F C;simp only at f;obtain ⟨N,V⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m,YF⟩|⟨N,V,YB,m,YF⟩:=h.ubv high;exact ZkG 27 Q V h.pay.floor C A g av n f I W K un D B F;exact ZkG 13 V m A C Q f W I n K o N D B E F;exact ZkG 19 high.w5 V m g C Q n f W I P K o N D F;exact ZkG 23 V m C A g f I W K o N D n B E F;exact ZkG 23 V m C A g f I W K o N D n B E F;obtain ⟨N,V⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m⟩|⟨N,V,YB,m,YF⟩|⟨N,V,YB,m,YF⟩:=h.ubv high
  exact ZkH 0 Q V h.pay.floor S A g av n M I W K un D B F;exact ZkG 14 V m A S Q M W I n K o N D B E F;exact ZkG 20 high.w5 V m g S Q n M W I P K o N D F;exact ZkG 24 V m S A g M I W K o N D n B E F;exact ZkG 24 V m S A g M I W K o N D n B E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain s|⟨s,YL⟩:=h.cash67;exact Zmh 19 l Q A g y J y2 I j K o s P yn ya B YC F;exact ZkG 9 l la av Q A g y J y2 I P K s j B YC F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain s|⟨s,YL,YS⟩|s:=hb3 F;exact ZkG 18 s la A av o y J y2 I n E K R j cm B F;exact ZkG 1 s la y J y2 YL j K R g av n B un cm F P;exact Zmh 25 Q h.pay.floor s av A g n y y2 I yn ya K R cm F B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain s|s:=ubV hb0 (by decide) (26);exact ZkH 1 Q la A g av o y J y2 I F P K R j YC B;exact ZkG 2 h.pay.floor cm g s Q y J av o R I P y2 K E B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qEJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):qJx z:=by
 have h:=pay ⟨25130425,25130425,-31749692,7538100,18122912,-21120727,392724,0,11810091,38301231,640366,4597157,-15936169,4162284,875073,0,225587⟩ (693713) ⟨by decide,by decide,by decide,qbE⟩
 dsimp only [qJx,holds,coords,qLM,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qiv:Rules53 .a 2048 ⟨2102838,2102838,-8856638,1757307,4198730,-5955898,-345077,0,2795861,10711400,113775,1486434,-3104119,4000000002,245459,0,141493⟩:=by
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
  obtain ⟨B,C,M,E⟩|⟨B,C,M,E,x⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C⟩|⟨B,C,M⟩|⟨B,C,M⟩|⟨B,C⟩:=cost
  obtain ⟨F,I⟩|⟨F,I⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩|⟨F,I,O,R⟩:=h.ucJ;exact Zrc 1 ue o B K J d A C E j F D G;obtain f|f:=ubS h.q.hp (by omega) (0);obtain s|s:=step53 i (0);exact Zrc 2 h.q.hr h.b0 h.bi B K J d A C E W D j G;exact Zrc 3 A C E J V m B hz.hw h.q.hr N D s G;exact Zrc 0 V K o J f A C E P W j D G;exact ZkI 11 O I B K J V A C E W j D P G;exact ZkI 11 O I B K J V A C E W j D P G;exact ZkI 11 O I B K J V A C E W j D P G;obtain f|f:=ubS h.q.hp (by omega) (23)
  exact ZkI 7 V O R K h.so B I A h.b0 E C W F D G;exact ZkI 6 V B R h.pay.floor h.so m f A E C W F h.b0 D G;exact ZkI 12 O R I B K V A S E C W F D G;exact ZkI 13 ue o B K J d A C x j N D E lev;exact ZkI 14 N rb W B J K Q C lev D V U S G;exact ZkI 15 d rb W B J K Q M D V U S C lev;obtain F|⟨F,I⟩|F:=h.noGPay;exact Zan 20 U B F az h.so hz.hw h.b0 lev m S;exact ZbS 22 I h.pay.floor C Q B J K h.q.hr yn ya lev D U m S G;exact Zbb 4 F Q C av B hz.hw V J h.q.hr j lev U N D G;exact ZkI 9 g W l B n o V A Q M lev D P G
  exact ZkI 8 g W l B n o V A Q M D P C lev;exact ZkI 10 g W l B n o V A Q C lev D P G
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N E hw hf hp cost
  norm_num[ubJ] at lev
  obtain ⟨W,S,U,D,F,O,M,R,V,P,Q,j,K,f⟩:=h.basics
  have I:=h.pay.pos
  have J:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  exact ZkJ 0 K lev h.q.hL A gr her h.so E I M D h.pay.pole.1 h.b0 h.q.hc J h.cz;exact ZkK 26 B h.so I C h.q.hL gr her lev D F E h.q.he.1 h.b0 h.q.hc J h.cz;exact ZkK 25 B ef I A C gr her lev D F E h.q.he.1 h.b0 h.q.hc J h.cz;exact Zim 6 h.pay.floor O h.q.hL K gr D F B hw her E h.q.hv.2 A lev J h.cz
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=n;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,U,K⟩|⟨C,I,U,K⟩|⟨C,I,U⟩:=eqn;obtain D|D:=nu;exact Zna 5 D hk O A I lmu C W N d P B f j R lev E Q J;exact Zim 3 hk O A I hL V m N h.q.hv.2 D S P E C R lev J;obtain D|D:=nu;exact Zna 6 D hk O A K I C P B W f j R lev E N S d J;exact Zim 4 hk O A K D N S m V B I P C R lev E J;obtain D|D:=nu;exact Zna 7 D hk O A K lmu C W N d P B f j E Q R lev J;exact Zim 5 hk O A K D N S lmu m V s C R lev P E J
  exact ZkK 27 lev h.q.hs hk U C F A o N rv n E B S J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zrd 6 h.q.hs lmu y O C hs W N A n P B Q s x F lev J;exact Zim 2 hk O y lmu C x F lev A V o N rv n P Q J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,W⟩|⟨I,W⟩|⟨I,W⟩:=h.bucket x
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨F,D,S,s⟩|⟨F,D,S⟩|⟨F,D,S⟩|⟨F,D⟩|⟨F,D,S,s⟩|⟨F,D,S⟩|⟨F,D,S,_⟩|⟨F,D⟩:=one;exact Zan 15 B h.q.ha F A h.so h.q.hv.2 hw m x lev;exact Zay 2 lev h.q.ha A x F h.so hw m h.q.hv.2 B;exact Zim 7 hw F la A U P S D n o E x lev J m B N;exact Zrd 2 F h.so A P D K m E n g l x lev J U h.q.hi B N;exact Zrd 3 F h.so A P s D x lev n U B m E g l J C N;exact Zrd 4 F lev h.so A S K x P n U B m E g l J C N;exact Zim 13 R h.pay.floor F A j n U C S I lev D un J E N
  obtain ⟨f,YA⟩|f:=se I F;simp only at YA;obtain ⟨O,M⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q,d⟩|⟨O,M,V,Q,d⟩:=h.ubv high;exact Zim 14 R M h.pay.floor n F A j D K U C I lev J B N;exact Zim 8 M Q A F R D K o O I lev U C J B N;exact Zim 17 R M Q F A j U D K h.q.he.2 o O I lev J N;exact Zim 11 M Q F A j D K o O I lev J U C B N;exact Zim 11 M Q F A j D K o O I lev J U C B N;obtain ⟨O,M⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q⟩|⟨O,M,V,Q,d⟩|⟨O,M,V,Q,d⟩:=h.ubv high;exact Zim 15 R M h.pay.floor n f A j D K U C I lev J B N
  exact Zim 9 M Q A f R D K o O U C I lev J B N;exact Zim 18 R M Q f A j U h.q.hv.2 D K o O I lev J N;exact Zim 12 M Q f A j D K o O J U C I lev B N;exact Zim 12 M Q f A j D K o O J U C I lev B N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zim 10 P y K h.so A j n U h.q.hi m C E W un I lev N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zim 16 R la A j n U P y K un m E cm C I lev N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrd 5 P y K la A j n g l I U h.q.hi C m E W lev N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FHQ (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):jj0 z:=by
 have h:=pay ⟨2102838,2102838,-8856638,1757307,4198730,-5955898,-345077,0,2795861,10711400,113775,1486434,-3104119,4000000002,245459,0,141493⟩ ⟨by decide,by decide,by decide,qiv⟩
 dsimp only [jj0,holds,coords,jpn,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qc6:EvenRules53 1024 ⟨84918714,74033449,-113937346,32512675,24456123,-56968658,-32560352,8104299,8095067,10,0,-12156442,55753,0,0,0,0⟩:=by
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
  obtain J|J|J:=cost
  obtain F|⟨F,o,n,m,j,R⟩:=h.vCases;obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩|⟨C,D,E,L⟩:=h.ucJ;exact ZbK 23 S F Q G J N P C B M I A;obtain O|O:=ubS h.q.hp (by decide) (0);exact ZbK 22 h.q.hs C K P J G O B I A h.q.hv.1;exact ZbK 17 J C K D h.so B h.b0 M O h.q.he.2 A F;exact ZbK 21 N F C D G E J K B M I A;exact ZbK 21 N F C D G E J K B M I A;exact ZbK 21 N F C D G E J K B M I A;exact ZbK 21 N F C D G E J K B M I A;exact ZbK 21 N F C D G E J K B M I A
  exact ZbK 18 P J h.so I h.pay.pole.1 B R W U F A;exact ZbK 19 h.q.he.1 h.q.hv.1 V K G J N P M B I A;exact ZbK 20 h.pay.pole.1 S K P J h.so U I B A h.q.he.2
 ·intro k r e w a H G c b v i p T u h lev hb0 F O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,Q,n,j,P,U,o,m,R,E,f,S,d,x⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have M:=h.q.hi
  have N:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain I|I:=ubV hb0 (by decide) (0)
  obtain C|C:=step53 k (1);obtain D|⟨D,W,L,K,V,J⟩:=h.vCases;exact ZoY 14 I E h.so F A N R M Q h.b0 D B;exact ZoY 12 E F A N J h.bi K C L B h.q.hv.2 M;exact ZoY 13 E F I h.so h.bi A N P C O B M;exact ZoY 5 h.so I hw F h.bi U E S A N O B M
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
  have hw:r+1<=w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high.toHigh53
  obtain O|O:=ubV hb0 (by decide) (2)
  obtain C|C:=ubS h.q.hp (by decide) (409);exact ZoY 6 h.q.hv.2 P N la L B O F M C Q A m;obtain E|⟨E,J,W,V,U,I⟩:=h.vCases;exact ZoY 9 N O R M B P L j Q D C E A;exact ZoY 15 O M B P F L J I Q h.q.hv.2 C A D;obtain C|⟨C,K⟩|⟨C,K⟩|⟨C,K⟩:=h.bucket m;obtain E|⟨E,J,W,V,U,I⟩:=h.vCases;exact ZoY 11 N R O B f L j h.q.hc h.bi D A C E;exact ZoY 4 B O S F h.q.hc h.bi L I D J A C E;exact ZoY 8 N la P S B f R K C j D Q A;obtain E|⟨E,J,W,V,U,I⟩:=h.vCases;exact ZoY 7 N f R L B la P M C D Q A E
  exact ZoY 3 B P S F M C L J Q E I D A;exact ZoY 10 N R P S B f L j M K Q D A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FgZ (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):jmu z:=by
 have h:=pay ⟨84918714,74033449,-113937346,32512675,24456123,-56968658,-32560352,8104299,8095067,10,0,-12156442,55753,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qc6⟩⟩
 dsimp only [jmu,holds,coords,jvY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
