import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive1x80q0N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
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
private theorem qMO {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.FMm hc ha h
private theorem xx3 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.VLI hc ha h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _lX {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfX hc h
private theorem _l0 {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem xcJ {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.jI5 hc ha hz h
private theorem _lXa {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfXa hc ha h
private theorem _lB {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0<=d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uCJv (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F566 z:=le_refl (0:ℚ)
theorem uCJw (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F567 z:=le_refl (0:ℚ)
theorem uCJx (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F568 z:=le_refl (0:ℚ)
theorem uCJy (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .p 32 d E -> 0<=T0 32 z d+E*z.x23):F569 z:=le_refl (0:ℚ)
theorem uAfp (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F570 z:=le_refl (0:ℚ)
theorem uAwr (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F571 z:=
 let d:Line53:=⟨100000000,198080,-100000000,25981963,25404597,-50643760,-18580852,0,3461473,99257200,0,100000000,-10588189,2352121,163818,1300620,1054696⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDC1⟩)
theorem uCJz (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F572 z:=le_refl (0:ℚ)
theorem uCJ0 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F573 z:=le_refl (0:ℚ)
theorem uCJ1 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):F574 z:=
 let d:Line53:=⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDY⟩)
theorem uCJ2 (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F575 z:=
 let d:Line53:=⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDZ⟩)
theorem uCJ3 (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F576 z:=le_refl (0:ℚ)
theorem uCJ4 (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F577 z:=
 let d:Line53:=⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩
 qMO 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDM⟩)
theorem uCJ5 (z:wb9) (pay:∀ (d:Line53),ub6 .f 2048 d -> 0<=T0 2048 z d):F578 z:=le_refl (0:ℚ)
theorem uCJ6 (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):F579 z:=le_refl (0:ℚ)
theorem uCJ7 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):F580 z:=
 let d:Line53:=⟨65136461,63772822,-61216000,12780727,37219347,-49999925,-9718126,0,100000000,100000000,909092,100000000,-19966694,0,1899237,0,995118⟩
 _lC 1 d 569171 (by decide +kernel) (pay d 569171 ⟨by decide,by decide,by decide,uDDz⟩)
theorem uCJ8 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):F581 z:=le_refl (0:ℚ)
theorem uCJ9 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F582 z:=le_refl (0:ℚ)
theorem uCKA (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=T0 64 z d+C*z.mix):F583 z:=
 let d:Line53:=⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCgT⟩)
theorem uCKB (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 128 d C E -> 0<=T0 128 z d+C*z.mix+E*z.x23):F584 z:=le_refl (0:ℚ)
theorem uCKC (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):VoT z:=
 let d:Line53:=⟨100000000,40859986,-100000000,24954745,31661005,-56201932,-15905241,0,496686,0,0,100000000,-14316940,0,1166954,0,479856⟩
 _lC 1 d 935820 (by decide +kernel) (pay d 935820 ⟨by decide,by decide,by decide,uDEg⟩)
theorem uAfq (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):Xl5 z:=le_refl (0:ℚ)
theorem uAfr (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F587 z:=le_refl (0:ℚ)
theorem uCKD (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F588 z:=
 let d:Line53:=⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩
 xx3 2 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDI⟩)
theorem xVu (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=T0 32 z d+C*z.mix):xHr z:=
 let d:Line53:=⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDI⟩)
theorem uAwt (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F590 z:=
 let d:Line53:=⟨59791581,55231475,-64445593,22346732,29966911,-52296241,-31522997,1083253,10741052,100000000,1067278,-549563,17402,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDN⟩⟩)
theorem uCKE (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F591 z:=le_refl (0:ℚ)
theorem uCKF (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F592 z:=le_refl (0:ℚ)
theorem uCKG (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .a 128 d E -> 0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F593 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,25271515,24760803,-50000000,-8088722,1952683,3208911,-100000000,0,100000000,-23498557,1952683,4827088,88436,293978⟩
 _lXa 1 d 74508716 (by decide +kernel) ha (pay d 74508716 (by decide) (by decide) (by decide) uDDH)
theorem uCKH (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F594 z:=
 let d:Line53:=⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSj⟩⟩)
theorem VEU (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):VJq z:=
 let d:Line53:=⟨100000000,0,-100000000,9728234,90553559,-100000000,9446441,33560411,9528499,100000000,8960379,-56114112,-72835593,9451632,8020178,2681967,1752984⟩
 _lC 2 d 1391934 (by decide +kernel) (pay d 1391934 ⟨by decide,by decide,by decide,uDEZ⟩)
theorem qPY (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):qIq z:=
 let d:Line53:=⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBCw⟩)
theorem uCKJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F597 z:=
 let d:Line53:=⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩
 xcJ 1 d 0 88074 (by decide +kernel) ha hz (pay d 0 ⟨by decide,by decide,by decide,uBCw⟩)
theorem uCKK (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F598 z:=le_refl (0:ℚ)
theorem uCKL (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 128 d E -> 0<=T0 128 z d+E*z.x23):F599 z:=
 let d:Line53:=⟨100000000,71570432,-100000000,25103369,25308121,-50401808,-9000599,0,4817174,-100000000,0,100000000,-24316458,0,6004310,0,19656⟩
 _lX 1 d 100000000 (by decide +kernel) (pay d 100000000 (by decide) (by decide) (by decide) uDDh)
theorem uCKM (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F600 z:=le_refl (0:ℚ)
theorem uCKN (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F601 z:=le_refl (0:ℚ)
theorem uCKO (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E -> 0<=T0 64 z d+C*z.mix+E*z.x23):F602 z:=le_refl (0:ℚ)
theorem uAwv (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):Fgp z:=
 let d:Line53:=⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=1024) (by decide))⟩⟩)
theorem uAww (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):Fgp z:=
 let d:Line53:=⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=2048) (by decide))⟩⟩)
theorem uAwx (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F604 z:=le_refl (0:ℚ)
theorem uCKP (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F605 z:=le_refl (0:ℚ)
theorem uCKQ (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F606 z:=le_refl (0:ℚ)
theorem uAwy (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):VX5 z:=
 let d:Line53:=⟨100000000,100000000,-49054287,19142363,42957196,-62088700,-5712806,0,12600125,49043428,967965,100000000,-30998432,0,2200637,311915,714101⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDW⟩)
theorem uCKR (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F608 z:=le_refl (0:ℚ)
theorem uAwz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F609 z:=
 let d:Line53:=⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩
 _lC 1 d 1425091 (by decide +kernel) (pay d 1425091 ⟨by decide,by decide,by decide,uDCv⟩)
theorem uCKS (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F610 z:=le_refl (0:ℚ)
theorem uAw0 (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F611 z:=
 let d:Line53:=⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNV⟩)
theorem uAw1 (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F612 z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=512) (by decide))⟩)
theorem uCKT (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):jnm z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=1024) (by decide))⟩)
theorem uAw2 (z:wb9) (pay:∀ (d:Line53),ub6 .p 2048 d -> 0<=T0 2048 z d):F614 z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=2048) (by decide))⟩)
theorem uCKU (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F615 z:=
 let d:Line53:=⟨72478262,66892258,-78029519,14539117,48858384,-63396948,-12254780,0,3375823,100000000,1475878,-14809225,-26161117,0,2412018,0,1478027⟩
 _lB 1 d 0 803943 (by decide +kernel) (pay d 0 803943 ⟨by decide,by decide,by decide,uDCf⟩)
theorem uCKV (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F616 z:=le_refl (0:ℚ)
theorem uCKW (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F617 z:=le_refl (0:ℚ)
theorem uCKX (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F618 z:=le_refl (0:ℚ)
theorem uAw3 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=T0 64 z d+C*z.mix):F619 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qiD:JRulesB72 .d .psi 64 ⟨26996069,18981227,-22971422,5171360,13451320,-18622540,-3069928,0,448820,8600555,448302,710741,-7970164,0,743398,0,185958⟩ 553843 0:=by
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
  have J:=h.bi
  have K:=h.q.hr
  have M:=h.limit
  have N:=h.q.hv.2
  have O:=h.q.he.2
  have P:=h.pay.pos
  have V:=h.q.hi
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,o,U,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨E,G,YG,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  obtain ⟨l,S,d,YE⟩|⟨l,S,d,YE,YB⟩:=uqn (mix) E (by decide);obtain j|j:=ubS h.q.hp (by decide) (0);obtain ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩:=h.ucJ;exact Zfj 26 YC o E U re x B P G YE I C J A V;exact Zfj 21 YA E U o re x B P G YE n I J A V;exact Zab 21 O f j E Q;exact Zab 21 O f j E Q;exact Zab 21 O f j E Q;exact Zab 21 O f j E Q;exact Zab 21 O f j E Q;obtain I|⟨I,Q⟩:=h.cash67;exact ZbF 0 F E U o j x B P G YE n I J A V;exact Zfj 20 E YA x B P G YE I o s j O J A V
  obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩:=h.ucJ;exact Zfj 24 YC E U o ue x B P G YB I J V un A;exact Zfj 25 YC E U o x B P n G YB J A V C un;exact Zdc 12 E Q f U x B P G YB s O J n I A V;exact Zdc 12 E Q f U x B P G YB s O J n I A V;exact Zdc 12 E Q f U x B P G YB s O J n I A V;exact Zdc 17 f W Q E U x B G YB J s O C n I A;exact Zdc 15 YA f W Q E U J s x B G YB n I A C;exact ZmQ 21 x B P n G YB o E U C M j ya O J V A
  obtain ⟨l,S⟩|⟨l,S,d⟩:=uhz (mix) E (by decide);obtain j|⟨j,YF⟩|j:=h.noGPay;exact Zin 18 az j E U G B P D n S J A um s F C;obtain I|⟨I,Q⟩:=h.cash67;exact yk 6 j I;exact ZmQ 23 G Q B h.pay.floor D S E o U K yn ya J s A F C;obtain ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩:=h.ucJ;obtain R|⟨R,g⟩:=h.cash67;exact yk 6 I R;exact Zin 15 g j G B S D az o E U K J s A F C;exact Zdc 13 E j Q G B D M o s O n S J V un A;obtain R|R|R|R|⟨R,g⟩|R|R|R:=h.ucM;exact yk 8 I R;exact gk 0 Q R
  exact Zin 8 G W B D J U F S E f n I R A C K;exact Zin 6 G R B D S M E U K J n s I A F C;exact Zin 5 G g B D E U F S M J N C K n I A;exact Zin 4 G R B D S E f U K F J N n I A C;exact Zdc 22 R G B D S E U F M J N C K n I A;exact Zdc 26 R G B D M S E U F J N K n I A C;obtain R|R|R|⟨R,g⟩|R|R|R:=h.zero67;exact yk 8 I R;exact gk 0 Q R;exact Zdc 21 R W E M U J s o G B D n S A C un;exact Zff 0 W g E U G B D S M J N C K n I A;exact Zin 27 W R G B E U F D S J N C K n I A;exact Zdc 23 R G B D S E U F M J N C K n I A
  obtain m|m:=step53 p (281);exact Zin 0 R G B D M S E U F J N K n I A C;exact Zfj 27 K E U o ue G B m D n S J V un A;exact Zin 7 G W B D S E f U s J N K n I A C;obtain R|R|R|⟨R,g⟩|R|R|R:=h.zero67;exact yk 8 I R;exact gk 0 Q R;exact Zdc 18 U R M E hz.hw o J s G B D S n I A F;obtain m|m|m|m|⟨m,YD⟩|m|m|m:=h.ucM;exact yk 8 I m;exact gk 0 Q m;exact Zdc 20 R g E J U G o re B D S n I m A K;exact Zin 6 G m B D S M E U K J n s I A F C;exact Zdc 19 m YD E U G B D S M J N C K n I A
  exact Zin 22 W m G B D S E U F J N K n I A C;exact Zdc 22 m G B D S E U F M J N C K n I A;exact Zdc 26 m G B D M S E U F J N K n I A C;exact Zin 23 W R G B D S E U F J N K n I A C;exact Zdc 23 R G B D S E U F M J N C K n I A;exact Zin 0 R G B D M S E U F J N K n I A C;obtain R|R|R|⟨R,g⟩|R|R|R:=h.zero67;exact yk 8 I R;exact gk 0 Q R;exact Zdc 18 U R M E hz.hw o J s G B D S n I A F;obtain m|m|m|m|⟨m,YD⟩|m|m|m:=h.ucM;exact yk 8 I m;exact gk 0 Q m;exact Zin 26 W g E J U G B S D o re n I m A K
  exact Zin 6 G m B D S M E U K J n s I A F C;exact Zdc 19 m YD E U G B D S M J N C K n I A;exact Zin 24 W m G B D S E U F J N K n I A C;exact Zdc 22 m G B D S E U F M J N C K n I A;exact Zdc 25 m G B D M S E U K J n s I A F C;exact Zin 25 W R G B D S E U K n J s I A F C;exact Zdc 24 R G B D S M E J U s F C K n I A;exact Zdc 27 R G B D M S E U K J n s I A F C;exact Zin 21 rb G B h.pay.floor av d D E o U K J s A F C
  obtain ⟨l,S⟩:=ugc (mix) E (by decide);obtain j|⟨j,YF⟩|j:=h.noGPay;exact Zae 12 F E j az YA hz.hw h.b0 N C;obtain I|⟨I,Q⟩:=h.cash67;exact yk 6 j I;exact ZmQ 22 G Q B h.pay.floor D S E o U K yn ya J s A F C;obtain ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩:=h.ucJ;exact Zin 19 az Q j av o E U G B S D J A s F C;exact Zdc 14 E j Q G B D M o s O n S J V un A;exact Zin 2 G W B D S M E U K F J N n I A C;exact Zin 3 G W B D n E U J M s S o O C A un;exact Zin 1 G W B D S E f U s J N K n I A C
  exact Zin 16 j W E G B M o s O S D n un J V A;exact Zin 17 j W E G B D M o s O n S un J V A
  obtain ⟨l,S⟩:=ugT (mix) E (by decide);exact Zin 20 rb G B h.pay.floor av S D E o U K J s A F C;obtain ⟨l,S,d⟩|⟨l,S,d⟩|⟨l,S⟩:=uqo (mix) E (by decide);obtain j|j:=ubS h.q.hp (by decide) (7);exact Zai 2 C E YC s j;obtain ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩|⟨I,Q,f,W⟩:=h.ucJ;exact Zdc 16 uv Q av G E uk kz s j B P d D J A V;exact ZbF 2 E G YA kz s j B P d D n I J A V;exact Zin 9 E G f Q YA B P D d s O n I A J h.b0;exact Zin 13 E G W f Q YA B D d J n I A s O V
  exact Zin 10 E G f Q YA B P D d s O J n I A V;exact Zin 11 E G W f Q YA B D d J s V n I A O;exact Zin 12 E G W f Q YA B D d J s V n I A O;obtain j|j:=ubS h.q.hp (by decide) (7);exact Zai 2 C E YC s j;exact Zfj 23 uv G E n uk kz s j B P d D J A V;obtain j|j:=ubS h.q.hp (by decide) (15);exact Zai 7 C l YC s j;obtain I|I:=ubV hb0 (by decide) (-3);exact ZbF 1 kz G S n I YC uk uv s B P D J A V;obtain R|⟨R,g⟩:=h.cash67;exact Zfj 22 YA G S I kz s j B P D n R J A V;obtain m|⟨m,YD,YH⟩:=h.fix;exact yk 6 R m
  exact Zin 14 g av G S I uk B D P R A j O J V YD
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m g hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,d,n,uk,ur,ue,s,x,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.q.hi
  have K:=h.q.hL
  have N:=h.bi
  have Q:=h.q.hv.1
  have S:=h.so
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,P⟩|⟨E,J,P⟩|⟨E,J⟩:=cost
  obtain ⟨R,M⟩|⟨R,M,O⟩:=ulh (ucN mix hp) E (by decide);obtain I|I:=hf;exact Zre 9 J M h.pay.floor D n W K B uk h.q.hK N A I g F m C;exact Zrf 1 E J M S I K D B W n Q N s x A C F m;obtain I|I:=hf;exact ZqW 20 R J S N I F D W K B O d un A C m;exact Zrf 2 E J S I K D B W O n Q N s x A C F m
  obtain ⟨R,M,O⟩:=uet (ucN mix hp) E (by decide);obtain I|I:=hf;exact ZqW 16 E S J D W K B O d g N I F A C m;obtain U|U:=h.far1 m more E;obtain j|j:=ubS h.q.hp (by decide) (34);exact Zah 1 C E S h.b0 I j V h.q.ha Q m;obtain f|⟨f,YA,YG,YF,YE,l⟩:=h.vCases;exact Zrg 21 E W S I n s x J D O K B j C N f F A;exact ZkL 25 E S I J K D B W O V N A C F m YA l;exact Zrg 20 E S I J K D B W O n Q N s x A C F U;obtain ⟨R,M,O⟩|⟨R,M⟩:=umh (ucN mix hp) E (by decide);obtain I|I:=hf
  exact ZqW 22 E P S N I F D W B M O d un A C m;obtain U|⟨U,o⟩|⟨U,o⟩|⟨U,o⟩:=h.bucket m;obtain j|⟨j,YD,YI,YC,YH,YB⟩:=h.vCases;exact Zre 21 B E P ut n ef I her h.q.hc D O M U N F j A;obtain f|f:=ubS h.q.hp (by decide) (32);exact Zai 19 C R YC I f YD m;exact ZqW 21 E P S h.q.hc D B M O f g N U A V YB F;exact Zrg 22 R P S I D B M O o n Q N s x A C F U;exact Zrg 24 R P S I D B W M O n Q N s x A C F U;exact Zrg 23 R P S I D B M O o n Q N s x A C F U;exact ZkM 15 P h.pay.floor n W K B M R gr hw her N A C d V F
  obtain ⟨R,M⟩:=uqh (ucN mix hp) E (by decide);exact Zre 23 P h.pay.floor n W K B M E gr hw her N A C d V F
  obtain ⟨R,M⟩:=uqi (ucN mix hp) E (by decide);exact Zre 22 J h.pay.floor n W K B M E gr hw her N A C d V F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,x,S,f,j,uk,g,o,m,n,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have F:=h.q.hc
  have K:=h.bi
  have N:=h.so
  have P:=h.q.hv.2
  have Q:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain J|J:=nu;exact ZqH 17 hs N J wx1 F B E hL wx3 j Q wx0 K D m n A C U;exact Zre 13 N hs wx1 F B S hL wx3 f P K J D wx0 A C U;obtain J|J:=nu;exact ZqH 18 hs N J wx3 F B E wx1 wx7 j Q wx0 K D m n A C U
  exact Zre 14 N hs wx3 F B S wx1 wx7 f P K J D wx0 A C U;obtain J|J:=nu;exact ZqH 19 hs N J wx3 F B E wx1 wx7 j Q wx0 K D m n A C U;obtain O|O:=ubS h.q.hp (by decide) (15);exact Zre 4 hk N wx3 F B S wx1 wx7 K A P x J wx0 O C U;exact ZqW 18 N hs S O ie f x wx3 F B wx1 wx7 K I A D;obtain J|J:=nu;exact Zrf 3 wx2 F B wx5 E lmu J N hs j rv I o C K D l A;obtain O|⟨O,YE⟩:=uca nuq;exact Zre 15 N hs wx2 F B S wx0 wx5 f P K J D O I A C;obtain V|⟨V,YD,YC,YB,YA,s⟩:=h.vCases
  exact ZqW 23 g S uk o hs re wx2 F B wx5 wx0 K D I A V;exact ZqW 19 N hs wx2 F B E wx0 wx5 K I A C D rv V s
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-128+2*U67<=yW:=Zaf 15 y2 ur67;obtain W|W:=nu;exact ZqH 16 hs N W y71 w71 lmu B E d hL j Q K D m n A C I;exact ZkM 0 rv N hs y71 S lmu w71 W f o B d K D I C A
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have D:=h.q.hv.1
  have F:=h.q.hv.2
  have I:=h.q.hL
  have K:=h.q.hc
  have M:=h.pay.pos
  have N:=h.bi
  have R:=high.w2
  have W:=h.q.hi
  have l:=h.so
  have YD:=h.pay.pole.1
  have YG:=h.b0
  have YH:=h.q.ha
  have YN:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨J,Q,f,YJ⟩|⟨J,Q,f⟩|⟨J,Q,f⟩|⟨J,Q⟩|⟨J,Q,f,YJ⟩|⟨J,Q,f⟩|⟨J,Q,f,_⟩|⟨J,Q⟩:=one
  obtain ⟨V,S,U,o⟩:=wcn (extra) J (by decide);exact Zaa 7 D YH J B l F hw YG hg
  obtain ⟨V,S,U⟩:=wco (extra) J (by decide);exact Zaa 14 D YH J B l F hw YG hg
  obtain ⟨V,S,U⟩:=uqj (extra) J (by decide);exact Zre 11 l d la J av B hw f K M U Q C YG D hg A
  have ineq:=ex rfl rfl E J
  obtain ⟨V,S⟩:=uqk (extra) J (by decide);obtain P|P:=ubS h.q.hp (by decide) (28);exact Zrg 26 Q K M ineq I l YG YD av J A D B yn ya P C hg;obtain O|O:=step53 k (35);exact ZkL 27 J d av B l ie P Q K M ineq I YG E A O D;obtain j|⟨j,YF⟩:=h.cash67;exact ZkL 26 J l av B Q K M ineq I d hg N P C un A W;exact ZkM 11 YF M Q K ineq I av B l J P C N E O A W
  obtain ⟨V,S,U,o⟩:=uql (extra) J (by decide);obtain P|P:=ubS h.q.hp (by decide) (25);exact Zrg 27 YJ K M YD Q o la J av B yn ya D YG P A C hg;exact Zre 0 J l B av d uv ie P YJ K M o Q N E A W
  obtain ⟨V,S,U⟩:=uqm (extra) J (by decide);obtain P|P:=ubS h.q.hp (by decide) (22);exact Zre 2 J d av la B f K M U I P D W YG C hg A;obtain O|O:=step53 e (0);exact Zre 1 J d av B l f K M I U E N ie P O A W;exact ZqW 17 J l f K M I YD U uv F P O N E A W
  obtain ⟨V,S,U,_⟩:=uiO (extra) J (by decide);obtain ⟨P,m⟩|⟨P,m,YE,YC⟩|⟨P,m,YE,YC⟩|⟨P,m,YE,YC,YP⟩|⟨P,m,YE,YC,YP⟩:=h.ubv high;obtain O|⟨O,n⟩:=h.cash67;exact yk 6 P O;exact ZkM 17 R n h.pay.floor J B lm av uv F N f K Q U C A E;obtain O|O:=ubS h.q.hp (by decide) (21);obtain j|j:=step53 p (194);obtain YB|YB:=ubS h.q.hp (by decide) (20);exact Zaj 6 C lm YB F D YH hg;exact Zre 18 ie R m YC YE N J B YB f K Q U d P A E;exact Zre 7 B R J N YE lm O av f K j d Q U E A un
  obtain ⟨j,YF⟩|j|⟨j,YF,YQ,YK⟩|⟨j,YF,YQ,YK⟩:=h.ueM high;exact yk 8 P j;exact Zre 26 f YC K Q U J ie B O h.q.he.1 N d P A j W E;obtain YB|YB:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YB YF;exact Zre 19 m YE YK J B ie O f K Q U N d P A W E;exact Zre 5 B m YK J YE ie O f K Q U N d P A W E;obtain O|⟨O,n,YA,g,YI,YO⟩:=h.vCases;obtain j|j:=ubS h.q.hp (by decide) (20);exact Zaj 25 C F m lm j YH hg;obtain YB|YB:=step53 i (0);exact Zre 27 f YC K Q U J B lm j N d P YB A C E O
  exact gk 8 C m O YB;exact Zag 9 C YE R W n O;exact ZkM 4 m YC J B lm f K Q U N ie F d P A D E;obtain O|O:=ubS h.q.hp (by decide) (25);obtain j|j:=ubS h.q.hp (by decide) (21);exact Zak 22 D B m lm j ie F hg;exact Zre 24 f K YC N J B lm ie D Q U j h.q.he.1 d P A E;exact Zre 25 f YC B J YN N ie D K Q U d P A O h.q.he.1 E
  obtain ⟨V,S⟩:=ued (extra) J (by decide);obtain ⟨P,m⟩|P:=se E J;simp only at m;obtain ⟨O,n⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g,YI⟩|⟨O,n,YA,g,YI⟩:=h.ubv high;obtain j|⟨j,YF⟩:=h.cash67;exact yk 6 O j;exact ZkM 18 R YF h.pay.floor J B lm av uv F N m K I S C A E;exact ZkM 12 YA g J B R m K I S C N F d O A D E;obtain j|j:=ubS h.q.hp (by decide) (20);exact Zaj 25 C F n lm j YH hg;exact ZkM 1 YN g B J R m K I S N ie uv d O A C E;exact ZkM 5 n g J B lm m K I S N ie F d O A D E
  exact ZkM 6 n g J B lm m K I S N ie C d O A D E;obtain ⟨O,n⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g⟩|⟨O,n,YA,g,YI⟩|⟨O,n,YA,g,YI⟩:=h.ubv high;exact Zrf 4 R n h.pay.floor av P N F lm B Q K yn ya S I C A E;exact ZkM 13 YA g P B R Q K I S C N F d O A D E;exact ZkM 2 YN g B P R Q K I S N ie uv d O A C E;exact ZkM 7 n g P B lm Q K I S N ie F d O A D E;exact ZkM 7 n g P B lm Q K I S N ie F d O A D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YM⟩|s:=hb2 E;exact Zre 16 l s B la d av y M x y2 I D YG C W E A;exact Zre 10 l s B la d av y M x y2 YM D YG C W E A;obtain ⟨V,S⟩|⟨V,S,U,o⟩|⟨V,S,U,o⟩|⟨V,S,U,o,YL⟩|⟨V,S,U,o,YL⟩:=h.ubv high;obtain P|⟨P,m⟩:=h.cash67;exact yk 6 V P;exact Zre 8 h.pay.floor uv m av s R B lm N M y I x y2 C A E;obtain P|P:=step53 p (53);exact Zre 20 S o s U B y x y2 I N d V P A F D E;obtain O|⟨O,n,YA,g,YI,YO⟩:=h.vCases
  exact Zrg 25 lm o s U B N y x P I y2 d yn ya V A E O;exact Zre 6 B o s R y x I YD y2 N F n A C YO E O;obtain P|⟨P,m,YE,YC,YP,YR⟩:=h.vCases;exact Zrf 0 y o x I s B lm yn ya y2 N S d V A C E P;exact Zag 9 C U R W m P;exact ZkM 8 S o s B lm y x I y2 N ie F d V A D E;exact ZkM 8 S o s B lm y x I y2 N ie F d V A D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain s|⟨s,YM,YS⟩|s:=hb3 E;exact Zre 17 l s B la d av y M cm y2 I D YG C W E A;obtain V|V:=ubS h.q.hp (by decide) (63);exact Zal 26 C lm V F D YH E;exact Zre 3 s d l av R B y M cm y2 YM E V C N W A;obtain ⟨V,S⟩|⟨V,S,U,o⟩|⟨V,S,U,o⟩|⟨V,S,U,o,YL⟩|⟨V,S,U,o,YL⟩:=h.ubv high;exact ZkM 16 R S h.pay.floor s B lm av N F y cm y2 I un C A E;exact ZkM 14 U o s B R y cm I y2 C N F d V A D E;exact ZkM 3 YN o B s R y cm I y2 N F uv d V A C E
  exact ZkM 9 S o s B lm y cm I y2 N ie F d V A D E;exact ZkM 10 S o s B lm y cm I y2 N ie C d V A D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zre 12 l d la av R B lm y M E x y2 I N C W A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xR9 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xAY z:=by
 have h:=pay ⟨26996069,18981227,-22971422,5171360,13451320,-18622540,-3069928,0,448820,8600555,448302,710741,-7970164,0,743398,0,185958⟩ (553843) (0) ⟨by decide,by decide,by decide,qiD⟩
 dsimp only [xAY,holds,coords,xHY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FjU (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):FzL z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fqf (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):Fic z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zJX:MixRules62 .psi 2048 ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ 21071:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hv.2
  have F:=h.pay.pos
  have G:=h.q.hL
  have I:=h.bi
  have J:=h.q.hX
  have K:=h.cz
  have P:=h.q.hr
  have S:=h.q.he.2
  have U:=h.q.hi
  have j:=h.q.he.1
  have s:=h.limit
  have l:=h.pay.pole.1
  have YD:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,O,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨d,M,YA,x⟩|⟨d,M,YA,x,YH⟩:=uqn (mix) C (by omega);obtain R|⟨R,YC⟩:=h.cash67;obtain ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩:=h.ucJ;exact yk 8 R N;obtain V|V:=ubS h.q.hp (by omega) (0);obtain YF|YF:=step53 i (0);exact Zmr 15 P C O m re x f K F W A g un D I h.b0;obtain YE|YE:=step53 k (-1);exact Zmr 16 x f K F W YD d A D l ez B P uk YE YF;exact Zmr 17 x f K F W A m ez E D l I C P YE YF;exact Zmr 18 x f K F W A D O V ez kz uv g R I U
  exact ZjN 22 C Q o O x f K F W A D ez S I g R U;exact ZjN 22 C Q o O x f K F W A D ez S I g R U;exact ZjN 22 C Q o O x f K F W A D ez S I g R U;exact ZjN 27 o n Q C O x f I ez B K W A D g R S;exact Zio 0 o n Q C O x f K W A D I ez S g R B;obtain N|N:=ubS h.q.hp (by omega) (0);obtain V|V:=ubS h.modT (by omega) (0);exact Zab 7 B m N V R;exact Zmr 14 YB C O m re x f K F W A V un D I U;exact Zmr 13 C YD x f I K F W A D R m ez N S U;exact ZjN 23 YD C O m ue YH f F W x lev A D I U l un
  obtain ⟨d,M⟩|⟨d,M,YA⟩:=uhz (mix) C (by omega);obtain R|⟨R,YC⟩|R:=h.noGPay;exact Zan 27 lev j R az C YD hz.hw h.b0 E B;exact Zpi 8 M YC J h.pay.floor D G C lev K A av m O j P I E B;obtain ⟨N,Q⟩|⟨N,Q⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩|⟨N,Q,o,n⟩:=h.ucJ;exact Zpi 3 ez Q R av m I C O hz.hw M J D G lev K A P B;exact Zpi 2 C R Q M J G s m ez S K D A g lev I U un;exact Zpi 13 M J n D G C lev O m K A s I E P g N B;exact Zpi 14 M J n D G C lev K I s O ue A m S g B un
  exact Zpi 17 hz.hw n o C O re M J D G lev K A I E g N B;exact Zpi 4 O n C M J D G lev s m ez S K A g I un U;obtain V|V|V|⟨V,YG⟩|V|V|V:=h.zero67;exact yk 8 N V;exact gk 0 Q V;exact Zpi 12 M J V D G C lev K A s I O E P g N j B;exact Zpi 11 M J YG D G C lev s I O ez E K A B g N P;exact Zpi 16 n V M J D G C lev O j K A I E g N B P;exact Zpi 9 M V J G D C lev s O ez I E K A B g N P;exact Zpi 10 M V J G D C lev K s A O ez I E g N B P;exact Zpi 15 YA rb h.pay.floor J G D M C lev az O m j A um I E B
  obtain ⟨d,M⟩:=ugc (mix) C (by omega);obtain R|⟨R,YC⟩|R:=h.noGPay;exact Zam 10 j C R az YD hz.hw h.b0 lev E B;exact Zpi 5 M YC J h.pay.floor K D G C lev A av m O j P I E B;exact Zpi 6 M J R G D C lev O m P K A av un l I E B
  obtain ⟨d,M⟩:=ugT (mix) C (by omega);exact Zpi 7 M rb h.pay.floor az J G D C lev O m j K A um I E B;obtain ⟨d,M,YA⟩|⟨d,M,YA⟩|⟨d,M⟩:=uqo (mix) C (by omega);exact ZjN 25 YD D g C uk YB kz ez YA M K F A G lev I U;exact ZjN 26 YD D g C uk YB kz ez YA J F M A G lev I U;exact ZjN 24 YD M D g d uk YB kz ez J K F A G I lev U
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 W V hw hf hp cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,g,um,o,j,f,l,ur,ue,m,n,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hX
  have E:=h.q.hL
  have F:=h.pay.pos
  have K:=h.q.hi
  have M:=h.q.he.1
  have O:=h.q.hc
  have Q:=h.cz
  have S:=h.bi
  have U:=h.q.hv.2
  have x:=h.so
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,R⟩|⟨B,C,R⟩|⟨B,C⟩:=cost
  obtain ⟨N,I⟩|⟨N,I,P⟩:=ulh (ucN mix hp) B (by omega);obtain J|J:=hf;exact Zfl 10 lf I h.pay.floor C D E J W lev f Q O A S l g V U K;exact Zrh 26 B I C x J D Q F O E f d W lev h.b0 A K m n M;obtain J|J:=hf;exact Znb 11 N C x P D o j V M S Q F O E J K W lev;exact Zrh 25 B C x J P D Q F O E f d W lev h.b0 A K m n M
  obtain ⟨N,I,P⟩:=uet (ucN mix hp) B (by omega);obtain J|J:=hf;exact Znb 10 B x P D o j V M S Q F C O E J K W lev;exact Zrh 18 B x J P D Q F C E W lev O f d A S m n M h.b0;obtain ⟨N,I,P⟩|⟨N,I⟩:=umh (ucN mix hp) B (by omega);exact Znb 13 B R x P D S Q F O I gr her lev o j V M K;exact Zfl 16 I D Q h.pay.floor f R E s A N gr hw her lev S j V U K
  obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by omega);exact Zfl 15 I D Q h.pay.floor f R E s A B gr hw her lev j V U S h.b0
  obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by omega);exact Zfl 14 I D Q h.pay.floor f C E s A B gr hw her S lev j V U K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P V hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  obtain ⟨g,s,x,W,j,f,d,m,o,S,U,ay,n,l⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step P
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by omega);obtain E|E:=nu;exact ZhS 15 E J hs wx3 xmu K A wx1 I f O N lmu wx0 C P lev D S U B;exact Zfl 17 wx3 hX J hs W j V B K A wx1 I N lmu E D wx0 P lev;obtain E|E:=nu;exact ZhS 16 E J hs wx7 xmu K A wx3 I f O N wx1 C wx0 D S U P lev B
  exact Zfl 18 wx7 wx2 J hs W j V B K A wx3 I N wx1 E D wx0 P lev;obtain E|E:=nu;exact ZhS 17 E J hs wx7 xmu K A wx3 I f O N lmu wx0 C D S U P lev B;exact Zfl 19 wx7 wx2 J hs W j V B K A wx3 I N lmu E wx0 P lev D;obtain E|E:=nu;exact ZhS 18 wx5 xmu A J N K lmu E F wx2 I hs V o lev m h.q.hr C S U D;exact Znb 12 lev wx5 wx1 wx2 wx0 F K A J hs I N m rv h.q.hr C B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67;obtain Q|Q:=nu;exact ZhS 14 hs J hk Q w71 y71 lmu hL hX K A f O n C D S U B F lev;exact Zfl 9 w71 xmu K A J hs y71 N n lmu W Q m rv V F lev B D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hX
  have K:=h.pay.pole.1
  have M:=h.q.hL
  have N:=h.q.hi
  have O:=h.cz
  have P:=high.w2
  have R:=h.pay.pos
  have V:=h.bi
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,l⟩|⟨I,l⟩|⟨I,l⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,J,Q,YA⟩|⟨D,J,Q⟩|⟨D,J,Q⟩|⟨D,J⟩|⟨D,J,Q,YA⟩|⟨D,J,Q⟩|⟨D,J,Q,_⟩|⟨D,J⟩:=one
  obtain ⟨x,f,n,YE⟩:=wcn (extra) D (by omega);exact Zan 15 B h.q.ha D A g h.q.hv.2 hw h.b0 hg lev
  obtain ⟨x,f,n⟩:=wco (extra) D (by omega);exact Zan 16 B h.q.ha D A hg lev g h.q.hv.2 hw h.b0
  obtain ⟨x,f,n⟩:=uqj (extra) D (by omega);exact Zrh 22 hw d g D A n F R O J Q E hg lev K h.b0 av yn ya B
  obtain ⟨x,f⟩:=uqk (extra) D (by omega);exact Zrh 16 D lev g A f F J M hg O R E av B h.b0 K N yn ya C
  obtain ⟨x,f,n,YE⟩:=uql (extra) D (by omega);exact Zrh 17 D g A YE Q O R YA E av B J hg lev h.b0 K N yn ya C
  obtain ⟨x,f,n⟩:=uqm (extra) D (by omega);obtain U|U:=ubS h.q.hp (by omega) (716);exact Zrh 21 d g D U A n J O R Q E M K h.b0 av B yn ya hg lev;exact Zrh 23 lev D g A M hg n J O R Q E av B h.b0 K N yn ya C
  obtain ⟨x,f,n,_⟩:=uiO (extra) D (by omega);obtain ⟨U,j⟩|⟨U,j,YC,s⟩|⟨U,j,YC,s⟩|⟨U,j,YC,s,YG⟩|⟨U,j,YC,s,YG⟩:=h.ubv high;exact Zfl 26 P j h.pay.floor av D A lm n F Q I lev O E J d C V N;exact Zfl 11 j s D A P n F Q I lev O J E V N ut U C B;exact Zfl 20 high.w5 j s lm D P d n F Q I lev O J E V N ut U;exact Zfl 23 j s D A lm n F O J Q I lev E ut U V d B C;exact Zfl 23 j s D A lm n F O J Q I lev E ut U V d B C
  obtain ⟨x,f⟩:=ued (extra) D (by omega);obtain ⟨U,j⟩|U:=se I D;simp only at j;obtain ⟨S,W⟩|⟨S,W,o,m⟩|⟨S,W,o,m⟩|⟨S,W,o,m,YB⟩|⟨S,W,o,m,YB⟩:=h.ubv high;obtain YD|⟨YD,YF⟩:=h.cash67;exact yk 6 S YD;exact Zri 0 P YF av D A lm f F M O j E S I lev d C V N;exact Zfl 12 W m D A P f F M j I lev O E V N ut S C B;exact Zfl 21 high.w5 W m lm D P d f F M j I lev O E V N ut S;exact Zfl 24 W m D A lm f F M O j E I lev ut S V d B C;exact Zfl 24 W m D A lm f F M O j E I lev ut S V d B C
  obtain ⟨S,W⟩|⟨S,W,o,m⟩|⟨S,W,o,m⟩|⟨S,W,o,m,YB⟩|⟨S,W,o,m,YB⟩:=h.ubv high;exact Zfl 27 P W h.pay.floor av U A lm f F O J M I lev E d C V N;exact Zfl 13 W m U A P f F M O J I lev E V N ut S C B;exact Zfl 22 high.w5 W m lm U P d f F M O J I lev E V N ut S;exact Zfl 25 W m U A lm f F M O J E ut S I lev V d B C;exact Zfl 25 W m U A lm f F M O J E ut S I lev V d B C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zrh 19 A g P y2 F y M l I lev O R av yn ya V K C N B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zrh 20 A g P y2 F y M cm I lev O R av yn ya V K C N B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zrh 24 y2 F g av P A lm I O R y M V l K yn ya lev C N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBi (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=T0 2048 z d+C*z.mix):qRd z:=by
 have h:=pay ⟨18634892,15617016,-22356506,4711866,12361245,-17072971,-3440298,0,862944,23476774,271738,1832332,-6601110,456817,641892,122477,393311⟩ (21071) ⟨by decide,by decide,by decide,zJX⟩
 dsimp only [qRd,holds,coords,qKx,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qb3:MixRules62 .aux 1024 ⟨81305358,75313000,-114999980,29242082,28258033,-57499975,-6949228,0,20996832,124244993,0,14205828,-25967050,6866215,1567203,0,306506⟩ 1129319:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have G:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have P:=h.q.hr
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,S,M,d,s,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,D,YB,Q⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩:=cost
  obtain ⟨j,K,n,V⟩|⟨j,K,n,V,YA⟩:=uqn (mix) A (by decide);obtain O|⟨O,l,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨R,N⟩|⟨R,N⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩:=h.ucJ;exact Zgt 9 h.q.hs W ue A M Q D V J I R B C O;obtain g|g:=step53 i (0);exact Zgt 8 h.q.hK A M re Q D V I m W B J h.b0 O;exact Zgt 6 Q h.so A D V I m W B x h.q.hv.2 P h.q.hK g;exact ZbT 24 A N U M Q D V J I m W B o C O;exact ZbT 24 A N U M Q D V J I m W B o C O;exact ZbT 24 A N U M Q D V J I m W B o C O
  exact ZbT 24 A N U M Q D V J I m W B o C O;exact ZbT 24 A N U M Q D V J I m W B o C O;exact Zgt 7 Q D V J I A F B S W x d O C;exact Znc 23 S d s M A Q D YA J V F B W C;obtain ⟨j,K⟩|⟨j,K,n⟩:=uhz (mix) A (by decide);obtain O|⟨O,l⟩|O:=h.noGPay;exact Zae 11 E A O az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zgt 1 E P A M S D G K J I O B W C;obtain ⟨R,N⟩|⟨R,N⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩|⟨R,N,U,f⟩:=h.ucJ;exact Zgt 1 E P A M S D G K J I R B W C;exact ZbT 25 A N D G K J I m B h.limit S x uv C W
  exact Zgt 2 E P A M S D G K J I m B C W;exact Zgt 2 E P A M S D G K J I m B C W;exact Zgt 2 E P A M S D G K J I m B C W;exact Znc 27 ue A M S E D G K J I m B C W;exact Zgt 2 E P A M S D G K J I m B C W;exact Zgt 0 E P A M S D G n J K F B W C
  obtain ⟨j,K⟩:=ugc (mix) A (by decide);obtain O|⟨O,l⟩|O:=h.noGPay;exact Zae 16 E A O az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zgt 4 E P A M S D G K J I O B W C;exact Zgt 3 E P A M S D G K J I F B W C
  obtain ⟨j,K⟩:=ugT (mix) A (by decide);exact Zgt 5 E P A M S D G K J I F B W C;obtain ⟨j,K,n⟩|⟨j,K,n⟩|⟨j,K⟩:=uqo (mix) A (by decide);exact Znc 25 h.so D A s d x G h.b0 n m F I B C;exact Znc 24 h.so D A s d x G h.b0 n m F K B C;exact Znc 26 h.so D j s d x G h.b0 K m F I B C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,d,f,m,j,s,x,g,V,W,ay,Q,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.he.1
  have J:=h.q.hL
  have K:=h.cz
  have S:=h.so
  have U:=h.b0
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,O⟩|⟨B,D,O⟩|⟨B,D⟩:=cost
  obtain ⟨N,I⟩|⟨N,I,M⟩:=ulh (ucN mix hp) B (by decide);obtain E|E:=hf;exact Znd 9 D J I S h.bi K s o A Q E P h.q.he.2 R C;exact Zne 9 B D S E J I K j U A V W Q P F C R;obtain E|E:=hf;exact Znd 12 F N D S P J M f A U K Q E R C;exact Zne 10 B D S E J M K j U A V W Q P F C R
  obtain ⟨N,I,M⟩:=uet (ucN mix hp) B (by decide);obtain E|E:=hf;exact Znd 10 F B S P D J M f A U K Q E R C;exact Zne 1 B S E D J M K j U A V W Q P F C R;obtain ⟨N,I,M⟩|⟨N,I⟩:=umh (ucN mix hp) B (by decide);obtain E|E:=hf;exact Znd 13 F B O S P I M f A U K Q E R C;exact Zne 11 O I M K j S E V W U A her Q R P F C;exact Znd 17 O J I f A h.bi K Q gr N hw her P n C
  obtain ⟨N,I⟩:=uqh (ucN mix hp) B (by decide);exact Znd 15 O J I h.bi K Q gr B hw her m P n A C
  obtain ⟨N,I⟩:=uqi (ucN mix hp) B (by decide);exact Znd 14 D J I h.bi K Q gr B hw her m P n A C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O N hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,l,S,g,m,uk,W,ue,U,V,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step O
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;exact ZpO 18 hk D I wx1 hL wx3 S A J wx0 K O E N B U V C;exact ZkN 26 B hk I N wx1 hL wx3 S A K J D wx0 E O C;obtain D|D:=nu;exact ZpO 19 hk D I wx3 wx1 wx7 S A J wx0 K O E N B U V C
  exact ZkN 27 B hk I N wx3 wx1 wx7 S A K J D wx0 E O C;obtain D|D:=nu;exact ZpO 20 hk D I wx3 wx1 wx7 S A J wx0 K O E N B U V C;obtain P|⟨P,d,x,s,o,f⟩:=h.vCases;exact ZkN 20 hk I wx3 wx1 wx7 S A K J D C wx0 E B O P;exact ZkN 18 hk P I N wx3 wx1 wx7 K J A D wx0 E f O C;obtain D|D:=nu;exact Zne 4 hk lmu D I wx2 m W wx5 K J N B A F E h.q.hr C;exact Znd 11 B hk I N wx2 wx0 wx5 K J A W E h.q.hr F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-4096+2*U67<=yW:=Zaf 0 y2 ur67;obtain Q|Q:=nu;exact Zne 6 y71 w71 lmu Q I hs rv K J A m j N n F B C;exact ZkN 19 hk I y71 lmu w71 K J Q A W rv j F N B C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have I:=h.q.hi
  have M:=h.cz
  have P:=h.q.hL
  have R:=high.w2
  have S:=h.q.hv.1
  have f:=h.bi
  have j:=h.b0
  have o:=h.so
  have YB:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,s⟩|⟨K,s⟩|⟨K,s⟩:=h.bucket x
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY K;simp only[Main,ubq,auxSpec] at extra;obtain ⟨C,F,J,YC⟩|⟨C,F,J⟩|⟨C,F,J⟩|⟨C,F⟩|⟨C,F,J,YC⟩|⟨C,F,J⟩|⟨C,F,J,_⟩|⟨C,F⟩:=one
  obtain ⟨m,V,N,YF⟩:=wcn (extra) C (by decide);exact Zaa 11 S h.q.ha C A o YB hw j x
  obtain ⟨m,V,N⟩:=wco (extra) C (by decide);exact Zaa 18 S h.q.ha C A o YB hw j x
  obtain ⟨m,V,N⟩:=uqj (extra) C (by decide);exact ZkN 23 A n o C hw J N F M E B j av x g S
  obtain ⟨m,V⟩:=uqk (extra) C (by decide);exact ZkN 15 C o A F P V M j B x E av n D I g
  obtain ⟨m,V,N,YF⟩:=uql (extra) C (by decide);exact ZkN 16 C o A YC F YF M j B x E av n D I g
  obtain ⟨m,V,N⟩:=uqm (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (358);obtain U|U:=step53 i (0);exact ZkN 17 C la A O J P N M B E av S j g U x;exact Zne 2 C o A J P N d B M j x E n S yn ya U;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zne 8 J P N d B f M C E A n O D U ay K I;exact Zne 3 C o A J P N d B M j x E n D U ya I
  obtain ⟨m,V,N,_⟩:=uiO (extra) C (by decide);obtain O|⟨O,YA,YK,YJ,YI,YH⟩:=h.vCases;obtain ⟨U,W⟩|⟨U,W,YE,YD⟩|⟨U,W,YE,YD⟩|⟨U,W,YE,YD,YG⟩|⟨U,W,YE,YD,YG⟩:=h.ubv high;exact ZkO 1 R av C A l J F N f M U E I K D O;obtain Q|Q:=ubS h.q.hp (by decide) (341);exact Zne 5 A f C R l Q J F N M d g O E x yn ya;exact ZkN 21 A C W J F N f M d g E K Q D I O;obtain Q|Q:=ubS h.q.hp (by decide) (341);exact Zne 7 W f C A l Q J F N M d g E x yn ya O;exact Znd 16 J N F f M d g C high.w5 E Q W K I O
  obtain Q|Q:=ubS h.q.hp (by decide) (341);exact Zak 26 S A W l Q n YB x;exact ZkO 0 J F N f M d g C A l E Q I K D O;obtain Q|Q:=ubS h.q.hp (by decide) (341);exact Zak 26 S A W l Q n YB x;exact ZkO 0 J F N f M d g C A l E Q I K D O;exact ZkN 22 A C R J F N f M YA B E YH n K I O
  obtain ⟨m,V⟩:=ued (extra) C (by decide);obtain ⟨O,YA⟩|O:=se K C;simp only at YA;exact ZkN 24 l C A R YA P V d B f M E n D K I;exact ZkN 25 l O A R F P V d B f M E n D K I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zne 12 R o A y y2 P j M av yn ya B n s K D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zne 13 R o A y y2 P j M av yn ya B cm n K D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zne 14 R o A y y2 P K j M av yn ya B n s D I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zhu (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=T0 1024 z d+C*z.mix):ztC z:=by
 have h:=pay ⟨81305358,75313000,-114999980,29242082,28258033,-57499975,-6949228,0,20996832,124244993,0,14205828,-25967050,6866215,1567203,0,306506⟩ (1129319) ⟨by decide,by decide,by decide,qb3⟩
 dsimp only [ztC,holds,coords,ztG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qay:Rules53 .a 128 ⟨5073772,5073772,20,1181276,1355475,-2536611,-324398,0,1014237,1505637,0,660338,-1124765,338078,69925,0,56345⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,S,uv,av,uk,x,m,yn,g,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hi
  have C:=h.q.hc
  have F:=h.q.he.2
  have K:=h.q.hL
  have N:=h.cz
  have P:=h.pay.pole.1
  have f:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,d,I,kz,s,l,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,E,R,G⟩|⟨D,E,R,G,Q⟩|⟨D,E⟩|⟨D,E,R⟩|⟨D,E⟩|⟨D,E,R⟩|⟨D,E,R⟩|⟨D,E⟩:=cost
  obtain ⟨M,J⟩|⟨M,J⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩:=h.ucJ;exact Zij 16 h.q.hs U m I D G E N C M B A;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zij 14 h.q.hs D I m G E N C S U B A;exact Zpf 17 h.limit V g D I m G E N C S U B A;exact ZaV 3 D J O I G E N S U C F B A;exact ZaV 3 D J O I G E N S U C F B A;exact ZaV 3 D J O I G E N S U C F B A;exact ZaV 3 D J O I G E N S U C F B A;exact ZaV 3 D J O I G E N S U C F B A
  obtain ⟨M,J⟩|⟨M,J⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩|⟨M,J,O,W⟩:=h.ucJ;exact Zij 17 h.q.hs U m I D Q E G C M B A;exact Zij 15 h.q.hs D I m Q E G C S U B A;exact ZaV 4 D J O I Q E S U G C F B A;exact ZaV 4 D J O I Q E S U G C F B A;exact ZaV 4 D J O I Q E S U G C F B A;exact ZaV 4 D J O I Q E S U G C F B A;exact ZaV 4 D J O I Q E S U G C F B A;obtain M|⟨M,J⟩|M:=h.noGPay;exact Zae 8 h.q.he.1 D M l h.so hz.hw h.b0 h.q.hv.2 A;exact Zij 12 f x D m I E K N C M B A
  obtain ⟨V,j⟩|⟨V,j⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩|⟨V,j,o,n⟩:=h.ucJ;exact Zij 6 D m I h.q.he.1 E K N C V B A;exact ZaV 5 D A j E K N C S h.limit m F U B;exact Zij 18 hz.hw D I d E K N C S B U A;exact Zij 10 f D I m E K N C S U B A;exact Zij 10 f D I m E K N C S U B A;exact Zij 10 f D I m E K N C S U B A;exact Zij 10 f D I m E K N C S U B A;exact Zij 11 f x D m I R K E C P B A;exact Zij 13 f x D m I E K N C P B A;exact Zij 8 h.so D s K R S P N h.b0 C F B A;exact Zij 7 h.so D s K R S P E h.b0 C F B A
  exact Zij 9 h.so D s K E S P N h.b0 C F B A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K n hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,J,R,s,W,S,f,P,Q,o,M,m⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hv.1
  have F:=h.q.hi
  have N:=h.q.hL
  have O:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩:=ucN cost hp
  obtain I|I:=hf;exact ZjL 15 B N J A h.so h.b0 h.cz O h.q.hK M D I F K;exact Zpg 26 C h.so I B N J A h.cz O h.b0 P Q M K F D;exact ZjL 16 C h.so N E J A h.cz h.b0 her gr M K D F;exact ZjL 12 C h.so B E J A h.cz h.b0 her gr M K D F;exact ZjL 18 D B N M gr C hw her O J A h.cz F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,d,g,U,x,f,l,n,j,V,W,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hv.1
  have D:=h.q.hi
  have E:=h.q.he.2
  have J:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step S
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,R,Q⟩|⟨F,K,R,Q⟩|⟨F,K,R⟩:=eqn;obtain C|C:=nu;exact Zmo 18 C hk O hL K N f F A V W J E P S D B;exact Zip 7 hk O hL K U A N P J E C F D B S;obtain C|C:=nu;exact Zmo 19 C hk O K Q N f F A V W J E P S D B;exact Zip 8 hk O K Q U A N P J E C F D B S;obtain C|C:=nu;exact Zmo 20 C hk O K Q N f F A V W J E P S D B;exact Zip 9 hk O K Q U A N P J E C F D B S;obtain C|C:=nu;exact Zmo 17 f hk j lmu C h.q.hs O R N V W P A I J D B
  exact ZjL 19 h.q.hs B hk F R N o n U A J I D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Zmo 16 y lmu F O hs N j U A E P V W m I D B;obtain C|⟨C,s⟩:=uca nuq;exact Zip 10 hk O lmu y U A N P F C m I E D B;exact Zip 17 h.q.hs n B hk j y F h.q.hr C N A m I D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,R,uv,av,uk,ur,ue,o,m,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.he.2
  have M:=h.q.hL
  have N:=h.cz
  have S:=h.b0
  have V:=h.q.he.1
  have n:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩:=h.bucket x
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,K,O,g⟩|⟨D,K,O⟩|⟨D,K,O⟩|⟨D,K⟩|⟨D,K,O,g⟩|⟨D,K,O⟩|⟨D,K,O,_⟩|⟨D,K⟩:=one;exact Zaa 8 A n D B h.so h.q.hv.2 hw S x;exact Zaa 15 A n D B h.so h.q.hv.2 hw S x;exact Zip 11 ie la h.so D B hw K O R C N E x S A;obtain P|P:=ubS h.q.hp (by decide) (57);exact Zpg 25 K M R C N la D E B o m P I S x A;exact ZjL 13 D h.so M K R C N P V S E J A F;obtain P|P:=ubS h.q.hp (by decide) (50);exact Zah 19 I D h.so S B P h.q.hv.2 n A x
  exact Zpg 19 o D m la B P g K R C N x E F S A;obtain P|P:=ubS h.q.hp (by decide) (44);exact Zpg 24 O M R C N la D E B o m P I S x A;obtain Q|Q:=step53 k (83);exact ZjL 14 D h.so ie P O M N R s E J S Q A;obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YD|YD:=step53 e (0);exact ZjL 17 A ie D P O M R C N E J Q F;exact Zpg 22 A O M R C N D E B l ay J P YD F;exact Zpg 13 D A B O M J R C N l m E I Q F;obtain ⟨P,U⟩|⟨P,U,YC,YB⟩|⟨P,U,YC,YB⟩|⟨P,U,YC,YB,YG⟩|⟨P,U,YC,YB,YG⟩:=h.ubv high
  exact Zpg 23 K O av D B W o m A N I P E J F;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact Zip 12 A K O N R s D E B W x Q I n;exact Zip 13 V B A D U Q O K N R s E J F;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact ZaB 16 I B high.w2 U W Q n x;exact Zip 18 high.w2 U D B W Q K O N R s E J F;exact Zip 14 U A D B W O K N R s E V F J;exact Zip 14 U A D B W O K N R s E V F J;obtain ⟨P,U⟩|P:=se J D;simp only at U;obtain ⟨Q,j⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA,YF⟩|⟨Q,j,d,YA,YF⟩:=h.ubv high
  exact Zpg 15 M K av D B W o m A N I Q E J F;exact Zip 16 d D W B M K A N R s n E J F;exact Zpg 21 A K M D B W I N R s o m E J F;exact Zip 15 j A D B W K M N R s E V F J;exact Zip 15 j A D B W K M N R s E V F J;exact Zpg 20 A K M R C P B W I N o m E J F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpg 17 M y R C la B W I N o m S f J F A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpg 18 M y R C la B W I N o m S cm J F A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YE|YE:=ubV hb0 (by decide) (26);exact Zpg 16 M y R C la B W J I N o m S f F A;exact Zpg 14 la YE cm B W y M R C I S N o m A F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQm (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):xve z:=by
 have h:=pay ⟨5073772,5073772,20,1181276,1355475,-2536611,-324398,0,1014237,1505637,0,660338,-1124765,338078,69925,0,56345⟩ ⟨by decide,by decide,by decide,qay⟩
 dsimp only [xve,holds,coords,xK7,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXw:MixRules62 .aux 1024 ⟨500,500,20,45,70,25,-2,0,10,-124244944,0,0,121453,0,0,0,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,P,n,m,av,Q,O,s,f,j,ay,cm,d⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,V,M,g,K,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨A,I,U,S⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩:=cost
  obtain ⟨F,G,N,R⟩|⟨F,G,N,R,W⟩:=uqn (mix) A (by decide);exact ZaL 13 h.q.hs K E B C O J D;exact ZaL 13 h.q.hs K E B C O J D;obtain ⟨F,G⟩|⟨F,G,N⟩:=uhz (mix) A (by decide);exact ZaL 1 E A O M J C B D;exact ZaL 1 E A O M J C B D
  obtain ⟨F,G⟩:=ugc (mix) A (by decide);exact ZaL 2 E A O M J C B D
  obtain ⟨F,G⟩:=ugT (mix) A (by decide);exact ZaL 12 E A O M J C B D;obtain ⟨F,G,N⟩|⟨F,G,N⟩|⟨F,G⟩:=uqo (mix) A (by decide);exact ZaL 6 E C B A K Q P D;exact ZaL 6 E C B A K Q P D;exact ZaL 8 E C B F K Q P D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 K n hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,W,M,U,S,x,P,V,f,Q,R,s,o,m⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨A,I⟩|⟨A,I⟩|⟨A,I,O⟩|⟨A,I,O⟩|⟨A,I⟩:=cost
  obtain ⟨D,J⟩|⟨D,J,N⟩:=ulh (ucN mix hp) A (by decide);exact ZbG 1 h.so h.b0 F B P M her E K C;linarith only[F,C,E,B,h.b0,h.so,M,K,her,D]
  obtain ⟨D,J,N⟩:=uet (ucN mix hp) A (by decide);linarith only[F,C,E,B,h.b0,h.so,M,K,her,A];obtain ⟨D,J,N⟩|⟨D,J⟩:=umh (ucN mix hp) A (by decide);linarith only[F,C,E,B,h.b0,M,K,ef,her,A];exact ZbG 3 F D B hw M her E K C
  obtain ⟨D,J⟩:=uqh (ucN mix hp) A (by decide);exact ZbG 4 F A B hw M her E K C
  obtain ⟨D,J⟩:=uqi (ucN mix hp) A (by decide);exact ZbG 5 F A B hw M her E K C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev I j hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,E,U,Q,P,n,V,S,F,N,O,m,K,f⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain C|C:=h.step I
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);exact ZbG 2 J hk hs F E A D I B;exact ZbG 2 J hk hs F E A D I B;exact ZbG 2 J hk hs F E A D I B;exact ZbG 2 J hk hs F E A D I B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-4096+2*U67<=yW:=Zaf 0 y2 ur67;linarith only[B,D,A,E,F,K,hk,hs,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,d,x,S,uk,g,ue,U,V,ay,s,rb⟩:=h.basics
  have B:=h.q.hv.1
  have C:=high.eq
  have D:=h.q.he.2
  have F:=h.q.hi
  have J:=h.q.hc
  have P:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have R:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨W,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,O⟩|⟨E,O⟩|⟨E,O⟩:=h.bucket R
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,auxSpec] at extra;obtain ⟨A,I,K,j⟩|⟨A,I,K⟩|⟨A,I,K⟩|⟨A,I⟩|⟨A,I,K,j⟩|⟨A,I,K⟩|⟨A,I,K,_⟩|⟨A,I⟩:=one
  obtain ⟨N,M,Q,n⟩:=wcn (extra) A (by decide);exact Zaa 11 B h.q.ha A C o h.q.hv.2 hw P R
  obtain ⟨N,M,Q⟩:=wco (extra) A (by decide);exact Zaa 18 B h.q.ha A C o h.q.hv.2 hw P R
  obtain ⟨N,M,Q⟩:=uqj (extra) A (by decide);exact Zrj 27 o S la A C hw J P B R D
  obtain ⟨N,M⟩:=uqk (extra) A (by decide);exact Zrj 24 o A la C S J P B F R D
  obtain ⟨N,M,Q,n⟩:=uql (extra) A (by decide);exact Zrj 25 o A la C S J P B F R D
  obtain ⟨N,M,Q⟩:=uqm (extra) A (by decide);exact Zrj 26 o A la C S J P B F R D
  obtain ⟨N,M,Q,_⟩:=uiO (extra) A (by decide);exact Zrk 9 J A S C W U V B F R D
  obtain ⟨N,M⟩:=ued (extra) A (by decide);obtain ⟨f,m⟩|f:=se E A;simp only at m;exact Zrk 10 J A S C W U V B F R D;exact Zrk 11 J f S C W U V B F R D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zrk 6 U V la C W S O P B F E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zrk 8 U V la C W S s P B F E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zrk 7 U V la C W S O P B F E D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wwc (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=T0 1024 z d+C*z.mix):zhh z:=by
 have h:=pay ⟨500,500,20,45,70,25,-2,0,10,-124244944,0,0,121453,0,0,0,0⟩ (0) ⟨by decide,by decide,by decide,zXw⟩
 dsimp only [zhh,holds,coords,zhQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zP6:EvenRules53 32 ⟨408799647,284989442,-328773433,145296068,100200302,-166510857,-139692921,0,34130860,70020417,0,0,480775,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,K,x,o,n,av,d,s,g,m,S,V,cm,l⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.so
  have F:=h.bi
  have O:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,j,G,U,f,P,ar⟩:=h.noG hz
  obtain J|J|J:=cost
  obtain R|R:=ubS h.q.hp (by decide) (1);obtain ⟨L,D⟩|⟨L,D⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩|⟨L,D,N,M⟩:=h.ucJ;linarith only[B,C,A,F,E,K,G,U,J];obtain I|I:=ubS h.q.hp (by decide) (0);obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);linarith only[B,C,A,F,E,W,K,G,J];exact ZtW 11 E J G I h.limit F Q S B K A;linarith only[B,O,C,A,F,E,K,G,I];obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZtW 12 E G J D P F I V B K A;exact ZtW 13 D J E B K I S A F h.b0 O
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZtW 12 E G J D P F I V B K A;exact ZtW 14 S I D G J E B F C K A;linarith only[B,C,A,F,E,K,G,P,J,D];linarith only[B,C,A,F,E,K,G,P,J,D];linarith only[B,C,A,F,E,K,G,P,J,D];linarith only[B,O,C,A,F,E,K,J,R];linarith only[B,h.q.he.1,C,A,F,E,K,G,J];linarith only[B,O,C,A,F,E,K,U,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 I O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨N,F,V,S,R,n,W,U,M,P,Q,m,j,f⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hv.2
  have D:=h.q.he.2
  have L:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain K|K:=ubV hb0 (by decide) (0)
  ·obtain E|E:=step53 i (0)
   ·obtain A|A:=step53 k (0)
    ·obtain J|J:=ubV hb0 (by decide) (-1)
     ·linarith only[B,D,C,h.q.hK,h.bi,L,F,I,A,J]
     ·linarith only[B,h.q.hv.1,h.q.hr,h.b0,L,F,M,I,E,A]
    ·linarith only[B,D,h.b0,h.bi,L,F,M,I,K,A]
   ·obtain A|A:=step53 k (-1)
    ·linarith only[B,h.q.hv.1,C,h.b0,L,N,F,I,O,A]
    ·linarith only[B,D,C,h.bi,L,F,I,K,E,A]
  ·linarith only[B,D,h.q.hi,C,h.bi,L,F,I,hw,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,J,um,l,g,av,uk,ur,ue,d,f,x,O,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.q.hi
  have C:=high.eq
  have I:=h.bi
  have K:=h.q.hv.1
  have M:=high.w2
  have Q:=h.so
  have R:=h.q.hc
  have V:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have U:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  obtain N|N:=ubV hb0 (by decide) (2)
  obtain D|D:=ubS h.q.hp (by decide) (12);exact Ziq 8 Q la N C J O D A h.b0 K U;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdd 13 N O C Q D A F x K I J B;obtain E|E:=step53 k (19);exact Zdd 9 C D N Q F f h.b0 J O U E K;linarith only[A,B,I,Q,J,O,U,N,D,E];obtain D|⟨D,P⟩|⟨D,P⟩|⟨D,P⟩:=h.bucket U;obtain F|F:=ubS h.q.hp (by decide) (11);obtain E|⟨E,W,s,o,n,m⟩:=h.vCases;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Ziq 11 B V N C S F I R J D E
  exact Zdd 11 S N V F j I L f R J D E;linarith only[R,A,B,I,J,U,M,N,F,E];obtain E|⟨E,W,s,o,n,m⟩:=h.vCases;linarith only[R,h.q.he.1,B,I,J,V,N,D,F,E];exact Ziq 12 R J I N C F j E W B D;exact Ziq 9 la Q M C S P D I J A B;obtain F|F:=ubV hb0 (by decide) (7);exact Ziq 7 C la F Q h.b0 J O A B K D;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdd 12 la M C S A h.b0 O D B J E x;obtain L|L:=ubV hb0 (by decide) (8);exact Zdd 10 C L Q I J E f O A B K D;linarith only[B,h.q.hv.2,I,J,O,j,M,V,D,L]
  exact Ziq 10 la Q M C S O P I J A B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qkx (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):qrg z:=by
 have h:=pay ⟨408799647,284989442,-328773433,145296068,100200302,-166510857,-139692921,0,34130860,70020417,0,0,480775,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zP6⟩⟩
 dsimp only [qrg,holds,coords,qsZ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qcV:JRulesB72 .z .skip 32 ⟨2606380407,2606380407,-2603922203,924818030,1156878793,-2081696683,-144905084,215346273,799392400,4000000010,0,290640552,-1135089689,0,167123733,7889536,12075423⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,o,um,P,uv,av,s,S,R,O,j,g,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have W:=h.q.hX
  have f:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,J,K,m,U,d,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨D,C,I,G⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩:=cost
  obtain N|⟨N,V,YC,YB,YA,l⟩:=h.vCases;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdC 16 h.q.hs O D K R I G P C E B N F;obtain Q|Q:=ubS h.q.hp (by decide) (0);exact ZdC 17 h.limit j M J D K x I G C F h.q.hv.1 B E;exact ZdC 10 h.so J d D P I G C h.b0 g Q h.q.he.2 F E N;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdC 11 O I G D C F B J o n m E N;exact Zac 3 j M V;exact ZdC 13 S O D K J R W C P f F E B;exact ZdC 14 S O D K J R W C P f F E B
  exact ZdC 15 S O D K J R W C P f F E B;exact ZdC 12 O W C f n m D U s P B F E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P Q hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,f,j,O,U,R,m,W,n,M,V,S,N,s⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain I|I:=hf;exact Zrl 6 h.b0 R S h.so C M O E F Q h.q.he.2 h.q.hK N I P D;exact Zrl 7 B C h.so I E R F O h.pay.pole.1 M D h.q.ha h.b0 N P K;obtain I|I:=hf;exact Zrl 1 R S B h.so M O E C F h.b0 Q K I D N P;exact Znf 11 B h.so I E C F M R h.q.hv.1 h.q.ha D h.b0 h.pay.pole.1 N K P;exact Zrl 2 R S B M J ef O E F h.b0 Q K N gr P D;exact Zrl 3 U M O E B N gr hw her Q h.q.hv.2 J F D;exact Zrl 4 U M O E B N gr hw her Q h.q.hv.2 C F D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,V,uk,s,ue,R,ya,m,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have K:=h.q.hc
  have O:=h.so
  have P:=h.b0
  have U:=h.q.hv.1
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,I⟩|⟨E,I,N,Q⟩|⟨E,I,N,Q⟩|⟨E,I,N⟩:=eqn
  have lh:=(logs rfl J).1 hL;obtain F|F:=nu;exact Zrm 20 F hk O hX I R E lh V U o S K D P B C;obtain W|⟨W,YA,l,g,d,n⟩:=h.vCases;exact Zrm 14 O V m R hk f hX I F D lh P E K W C S;exact Zrm 17 O R hk hX I lh P F E K B j W D S n;obtain F|F:=nu;exact Zrm 21 F hk O N Q R E I V U o S K D P B C;exact Zrm 15 O V m R hk f N Q I P F E K j C D S;obtain F|F:=nu;exact Zrm 22 F hk O N Q R E I V U o S K D P B C;exact Zrm 16 O V m R hk f N Q I P F E K j C D S
  have lz:=(logs rfl J).2 E;exact Znf 24 O R hk I N lz P s h.q.hr K j C B J D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zrm 19 hs E O y lmu xmu hX R V U o P D B x C J;exact Zrm 18 O R hk xmu y lmu P E rv s f B x J D C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,s,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.q.hX
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.q.hv.1
  have O:=high.w2
  have V:=h.b0
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,Q,P,YB⟩|⟨E,Q,P⟩|⟨E,Q,P⟩|⟨E,Q⟩|⟨E,Q,P,YB⟩|⟨E,Q,P⟩|⟨E,Q,P,_⟩|⟨E,Q⟩:=one
  have lz:=(logs rfl F).1 Q;exact Zaa 6 N o E B h.so h.q.hv.2 hw V hg;exact Zaa 13 N o E B h.so h.q.hv.2 hw V hg
  have lz:=(logs rfl F).1 Q;exact Znf 22 h.so s E m j la B hw l J P lz I hg V N;exact Znf 12 E B la J Q K M j s N m D I hg V C
  have lz:=(logs rfl F).1 Q;exact Znf 13 E B la P YB K j s N lz m D I hg V C;obtain U|U:=ubS h.q.hp (by decide) (11);obtain R|R:=step53 i (0);obtain W|W:=step53 e (0);exact Zan 4 N h.so E V B o R hg U W;exact Znf 14 E B la Q P h.bi s M j o m D I hg V W;exact Znf 26 s E m B la Q P M j o hg I V l N R;exact Znf 25 s E B h.so m Q P M ay V I l F U C K
  have lz:=(logs rfl F).1 Q;obtain U|⟨U,f,YO,YN,YM,YG⟩:=h.vCases;obtain ⟨R,S⟩|⟨R,S,n,x⟩|⟨R,S,n,x⟩|⟨R,S,n,x,YD⟩|⟨R,S,n,x,YD⟩:=h.ubv high;exact Zrl 10 O j E s B g J P lz I K F R C U;exact Znf 20 B R m j S E O J P lz I F C K N;exact Zrl 13 R m J P j E lz I B g o S F K U;exact Znf 19 B R m E S g J P lz ay I l F U C;exact Znf 19 B R m E S g J P lz ay I l F U C;exact Znf 15 B E O J P j f lz I D F l YG K U;obtain ⟨U,f⟩|U:=se F E;simp only at f
  obtain ⟨R,S⟩|⟨R,S,n,x⟩|⟨R,S,n,x⟩|⟨R,S,n,x,YD⟩|⟨R,S,n,x,YD⟩:=h.ubv high;exact Zrl 11 O j E s B g J f M l C I F R K;obtain W|⟨W,YF,YL,YK,YJ,YE⟩:=h.vCases;obtain YC|YC:=ubS h.q.hp (by decide) (10);exact Zrl 15 R n m E O g YC J f M j hg I N o;exact Znf 18 B R j E S m J f M I YC C K F W;exact Znf 17 B E O J f j YF M I D F l YE K W;exact Znf 16 B E O g j s S J f M m un I F K;obtain W|W:=ubS h.q.hp (by decide) (11);exact Zrl 14 R S m E B g W l J f M ay I hg N
  exact Zrl 12 R m J f M B E high.w5 ay I W l C F K;exact Znf 21 B R m E S g J f M ay I F l C K;exact Znf 27 s j U O B g J Q M m D I K F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Znf 23 h.so la s O B g j J y M K V D d F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YI,YH⟩|YA:=hb3 F;exact Zrl 8 YA B la J y K M j s N m D cm V F C;exact Zrl 5 la YA h.so O s j g y YH YI V cm F D K C;exact Zrl 0 s j YA O B g J y M m D cm F K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrl 9 O B la J y F M j s m D K N V d C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qkO (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):ja2 z:=by
 have h:=pay ⟨2606380407,2606380407,-2603922203,924818030,1156878793,-2081696683,-144905084,215346273,799392400,4000000010,0,290640552,-1135089689,0,167123733,7889536,12075423⟩ (0) (0) ⟨by decide,by decide,by decide,qcV⟩
 dsimp only [ja2,holds,coords,qte,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qky:uAos .skip 1024 ⟨4000000500,4000000500,-3999999980,1256629867,2743370248,-3999999975,-993533198,0,1865892652,4000000010,93778690,645983228,-1446676435,414315767,206300728,0,0⟩ 0 207157881:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,m,U,g,av,l,ur,ue,yn,d,ay,cm,rb⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.cz
  have F:=h.pay.pole.1
  have G:=h.q.hv.2
  have I:=h.pay.pos
  have K:=h.q.hL
  have R:=h.q.hi
  have s:=h.q.he.2
  have x:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨P,N,S,kz,j,Q,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  obtain ⟨A,J,o,n⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩:=cost
  ·have M:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,O,YD,YC,YB,YA⟩:=h.vCases
   ·obtain W|W:=ubS h.q.hp (by decide) (5)
    ·obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact ZfN 2 h.q.hK E M N A S re I J F C R B
     ·exact ZaS 27 R E h.limit U V d ue S A M I J B F C
    ·exact ZfN 0 E A M h.so I J U m h.b0 D C W s R
   ·exact ZfN 1 E M I J F A C N f P kz R D
  ·have M:-2048<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,O⟩|D:=h.noGPay
   ·exact Zae 11 x A D Q h.so hz.hw h.b0 G B
   ·exact ZpX 12 O h.pay.floor K Q M A hz.hw N P G E C B f
   ·exact ZpX 14 D Q A hz.hw N P G U K M B E F C
  ·have M:-2048<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,O⟩|D:=h.noGPay
   ·exact Zae 16 x A D Q h.so hz.hw h.b0 G B
   ·exact ZpX 13 O h.pay.floor K Q M A hz.hw N P G E C B f
   ·exact ZpX 15 D Q A hz.hw N P G U K M B E F C
  ·have M:-2048<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZpX 16 rb h.pay.floor Q A S N x K M E C m G B
  ·have M:-2048<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,O⟩:=h.neg hz
   ·exact Zkj 26 h.so U l P A h.q.hK I K M E h.b0 C s D
   ·exact Zkj 27 I K M U g P s E A C j R D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,f,V,N,M,Q,j,W,m,S,U,s,K,o⟩:=h.basics
  have C:=h.q.hL
  have D:=h.pay.pos
  have F:=h.q.hi
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  have J:-2048<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩:=cost
  obtain I|I:=hf;exact Zkk 5 A h.so D C I O M N V J R h.q.he.2 h.b0 K E;exact Zng 9 A h.q.he.1 h.so I D C F J R h.pay.pole.1 Q h.b0 S U h.q.hv.1 K E;exact Zkk 2 A h.so D C J R N M h.b0 O her K gr F E;exact Zkk 4 A ef D C J R N M h.b0 O her K gr E F;exact ZhT 7 h.pay.floor Q C N M J R K E A hw her O h.q.hv.2 F;exact ZhT 8 h.pay.floor Q C N M J R K E A hw her O h.q.hv.2 F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,m,Q,j,V,uk,o,l,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have F:=h.q.hc
  have J:=h.q.he.1
  have N:=h.q.hi
  have O:=h.cz
  have P:=h.pay.pole.1
  have x:=h.q.hv.1
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain E|E:=h.step R
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 E;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,I⟩,K⟩|⟨⟨B,I,S,n⟩,K⟩|⟨⟨B,I,S,n⟩,K⟩|⟨⟨B,I,S⟩,K⟩:=wms eqn lo eqn3 ud (by decide);obtain C|C:=nu;exact Zqa 27 hs J h.so C A N hL K h.b0 O P V B W f F x R;exact ZhT 14 A hk hs C U j Q m hL K O d F B R;obtain C|C:=nu;exact ZjC 0 hs J h.so C A Q V N I K h.b0 O B x W f F R;exact ZhT 15 A hk hs C U j Q m I K O d F B R;obtain C|C:=nu;exact ZjC 1 hs J h.so C A Q V N I K h.b0 O B x W f F R
  exact ZhT 16 A hk hs C U j Q m I K O d F B R;exact Zkk 3 J A hs rv o Q B K O P h.q.hK N F E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have K:=rest3 (by omega);norm_num[urn,urj] at K;obtain B|B:=nu;exact Zng 1 hk lmu B V hs l U A K O P h.q.hK N g s E;exact ZhT 13 J Q o hs lmu B rv h.q.hr A K O h.q.hK N s E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.q.hL
  have J:=h.q.he.1
  have K:=h.cz
  have M:=h.pay.pos
  have N:=high.w2
  have U:=h.q.hv.2
  have m:=h.b0
  have o:=h.q.hi
  have YB:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩:=h.bucket hg
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm E
   simp only[Main,urn,urj] at jm
   obtain ⟨B,O,s,YC⟩|⟨B,O,s⟩|⟨B,O,s⟩|⟨B,O⟩|⟨B,O,s,YC⟩|⟨B,O,s⟩|⟨B,O,s,_⟩|⟨B,O⟩:=one
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    exact Zaa 11 C h.q.ha B A h.so U hw m hg
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    exact Zaa 18 C h.q.ha B A h.so U hw m hg
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    exact Zng 5 f hw la B A W g yn ya M O Q K D C m hg
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    exact ZcB 25 B la A M W g yn ya F f J Q K D C m hg
   ·have Q:-1024<=yJ:=by clear*-jm B;omega
    exact ZcB 26 B la A M W g yn ya f J O Q K D C m hg
   ·have Q:1024<=yJ:=by clear*-jm B;omega
    obtain P|P:=ubS h.q.hp (by decide) (358)
    ·obtain I|I:=step53 i (0)
     ·exact Zng 0 B la A P M F g yn ya Q K h.pay.pole.1 D C I m hg
     ·exact ZcB 27 B f h.so A M W g F Q I K C m yn ya D hg
    ·obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zng 6 M W g F B Q K D A f P J I ay o E
     ·exact ZhT 6 B h.so A g W M F Q K m f D P J E o
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    obtain ⟨P,V⟩|⟨P,V,l,n⟩|⟨P,V,l,n⟩|⟨P,V,l,n,YD⟩|⟨P,V,l,n,YD⟩:=h.ubv high
    ·exact Zng 2 U N V h.pay.floor g f d B A yn ya O Q K D E
    ·obtain I|I:=ubS h.q.hp (by decide) (341)
     ·exact ZhT 11 V l n A B N f O Q W P K D C E
     ·exact ZhT 10 V l n B A f I O Q W P K D o E
    ·obtain I|⟨I,R,j,S,YA,YE⟩:=h.vCases
     ·exact ZhT 17 high.w5 n B A d O Q W P K V D YB E I
     ·exact Zag 9 YB l N o R I
    ·obtain I|I:=ubS h.q.hp (by decide) (341)
     ·exact Zak 26 C A V d I f U hg
     ·exact ZhT 22 n O Q W P K B A d f C I D J E
    ·exact ZhT 18 V n B A d O Q W P K f J D C E
   ·have Q:-2048<=yJ:=by clear*-jm B;omega
    obtain ⟨P,V⟩|P:=se E B
    ·simp only at V
     obtain ⟨I,R⟩|⟨I,R,j,S⟩|⟨I,R,j,S⟩|⟨I,R,j,S,YA⟩|⟨I,R,j,S,YA⟩:=h.ubv high
     ·exact Zng 3 U N R h.pay.floor g f d B A yn ya F Q K D E
     ·exact ZhT 12 R j S A B N f F Q W I K D C E
     ·exact ZhT 23 N S A B high.w5 f uv F Q W I K D YB E
     ·exact ZhT 19 R S B A d F Q W I K f J D C E
     ·exact ZhT 19 R S B A d F Q W I K f J D C E
    ·obtain ⟨I,R⟩|⟨I,R,j,S⟩|⟨I,R,j,S⟩|⟨I,R,j,S,YA⟩|⟨I,R,j,S,YA⟩:=h.ubv high
     ·exact Zng 4 U N R h.pay.floor g f d P A yn ya F Q K D E
     ·exact ZhT 21 j S P R A N F Q W I U K D C E
     ·exact ZhT 24 N S A P high.w5 f uv F Q W I K D YB E
     ·exact ZhT 20 R S P A d F Q W I K f J D C E
     ·exact ZhT 20 R S P A d F Q W I K f J D C E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact Zng 7 W g h.so N A M F d J Q m K o yn ya x E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact Zng 8 W g la N A d o M F yn ya Q K J m cm E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZhT 9 h.so W g la A N M cm F Q J o K m C x
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zEg (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 1024 d C E -> 0<=T0 1024 z d+C*z.mix+E*J):jex z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1256629867,2743370248,-3999999975,-993533198,0,1865892652,4000000010,93778690,645983228,-1446676435,414315767,206300728,0,0⟩ (0) (207157881) ⟨by decide,by decide,by decide,qky⟩
 dsimp only [jex,holds,coords,qIp,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (207157881:ℚ)/1*b
end uga.Frame
section
namespace ube.ubf
theorem qbq:MixRules62 .aux 16 ⟨132683591,94010672,-132683071,34846713,37602571,-72449144,-17426229,4879347,3683580,80410206,0,15047563,-25805144,2104611,2780238,510674,876752⟩ 350767:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,m,uv,av,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.pay.pole.1
  have I:=h.q.hv.1
  have J:=h.bi
  have K:=h.cz
  have P:=h.q.hr
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,Q,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,f,W⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨x,N,s,d⟩|⟨x,N,s,d,YE⟩:=uqn (mix) C (by decide);obtain O|⟨O,o,YA,l,YG,YF⟩:=h.vCases;obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩|⟨M,U,n,g⟩:=h.ucJ;exact Zbq 17 h.q.hs j C Q R f d W B K D I V M J A;exact Zbq 18 h.q.hs j C Q ue f d W B K D J A m O V;exact Zbq 2 C U n Q f d W B K D ay S m V J A O;exact Zbq 2 C U n Q f d W B K D ay S m V J A O;exact Zbq 2 C U n Q f d W B K D ay S m V J A O;exact Zbq 2 C U n Q f d W B K D ay S m V J A O;exact Zbq 2 C U n Q f d W B K D ay S m V J A O
  exact Zbq 9 j f d W B K D C R V G J ez kz O A;exact Zbq 7 YB C Q R ue j f YE W B D d V G J A;obtain ⟨x,N⟩|⟨x,N,s⟩:=uhz (mix) C (by decide);obtain ⟨O,o⟩|⟨O,o⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩|⟨O,o,YA,l⟩:=h.ucJ;exact Zbq 12 P C Q R ue j F N D B E K V O J A;exact Zbq 5 C o F N D B E K ay h.limit R ez h.q.he.1 m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;obtain M|M|M|⟨M,U⟩|M|M|M:=h.zero67;exact yk 8 O M;exact gk 0 o M
  exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;obtain M|M|M|⟨M,U⟩|M|M|M:=h.zero67;exact yk 8 O M;exact gk 0 o M;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V;exact Zbq 13 P j C Q R F N D B E K I m J A V
  exact Zbq 13 P j C Q R F N D B E K I m J A V;obtain O|⟨O,o⟩|O:=h.noGPay;exact Zbq 14 ur C Q R ue j F s D B E N V G J A;exact Zbq 11 P C Q R ue j F s D B E N V O J A;exact Zbq 14 ur C Q R ue j F s D B E N V G J A
  obtain ⟨x,N⟩:=ugc (mix) C (by decide);exact Zbq 15 ur C Q R ue j F N D B E K V G J A
  obtain ⟨x,N⟩:=ugT (mix) C (by decide);exact Zbq 16 ur C Q R ue j F N D B E K V G J A;obtain ⟨x,N,s⟩|⟨x,N,s⟩|⟨x,N⟩:=uqo (mix) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (1);exact Zai 4 I C YB ez O;obtain M|⟨M,U,n,g,YD,YC⟩:=h.vCases;exact Zbq 3 x D az h.so N s B E K ay m G O S J A M;exact Zbq 8 j N s D C B E K G O ez kz M YC J A;obtain O|O:=ubS h.q.hp (by decide) (1);exact Zai 4 I C YB ez O;obtain M|⟨M,U,n,g,YD,YC⟩:=h.vCases;exact Zbq 4 x D az h.so F s B E N ay m G O S J A M
  exact Zbq 10 j F s D C B E N G O ez kz M YC J A;exact Zbq 6 h.so j D x YB F N B E K ez S m G J A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 j W hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,d,o,m,n,g,x,l,U,s,ay,V,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hX
  have F:=h.q.hL
  have K:=h.cz
  have M:=h.q.he.2
  have N:=h.bi
  have S:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside j hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,E⟩|⟨B,E⟩|⟨B,E,Q⟩|⟨B,E,Q⟩|⟨B,E⟩:=cost
  obtain ⟨P,J⟩|⟨P,J,O⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zrn 15 U D J E F K V S W h.q.hK N I C A j m f;obtain R|R:=ubS h.q.hp (by decide) (9);exact Zrn 20 D J E F K S h.b0 U V o A B h.q.hv.1 I R M h.q.ha j;exact Zrn 21 D J E F K V U S I n R W M N j A f C;obtain I|I:=hf;exact Zrn 14 P U E S D O F K V W N I C A m f j;exact ZjP 1 B E S I O D F U n W M K V N A j f C
  obtain ⟨P,J,O⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zro 21 B U S D O E F K V W N I C A m f j;obtain R|R:=h.far1 j more B;exact Zro 19 B S I O R E F U n W M K V N A j f C;exact Zro 20 B S I O D E F U n W M K V N A R f C;obtain ⟨P,J,O⟩|⟨P,J⟩:=umh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zrn 25 B U Q S D O K V J W N I C A m f j;exact Zro 22 P Q S I O D U n W M K J V N A j f C;exact ZjP 8 ef U Q V P gr hw D J F K o A W N h.q.hv.2 C
  obtain ⟨P,J⟩:=uqh (ucN mix hp) B (by decide);exact ZjP 9 ef U V B gr hw D J Q F K W A N C m f
  obtain ⟨P,J⟩:=uqi (ucN mix hp) B (by decide);exact ZjP 10 ef U V B gr hw D J E F K W A N C m f
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,V,x,S,j,W,d,m,n,O,s,ay,f,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step U
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;obtain N|N:=ubS h.q.hp (by decide) (8);exact Zmw 2 hs N C I wx3 O W h.q.hv.1 hX wx1 J hL D wx0 K A B V U;exact Zrn 26 hs O I hX wx3 wx1 D J hL N P j S K A E B;exact Zir 26 hs O I hX wx3 wx1 D J hL P S A K C wx0 F U B
  obtain C|C:=nu;exact Zmw 4 C hs I wx7 wx2 wx3 O P W F J wx1 D wx0 K A U B V;exact Zir 27 hs O I wx2 wx7 wx3 D J wx1 P S A K C wx0 F U B;obtain C|C:=nu;exact Zmw 5 C hs I wx7 wx2 wx3 O P W F J wx1 D wx0 K A U B V;obtain N|N:=ubS h.q.hp (by decide) (3);exact Zir 24 hk O I wx2 wx7 wx3 D J wx1 S A K F C wx0 N h.q.he.2 U;exact Zrn 27 hs O I wx2 wx7 wx3 D J wx1 S A N P F K E B;obtain C|C:=nu;exact Zir 25 n xmu lmu O C I hs rv W P U wx5 wx2 J D K V A B
  exact ZjP 0 hs O I wx1 wx5 wx2 D J wx0 h.q.he.1 rv m S A K E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-48+3*U67<=yT:=Zaf 19 y um67
  have w71:-64+2*U67<=yW:=Zaf 17 y2 ur67;obtain Q|Q:=nu;exact Zmw 3 Q hs I w71 y71 lmu hL hX O W P h.q.he.2 J f K A E B V;obtain C|⟨C,o⟩:=uca nuq;exact Zmw 1 hs O I xmu w71 y71 J f lmu P Q C E S A K F B;exact Zmw 0 hs O I xmu w71 y71 J f Q rv P C h.q.he.1 E S A K B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,d,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.hX
  have K:=h.cz
  have N:=high.w2
  have O:=h.bi
  have Q:=h.q.hL
  have R:=h.q.he.1
  have m:=h.q.hv.1
  have n:=h.so
  have x:=h.q.ha
  have YB:=h.q.he.2
  have YJ:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,auxSpec] at extra;obtain ⟨D,J,M,YC⟩|⟨D,J,M⟩|⟨D,J,M⟩|⟨D,J⟩|⟨D,J,M,YC⟩|⟨D,J,M⟩|⟨D,J,M,_⟩|⟨D,J⟩:=one
  obtain ⟨s,j,V,YH⟩:=wcn (extra) D (by decide);exact Zaa 5 m x D B n YJ hw h.b0 hg
  obtain ⟨s,j,V⟩:=wco (extra) D (by decide);exact Zaa 12 m x D B n YJ hw h.b0 hg
  obtain ⟨s,j,V⟩:=uqj (extra) D (by decide);exact Zrn 7 B g n D hw I V M K J F d h.b0 av x A hg m
  obtain ⟨s,j⟩:=uqk (extra) D (by decide);obtain S|S:=ubS h.q.hp (by decide) (7);exact Zrn 16 C la D S B I j J Q K F d av x m h.b0 A hg;exact Zro 23 D B n I j J F Q K S g uv ut ay O A E C
  obtain ⟨s,j,V,YH⟩:=uql (extra) D (by decide);obtain S|S:=ubS h.q.hp (by decide) (6);exact Zrn 17 C la D S B M YH YC K J F d av x m h.b0 A hg;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrn 18 R D B g S M YH YC F K J ut A O P ay E C;exact Zro 24 D P n M YH YC F K J S g uv ut O A E C
  obtain ⟨s,j,V⟩:=uqm (extra) D (by decide);obtain S|S:=ubS h.q.hp (by decide) (5);exact ZjP 7 YB la D B S J V M F Q K d av m un h.b0 A hg;obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;obtain ⟨U,YL⟩|U|⟨U,YL,YN,YP⟩|⟨U,YL,YN,YP⟩:=h.ueM high;exact Zro 26 D av B n V J M F Q K ay O E S U R C P;exact Zrn 19 J V M F Q K d ut A D O B U S R C E P;exact Zro 25 D n B V J M Q K F ay R O ut un hg C P YL;exact Zrn 2 B D n YN S J V M K F Q O ay hg ut un P C;exact Zrn 0 P D B g S J V M F Q K d A YA O o E C
  obtain ⟨s,j,V,_⟩:=uiO (extra) D (by decide);obtain ⟨S,W⟩|⟨S,W,YD,YM⟩|⟨S,W,YD,YM⟩|⟨S,W,YD,YM,YQ⟩|⟨S,W,YD,YM,YQ⟩:=h.ubv high;exact Zrn 4 B D N lm av uv g I V M K F ay J O S C E;obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (5);exact ZjP 6 YD D O lm B U I V M K F J d E ut un x P;exact Zrn 3 B D W I V M F K J ay ut un U R O C E P;obtain U|U:=ubS h.q.hp (by decide) (5);exact Zch 8 YB YJ N B o U hg P;exact Zrn 1 P D B g U I V M F K J d A YA O o E C
  obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (5);obtain YK|YK:=step53 e (0);exact Zak 27 C lm YD N W hg U YK;exact Zrn 23 I V M K J F d D B lm x ut un O C YK E P;exact Zrn 24 I V M K J F ay B D high.w5 ut un U W O E C P;exact Zag 9 YB YD N C o P;obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;exact ZjP 5 W D B lm I V M K J F ay ut un O g R E P;exact Zad 0 g N W o P;obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;obtain U|U:=ubS h.q.hp (by decide) (5);exact Zak 20 m B W lm U g YJ hg
  exact Zrn 22 I V M F K J ay D B lm ut un U R O C E P;exact Zad 0 g N W o P
  obtain ⟨s,j⟩:=ued (extra) D (by decide);obtain ⟨S,W⟩|S:=se E D;simp only at W;obtain P|⟨P,o,YG,YF,YE,YA⟩:=h.vCases;exact Zrn 9 lm d D B N I j W Q K F ut A R O C E P;exact Zrn 8 B D N I j W Q K F d g o O A P YA C E;exact Zrn 10 lm S g N B d j I J Q K F ay ut A O E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain f|⟨f,YI⟩|f:=hb2 E;exact ZjP 2 f n B y2 I y Q d av g YB K l O A E un C;exact Zro 27 f n B y2 I y K d g av uv YI l O A E C un;exact Zrn 11 lm f g N B d y2 I y Q K ay l ut A O E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain f|⟨f,YI,YO⟩|f:=hb3 E;exact ZjP 3 f n B y2 I y Q d av g YB K cm O A E un C;obtain s|⟨s,j,V,YH,YS,YR⟩:=h.vCases;exact Zrn 6 B n N y2 YO y K YI d cm E R ut A x O s C;exact Zrn 5 B f N y2 YO y K YI d cm g j O A E s YR C;exact Zrn 13 lm f g N B d y2 I y Q K ay cm ut A O E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain f|f:=ubV hb0 (by decide) (26);exact ZjP 4 f B N n I y2 d av g y Q K l R un O A C;exact Zrn 12 lm f cm n B N d av I y2 y K Q un R O A C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xOJ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=T0 16 z d+C*z.mix):xCJ z:=by
 have h:=pay ⟨132683591,94010672,-132683071,34846713,37602571,-72449144,-17426229,4879347,3683580,80410206,0,15047563,-25805144,2104611,2780238,510674,876752⟩ (350767) ⟨by decide,by decide,by decide,qbq⟩
 dsimp only [xCJ,holds,coords,xE7,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zV9:JRulesB72 .z .skip 256 ⟨38063261,15282976,-109148490,20756767,36115394,-41589546,-2166993,0,30956002,105954803,0,16974170,-30955872,4000000002,5159333,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,W,um,V,s,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hv.2
  have E:=h.q.he.1
  have G:=h.cz
  have I:=h.bi
  have M:=h.q.hL
  have Q:=h.q.hr
  have U:=h.q.hi
  have f:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,R,N,d,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,J,l,g⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩:=cost
  obtain P|⟨P,o,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨F,K⟩|⟨F,K⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩:=h.ucJ;exact Zbj 7 U h.so uk C I R h.q.hv.1 J B F W G;obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zbj 8 h.q.hs N C F h.so I V x J B P G;exact Zis 16 h.so h.limit N F m ya C I V x J B P G;exact Zgu 1 C F V K O N I j J h.q.he.2 B P G;exact Zgu 0 C F V K O N J I j U B P G;exact Zgu 1 C F V K O N I j J h.q.he.2 B P G;exact Zgu 0 C F V K O N J I j U B P G
  exact Zgu 0 C F V K O N J I j U B P G;exact Zbj 6 U C I d j R J P B f W G;obtain P|⟨P,o⟩|P:=h.noGPay;exact Zae 9 E C P az h.so hz.hw h.b0 D h.q.hv.1;exact Zbj 2 M C I N D R Q E B W P G;obtain ⟨F,K⟩|⟨F,K⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩|⟨F,K,O,S⟩:=h.ucJ;exact Zbj 2 M C I N D R Q E B W F G;exact Zgu 2 U C K I h.limit j R M B V s W G;exact Zbj 3 M C I N D R Q E B V W G;exact Zbj 3 M C I N D R Q E B V W G;exact Zbj 3 M C I N D R Q E B V W G;exact Zbj 3 M C I N D R Q E B V W G;exact Zbj 3 M C I N D R Q E B V W G
  exact Zbj 4 M C I N D R Q E B f W G;exact Zbj 5 M C I N D R Q E B f W G;exact Zbj 1 s V M C B n d j D I U G
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E J hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,s,S,M,R,av,U,o,x,m,n,l,K,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hL
  have F:=h.q.hi
  have P:=h.cz
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  exact Zif 10 U E gr M K h.so her J D h.q.hK Q F P;exact Zif 11 S B h.so M D Q J her K gr E F P;obtain I|⟨I,j,f,W,V,O⟩:=h.vCases;exact Zif 12 S B ef M Q J D K gr E h.q.he.1 I P;exact Zif 9 E B h.so K D Q h.pay.pole.1 her J I O F P;exact Zif 7 R E M K D B hw her J h.q.he.2 Q F P;exact Zif 8 R E M K D B hw her J h.q.he.2 Q F P
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,g,U,j,V,d,s,l,W,f,ay,n,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,J⟩|⟨C,J,S,m⟩|⟨C,J,S,m⟩|⟨C,J,S⟩:=eqn
  have lh:=(logs rfl F).1 hL;obtain E|E:=nu;exact ZpL 2 hs E N C lh P V Q D B W f I K R O;exact ZhN 23 j hk N U lh Q o P E C I D R O;obtain E|E:=nu;exact ZpL 3 hs E N C J P V Q D B W f I K R O;exact ZhN 24 j hk N U J Q o P E C I D R O;obtain E|E:=nu;exact ZpL 4 hs E N C J P V Q D B W f I K R O;exact ZhN 25 j hk N U J Q o P E C I D R O
  have lz:=(logs rfl F).2 C;exact Zif 6 N s Q rv h.q.hr lz h.q.hK I P B F D O
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZdP 17 hk lmu C N P rv V Q D B x n K F O;exact ZhN 19 N d U B lmu C rv Q K P D n F O
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hv.1
  have U:=h.so
  have W:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have S:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,o⟩|⟨F,o⟩|⟨F,o⟩:=h.bucket l
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,R,j,YC⟩|⟨E,R,j⟩|⟨E,R,j⟩|⟨E,R⟩|⟨E,R,j,YC⟩|⟨E,R,j⟩|⟨E,R,j,_⟩|⟨E,R⟩:=one
  have lz:=(logs rfl F).1 R;exact Zaa 9 Q h.q.ha E B U h.q.hv.2 hw h.b0 l;exact Zaa 16 Q h.q.ha E B U h.q.hv.2 hw h.b0 l
  have lz:=(logs rfl F).1 R;exact ZhN 13 B S U E hw lz h.b0 J D s l un Q M;exact ZhN 10 E U B K N s S I J l D C un M
  have lz:=(logs rfl F).1 R;exact ZhN 11 E U B N s S I lz J l D C un M;obtain P|P:=ubS h.q.hp (by decide) (89);exact ZhN 26 la U E S B P K D J s Q l un M;obtain ⟨O,V⟩|O|⟨O,V,m,x⟩|⟨O,V,m,x⟩:=h.ueM high;exact ZhN 12 E U s B K N F P O D S C I M;exact ZhN 22 s n K E D B P S C N O F I M;obtain YA|YA:=ubS h.q.hp (by decide) (90);exact ZkP 2 N O n U E S YA B K Q D l V M;exact Zif 5 E O U n K N D YA S C F I M;exact ZhN 14 B O n m E U K I D Q h.b0 h.q.he.2 l M
  have lz:=(logs rfl F).1 R;obtain ⟨P,f⟩|⟨P,f,d,YB⟩|⟨P,f,d,YB⟩|⟨P,f,d,YB,YE⟩|⟨P,f,d,YB,YE⟩:=h.ubv high;exact ZhN 16 g E s B W lz S C P D N I F M;obtain O|O:=ubS h.q.hp (by decide) (85);exact ZdP 19 S P n E N W B O l lz D yn ya Q M;exact ZhN 15 B P d E f n O S lz D N F I M;exact ZhN 20 S B P n E d W f lz D N I F M;exact ZkP 3 P f n E B g lz S C D N I F M;exact ZkP 3 P f n E B g lz S C D N I F M;obtain ⟨P,f⟩|P:=se F E;simp only at f;exact ZkP 1 E W g s N S Q K n J D F C M
  obtain ⟨O,V⟩|⟨O,V,m,x⟩|⟨O,V,m,x⟩|⟨O,V,m,x,YD⟩|⟨O,V,m,x,YD⟩:=h.ubv high;exact ZhN 17 g P s B W K S C O D N I F M;exact ZdP 18 B O n P W K yn ya N S Q D F C M;exact ZhN 21 S B O n P m W V K D N I F M;exact ZkP 4 O V n P B g K S C D N I F M;exact ZkP 4 O V n P B g K S C D N I F M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZhN 27 K U B g N s S C I J un o F M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZkP 0 K U B g N s S C I J un cm F M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZhN 18 U B g F K N s S C I J un o M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zci (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xYs z:=by
 have h:=pay ⟨38063261,15282976,-109148490,20756767,36115394,-41589546,-2166993,0,30956002,105954803,0,16974170,-30955872,4000000002,5159333,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,zV9⟩
 dsimp only [xYs,holds,coords,zm2,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qjM:Rules53 .a 64 ⟨1209727,1209727,20,273753,1410479,-1684092,273706,0,1262512,3368243,69965,154422,-1340150,420836,72047,0,70138⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,un,um,S,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have E:=h.q.hr
  have G:=h.cz
  have I:=h.limit
  have J:=h.q.hv.2
  have K:=h.q.he.1
  have N:=h.pay.pos
  have U:=h.q.hi
  have W:=h.q.he.2
  have YD:=h.b0
  have YH:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,l,o,kz,YE,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨D,F,f,j⟩|⟨D,F,f,j,YA⟩|⟨D,F⟩|⟨D,F,f⟩|⟨D,F⟩|⟨D,F,f⟩|⟨D,F,f⟩|⟨D,F⟩:=cost
  obtain ⟨R,g⟩|⟨R,g⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩|⟨R,g,YC,YG⟩:=h.ucJ;exact ZjR 21 uk ur D l x N F j R G B U A;obtain M|M:=step53 k (2);obtain Q|Q:=step53 i (0);obtain O|⟨O,d⟩:=h.neg hz;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjR 16 h.q.hK D o N F j G Q S R B O A;exact Zbb 0 I o A P ya D x N F j G S R B h.bi YD;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjR 13 E O A D x N F j G S R B h.bi YD
  exact Zbb 2 I O A P ya D x N F j G S R B h.bi YD;exact ZjR 17 h.q.hK D N F j G S R B n A E Q;exact ZcE 13 h.q.ha A h.pay.floor D M x N F j G S R B U;exact Zbx 12 o YC D g A N F j G S R B W U;exact Zbx 12 o YC D g A N F j G S R B W U;exact Zbx 12 o YC D g A N F j G S R B W U;exact Zbx 10 YC YG g D o n N F j G S R B A;exact Zbx 11 YC YG g D o n N F j G S R B A;obtain R|⟨R,g⟩|R:=h.noGPay;exact ZjR 15 ur o D l x N F YA h.pay.pole.1 j B U A;exact ZjR 22 uk ur D l x N F YA R j B U A;obtain M|M:=step53 k (-1)
  exact ZjR 14 N F YA h.pay.pole.1 D j B E uk n kz A M;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain O|O:=step53 k (2);exact ZjR 10 YE M D S l x N F YA j B U A;exact ZcE 18 R S D l av h.q.ha F YA n W j B A O;exact Zbb 1 I o Q ya D S ue l x N F YA A j B;obtain R|⟨R,g⟩|R:=h.noGPay;exact ZcE 19 az R D o C N F S G B um K J A;obtain M|⟨M,V⟩:=h.cash67;exact yk 6 R M;exact ZcE 15 V h.pay.floor C F av l D o E G J B K A
  obtain ⟨M,V⟩|⟨M,V⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩:=h.ucJ;obtain Q|⟨Q,YB⟩:=h.cash67;exact yk 6 M Q;exact ZcE 17 YB R C F av l D o E G B J K A;exact Zbx 9 D R V C F G I x n S M B J A;obtain Q|Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.ucM;exact yk 8 M Q;exact gk 0 V Q;exact ZkI 3 m C F G o D hz.hw s S M B x E Q;exact Zbx 19 Q C F I D hz.hw E G n A S M B K;exact Zbx 18 Q YB D C F I n K G S M B A E;exact Zbx 13 Q C F D s hz.hw E G S M B n K A;exact Zbx 26 Q C F I G D S M B hz.hw n K A E
  exact ZcE 5 Q C F I G D S M B hz.hw n K A E;obtain Q|⟨Q,YB⟩:=h.neg hz;obtain O|O|O|⟨O,d⟩|O|O|O:=h.zero67;exact yk 8 M O;exact gk 0 V O;obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM;exact yk 8 M P;exact gk 0 V P;exact Zbx 25 O m o D C F A G x S M P B E;exact Zbx 19 P C F I D hz.hw E G n A S M B K;exact Zbx 15 YF C F G I D hz.hw n K E S M B A;exact ZkI 4 m P C F D hz.hw n K G A S M B E;exact Zbx 26 P C F I G D S M B hz.hw n K A E;exact ZcE 5 P C F I G D S M B hz.hw n K A E;obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
  exact yk 8 M P;exact gk 0 V P;exact Zbx 23 O d D C F n A x G S M P B E;exact Zbx 19 P C F I D hz.hw E G n A S M B K;exact Zbx 16 YF C F I D x hz.hw E G S M B J A;exact Zbx 22 O P C F G x D hz.hw J A S M B E;exact ZcE 0 P C F I x D hz.hw E G S M B J A;exact ZcE 7 P C F I x D hz.hw E G S M B J A;exact ZkI 5 m O C F G D hz.hw J A x E S M B;exact ZcE 3 O C F I x D hz.hw E G S M B J A;exact ZcE 10 O C F I G n D S M B hz.hw J A E;obtain O|O|O|⟨O,d⟩|O|O|O:=h.zero67;exact yk 8 M O;exact gk 0 V O
  exact Zbx 24 O C F l K G I S D M U B E Q;exact Zbx 21 d C F G I D J A x S M Q B E;exact Zbx 20 O K C F J A G D E S M B h.q.ha Q;exact ZcE 1 O C F I J A G x D S M B E Q;exact ZcE 9 O C F I J A G x D S M B Q E;exact ZcE 25 m C F D s o E G n J S M B A;obtain Q|⟨Q,YB⟩:=h.neg hz;obtain O|O|O|⟨O,d⟩|O|O|O:=h.zero67;exact yk 8 M O;exact gk 0 V O;obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM;exact yk 8 M P;exact gk 0 V P;exact ZcE 24 m O D o C F K G A S M B P E;exact Zbx 19 P C F I D hz.hw E G n A S M B K
  exact Zbx 15 YF C F G I D hz.hw n K E S M B A;exact ZcE 21 m P C F G D S M B hz.hw n K A E;exact Zbx 26 P C F I G D S M B hz.hw n K A E;exact ZcE 5 P C F I G D S M B hz.hw n K A E;obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM;exact yk 8 M P;exact gk 0 V P;exact ZcE 23 m d D C F n A G x S M B P E;exact Zbx 19 P C F I D hz.hw E G n A S M B K;exact Zbx 14 YF C F G I D n hz.hw J E S M B A;exact ZcE 20 m P C F n G D S M B hz.hw J A E;exact Zbx 27 P C F I G n D S M B hz.hw J A E;exact ZcE 6 P C F I G n D S M B hz.hw J A E
  exact ZcE 22 m O C F n G D S M B hz.hw J A E;exact ZcE 2 O C F I G n D S M B hz.hw J A E;exact ZcE 8 O C F I D o K G S M B J E A;obtain O|O|O|⟨O,d⟩|O|O|O:=h.zero67;exact yk 8 M O;exact gk 0 V O;exact Zbx 24 O C F l K G I S D M U B E Q;exact Zbx 21 d C F G I D J A x S M Q B E;exact Zbx 20 O K C F J A G D E S M B h.q.ha Q;exact ZcE 1 O C F I J A G x D S M B E Q;exact ZcE 9 O C F I J A G x D S M B Q E;obtain Q|Q|Q|⟨Q,YB⟩|Q|Q|Q:=h.zero67;exact yk 8 M Q;exact gk 0 V Q;obtain O|O|O|O|⟨O,d⟩|O|O|O:=h.ucM
  exact yk 8 M O;exact gk 0 V O;exact ZkI 2 m Q o D C F x G A S M B O E;exact Zbx 19 O C F I D hz.hw E G n A S M B K;exact Zbx 18 O d D C F I n K G S M B A E;exact ZcE 27 m O C F G D hz.hw n K E S M B A;exact Zbx 26 O C F I G D S M B hz.hw n K A E;exact ZcE 5 O C F I G D S M B hz.hw n K A E;obtain O|O|O|O|⟨O,d⟩|O|O|O:=h.ucM;exact yk 8 M O;exact gk 0 V O;exact ZkI 1 m YB D C F n A G x S M O B E;exact Zbx 19 O C F I D hz.hw E G n A S M B K;exact Zbx 17 O d D C F I n J G S M B A E
  exact ZcE 26 m O C F G D o K E S M B J A;exact ZcE 0 O C F I x D hz.hw E G S M B J A;exact ZcE 4 O C F I D o K G S M B J E A;exact ZkI 0 m Q C F G x D hz.hw E S M B J A;exact ZcE 3 Q C F I x D hz.hw E G S M B J A;exact ZcE 10 Q C F I G n D S M B hz.hw J A E;exact Znh 27 rb h.pay.floor yn ya C f D l o K E F B J A;obtain R|⟨R,g⟩|R:=h.noGPay;exact Zaq 8 K D R az YH hz.hw YD J A;obtain M|⟨M,V⟩:=h.cash67;exact yk 6 R M;exact ZcE 14 V h.pay.floor C F av l D o E G J B K A
  exact Znh 26 R C S D o l av yn ya F K G B J A;obtain R|R:=ubS h.q.hp (by decide) (7);exact Zad 8 A D YE n R;obtain ⟨M,V⟩|⟨M,V⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩|⟨M,V,s,m⟩:=h.ucJ;obtain Q|⟨Q,YB,YI,YK,YJ⟩:=h.uCases;exact ZjR 19 h.q.hK YE A D R C N f M G B U Q;obtain O|⟨O,d⟩:=h.cash67;exact yk 6 YB O;obtain P|P:=ubS h.modT (by decide) (2);exact ZcE 12 A C f d P D uk U G R YI B W Q;exact ZcE 16 d YI D R uk C N f P G B U uv A;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  obtain O|O:=step53 e (0);exact ZjR 12 YD YH A YE C N f R O G S M B U;obtain P|⟨P,YF⟩:=h.neg hz;exact Zbb 3 ay O A Q V D R C N f G S M B U;exact ZjR 9 O P A D R C N f G S M B U;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (16);obtain P|P:=step53 k (0);exact ZjR 18 h.q.hK YE A D R C N f G S M B U;exact ZjR 11 YE P A D R C N f G S M B U;exact Znh 25 YH h.pay.floor D I R N O ya C YD f A G S M B;exact ZcE 11 YD D YH s V A C N f G S M B U W;exact Zbx 8 D m s V YH C YD f G n W S M B A
  exact ZcE 11 YD D YH s V A C N f G S M B U W;exact Zbx 6 D m s V YH C f YD n W G S M B A;exact Zbx 7 D m s V YH C f n W YD G S M B A;exact ZjR 20 uk D YE C N f S n A F B W um;exact ZjR 23 uk D YE C N F S n A G B W um
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K R hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,Q,O,j,S,f,m,o,V,W,d,M,x⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.pay.pos
  have E:=h.q.he.1
  have J:=h.q.hL
  have P:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨D,A⟩|⟨D,A,I⟩|⟨D,A,I⟩|⟨D,A⟩:=ucN cost hp
  obtain F|F:=hf;obtain N|⟨N,U⟩:=h.cash67;exact ZkK 2 h.pay.floor C J h.q.ha A P h.q.hK O N R F h.q.hv.2 M B K;exact ZkK 21 U J C S A N f F R B P Q E M K;exact Zrp 21 D h.so F J C A h.q.hi O h.b0 P S V W M E B K;obtain F|F:=hf;exact Zrq 12 h.b0 h.so D J C I O F R B P E Q M K;exact Zrp 22 A h.so F J C I h.q.hi O h.b0 P S V W M E B K;exact Zrq 15 h.b0 ef B D C A I O P E h.q.hi Q M gr K;exact ZkK 7 J h.pay.floor S A O D P R E B hw Q M gr K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,m,S,uv,d,g,j,ue,n,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have J:=h.q.hi
  have K:=h.cz
  have O:=h.pay.pole.1
  have U:=h.so
  have V:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step f
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,N⟩|⟨F,N,R,Q⟩|⟨F,N,R,Q⟩|⟨F,N,R⟩:=eqn;obtain D|D:=nu;exact Zit 15 U hk D A hL N J S V F K d n W f E C B;exact ZkK 11 V U hk A hL N S D o B K E C m F f;obtain D|D:=nu;exact Zit 16 U hk D A N Q J S V F K d n W f E C B;exact ZkK 12 V U hk A N Q S D o B K E C m F f;obtain D|D:=nu;exact Zit 17 U hk D A N Q J S V F K d n W f E C B;obtain P|P:=ubS h.q.hp (by decide) (15);exact ZkK 15 V P U hk o D A N Q S K E B m F f
  exact Zrq 14 V U B hk A N Q S K E J m I P C;obtain D|D:=nu;exact Zit 19 h.q.hs B hk lmu D j J A R O h.q.hr n W K E I C;obtain P|⟨P,YA⟩:=uca nuq;exact ZkK 13 V U hk A F R S D o B K E C m P I;obtain s|s:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrq 16 h.q.hs B hk A F R O j J K E h.q.hr I C;exact Zrp 25 g B hk S j h.limit J A F R K s W E C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact Zit 18 A lmu y O g F hs j J K d n W B x C I;obtain D|⟨D,l⟩:=uca nuq;exact ZkK 14 V U hk A lmu y S F o B K D C m x I;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZkK 18 h.q.hK B hk y F j J A D O K h.q.hr x I C;exact Zit 20 g B hk S j h.limit J A y D l K P W x I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.he.1
  have J:=h.cz
  have K:=h.q.hL
  have P:=h.q.hi
  have R:=h.q.hv.2
  have U:=h.b0
  have W:=h.q.he.2
  have j:=h.so
  have l:=high.w2
  have YA:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,d⟩|⟨I,d⟩|⟨I,d⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,M,O,YB⟩|⟨E,M,O⟩|⟨E,M,O⟩|⟨E,M⟩|⟨E,M,O,YB⟩|⟨E,M,O⟩|⟨E,M,O,_⟩|⟨E,M⟩:=one;exact Zaa 7 A YA E B j R hw U hg;exact Zaa 14 A YA E B j R hw U hg;exact ZkK 3 j E m av la B hw x C M O J D U hg A;exact Zrp 11 E la B K C M m x av yn ya U J hg D F A;obtain Q|Q:=ubS h.q.hp (by decide) (25);exact Zrp 12 E la x B Q C M YB m J av yn ya D U hg A;obtain ⟨N,o⟩|N|⟨N,o,YG,YC⟩|⟨N,o,YG,YC⟩:=h.ueM high;exact Zfm 20 E j av B C M YB N U I P J D A Q F
  exact Zfm 23 B E C M YB m av A J N D P I Q F;exact Zfm 19 E j B C M YB P U J hg m N D A o F;exact Zfm 26 B h.pay.floor YG E j M YB J m N D x U W A hg;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain N|N:=step53 i (0);exact Zrp 14 E la B Q K C O m J av D U yn ya A hg N;obtain S|S:=ubS h.q.hp (by decide) (21);exact Zah 23 W E j U B S R YA A hg;obtain V|V:=step53 k (41);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YE|⟨YE,YR⟩:=h.cash67
  exact Ziu 0 ay f B E K C O J m YE D I S x A N;exact Zrp 15 B E K C O YE J av f ay D I S x A N;exact ZaH 22 W E j U B Q R f ya A hg;exact ZkK 8 K C av B E O h.pay.pole.1 I J S V D x A N;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|⟨S,YF⟩:=h.cash67;exact Zrp 26 ay A N B E K C O J m S D P I Q F;exact Zrp 24 YF C K O av A J E D P B N ay Q F I;obtain S|⟨S,YF⟩:=h.cash67;obtain V|V:=step53 e (0);exact Zrq 11 U j E K C O J m S D I Q x P A
  obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zrp 27 ay A f B E K C O J m S D P I Q V;exact Zrp 13 E j B K C O P U J hg m S D A f ya V;obtain V|⟨V,YU,YN,YT,YS⟩:=h.uCases;obtain f|f:=ubS h.modT (by decide) (0);exact Zac 2 S f V;exact Zrq 13 U j A E K C O f J D P I V Q F;obtain f|f:=ubS h.q.hp (by decide) (23);exact Zfm 21 E j x B f K C O S J U D uv hg YN A;exact Zfm 22 E YF B j C K O J D P U uv I f F A;obtain ⟨Q,n⟩|⟨Q,n,YH,g⟩|⟨Q,n,YH,g⟩|⟨Q,n,YH,g,YP⟩|⟨Q,n,YH,g,YP⟩:=h.ubv high
  obtain N|⟨N,o⟩:=h.cash67;exact yk 6 Q N;exact ZkK 24 l o h.pay.floor av E B lm M O J D x F A I;obtain N|N:=ubS h.q.hp (by decide) (21);obtain S|S:=ubS h.q.hp (by decide) (20);exact Zaj 6 W lm S R A YA hg;obtain V|V:=step53 i (0);exact ZkK 1 B g E YH N M O J m Q D A hg YA V;obtain f|f:=step53 p (158);exact ZbP 7 W g N E n B f R A I;obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YM|YM:=step53 k (53);exact Ziu 1 ay YE B E M O f J m Q D I S x A V
  exact ZkK 22 g M O J B N YA m I Q D x A V YM;exact Zal 5 W B n N YE ya hg;exact ZkK 0 B g E n M O x A J m Q D N F I;obtain N|N:=ubS h.q.hp (by decide) (21);obtain S|S:=ubS h.q.hp (by decide) (20);exact Zaj 25 W R n lm S YA hg;obtain V|V:=step53 i (0);exact Zrp 16 lm g E N B M O m av yn ya J un D I V;exact gk 9 W n R V;obtain ⟨S,YF⟩|S|⟨S,YF,YK,YJ⟩|⟨S,YF,YK,YJ⟩:=h.ueM high;exact yk 8 Q S;exact ZaC 24 P l n YH B N I S;obtain V|V:=step53 p (194);exact ZkK 6 x B YJ E YK n N M O J m Q D P I
  exact ZkK 5 x B YK E n N M O V J m Q D I P;exact ZkK 17 n YJ lm E high.w5 x N M O P J m Q D I;obtain N|N:=ubS h.q.hp (by decide) (22);exact ZkK 19 n g E B lm M O J m Q D x F I A;exact ZkK 16 M O g B J E high.w5 m Q D N x F A I;exact ZkK 19 n g E B lm M O J m Q D x F I A;obtain ⟨Q,n⟩|Q:=se I E;simp only at n;obtain ⟨N,o⟩|⟨N,o,YG,YC⟩|⟨N,o,YG,YC⟩|⟨N,o,YG,YC,YO⟩|⟨N,o,YG,YC,YO⟩:=h.ubv high;exact ZkK 23 l o h.pay.floor E av B lm K M x R J D I A;exact ZkK 10 o YC B E l K M x F J m N D I A
  exact ZkK 4 R l YC E B lm o K M J m N D W I;exact ZkK 20 o YC E B lm K M J m N D x F I A;exact ZkK 20 o YC E B lm K M J m N D x F I A;exact Zfm 24 B h.pay.floor m av lm Q l K M x R J D I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zrp 20 K C y la B lm P m U av yn ya J A d F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain s|⟨s,YD,YI⟩|s:=hb3 I;exact Zrp 23 s j B K C y P m U J av yn ya cm F A I;exact Zrp 17 la U s C y YD m lm P av A J yn ya cm I F;exact Zfm 25 B h.pay.floor m av lm s l K y x R cm I J A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨s,YD⟩|⟨s,YD,YI,YL⟩|⟨s,YD,YI,YL⟩|⟨s,YD,YI,YL,YQ⟩|⟨s,YD,YI,YL,YQ⟩:=h.ubv high;exact Zrp 19 K C y j U B lm I s P av yn ya J A d F;exact ZkK 9 K C y j U B lm I P A J m s YA d F;exact Zrp 18 K C la B lm YD av y I U J m yn ya s P d;exact Zfm 27 B j YD lm K C y U I J m s d x F A;exact Zfm 27 B j YD lm K C y U I J m s d x F A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fx5 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):jr8 z:=by
 have h:=pay ⟨1209727,1209727,20,273753,1410479,-1684092,273706,0,1262512,3368243,69965,154422,-1340150,420836,72047,0,70138⟩ ⟨by decide,by decide,by decide,qjM⟩
 dsimp only [jr8,holds,coords,jhv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWE:JRulesB72 .e .psi 2048 ⟨27401623,500,-73684186,17329806,19512412,-36842078,-10071364,0,7926472,58256522,0,9133711,-10766063,28448,1064032,0,0⟩ 871163 320769:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,m,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.cz
  have G:=h.q.hv.1
  have I:=h.bi
  have K:=h.q.hL
  have O:=h.q.he.1
  have S:=h.q.hr
  have j:=h.so
  have YB:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,W,N,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨C,J,YG,YF⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩:=cost
  ·have U:0<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨n,M,l,V⟩|⟨n,M,l,V,YE⟩:=uqn (mix) C (by omega)
   ·obtain Q|⟨Q,YD,YK,YJ,YI,YH⟩:=h.vCases
    ·obtain ⟨R,P⟩|⟨R,P⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩:=h.ucJ
     ·exact ZkD 26 N C j I o W F U J V B R G m
     ·obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0)
      ·obtain g|g:=step53 i (0)
       ·exact Ziv 4 h.q.hK C N re F U V J B s m I Q g
       ·obtain d|d:=step53 k (-1)
        ·exact Ziv 2 F U V J B D uk j o E n S d G
        ·exact Ziv 0 F U V J B C S s m I d o E g
      ·obtain g|g:=step53 k (-1)
       ·exact Ziv 3 F U V J B s m j o E n S g G
       ·obtain d|d:=step53 i (0)
        ·exact Zff 2 h.limit YA ya C N re F U V J B s m I Q d
        ·exact Ziv 0 F U V J B C S s m I g o E d
     ·exact ZbF 18 j f P C N I o F U V J B Q s m
     ·exact ZbF 18 j f P C N I o F U V J B Q s m
     ·exact ZbF 18 j f P C N I o F U V J B Q s m
     ·exact ZbF 18 j f P C N I o F U V J B Q s m
     ·exact ZbF 18 j f P C N I o F U V J B Q s m
    ·obtain R|⟨R,P⟩:=h.neg hz
     ·obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0)
      ·exact Ziv 1 F U V J B N W I o kz E D m Q
      ·exact Zac 3 ya YA YD
     ·exact ZkD 27 O YB Q I W C F U V J B D R m
   ·exact ZbF 19 N C j I o W V lev U J YE B D G m
  ·have U:-(2*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨n,M⟩|⟨n,M,l⟩:=uhz (mix) C (by omega)
   ·obtain Q|⟨Q,YD⟩|Q:=h.noGPay
    ·exact Zan 27 lev O Q az C j hz.hw h.b0 E G
    ·exact Zbk 1 hz.hw W C I N o U M K lev F B S O Q
    ·obtain ⟨R,P⟩|⟨R,P⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩|⟨R,P,f,x⟩:=h.ucJ
     ·exact Zbk 1 hz.hw W C I N o U M K lev F B S O R
     ·exact Zff 1 YB C P h.limit W I o F U M K lev B s uv m
     ·exact ZbF 24 S C N W U M K lev F B s I E G m
     ·exact ZbF 26 O C N W U M K lev F B s I E G m
     ·exact ZbF 27 U M K C lev F B N o I E G S s m
     ·exact ZbF 26 O C N W U M K lev F B s I E G m
     ·exact ZbF 26 O C N W U M K lev F B s I E G m
   ·exact Zbk 2 hz.hw W C I N o M U l K lev B S O D
  ·have U:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨n,M⟩:=ugc (mix) C (by omega)
   obtain Q|⟨Q,YD⟩|Q:=h.noGPay
   ·exact Zan 26 lev O Q az C j hz.hw h.b0 E G
   ·exact ZbF 23 S C N W F U M K lev B m Q I E G
   ·exact Zbk 0 hz.hw C N W F U M K lev B D m I E G
  ·have U:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨n,M⟩:=ugT (mix) C (by omega)
   exact ZbF 25 S C N W F U M K lev B D m I E G
  ·have U:-(4*H)<=yJ:=by clear*-lev jet C h;have:=h.cz;omega
   obtain ⟨n,M,l⟩|⟨n,M,l⟩|⟨n,M⟩:=uqo (mix) C (by omega)
   ·exact ZbF 21 YB j C YC kz o I F U l K lev B s D
   ·exact ZbF 22 YB j C YC kz o I M U l K lev B s D
   ·exact ZbF 20 YB j M n YC kz o I F U K lev B s D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 V R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,g,l,U,s,o,x,d,ue,m,n,ay,W,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hv.2
  have F:=h.q.hL
  have J:=h.q.hi
  have O:=h.cz
  have P:=h.bi
  have S:=h.q.hc
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside V hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:-(4*H)<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,M⟩|⟨C,M⟩|⟨C,M,f⟩|⟨C,M,f⟩|⟨C,M⟩:=cost
  obtain ⟨I,E⟩|⟨I,E,N⟩:=ulh (ucN mix hp) C (by omega);obtain K|K:=hf;exact Zni 15 O Q E F j x s S K V lev R D P J B;exact Zrf 10 C E j K O Q F o V lev P R D h.q.hv.1 S B m n;obtain K|K:=hf;exact Zni 21 C j O R D P K J Q F N U B S V lev;exact Zrf 11 C j K O Q F N o V lev P R D h.q.hv.1 S B m n
  obtain ⟨I,E,N⟩:=uet (ucN mix hp) C (by omega);exact Zni 19 lev S C j Q F N W gr her R O U B P J;obtain ⟨I,E,N⟩|⟨I,E⟩:=umh (ucN mix hp) C (by omega);exact Zni 22 ef I j W gr her R O Q N lev E U B P J;exact Zni 18 O Q E F W gr I hw her lev U B P R D J
  obtain ⟨I,E⟩:=uqh (ucN mix hp) C (by omega);exact Zni 16 O Q E F W gr U B C hw her lev P R D J
  obtain ⟨I,E⟩:=uqi (ucN mix hp) C (by omega);exact Zni 17 O Q E F W gr U B C hw her lev P R D J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨n,un,um,f,uv,m,uk,x,l,V,W,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have E:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have O:=h.q.hv.2
  have S:=h.q.hv.1
  have g:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;specialize eqn3 F;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,N⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,N⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega);obtain C|C:=nu;obtain j|⟨j,s,YC,YB,YA,o⟩:=h.vCases;exact ZqH 24 C hk I J N lmu wx3 wx0 Q lev K P O S f B E V W;exact Zrf 12 C hk I J N hL wx3 wx0 K P O Q lev j E B s o;exact Znj 3 hk I hs C P O K J N hL wx3 f B E wx0 Q lev
  obtain C|C:=nu;exact ZqH 21 C hk I J N wx1 wx7 m wx0 K P O S E B V W Q lev;exact Znj 1 hk I J C K P h.q.hi N wx1 wx7 f B wx0 Q lev E g;obtain C|C:=nu;exact ZqH 22 C hk I J N lmu wx7 m wx0 K P O S Q lev E B V W;exact Znj 2 hk I N lmu C wx0 Q lev J K P h.q.hi wx7 f B E g;obtain C|C:=nu;exact ZqH 20 m lmu C I hs l K P J N wx5 n h.q.hr F V W lev E B;exact Zni 20 lev N wx0 wx5 F J I hs x K P n rv h.q.hr E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:(-3*H)+3*U67<=yT:=ZtV 1 y um67
  have w71:(-2*H)+2*U67<=yW:=ZtV 2 y2 ur67
  have N:=rest3 (by omega);norm_num[urn,eSpec] at N;obtain U|U:=nu;exact ZqH 23 U hk I w71 lmu hL J N m K P g S B V W d F lev;exact Znj 17 n I hs lmu w71 P rv U x K J N f d F lev B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pole.1
  have D:=high.eq
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=high.w2
  have M:=h.cz
  have O:=h.bi
  have P:=h.q.hL
  have V:=h.q.he.1
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩:=h.bucket l
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨B,J,n,YC⟩|⟨B,J,n⟩|⟨B,J,n⟩|⟨B,J⟩|⟨B,J,n,YC⟩|⟨B,J,n⟩|⟨B,J,n,_⟩|⟨B,J⟩:=one
   ·have Q:-(4*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S,YB⟩:=wcn (extra) B (by omega)
    exact Zan 15 E h.q.ha B D f h.q.hv.2 hw h.b0 l lev
   ·have Q:0<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S⟩:=wco (extra) B (by omega)
    exact Zay 2 lev h.q.ha D l B f hw h.b0 h.q.hv.2 E
   ·have Q:-(2*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S⟩:=uqj (extra) B (by omega)
    exact Znj 8 f hw la B D j M Q J S l lev av g F C E
   ·have Q:-(2*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W⟩:=uqk (extra) B (by omega)
    obtain N|N:=ubS h.q.hp (by omega) (312460)
    ·exact Znj 9 la B f D O j M Q P W l lev F av E C un
    ·exact Znj 7 f B av la D Q W P l M N O j V E F C
   ·have Q:-(4*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S,YB⟩:=uql (extra) B (by omega)
    exact ZkM 27 B av D la f M Q YB l lev J O j V E F C
   ·have Q:0<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S⟩:=uqm (extra) B (by omega)
    obtain N|N:=ubS h.q.hp (by omega) (111968)
    ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by omega) (0)
     ·exact Znj 12 lev la B f D P l O j M Q S av E h.q.ha F C
     ·exact Zrf 8 lev B f D P l M Q S O j h.q.hv.2 E g C F U ya
    ·exact Znj 0 B N av D la f P l M Q S O j V F E C
   ·have Q:-(2*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W,S,_⟩:=uiO (extra) B (by omega)
    obtain N|⟨N,d,YG,YF,YE,YD⟩:=h.vCases
    ·obtain ⟨U,R⟩|⟨U,R,m,o⟩|⟨U,R,m,o⟩|⟨U,R,m,o,YA⟩|⟨U,R,m,o,YA⟩:=h.ubv high
     ·exact Znj 16 lev V K av B D lm O j Q S I M J F U N
     ·exact Znj 14 lev V D B R K j O Q S I M J E F g un
     ·exact Zrf 9 lev Q S B D lm I M J yn ya F g un O R h.q.he.2 N
     ·exact Znj 15 lev V R B D lm Q S I O j M J F g un N
     ·exact Znj 15 lev V R B D lm Q S I O j M J F g un N
    ·obtain ⟨U,R⟩|⟨U,R,m,o⟩|⟨U,R,m,o⟩|⟨U,R,m,o,YA⟩|⟨U,R,m,o,YA⟩:=h.ubv high
     ·exact yk 8 YE U
     ·exact Znj 13 lev h.q.hi D B K j O Q S I M J F C d YD N
     ·exact Zag 9 h.q.he.2 m K h.q.hi d N
     ·exact Zad 0 j K R d N
     ·exact Zad 0 j K R d N
   ·have Q:-(4*H)<=yJ:=by clear*-lev jm B;omega
    obtain ⟨s,W⟩:=ued (extra) B (by omega)
    obtain ⟨N,d⟩|N:=se I B
    ·simp only at d
     exact Znj 10 h.q.hi high.w5 lm D B K j O Q P W I lev M g C F
    ·exact Znj 11 h.q.hi high.w5 lm D N K j O M Q P W I lev g C F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   exact Znj 5 D la f K O j M Q P av g y2 C x I lev E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   exact Znj 6 D la f K O j M Q P av g y2 C cm I lev E
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have Q:=jr (by omega)
   norm_num[urn,eSpec] at Q
   exact Znj 4 D la f K lm av j O M I Q y2 P un C x lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qiZ (z:wb9) (J:ℚ) (b:J+8192<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E -> 0<=d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jgk z:=by
 have h:=pay ⟨27401623,500,-73684186,17329806,19512412,-36842078,-10071364,0,7926472,58256522,0,9133711,-10766063,28448,1064032,0,0⟩ (871163) (320769) ⟨by decide,by decide,by decide,zWE⟩
 dsimp only [jgk,holds,coords,qri,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1283076:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qs0:Rules53 .a 1024 ⟨27042267,25556673,-32152939,7468115,18524725,-25992700,1809428,0,16960923,10,646400,4378199,-17440751,5721748,827462,0,943114⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pos
  have E:=h.q.hi
  have F:=h.bi
  have G:=h.q.hv.1
  have M:=h.cz
  have P:=h.q.he.2
  have S:=h.q.hL
  have d:=h.limit
  have l:=h.q.hv.2
  have YA:=h.q.he.1
  have YB:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,N,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨C,D,n,J⟩|⟨C,D,n,J,m⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D⟩|⟨C,D,n⟩|⟨C,D,n⟩|⟨C,D⟩:=cost
  obtain I|⟨I,W⟩:=h.cash67;obtain j|⟨j,YD⟩|j:=h.noGPay;obtain ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩:=h.ucJ;exact yk 8 I R;obtain x|x:=step53 i (0);exact ZkD 25 h.q.hK C N U B D J M V A G F h.b0 g;exact ZkD 21 h.so f l B D J C h.q.hK M V I A YB x;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 6 O Q K C N D J F f P E M V I A;exact ZbF 8 O Q K C N D J F f G P M V I A;exact yk 8 I j
  obtain ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩:=h.ucJ;exact yk 8 I R;obtain x|x:=step53 i (0);exact ZkD 25 h.q.hK C N U B D J M V A G F h.b0 g;exact ZkD 21 h.so f l B D J C h.q.hK M V I A YB x;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 3 C K O N U f B D J F M V I A E;exact ZbF 6 O Q K C N D J F f P E M V I A;exact ZbF 8 O Q K C N D J F f G P M V I A;exact ZkD 18 h.so C N U ue B D J F M I E g A
  obtain ⟨I,W⟩|⟨I,W⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩|⟨I,W,o,s⟩:=h.ucJ;exact ZkD 19 h.so C N U ue B D m F J I E g A;exact ZkD 20 h.so C N U B D m F V J A E G g;exact ZbF 4 C W o N U f B D m F J V I A E;exact ZbF 4 C W o N U f B D m F J V I A E;exact ZbF 4 C W o N U f B D m F J V I A E;exact ZbF 7 o s W C N D m F f P E J V I A;exact ZbF 9 o s W C N D m F f G P J V I A;obtain I|⟨I,W⟩:=h.cash67;obtain j|⟨j,YD⟩|j:=h.noGPay;exact Zae 11 YA C j az h.so hz.hw h.b0 l G;exact yk 8 I j
  obtain ⟨R,K⟩|⟨R,K⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩|⟨R,K,O,Q⟩:=h.ucJ;exact yk 8 I R;exact ZbF 5 C j K S F d f U P D G V M A g;exact ZbF 17 Q S C N YA D F d l YB M V I G A;exact ZbF 13 j Q C S F D d E U P M V G A g;exact ZbF 16 Q S D F C O N f G re YB M V I A;exact ZbF 11 j Q C F d U f E S D V P M A g;exact ZbF 12 j Q C S F d f U G D V P M A g;exact ZbF 10 S D W F N ue ur az C hz.hw E I YB M A;exact ZbF 14 rb h.pay.floor az S n F C N U um D A f YA G;exact ZbF 15 rb h.pay.floor az S D F C N U um M A f YA G
  exact ZkD 23 kz V C YC uk uv f B S n F M A E;exact ZkD 22 kz V C YC uk uv f B S n F D A E;exact ZkD 24 kz V C YC uk uv f B S D F M A E
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M V hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,Q,f,O,N,P,j,W,m,S,U,s,K,o⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zni 0 h.pay.floor D P J A h.bi O h.q.hK N h.q.hv.2 E I R C K M;exact ZkM 24 B h.so E P Q J D A h.b0 R h.pay.pole.1 S U I C K M;obtain E|E:=hf;exact ZqV 13 B h.so h.b0 J D F R O N h.q.hv.2 E I C K M;exact ZkM 25 A h.so E P Q J D F h.b0 R h.pay.pole.1 S U I C K M;exact ZqV 10 B h.so h.b0 K gr D A F her C R O N Q I;exact Zni 10 K gr J h.pay.floor P A h.bi B R O N hw V her C I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,S,W,f,uk,ur,m,s,x,ay,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,P⟩|⟨F,P,Q,R⟩|⟨F,P,Q,R⟩|⟨F,P,Q⟩:=eqn;obtain E|E:=nu;exact Zrf 5 E hk K f j A hL P F O N D s x C U I B;exact Zni 1 K hk O A hL P N S W o E C F I U B;obtain E|E:=nu;exact Zrf 6 E hk K f j A P R F O N D s x C U I B;exact Zni 2 K hk O A P R N S W o E C F I U B;obtain E|E:=nu;exact Zrf 7 E hk K f j A P R F O N D s x C U I B;exact Zni 3 K hk O A P R N S W o E C F I U B;obtain E|E:=nu;exact ZkM 21 hk lmu E K A f rv m S Q O D C N J I B
  obtain n|⟨n,YA⟩:=uca nuq;exact Zni 4 K hk O A F Q N S W o E C n I J B;obtain V|⟨V,g⟩:=h.cash67;exact ZqV 12 K hk O A F Q rv m S V N B C I J;exact Zni 9 g f K hk A F Q m re B O N j V I J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZkM 23 A lmu y F K hs f h.q.hv.1 O D m C N B j d J;obtain E|⟨E,l⟩:=uca nuq;exact Zni 5 K hk O A lmu y W h.q.hv.2 F C N D E d J B;exact Zni 6 K W hk S m rv O A y E l C N d J B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,d,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hv.2
  have I:=h.pay.pole.1
  have J:=h.pay.pos
  have K:=h.q.hv.1
  have M:=h.q.hc
  have P:=h.cz
  have R:=high.w2
  have S:=h.q.hi
  have U:=h.q.hL
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,j⟩|⟨F,j⟩|⟨F,j⟩:=h.bucket o
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,N,x⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,x⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩:=one;exact Zaa 11 K h.q.ha C B h.so D hw W o;exact Zaa 18 K h.q.ha C B h.so D hw W o;exact ZkM 22 hw la C B s yn ya J E N K P I W o M A;exact ZkM 19 C la B s l yn ya U J E S P I W o M A;exact ZkM 20 C la B s l yn ya J E x S P I W o M A;obtain O|O:=ubS h.q.hp (by decide) (358);obtain Q|Q:=ubS h.q.hp (by decide) (357);exact Zah 26 A C h.so W B Q D h.q.ha K o
  obtain g|⟨g,YJ⟩:=h.cash67;obtain YA|⟨YA,YD,YI,YC,YH,YG⟩:=h.vCases;exact ZqW 24 C la B U J N W Q A P d g S F M YA;exact Zal 4 A C YC B O YD o;exact ZqW 25 C la s B Q J l U N S g W P o M A;exact ZqV 11 C h.so W U J N O A uv D P I M S F;obtain ⟨O,V⟩|⟨O,V,m,f⟩|⟨O,V,m,f⟩|⟨O,V,m,f,YF⟩|⟨O,V,m,f,YF⟩:=h.ubv high;obtain Q|⟨Q,YB,YE⟩:=h.fix;exact yk 6 O Q;exact Zni 11 R V h.pay.floor s C B n E N h.bi P M A D K F;obtain Q|Q:=ubS h.q.hp (by decide) (340);exact Zaj 8 A n Q D K h.q.ha o
  exact Zni 7 D m f h.bi R B C E N Q A P d O M F;obtain Q|⟨Q,YB,YE,YM,YL,YK⟩:=h.vCases;exact ZkM 26 f E N h.bi C B n yn ya V P d O M A F Q;exact Zag 9 A m R S YB Q;exact Zni 8 V f C B n E N h.bi P d O M ie D K F;exact Zni 8 V f C B n E N h.bi P d O M ie D K F;obtain ⟨O,V⟩|O:=se F C;simp only at V;exact ZqW 26 B h.pay.floor d s n C R U E h.bi D P M F A K;exact ZqW 27 B h.pay.floor d s n O R U E h.bi D P M F A K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zni 12 R la B n s J U l y I S W P A j F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zni 13 R la B n s J U l y I S W P A cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zni 14 R la B n s J U l y F I S W P A j
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xaB (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):xdp z:=by
 have h:=pay ⟨27042267,25556673,-32152939,7468115,18524725,-25992700,1809428,0,16960923,10,646400,4378199,-17440751,5721748,827462,0,943114⟩ ⟨by decide,by decide,by decide,qs0⟩
 dsimp only [xdp,holds,coords,qYZ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zQX:MixRules62 .psi 256 ⟨30734064,500,-82582761,19110855,22180650,-41291366,-11622755,0,1524033,103071834,0,10244524,-11778351,1382149,1165409,0,132356⟩ 987604:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,m,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.2
  have E:=h.pay.pole.1
  have F:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.hL
  have J:=h.cz
  have o:=h.so
  have s:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,U,M,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,YC,P⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨W,K,n,S⟩|⟨W,K,n,S,YB⟩:=uqn (mix) B (by decide);obtain O|⟨O,YA,YG,YF,YE,YD⟩:=h.vCases;obtain ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩:=h.ucJ;exact ZkQ 13 M B o G V U P J C S A Q F m;obtain g|g:=step53 i (0);exact ZkQ 21 h.q.hs B M l P A J C S j m O G g;obtain d|d:=step53 k (-1);exact ZkQ 19 P S A J C E uk o V D W s F d;exact ZkQ 18 P S A J C B s j m G d V D g;exact ZbL 10 o R N B M G V P S A J C O j m;exact ZbL 10 o R N B M G V P S A J C O j m
  exact ZbL 10 o R N B M G V P S A J C O j m;exact ZbL 10 o R N B M G V P S A J C O j m;exact ZbL 10 o R N B M G V P S A J C O j m;exact ZkQ 15 h.q.hi B U G V kz P S A J C E m O;exact ZkQ 14 M B o G V U P C S YB A E F m;obtain ⟨W,K⟩|⟨W,K,n⟩:=uhz (mix) B (by decide);obtain O|⟨O,YA⟩|O:=h.noGPay;exact Zae 9 h.q.he.1 B O az o hz.hw h.b0 D F;exact Znk 0 hz.hw U B M l V D G C K A I J O;obtain ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩|⟨Q,N,R,f⟩:=h.ucJ;exact Znk 0 hz.hw U B M l V D G C K A I J Q
  exact ZbL 11 h.q.hi B N h.limit U G V C K A I J j uv m;exact ZkQ 25 hz.hw B M U C K A I J j G D F m;exact ZkQ 20 C K A I J B M V G D F s j m;exact ZkQ 20 C K A I J B M V G D F s j m;exact ZkQ 16 s B M U C K A I J j G D F m;exact ZkQ 25 hz.hw B M U C K A I J j G D F m;exact ZkQ 26 hz.hw B M l V D G C n A I K j E
  obtain ⟨W,K⟩:=ugc (mix) B (by decide);obtain O|⟨O,YA⟩|O:=h.noGPay;exact Zae 14 h.q.he.1 B O az o hz.hw h.b0 D F;exact Znk 1 hz.hw U B M l V D G C K A I J O;exact ZkQ 27 hz.hw B M l V D G C K A I J j E
  obtain ⟨W,K⟩:=ugT (mix) B (by decide);exact ZkQ 17 s B M U C K A I J E m G D F;obtain ⟨W,K,n⟩|⟨W,K,n⟩|⟨W,K⟩:=uqo (mix) B (by decide);exact ZkQ 23 h.q.he.2 C B x G kz V n A I J j E F;exact ZkQ 24 h.q.he.2 C B x G kz V n A I K j E F;exact ZkQ 22 h.q.he.2 C K W x V kz uk G j A I J E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U N hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,x,S,o,n,m,s,d,W,f,ay,O,l⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.he.1
  have P:=h.cz
  have Q:=h.bi
  have V:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain ⟨E,D⟩|⟨E,D,M⟩:=ulh (ucN mix hp) B (by decide);obtain R|R:=hf;exact Zrr 6 C D I P h.so m j O N J A R Q F U;exact Ziw 1 B C D h.so R I P O n Q N h.q.hv.1 A W f U J;exact Zrr 7 E C h.so I P M O S A gr U N J Q F
  obtain ⟨E,D,M⟩:=uet (ucN mix hp) B (by decide);exact Zrr 3 B h.so C I P M O S A gr U N J Q F;obtain ⟨E,D,M⟩|⟨E,D⟩:=umh (ucN mix hp) B (by decide);exact Zrr 10 B K ef M P O D S A gr U N J Q F;exact Zrr 11 K O E gr hw her D I P S A N V Q F
  obtain ⟨E,D⟩:=uqh (ucN mix hp) B (by decide);exact Zrr 9 K O B gr hw her D I P S A N V Q F
  obtain ⟨E,D⟩:=uqi (ucN mix hp) B (by decide);exact Zrr 8 C O B gr hw her D I P S A N V Q F
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O K hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,s,W,n,f,x,j,d,U,V,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have J:=h.bi
  have N:=h.q.hv.1
  have P:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step O
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (134);exact Zgv 25 J F hk C Q K wx1 D I hL wx3 f A wx0 U V N O;exact Zrr 5 hk F wx1 I hL wx3 D W A J K P E Q B;exact Znl 1 hk F wx1 C J K P I hL wx3 D W A wx0 B O;obtain C|C:=nu
  exact Zgv 22 C hk F wx3 I wx1 wx7 D f wx0 J K N A U V O B;exact Znl 2 hk F wx3 C J K P I wx1 wx7 D W A wx0 B O;obtain C|C:=nu;exact Zgv 23 C hk F wx3 I wx1 wx7 D f wx0 J K N A U V O B;exact Znl 3 hk F wx3 C J K P I wx1 wx7 D W A wx0 B O;obtain C|C:=nu;exact Zgv 24 wx2 I lmu wx5 C D F hs E j J K P U V h.q.hr A B;exact Zrr 12 h.q.hs hk F rv J K wx2 I wx0 wx5 D W A E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain S|S:=nu;exact Zgv 21 hs S F y71 w71 lmu hL I m f A U V J K N E B;exact Znl 8 y71 F hs I lmu w71 m j S J K rv h.q.hr E A B
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have M:=h.cz
  have O:=h.q.hi
  have P:=h.bi
  have Q:=h.q.hL
  have U:=h.so
  have W:=high.w2
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket d
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K⟩|⟨C,J⟩|⟨C,J,K,m⟩|⟨C,J,K⟩|⟨C,J,K,_⟩|⟨C,J⟩:=one
  obtain ⟨o,j,R,YA⟩:=wcn (extra) C (by decide);exact Zaa 9 I h.q.ha C A U YC hw h.b0 d
  obtain ⟨o,j,R⟩:=wco (extra) C (by decide);exact Zaa 16 I h.q.ha C A U YC hw h.b0 d
  obtain ⟨o,j,R⟩:=uqj (extra) C (by decide);exact Znm 22 A C U hw f h.b0 K M J R D av B yn ya d I
  obtain ⟨o,j⟩:=uqk (extra) C (by decide);exact Znl 9 U C la A av J Q M j D P f I B d E
  obtain ⟨o,j,R,YA⟩:=uql (extra) C (by decide);obtain S|⟨S,V,g,YB,YF,YG⟩:=h.vCases;obtain N|N:=ubS h.q.hp (by decide) (102);exact Znm 24 U la C A N f m YA D M J s B yn ya I d;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Znm 27 O P m YA D M J s B C A n ay N E F S;exact Znm 21 C U A m YA D M J P f I s B n ya d E;exact Zgw 26 C U A m YA D M J P B d V YG f O S
  obtain ⟨o,j,R⟩:=uqm (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (89);exact Znm 25 U la C f A S K Q M R D av B yn ya I d;obtain ⟨N,l⟩|N|⟨N,l,YD,YE⟩|⟨N,l,YD,YE⟩:=h.ueM high;exact Znl 0 C av A U K D Q M R F P f O N S E;exact Znl 11 K R D Q M s B C P A N f S E O F;obtain n|n:=ubS h.q.hp (by decide) (90);exact Zgw 27 C U P f A n K Q R D M s un I l d;exact Zrr 4 C U K Q M R D s un P f O F n E;exact Znl 6 A YD C U P K R D Q M s un h.b0 h.q.he.2 I d
  obtain ⟨o,j,R,_⟩:=uiO (extra) C (by decide);obtain ⟨S,V⟩|⟨S,V,g,YB⟩|⟨S,V,g,YB⟩|⟨S,V,g,YB,YF⟩|⟨S,V,g,YB,YF⟩:=h.ubv high;exact Znl 12 W av C A lm K M J R D f E S P O F;obtain N|N:=ubS h.q.hp (by decide) (85);exact Znm 26 f A W P C V N K D M J R F s un yn ya;exact Znl 7 A g C V N f K R D M J s un P F O;obtain N|⟨N,l,YD,YE,YI,YH⟩:=h.vCases;exact Ziw 0 K D M J R C A lm yn ya V P O s un F N;exact Zag 9 h.q.he.2 g W O l N;obtain N|N:=ubS h.q.hp (by decide) (85);exact Zak 24 I A V lm N f YC d
  exact Znl 10 E C A lm N f K M J R D s un P F O;obtain N|N:=ubS h.q.hp (by decide) (85);exact Zak 24 I A V lm N f YC d;exact Znl 10 E C A lm N f K M J R D s un P F O
  obtain ⟨o,j⟩:=ued (extra) C (by decide);obtain ⟨S,V⟩|S:=se F C;simp only at V;exact Znl 13 W C A lm V Q M j D s B P f O E F;exact Znl 14 W S A lm J Q M j D s B P f O E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znl 4 A U W lm av P f y Q M y2 x F B un E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znl 5 A U W lm av P f y Q M y2 cm F B un E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znm 23 A U W y F Q M y2 av yn ya x B P f I E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQd (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):xH6 z:=by
 have h:=pay ⟨30734064,500,-82582761,19110855,22180650,-41291366,-11622755,0,1524033,103071834,0,10244524,-11778351,1382149,1165409,0,132356⟩ (987604) ⟨by decide,by decide,by decide,zQX⟩
 dsimp only [xH6,holds,coords,xJB,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qt7:JRulesB72 .e .psi 256 ⟨32423468,25406394,-31503871,5035449,20465570,-25500879,-4074016,0,1695216,25595924,626789,4356860,-11283982,1415708,1091117,0,575820⟩ 54143 353095:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.he.1
  have I:=h.q.hr
  have J:=h.cz
  have K:=h.bi
  have M:=h.limit
  have N:=h.q.hv.2
  have R:=h.pay.pos
  have V:=h.pay.pole.1
  have f:=h.q.hi
  have d:=h.q.he.2
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,n,S,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨E,G,YM,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have W:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q,YH,YB⟩|⟨YD,Q,YH,YB,YJ⟩:=uqn (mix) E (by decide)
   ·obtain s|⟨s,YG,YU,YT,YS,YR⟩:=h.vCases
    ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩:=h.ucJ
     ·obtain U|U:=ubS h.modT (by decide) (0)
      ·exact Zic 22 YB W R x C J G S n d K uk A f B U O
      ·obtain P|P:=step53 i (0)
       ·exact Zic 23 h.q.hK E S n YB W R x C J G U A K h.b0 B un
       ·obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zic 12 E YE YB R x W G C J K U n l B A I P
        ·exact Zic 13 E YE YB R x W G C J K U n l A B un P
     ·obtain U|U:=step53 i (0)
      ·exact Zic 24 h.q.hK E S re YB W R x C J G o O A K h.b0 s
      ·obtain P|P:=ubS h.q.hp (by decide) (0)
       ·obtain YA|YA:=step53 k (-1)
        ·obtain YK|YK:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
         ·exact Zic 21 YB W R x C J G YE YD V A uk l B I U YA
         ·exact Zic 21 YB W R x C J G YE YD V A uk l B I U YA
        ·exact Zic 20 YB W R x C J G n l B E I K V A YA U
       ·exact Zic 11 E YE YB R x W G C J K o O P l A N U
     ·exact ZhZ 16 g m E S YB W R x C J G o O K A d f s
     ·exact ZhZ 16 g m E S YB W R x C J G o O K A d f s
     ·exact ZhZ 16 g m E S YB W R x C J G o O K A d f s
     ·exact ZhZ 17 g j m E S YB W x C J G K l B o O d A
     ·exact ZhZ 15 YE g j m E S K l YB W x C J G o O A B
    ·exact Zic 19 YB W R x C J G E K V A n un l kz f s
   ·obtain s|⟨s,YG⟩|s:=h.noGPay
    ·exact Zic 15 YE E S n ue YJ W R x C G YB K f V un A
    ·exact Zic 14 YE E S n ue YJ W R x C G YB K f un s A
    ·exact Zic 15 YE E S n ue YJ W R x C G YB K f V un A
  ·have W:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩|⟨YD,Q,YH⟩:=uhz (mix) E (by decide)
   ·obtain s|⟨s,YG⟩|s:=h.noGPay
    ·exact Zae 9 F E s az YE hz.hw h.b0 N B
    ·exact ZhZ 18 S YG h.pay.floor av K n E l hz.hw Q W G C D J B I A
    ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩:=h.ucJ
     ·exact ZhZ 21 S m s av n E K l hz.hw Q G W D B C I J A
     ·exact ZhZ 12 E s m Q G W D K M n l B C d J o A un
     ·obtain U|U|U|U|⟨U,YC⟩|U|U|U:=h.ucM
      ·exact yk 8 O U
      ·exact gk 0 m U
      ·exact ZbU 17 Q W j K S F G C D J E g o O U A B I
      ·exact ZbU 14 Q W U G C D J M E S I o O K l A F B
      ·exact ZbU 11 Q W YC E S n G C D J M o O K N B A I
      ·exact ZbU 10 Q W U G C D J o O K E g S N I A F B
      ·exact ZbU 19 Q U E S F G W D C J M K N B o O I A
      ·exact ZbU 2 U Q G W D M C E S F J o O K N B I A
     ·obtain U|U|U|U|⟨U,YC⟩|U|U|U:=h.ucM
      ·exact yk 8 O U
      ·exact gk 0 m U
      ·exact ZbU 18 Q W j G C D J E S K o A f n B I U un
      ·exact ZhZ 23 S U M E hz.hw n K l o un Q W G C D J A F
      ·exact ZbU 13 Q W YC G C D J M o O K E S l F B A I
      ·exact ZcZ 5 j U Q W G C D K E S l F J B o O A I
      ·exact ZbU 20 Q U G W D C J M E K S l B o O F I A
      ·exact ZbU 3 U Q G W D M C J E o O K S l F B I A
     ·exact ZbU 16 Q W j K E g S l N G C D J o O I A B
     ·obtain U|⟨U,YC,YQ,YP,YO,YN⟩:=h.vCases
      ·obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67
       ·exact yk 8 O P
       ·exact gk 0 m P
       ·obtain YA|YA|YA|YA|⟨YA,YL⟩|YA|YA|YA:=h.ucM
        ·exact yk 8 O YA
        ·exact gk 0 m YA
        ·exact ZbU 27 j P K E S Q W G C D J o O YA A F B I
        ·exact ZbU 15 Q W YA G C D J M E S I o O K N A F B
        ·exact ZbU 12 Q W YL E S l G C D J M o O K N B A I
        ·exact ZbU 25 j YA Q W G D J C E S F K N o O B I A
        ·exact ZbU 19 Q YA E S F G W D C J M K N B o O I A
        ·exact ZbU 2 YA Q G W D M C E S F J o O K N B I A
       ·exact ZhZ 27 P YF E S l K M Q W D G C J o O U A I
       ·exact ZbU 26 j P Q W G D J C E S F K N o O B I A
       ·exact ZhZ 14 l P M E K S hz.hw Q G W D C J o O I U A
       ·exact ZbU 4 P Q G W D M C E S F J o O K N B I A
      ·obtain P|P|P|⟨P,YF⟩|P|P|P:=h.zero67
       ·exact yk 8 O P
       ·exact gk 0 m P
       ·exact ZbU 0 P j E Q G W D C J V K A f YC n F un U
       ·exact ZhZ 26 YF j E Q W G C D J K V A f YC n F U un
       ·exact ZhZ 25 P j E Q G W D C J V K A n F f YC un U
       ·exact ZbU 1 P j E Q G W D C J V K A n F f YC un U
       ·exact ZbU 5 P j E Q G W D C J V K A f YC n F un U
     ·obtain U|U|U|⟨U,YC⟩|U|U|U:=h.zero67
      ·exact yk 8 O U
      ·exact gk 0 m U
      ·obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
       ·exact yk 8 O P
       ·exact gk 0 m P
       ·exact ZcZ 4 j U K E S Q W G C D J o O P A F B I
       ·exact ZhZ 23 S P M E hz.hw n K l o un Q W G C D J A F
       ·exact ZbU 13 Q W YF G C D J M o O K E S l F B A I
       ·exact ZcZ 1 j P Q W G D J C E K S l o O F B I A
       ·exact ZbU 20 Q P G W D C J M E K S l B o O F I A
       ·exact ZbU 3 P Q G W D M C J E o O K S l F B I A
      ·obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
       ·exact yk 8 O P
       ·exact gk 0 m P
       ·exact ZcZ 3 j YC K E S Q W n o O G C D J re P A I
       ·exact ZbU 14 Q W P G C D J M E S I o O K l A F B
       ·exact ZbU 12 Q W YF E S l G C D J M o O K N B A I
       ·exact ZcZ 0 j P Q W G D J C E S F K N o O B I A
       ·exact ZbU 19 Q P E S F G W D C J M K N B o O I A
       ·exact ZbU 2 P Q G W D M C E S F J o O K N B I A
      ·exact ZcZ 2 j U Q W G D J C E S F K N o O B I A
      ·exact ZbU 21 Q U E S F G W D C J M K N B o O I A
      ·obtain P|P|P|P|⟨P,YF⟩|P|P|P:=h.ucM
       ·exact yk 8 O P
       ·exact gk 0 m P
       ·exact ZbU 6 U j E K S Q W n o O G D J re C P A I
       ·exact ZbU 14 Q W P G C D J M E S I o O K l A F B
       ·exact ZbU 12 Q W YF E S l G C D J M o O K N B A I
       ·exact ZcZ 0 j P Q W G D J C E S F K N o O B I A
       ·exact ZbU 19 Q P E S F G W D C J M K N B o O I A
       ·exact ZbU 2 P Q G W D M C E S F J o O K N B I A
   ·exact ZbU 24 rb h.pay.floor az YH G W D C Q E hz.hw n K l N B um A
  ·have W:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugc (mix) E (by decide)
   obtain s|⟨s,YG⟩|s:=h.noGPay
   ·exact Zae 14 F E s az YE hz.hw h.b0 N B
   ·exact ZhZ 19 S YG h.pay.floor av K n E l hz.hw Q W G C D J B I A
   ·obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩|⟨O,m,g,j⟩:=h.ucJ
    ·exact ZhZ 22 S m s av n E K l hz.hw Q G W D B C I J A
    ·exact ZhZ 13 E s m Q G W D K M n l B C d J o A un
    ·exact ZbU 9 Q W j G C D J E S F M I o O K N A B
    ·exact ZbU 7 f j E S K M Q W G C D J n d B o A un
    ·exact ZbU 8 Q W j K E g S l N G C D J o O I A B
    ·exact ZbU 22 s j E Q W D G C J M n l d o K f A un
    ·exact ZbU 23 s j E Q W G C D J M n l d K f o A un
  ·have W:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q⟩:=ugT (mix) E (by decide)
   obtain s|⟨s,YG⟩|s:=h.noGPay
   ·exact Zaq 15 F E s az YE hz.hw h.b0 N B
   ·exact ZhZ 20 S YG h.pay.floor av K n E l hz.hw Q W G C D J B I A
   ·exact ZhZ 24 S s o av az E K l hz.hw Q G W D C J B I A
  ·have W:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YD,Q,YH⟩|⟨YD,Q,YH⟩|⟨YD,Q⟩:=uqo (mix) E (by decide)
   ·exact Zic 17 uv G o E uk YI kz l YH R W D C J K A f
   ·exact Zic 18 uv G o E uk YI kz l YH R W D C Q K A f
   ·exact Zic 16 uv Q G o YD uk YI kz l R W D C J K A f
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m s hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,l,j,uk,ur,ue,d,g,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.pay.pole.1
  have E:=h.q.hL
  have I:=h.q.hi
  have K:=h.cz
  have M:=h.q.hv.1
  have N:=h.q.he.1
  have O:=h.bi
  have R:=h.so
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,W⟩|⟨B,F,W⟩|⟨B,F⟩:=cost
  obtain ⟨S,Q⟩|⟨S,Q,P⟩:=ulh (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zqv 17 l lf Q h.pay.floor F j s o O uk h.q.hK J x U E K f A m;exact Zqy 12 B Q F R J N O U E C j M K f D d g A I m;obtain J|J:=hf;exact Zqs 15 I S F R s O J P C U E K f o A l un m;exact Zqy 11 B F R J P N O U E C j M K f D d g A I m
  obtain ⟨S,Q,P⟩:=uet (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zqs 14 I B R s O J P C F U E K f o A l un m;obtain YB|YB:=h.far1 m more B;obtain YA|YA:=ubS h.q.hp (by decide) (140);exact Zqy 8 P C F U E K f R h.b0 D j B A J YA h.q.he.2 M d g m;obtain V|⟨V,n⟩|⟨V,n⟩|⟨V,n⟩:=h.bucket m;exact Zqv 2 B R J j o P U C F h.q.hc E s YA N K O V A I;exact Zqr 22 B R J P N O U E C F j M K n D d g A I V;exact Zqr 24 B R J P N O U E C F j M K f D d g A I V;exact Zqr 23 B R J P N O U E C F j M K n D d g A I V
  exact Zqr 25 B R J P N O U E C F j M K f D d g A I YB;obtain ⟨S,Q,P⟩|⟨S,Q⟩:=umh (ucN mix hp) B (by decide);exact Zqs 17 B W R P C U Q K f o gr her s l un O A I;exact Zfa 3 Q U h.pay.floor j W E K f O o l S hw gr her s A x I
  obtain ⟨S,Q⟩:=uqh (ucN mix hp) B (by decide);exact Zfa 2 Q U h.pay.floor j W E K f B O o l hw gr her s A x I
  obtain ⟨S,Q⟩:=uqi (ucN mix hp) B (by decide);exact Zfa 1 Q U h.pay.floor j F E K f B O o l hw gr her s A x I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev f j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,W,n,m,uk,d,ue,s,x,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step f
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain F|F:=nu;obtain S|S:=ubS h.q.hp (by decide) (134);exact Zqt 25 F S hk N wx3 P Q B hL wx1 J m V O C wx0 s x A E f;exact Zqy 4 N hk F m W wx3 Q B wx0 wx1 J j S K O hL P I A E
  exact Zqv 24 E hk N j P F wx3 B wx1 Q hL J O W wx0 A n o f;obtain F|F:=nu;exact Zqt 23 F hk N wx7 K P Q B wx1 wx3 J m V O C wx0 s x A E f;exact Zqv 25 E hk N j P F wx7 B wx3 Q wx1 J O W wx0 A n o f;obtain F|F:=nu;exact Zqt 24 F hk N wx7 K P Q B wx1 wx3 J m V O C wx0 s x A E f;exact Zqv 26 E hk N j P F wx7 B wx3 Q wx1 J O W wx0 A n o f;obtain F|F:=nu;exact Zqy 1 hk lmu F N wx5 K Q B wx2 J O m d P I rv h.q.hr C A E;obtain S|⟨S,l⟩:=uca nuq;exact Zqv 27 E hk N j P F wx5 B wx2 Q wx0 J O W S A n o I
  exact Zqs 13 hk N wx5 K B wx2 Q wx0 J d rv h.q.hr O P C E A I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain U|U:=nu;exact Zqt 22 U hk N w71 y71 lmu hL K P Q B m V O g C s x A E I;obtain F|⟨F,YA⟩:=uca nuq;exact Zqv 23 E hk N j P U w71 B y71 Q lmu O g F I W A n o;exact Zqv 8 hk N w71 K B y71 Q F O U rv d W C g I P E A
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.hL
  have I:=h.pay.pos
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.q.he.1
  have O:=h.q.he.2
  have P:=h.bi
  have R:=high.w2
  have U:=h.q.hi
  have x:=h.so
  have YH:=h.b0
  have YJ:=h.q.ha
  have YQ:=h.pay.pole.1
  have YT:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YD⟩|⟨J,YD⟩|⟨J,YD⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,S,n,YL⟩|⟨D,S,n⟩|⟨D,S,n⟩|⟨D,S⟩|⟨D,S,n,YL⟩|⟨D,S,n⟩|⟨D,S,n,_⟩|⟨D,S⟩:=one
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s,YA⟩:=wcn (extra) D (by decide)
    exact Zaa 9 C YJ D B x K hw YH hg
   ·have o:0<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s⟩:=wco (extra) D (by decide)
    exact Zaa 16 C YJ D B x K hw YH hg
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s⟩:=uqj (extra) D (by decide)
    exact Zqy 5 hw ie x D B s I n o S E M ut av YH yn ya A C hg
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j⟩:=uqk (extra) D (by decide)
    obtain f|f:=ubS h.q.hp (by decide) (115)
    ·obtain Q|⟨Q,m,YF,g,YM,YW⟩:=h.vCases
     ·obtain V|V:=step53 i (0)
      ·obtain W|W:=step53 e (0)
       ·exact Zan 3 C x D YH B YJ V hg f W
       ·obtain l|⟨l,YO⟩:=h.cash67
        ·obtain YC|YC:=ubS h.q.hp (by decide) (114)
         ·exact Zar 1 O D la B YC YJ YH C hg V
         ·exact Zqs 8 D x j I S o F E M ut l A P YH J Q YC W
        ·exact Zqv 15 x D la B av j o F I S E C M l P W A YH hg
      ·exact Zqy 6 la x D B j ie o I S F ut av K M E yn ya hg V A
     ·exact Zai 23 O D g B f m hg
    ·obtain Q|⟨Q,m⟩:=h.cash67
     ·exact Zqs 7 D x j ie f N I S o F E M P ut Q A J U
     ·obtain V|⟨V,YV,Yn,Yd,Yx⟩:=h.uCases
      ·exact Zqs 6 D x j ie f N I S o F E M P Q A J V U
      ·exact Zqv 3 D x B N P j o I S F M E Q U uv C hg Yn A
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s,YA⟩:=uql (extra) D (by decide)
    obtain f|f:=ubS h.q.hp (by decide) (102)
    ·obtain Q|Q:=step53 i (0)
     ·exact Zqr 26 D la f B YA I YL o S E M av yn ya Q YQ C YH A hg
     ·obtain V|⟨V,YV⟩:=h.cash67
      ·obtain W|W:=ubS h.q.hp (by decide) (101)
       ·exact Zah 20 O D x YH B W K YJ C hg
       ·exact Zqs 9 D x YA W ie C I YL o S E M P ut V A J Q
      ·obtain W|⟨W,YE,YK,YG,YP⟩:=h.uCases
       ·exact Zqy 7 la x D B YA ie o I YL M S E K V yn ya hg A Q W
       ·exact Zay 15 O D x YH B f K YK C hg
    ·exact Zqv 4 D x B av ut YA o I YL E ie f N M S P J A U
   ·have o:0<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s⟩:=uqm (extra) D (by decide)
    obtain f|f:=ubS h.q.hp (by decide) (89)
    ·obtain Q|Q:=step53 i (0)
     ·exact Zar 7 O D la B f YJ YH C hg Q
     ·obtain V|V:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 O D x YH B V K YJ C hg
      ·obtain W|W:=step53 b (0)
       ·obtain l|⟨l,YO⟩:=h.cash67
        ·obtain YC|YC:=step53 k (165)
         ·exact Zak 13 C D x V ie K YH YC
         ·exact Zqs 16 s o I n d E F M ut l W A V ie K J YC Q
        ·exact Zqv 6 D x av B s J o I n E F M W V ie C l A Q
       ·exact Zqv 7 D ut av la B s o I n E F M V ie C hg W A Q
    ·obtain Q|⟨Q,m,YF,g,YM,YW⟩:=h.vCases
     ·obtain V|⟨V,YV⟩:=h.cash67
      ·obtain W|W:=ubS h.q.hp (by decide) (90)
       ·obtain ⟨l,YO⟩|l|⟨l,YO,YU,Ym⟩|⟨l,YO,YU,Ym⟩:=h.ueM high
        ·exact yk 8 V l
        ·exact Zfa 8 s o I n E F M D ut V P A B l U J Q f N
        ·obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
         ·exact Zac 13 ay YC YO
         ·obtain YN|YN:=step53 i (0)
          ·exact Zqr 27 D W x B s o I n F M E Q ut V P YH YC ya hg A
          ·exact Zqs 12 D x s f ie C I n o F E M P ut V A J YN
        ·exact Zay 21 O D W x YU B YH C hg
       ·exact Zqs 10 D x s I n o F E M P ut V A W N U J Q
      ·obtain W|⟨W,YE,YK,YG,YP⟩:=h.uCases
       ·obtain l|l:=ubS h.modT (by decide) (0)
        ·exact Zac 2 V l W
        ·exact Zqs 11 D x s I n o F E M P l W A f N U J Q
       ·exact Zqv 5 D x B N P s o I n F M E Q V U hg YK A um
     ·exact Zfa 7 s o I n E F M D B f ie Q P YQ A m YW J U
   ·have o:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j,s,_⟩:=uiO (extra) D (by decide)
    obtain f|⟨f,YI,Ys,Yo,Yj,Yf⟩:=h.vCases
    ·obtain ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩:=h.ubv high
     ·exact Zfa 13 R m h.pay.floor av D B lm s n o S E M P ie K C A J
     ·obtain V|V:=ubS h.q.hp (by decide) (85)
      ·obtain W|W:=step53 i (0)
       ·exact Zqy 3 B g D YF V s o n E M S ut Q P A C hg yn ya W
       ·obtain l|l:=ubS h.q.hp (by decide) (84)
        ·exact Zaj 7 O lm l K C YJ hg
        ·obtain YC|YC:=step53 p (798)
         ·exact ZbP 11 O g V D m B YC K C J
         ·exact Zqv 9 B D m s o n YC E M S ut Q P A l ie K J W
      ·exact Zqv 12 B g D m s o n E M S ut Q P A V N U f J
     ·obtain V|V:=ubS h.q.hp (by decide) (85)
      ·obtain W|W:=ubS h.q.hp (by decide) (84)
       ·exact Zaj 26 O K m lm W YJ hg
       ·obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·obtain YC|YC:=step53 i (0)
         ·obtain YN|YN:=step53 e (0)
          ·exact Zap 1 U lm YF R m hg V YN
          ·exact Zfa 6 s g n o S E M D B lm W YN ut Q P YC A J f
         ·exact gk 8 O m f YC
        ·exact ZaB 20 O lm m f V l ya hg
      ·exact Zfa 5 s g B D YT V m P U n o S E M ut Q A J f
     ·exact Zfa 9 m g D B lm s n o S E M P ie N ut Q A C J
     ·exact Zfa 9 m g D B lm s n o S E M P ie N ut Q A C J
    ·obtain ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩:=h.ubv high
     ·exact yk 8 Yj Q
     ·exact Zqv 13 B g D R s ie n o S E M YI P K YQ A Yf J f
     ·exact Zag 9 O YF R U YI f
     ·exact Zad 0 ie R m YI f
     ·exact Zad 0 ie R m YI f
   ·have o:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨d,j⟩:=ued (extra) D (by decide)
    obtain ⟨f,YI⟩|f:=se J D
    ·simp only at YI
     obtain ⟨Q,m⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g⟩|⟨Q,m,YF,g,YM⟩|⟨Q,m,YF,g,YM⟩:=h.ubv high
     ·exact Zfa 14 R m h.pay.floor av D B lm j YI o F E M P ie K C A J
     ·exact Zqv 19 m g D B R j P K YI o F E O M ut Q A C J
     ·exact Zqv 10 B YT g lm D R K P j YI o F E M O ut Q A J
     ·exact Zfa 10 m g D B lm j YI o F E M P ie N ut Q A C J
     ·exact Zfa 10 m g D B lm j YI o F E M P ie N ut Q A C J
    ·obtain Q|⟨Q,m⟩:=h.cash67
     ·obtain V|V:=ubS h.q.hp (by decide) (85)
      ·obtain ⟨W,YE⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG,YP⟩|⟨W,YE,YK,YG,YP⟩:=h.ubv high
       ·exact yk 8 Q W
       ·exact Zqv 20 YE YG f B R j P K S o F E O M ut Q A C J
       ·exact Zfa 0 YE YG P R lm f B j o S E F M ut Q V A O J
       ·exact Zak 24 C B YE lm V ie K hg
       ·exact Zak 24 C B YE lm V ie K hg
      ·obtain ⟨W,YE⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG⟩|⟨W,YE,YK,YG,YP⟩|⟨W,YE,YK,YG,YP⟩:=h.ubv high
       ·exact yk 8 Q W
       ·exact Zqv 18 YE YK YG f B ie V j o S E F M ut Q P A U J
       ·exact Zqv 16 K YG B f R YT P j o S V F M E O ut Q A J
       ·exact Zfa 4 j YG P f B lm ie U o S E F M ut Q A V N J
       ·exact Zfa 4 j YG P f B lm ie U o S E F M ut Q A V N J
     ·exact Zfa 17 R m av f B lm j S o F E M Q ie N P A U J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   obtain YB|⟨YB,YS⟩|YB:=hb2 J
   ·exact Zqy 13 YB x B N P y2 o I y F M YD ut av un U yn ya A J
   ·exact Zqy 0 YB x B N P y2 o I y M YS YD ut av un U yn ya A J
   ·obtain ⟨d,j⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA,YR⟩|⟨d,j,s,YA,YR⟩:=h.ubv high
    ·exact Zfa 15 R j h.pay.floor av YB B lm y2 y o F M YD P ie K C A J
    ·obtain f|f:=step53 p (373)
     ·exact Zqv 21 j YA YB B y2 o y F M YD ut d P f A O K C J
     ·exact Zqv 14 lm YA j B YB R P y2 f o y F M YD ut d A C J
    ·obtain f|⟨f,YI,Ys,Yo,Yj,Yf⟩:=h.vCases
     ·exact Zqy 10 y2 YA y o F M YB B lm yn ya YD ut d P j A O J f
     ·exact Zag 9 O s R U YI f
    ·exact Zfa 11 j YA YB B lm y2 y o F M YD P ie N ut d A C J
    ·exact Zfa 11 j YA YB B lm y2 y o F M YD P ie N ut d A C J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   obtain YB|⟨YB,YS,Yg⟩|YB:=hb3 J
   ·exact Zqy 14 YB x B N P y2 o I y F M cm ut av un U yn ya A J
   ·exact Zqy 9 y2 o I y YB R lm N M ut av yn ya cm YS C P J A U
   ·obtain ⟨d,j⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA⟩|⟨d,j,s,YA,YR⟩|⟨d,j,s,YA,YR⟩:=h.ubv high
    ·exact Zfa 16 R j h.pay.floor av YB B lm y2 y o F M cm P ie K C A J
    ·exact Zqv 22 j YA YB B R y2 P K y o F O M cm ut d A C J
    ·exact Zqv 11 B YT YA lm YB R K P y2 y o F M cm O ut d A J
    ·exact Zfa 12 j YA YB B lm y2 y o F M cm P ie N ut d A C J
    ·exact Zfa 12 j YA YB B lm y2 y o F M cm P ie N ut d A C J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have o:=jr (by omega)
   norm_num[urn,eSpec] at o
   exact Zqy 2 B x R y2 N J o I y F M YD ut av yn ya P A U C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDK (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jsy z:=by
 have h:=pay ⟨32423468,25406394,-31503871,5035449,20465570,-25500879,-4074016,0,1695216,25595924,626789,4356860,-11283982,1415708,1091117,0,575820⟩ (54143) (353095) ⟨by decide,by decide,by decide,qt7⟩
 dsimp only [jsy,holds,coords,qSu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1412380:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qtG:JRulesB72 .d .psi 512 ⟨90092675,90092675,-95070155,22822569,54370529,-77192957,-13677972,0,4000000010,161742371,1409826,20346248,-32234047,4000000002,3091147,0,885054⟩ 1982430 4752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have G:=h.q.hi
  have I:=h.cz
  have J:=h.q.he.2
  have K:=h.q.he.1
  have M:=h.limit
  have O:=h.pay.pos
  have U:=h.q.hr
  have m:=h.pay.pole.1
  have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,dSpec] at jet
  obtain ⟨B,F,YJ,o⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩|⟨B,F⟩:=cost
  ·have W:0<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨l,P,YC,YB⟩|⟨l,P,YC,YB,YI⟩:=uqn (mix) B (by decide)
   ·obtain S|⟨S,YE,YO,YN,YM,YL⟩:=h.vCases
    ·obtain N|N:=ubS h.q.hp (by decide) (0)
     ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain ⟨s,d⟩|⟨s,d⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩|⟨s,d,YA,YF⟩:=h.ucJ
       ·exact Zrs 14 h.b0 h.so V B R re W o O YB F D s A G C I
       ·exact Zrs 13 YD s n B R re W o O YB F S A G C I
       ·exact Zab 21 J YA N B d
       ·exact Zab 21 J YA N B d
       ·exact Zab 21 J YA N B d
       ·exact Zab 21 J YA N B d
       ·exact Zab 21 J YA N B d
      ·obtain s|s:=step53 e (0)
       ·exact ZkR 6 W o O YB F m V B A hz.hw ar Q ya S N s C I
       ·exact Zrs 10 s V B R re W o O YB F D m A G C I
     ·obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·exact ZkR 5 h.b0 uk h.so n W B N o O YB F az Q ay A G S C I
      ·exact Zrs 21 um n W o O YB h.so R F h.b0 N J A G S C I
    ·obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zrs 17 W o O YB F B m A V un ez kz G S C I
     ·exact Zac 3 ya N YE
   ·exact Zrs 12 YD B R V ue W o O YI F un G m A C YB
  ·have W:-1024<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨l,P⟩|⟨l,P,YC⟩:=uhz (mix) B (by decide)
   ·obtain S|⟨S,YE⟩|S:=h.noGPay
    ·exact Zae 10 K B S az h.so hz.hw h.b0 g D
    ·exact Zgx 3 W YE h.pay.floor F E P av V B R U g A K D C I
    ·obtain ⟨N,j⟩|⟨N,j⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩:=h.ucJ
     ·exact Zgx 0 ez j S av V B R hz.hw W F P E U A D C I
     ·exact ZdD 26 B S j W F P E M V ez J G n A un C I
     ·exact Zgx 14 N n W F f P E M B R G K U A D C I
     ·exact Zgx 10 W F f P E B M R V J G D n A un C I
     ·exact ZkR 3 yn ya f B x R ue V W F P E n un A D C I
     ·obtain Q|Q|Q|⟨Q,YG⟩|Q|Q|Q:=h.zero67
      ·exact yk 8 N Q
      ·exact gk 0 j Q
      ·exact Zgx 13 N n W F Q P E M B R G U A K D C I
      ·exact Zgx 8 W F YG P E M B R ue re n un D U A C I
      ·exact Zgx 15 N f Q n W F P E B R K G D U A C I
      ·exact Zgx 4 W Q M B R ue re F P E n un D U A C I
      ·exact Zgx 5 W Q F P E M B R G V K n A un D C I
     ·obtain Q|Q|Q|⟨Q,YG⟩|Q|Q|Q:=h.zero67
      ·exact yk 8 N Q
      ·exact gk 0 j Q
      ·exact Zgx 9 W F Q P E M B R G V n un A K D C I
      ·exact Zgx 8 W F YG P E M B R ue re n un D U A C I
      ·exact Zgx 16 N f Q n W F E B R G P K D U A C I
      ·exact Zgx 4 W Q M B R ue re F P E n un D U A C I
      ·exact Zgx 5 W Q F P E M B R G V K n A un D C I
   ·exact Zrs 15 K rb B R V W F YC E n um A g D C P
  ·have W:-1024<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨l,P⟩:=ugc (mix) B (by decide)
   obtain S|⟨S,YE⟩|S:=h.noGPay
   ·exact Zae 15 K B S az h.so hz.hw h.b0 g D
   ·exact Zgx 2 W YE h.pay.floor F E P av V B R U g A K D C I
   ·obtain ⟨N,j⟩|⟨N,j⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩|⟨N,j,x,f⟩:=h.ucJ
    ·exact Zgx 1 ez j S av V B R hz.hw W F P E U A D C I
    ·exact ZdD 27 B S j W F P E M V ez J G n A un C I
    ·exact Zgx 12 N n W F f P E M B R G K U A D C I
    ·exact Zgx 7 W F f P E B M R V J G D n A un C I
    ·exact ZkR 4 yn ya f B x R ue V W F P E n un A D C I
    ·exact Zgx 11 S f B W F P E M V ez J n A G un C I
    ·exact Zgx 6 W F f P E B R M V ez J G n A un C I
  ·have W:-1024<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨l,P⟩:=ugT (mix) B (by decide)
   exact Zrs 16 K rb B R V W F P E n um A g D C I
  ·have W:-1024<=yJ:=by clear*-jet B h;have:=h.cz;omega
   obtain ⟨l,P,YC⟩|⟨l,P,YC⟩|⟨l,P⟩:=uqo (mix) B (by decide)
   ·obtain S|S:=ubS h.q.hp (by decide) (63)
    ·exact Zad 27 D B YD ez S
    ·obtain N|⟨N,j,x,f,YK,YH⟩:=h.vCases
     ·exact Zrs 18 uk l F h.so n W O YC E h.b0 A S J G N C I
     ·exact Zrs 11 W F B O YC E S ez kz N m A YH G C I
   ·exact Zrs 20 uk n W F O YC E B YD kz ez A J G C P
   ·exact Zrs 19 uk n W F O P E l YD kz ez A J G C I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R j hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,g,n,uv,f,uk,ur,ue,x,d,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.he.1
  have N:=h.cz
  have V:=h.so
  have W:=h.b0
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024<=yJ:=by norm_num[urn,dSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩:=cost
  obtain ⟨P,M⟩|⟨P,M,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zix 27 S F M h.pay.floor D f I j h.q.he.2 uk l B A K E N U R;exact Zrt 24 C F M V K S D I f m A E W B x d J N U R;obtain K|K:=hf;exact Zro 7 g P F V n S D O I W A j J K E N U R;exact Zrt 25 C F V K S D O I f m A E W B x d J N U R
  obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zro 5 g C V n S F D O I W A j J K E N U R;obtain s|s:=h.far1 R more C;obtain o|o:=ubS h.q.hp (by decide) (281);exact Zrt 18 j V C K o S F D O I B f A W m x d N U R;exact Zix 23 f C K V n S F D I O W A j o J E N U R;exact Zrt 14 C V K S F D O I f m A E W B x d J N U s;obtain ⟨P,M,O⟩|⟨P,M⟩:=umh (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zro 8 g C Q V n S D O M W A j J K E N U R
  exact Zix 14 P Q V f K S D O M W l A E B gr J N U R;exact ZkS 3 S Q h.pay.floor f M I n B j her P hw gr A E N U R
  obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide);exact ZkS 2 S Q h.pay.floor f M I n B j her C hw gr A E N U R
  obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide);exact ZkS 1 S F h.pay.floor f M I n B j her C hw gr A E N U R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U f hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,x,o,l,j,uk,s,ue,m,n,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.cz
  have P:=h.q.hv.1
  have Q:=h.so
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,dSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wxF eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;exact Zqz 26 I Q hs O wx1 B wx3 hL wx0 j P S A F C m n U E J N;exact ZkS 6 x o O Q hs wx1 B wx3 hL S I wx0 A f E F U J N;obtain I|I:=nu;exact Zqz 27 I Q hs O wx3 B wx7 wx1 wx0 j P S A F C m n U E J N
  exact ZkS 7 x o O Q hs wx3 B wx7 wx1 S I wx0 A f E F U J N;obtain I|I:=nu;exact Zru 0 I Q hs O wx3 B wx7 wx1 wx0 j P S A F C m n U E J N;obtain V|V:=step53 k (85);exact Zix 22 Q x o O hk I f wx3 B wx7 wx1 S A wx0 V P U J N;exact Zix 26 l o O wx3 B wx7 f hs wx1 hk I wx0 V A U F J N;obtain I|I:=nu;exact Zrt 17 Q lmu I j s h.q.hs hs rv O wx2 S B wx5 K C A F E J N;exact Zro 4 O Q hs wx2 B wx5 wx0 S C K A f E s F d J N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,dSpec] at O;obtain W|W:=nu;exact Zqz 25 W Q hs O y71 B w71 lmu hL j P S A F C m n E N g K;exact ZkS 0 O Q hs y71 B w71 lmu S W C s d A f E F N g K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hv.1
  have K:=h.pay.pos
  have M:=h.q.hL
  have N:=h.cz
  have P:=h.q.hi
  have Q:=high.w2
  have W:=h.pay.pole.1
  have o:=h.b0
  have x:=h.so
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YD⟩|⟨F,YD⟩|⟨F,YD⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize jm F
   simp only[Main,urn,dSpec] at jm
   obtain ⟨C,O,U,YE⟩|⟨C,O,U⟩|⟨C,O,U⟩|⟨C,O⟩|⟨C,O,U,YE⟩|⟨C,O,U⟩|⟨C,O,U,_⟩|⟨C,O⟩:=one
   ·have f:1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m,YG⟩:=wcn (extra) C (by decide)
    exact Zaa 10 I h.q.ha C B x YC hw o hg
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m⟩:=wco (extra) C (by decide)
    exact Zaa 17 I h.q.ha C B x YC hw o hg
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m⟩:=uqj (extra) C (by decide)
    exact Zrt 23 hw d x C B f U K m O W av A yn ya o hg I D N
   ·have f:2048<=yJ:=by clear*-jm C;omega
    have ineq:=ex rfl rfl F C
    obtain ⟨YB,n⟩:=uqk (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (230)
    ·obtain J|J:=step53 i (0)
     ·exact Zix 15 C la B S f O K ineq M W A av o J I un hg D N
     ·exact Zrt 20 av C ut x B f O K ineq M A o yn ya hg d I J D N
    ·exact Zix 24 av C B x ut f O K M ineq o A d F S E P D N
   ·have f:1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m,YG⟩:=uql (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (204)
    ·exact Zrt 19 d x C B S f YE K YG O W av A o I yn ya hg D N
    ·exact Zix 25 av C B x ut f YE K O YG o A d F S E P D N
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m⟩:=uqm (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (179)
    ·obtain J|J:=step53 e (0)
     ·exact Zam 18 I C x d o B h.q.ha hg S J
     ·obtain j|j:=ubS h.q.hp (by decide) (178)
      ·exact Zah 25 h.q.he.2 C x o B j YC h.q.ha I hg
      ·exact Zix 16 C la av B f U P K m M j ut un A o hg J D N
    ·obtain J|J:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·obtain j|j:=step53 k (333)
      ·exact ZaH 8 I x C d B S o J ay F j
      ·obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Zrt 22 av ut f U K m M C A B g ay d S E F P D N
       ·exact Zrt 21 av C ut B S d f U K F m M g ya A j P D N
     ·obtain j|⟨j,YH,YN,YM,YL,YK⟩:=h.vCases
      ·obtain g|g:=ubS h.q.hp (by decide) (180)
       ·exact Zrt 26 um C ut x d g B f U K m M A o I J ya hg D N
       ·exact Zro 6 um C x ut f U K m M o F A P j g E D N
      ·exact Zac 6 ya J YH
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n,m,_⟩:=uiO (extra) C (by decide)
    obtain S|⟨S,l,YP,YO,YJ,YI⟩:=h.vCases
    ·obtain ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩:=h.ubv high
     ·exact ZkS 8 Q R h.pay.floor av C B lm f U m O d S A E F D N
     ·obtain j|j:=ubS h.q.hp (by decide) (170)
      ·exact Zrt 16 B J ut V C Q j f U m O F YC yn ya A I D N
      ·obtain g|g:=step53 p (1679)
       ·exact Zix 21 B J V ut C R d j f U m O g A S F D N
       ·obtain YF|YF:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zrt 27 J ut f U m g O C A B YF ay P F S j E D N
        ·exact Zrt 15 B J ut C R f U m g O A YF ya F E P S D N
     ·exact Zpp 0 J ut f U V O m C B lm yn ya R A P F S D N
     ·obtain j|j:=ubS h.q.hp (by decide) (171)
      ·exact ZkS 14 J R ut f V C B lm j d U m O A F I D N
      ·exact ZkS 13 J ut f U V O m B C high.w5 A d S j E F D N
     ·exact ZkS 15 J R ut V C B lm f U m O d I A E F D N
    ·obtain ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩:=h.ubv high
     ·exact yk 8 YJ J
     ·obtain j|j:=step53 p (1699)
      ·exact Zam 6 YC V j C Q B l F S
      ·exact Zix 17 B C Q f U l m j O W A F YI d P S D N
     ·exact Zag 9 h.q.he.2 s Q P l S
     ·exact Zad 0 d Q R l S
     ·exact Zad 0 d Q R l S
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YB,n⟩:=ued (extra) C (by decide)
    obtain ⟨S,l⟩|S:=se F C
    ·simp only at l
     obtain ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩:=h.ubv high
     ·exact ZkS 9 Q R h.pay.floor av C B lm f l n M d P A E F D N
     ·exact ZkS 11 J R ut V B C Q f l n M A P E I F D N
     ·exact ZkS 4 high.w5 J R ut V lm C Q d f l n M A P F D N
     ·exact ZkS 16 J R ut V C B lm f l n M d I A E F D N
     ·exact ZkS 16 J R ut V C B lm f l n M d I A E F D N
    ·obtain ⟨J,R⟩|⟨J,R,s,V⟩|⟨J,R,s,V⟩|⟨J,R,s,V,YA⟩|⟨J,R,s,V,YA⟩:=h.ubv high
     ·exact ZkS 10 Q R h.pay.floor av S B lm f O n M d P A E F D N
     ·exact ZkS 12 J R ut V B S Q f O n M A P E I F D N
     ·exact ZkS 5 high.w5 J R ut V lm S Q d f O n M A P F D N
     ·exact ZkS 17 J R ut V S B lm f O n M d I A E F D N
     ·exact ZkS 17 J R ut V S B lm f O n M d I A E F D N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   exact Zix 18 B x Q lm av f y K y2 M o W A P un E N YD F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   exact Zix 19 B x Q lm av f y K y2 M o W A P un E N cm F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,dSpec] at f
   exact Zix 20 B x Q lm av f F y K y2 M o W A P un E N YD
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qFa (z:wb9) (J:ℚ) (b:J+1024<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):js3 z:=by
 have h:=pay ⟨90092675,90092675,-95070155,22822569,54370529,-77192957,-13677972,0,4000000010,161742371,1409826,20346248,-32234047,4000000002,3091147,0,885054⟩ (1982430) (4752) ⟨by decide,by decide,by decide,qtG⟩
 dsimp only [js3,holds,coords,qLf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (19008:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qmJ:EvenRules53 512 ⟨56623203,55122240,-53034930,25072897,18547867,-43620624,-24962600,4793378,4000000010,93483659,0,-9586749,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,d,av,o,ur,ue,W,ya,S,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have F:=h.q.hi
  have I:=h.b0
  have L:=h.so
  have M:=h.bi
  have V:=h.q.hr
  have n:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,f,P,kz,g,U,ar⟩:=h.noG hz
  obtain O|O|O:=cost
  obtain x|⟨x,l⟩:=h.neg hz;obtain ⟨G,N⟩|⟨G,N⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩|⟨G,N,R,m⟩:=h.ucJ;obtain D|D:=ubS h.modT (by decide) (0);obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zdu 10 o O f M U F E S B D G A;exact Zrv 26 E O L o F I d D G C A;obtain E|⟨E,YD,YC,YB,YA⟩:=h.uCases;obtain Q|Q:=ubS h.modT (by decide) (1);obtain K|K:=step53 i (0);obtain J|J:=ubS h.q.hp (by decide) (0);exact Zrv 23 V D W O P J E M I B A;exact Zrv 19 L J D O P U E M I S B A
  obtain J|J:=step53 k (-1);exact Zdu 1 D W E V L I s K J B A;exact Zdu 3 D M O U W S E s h.q.hv.2 J K A;obtain K|K:=step53 i (0);obtain J|J:=ubS h.q.hp (by decide) (0);exact Zrv 24 V Q W O P J E M I B A;exact Zdu 5 Q U L P B E M S J C I A;obtain J|J:=step53 k (-1);exact Zdu 4 Q W E V L I s K J B A;exact Zdu 6 Q M O U W S E s h.q.hv.2 J K A;obtain Q|Q:=ubS h.modT (by decide) (2);obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zdu 11 o D O f M U F K S B E A
  exact Zdu 2 D K O L o F I d C E A;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zdu 12 o Q O f M U F K S B E A;exact Zdu 7 Q K O L o F I d C E A;obtain D|D:=step53 i (0);obtain E|E:=ubS h.q.hp (by decide) (0);exact Zrv 22 V W O P E j G M I B A;exact Zrv 21 L N O P E j G S M I B A;obtain E|E:=step53 k (-1);exact Zrv 25 n o N L E S I V s B D A;exact Zdu 8 M j O N W G S s h.q.hv.2 E D A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C R D O N;exact Zrv 20 L j G U O P D C F S B A
  obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C R D O N;exact Zdu 0 j G U L P B F S I D C A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C R D O N;exact Zrv 18 L D O P U M j G F S B A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C R D O N;exact Zdu 0 j G U L P B F S I D C A;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C R D O N;exact Zdu 0 j G U L P B F S I D C A;exact Zdu 9 l n W f ue O M F un x A;exact Zrv 27 ur j f O P U W M S F B A;exact Zrv 17 s n W L O g o I un C A
 ·intro k r e w a H G c b v i p T u h lev hb0 C F hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,M,N,D,L,J,O,E,P,B,K,I,S,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact Znn 26 h.pay.pole.1 C B h.so A E hw h.q.hi h.q.hr h.b0 h.q.he.1 h.q.hc;exact Znn 20 h.so D C A hw J B I h.b0 F h.q.he.1 h.q.hi h.q.hc
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,av,uk,ur,ue,x,ya,U,M,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hv.1
  have L:=h.bi
  have P:=h.pay.pole.1
  have V:=h.q.he.2
  have j:=high.w5
  have m:=high.step66
  have n:=h.so
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have N:=high.hi
  have R:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high.toHigh53
  obtain Q|Q:=ubV hb0 (by decide) (2)
  obtain K|K:=ubS h.q.hp (by decide) (204);exact ZfQ 3 Q f av x la A K R V o F M N;obtain J|⟨J,O⟩:=h.cash67;obtain E|E:=step53 k (307);obtain D|D:=ubV hb0 (by decide) (1);exact Znn 18 n A D hw R f J x h.q.ha o F M N;exact ZfQ 9 D A n K R f J U o E F M N;obtain D|D:=ubS h.q.hp (by decide) (205);obtain I|⟨I,YF,YK,YJ,YI,YE⟩:=h.vCases;exact Znn 24 x L f J Q D B C E I M N;exact Znn 27 P YE x n o A YF K R C I M N;exact Znn 21 n f J A Q D R B U E C M N;obtain E|⟨E,YB,YA,YH,YG⟩:=h.uCases
  obtain D|D:=ubS h.modT (by decide) (0);exact Zac 2 J D E;obtain I|I:=step53 k (307);obtain S|S:=ubV hb0 (by decide) (1);exact Znn 19 n A D x la S hw R E o F M N;exact ZfQ 10 S D A n K R E U o I F M N;obtain S|S:=ubS h.q.hp (by decide) (205);obtain W|⟨W,l,YD⟩:=h.fix;exact yk 6 J W;exact ZfQ 5 D x L E Q S B C I l M N;exact ZfQ 4 D A n Q E U I o S C B M N;obtain D|D:=ubS h.q.hp (by decide) (205);exact ZfQ 2 Q J n R A D uv U o YA F M N
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZfQ 0 J uv n F A I o U C D B M N;exact Znn 12 A J Q n C uv I ya F o B M N;obtain K|⟨K,YM⟩:=h.cash67;obtain ⟨J,O⟩|⟨J,O,s,g⟩|⟨J,O,s,g⟩|⟨J,O,s,g,YC⟩|⟨J,O,s,g,YC⟩:=h.ubv high.toHigh53;exact yk 8 K J;obtain E|E:=ubS h.q.hp (by decide) (170);exact ZfQ 13 L f K x Q high.w2 A h.q.ha E V F M N;exact Znn 25 B A Q O E R L f K U C M N;obtain E|⟨E,YB,YA,YH,YG,YL⟩:=h.vCases;exact ZfQ 11 L f Q A d x K U O C E M N;exact Zag 9 V s high.w2 C YB E
  obtain E|E|E:=m (0) C B P;exact Znn 17 A Q O E L f R B U F K M N;exact Zap 23 F R d A O E;obtain D|D:=ubS h.q.hp (by decide) (171);exact ZfQ 15 L f K U Q j R d D V E M N;obtain I|I|I:=m (1) C B P;exact ZfQ 12 L f U A Q I D R B K C M N;exact ZfQ 14 L f K U Q R C M A O I D B;exact Znn 16 A Q j L f K U I R B C M N;obtain E|E|E:=m (0) C B P;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zaa 3 F R d A O D U;exact Znn 14 A D O Q E L f R B C K M N;exact Zap 23 F R d A O E
  obtain D|D:=ubS h.q.hp (by decide) (171);exact ZfQ 15 L f K U Q j R d D V E M N;obtain I|I|I:=m (1) C B P;exact ZfQ 12 L f U A Q I D R B K C M N;exact ZfQ 14 L f K U Q R C M A O I D B;exact Znn 16 A Q j L f K U I R B C M N;obtain J|⟨J,O,s,g,YC⟩:=h.uCases;obtain E|E:=ubS h.q.hp (by decide) (170);obtain D|D:=ubS h.modT (by decide) (0);exact Zac 2 K D J;exact ZfQ 6 D L J x Q R A d h.q.ha E V M N;obtain D|D:=ubS h.modT (by decide) (0);exact Zac 2 K D J
  obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZfQ 7 D L J Q A I U R E B C M N;obtain S|S:=ubS h.q.hp (by decide) (171);obtain W|⟨W,l,YD⟩:=h.fix;exact yk 6 K W;exact Znn 23 R D L Q d A S J I ya l M N;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZfQ 8 D L J Q A W U R S B C M N;exact Znn 15 A D Q j L W ya J R B C M N;obtain E|E:=ubS h.q.hp (by decide) (171);exact Znn 22 R K L Q d A E U uv J s M N;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
  exact ZfQ 1 K L Q C uv A D U J E B M N;exact Znn 13 A K Q j L C D ya uv J B M N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VDv (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):jpz z:=by
 have h:=pay ⟨56623203,55122240,-53034930,25072897,18547867,-43620624,-24962600,4793378,4000000010,93483659,0,-9586749,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qmJ⟩⟩
 dsimp only [jpz,holds,coords,xYD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qjH:Rules53 .f 128 ⟨23425142,23425142,-29461597,5323573,18027136,-23350570,-807869,0,8307097,29461627,530494,4780572,-13247008,0,915508,0,319502⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hL
  have E:=h.q.hi
  have I:=h.pay.pole.1
  have K:=h.limit
  have M:=h.q.he.1
  have N:=h.pay.pos
  have O:=h.q.hr
  have P:=h.q.hv.1
  have R:=h.q.hv.2
  have o:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,n,S,kz,YA,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  obtain ⟨D,C,YM,f⟩|⟨D,C⟩|⟨tn71,C⟩:=cost
  obtain W|⟨W,x,YO,YN,YE,YC⟩:=h.vCases;obtain ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩:=h.ucJ;exact ZkT 9 h.b0 l h.so D S ue E f N C A F W;obtain G|G:=step53 i (0);exact ZkT 14 h.q.hK D S re f N C m F A h.bi h.b0 W;exact ZkT 15 h.q.hs f N C h.q.hK m F A s R O G;exact Zcm 19 D Q j S f N C m F A o E W;exact Zcm 19 D Q j S f N C m F A o E W;exact Zcm 19 D Q j S f N C m F A o E W;exact Zcm 26 j V Q D S f E C m F A W o;exact Zcm 27 j V Q D S f C m F A s E P
  obtain ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩:=h.ucJ;exact yk 8 YE F;obtain G|G:=step53 k (3);exact ZdW 27 Q D f N C A n M I x E W l;obtain J|⟨J,g⟩|J:=h.noGPay;exact Zad 11 M x J Q G R W;exact yk 8 YE J;exact ZdW 11 f J D n s R C x I YC A G E;obtain G|⟨G,d⟩:=h.neg hz;exact ZdW 10 f j N C x A I n s kz E l W;exact ZdW 13 f V C A I s R D Q x YC E G;obtain G|⟨G,d⟩:=h.neg hz;exact ZdW 10 f j N C x A I n s kz E l W;exact ZdW 9 f h.pay.floor C A s R I D Q x YC E G
  exact ZdW 10 f j N C x A I n s kz E l W;exact ZdW 12 f V C Q kz A n M I x E l W;exact Zcm 25 Q V D f C A I E x n M l W;obtain W|⟨W,x⟩|W:=h.noGPay;exact Zaq 4 M D W az h.so hz.hw h.b0 R P;exact Zcm 23 x h.pay.floor C B av D n A S M R O P;obtain ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩|⟨F,Q,j,V⟩:=h.ucJ;exact Zcm 24 Q W C B av n D S O A M R P;exact ZdW 14 D C W Q B K s n P o m A l;obtain G|G|G|G|⟨G,d⟩|G|G|G:=h.ucM;exact yk 8 F G;exact gk 0 Q G;exact Zcm 20 n C V D S hz.hw B E G A m P l
  exact ZdW 15 C G B D K S s m F A O M P;exact ZdW 0 S G d C D K hz.hw n B P m A l;exact ZdW 4 S C G D j hz.hw R n B M A m l;exact ZdW 1 S G C D K hz.hw n B R P m A l;exact ZdW 3 S G C K D hz.hw n B R P m A l;obtain G|⟨G,d,YL,YK,YJ,YI⟩:=h.vCases;obtain J|J|J|⟨J,g⟩|J|J|J:=h.zero67;exact yk 8 F J;exact gk 0 Q J;exact ZdW 18 C J B D K S R m F A O M P;exact ZdW 26 V g C D K S B re M m F A G;exact ZdW 5 S V J C D re hz.hw B E m F A G;exact ZdW 2 S J C D K hz.hw s re B m F A G
  exact ZbM 0 hz.hw J C K D S s B G m F A O;exact ZdW 22 C V D j B A I n M E d l G;exact ZdW 21 C V D j S s P B re O m F A;obtain G|⟨G,d⟩:=h.neg hz;obtain J|⟨J,g,YD,YH,YG,YF⟩:=h.vCases;obtain U|U|U|⟨U,YB⟩|U|U|U:=h.zero67;exact yk 8 F U;exact gk 0 Q U;exact ZdW 18 C U B D K S R m F A O M P;exact ZdW 16 C YB B D K S s re m F A J O;exact Zcm 21 s V U C S hz.hw D B m F J A O;exact ZdW 6 U C B D K S s re m F J A O;exact ZbM 0 hz.hw U C K D S s B J m F A O;exact ZdW 20 C V B D A I E G n M g J l
  obtain J|⟨J,g,YD,YH,YG,YF⟩:=h.vCases;obtain U|U|U|⟨U,YB⟩|U|U|U:=h.zero67;exact yk 8 F U;exact gk 0 Q U;exact ZdW 19 C U B D K m F A re E O G J;exact ZdW 17 C YB B D K m F A re O E G J;exact ZdX 22 C U B D ue E m l A O yn ya G J;exact ZdW 7 U C B D K m F A E re O G J;exact ZdW 8 U C B K D ue re m l A O G J;exact ZdW 24 W V C D B I A E n M g l J;obtain G|⟨G,d,YL,YK,YJ,YI⟩:=h.vCases;obtain J|J|J|⟨J,g⟩|J|J|J:=h.zero67;exact yk 8 F J;exact gk 0 Q J;exact ZdW 18 C J B D K S R m F A O M P
  exact ZdW 16 C g B D K S s re m F A G O;exact Zcm 22 s V J C D S hz.hw B m F G A O;exact ZdW 6 J C B D K S s re m F G A O;exact ZbM 0 hz.hw J C K D S s B G m F A O;exact ZdW 25 W V C D B A I E d n M l G
  have tf:4*(k-r+w)<= -128:=(by omega);obtain W|W:=ubS h.q.hp (by decide) (15);exact Zai 1 P tf YA s W;obtain F|⟨F,Q⟩:=h.neg hz;obtain G|⟨G,d⟩:=h.cash67;obtain J|J:=ubV hb0 (by decide) (-2);exact ZkT 8 h.so C J s h.q.hK B N m G A h.b0 o F;exact ZkT 12 J C h.so s W N B h.b0 m G A F E;obtain J|⟨J,g,YD⟩:=h.fix;exact yk 6 G J;exact ZkT 11 C B N uk h.q.hK E W A G F o g;obtain G|⟨G,d⟩:=h.cash67;obtain J|J:=ubS h.q.hp (by decide) (16);obtain U|U:=ubV hb0 (by decide) (-2);exact Zai 12 P U YA s J
  exact ZkT 13 U C W s Q B N m G A F E;exact ZkT 10 C B N m G J A s Q YA F E;exact ZdW 23 C B d av um W G A o Q YA E F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,U,W,P,O,S,f,V,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨D,A⟩|⟨D,A⟩:=cost
  obtain M|M:=hf;obtain E|E:=more (by omega);exact ZoO 18 h.so A E S Q R C I h.q.he.1 M F h.b0 B U K J;exact Ziy 19 D A E h.so I C N O P h.b0 F B K J;obtain E|E:=more (by omega);exact ZoO 19 h.so A D E S N C I h.q.he.1 F h.b0 B Q R K J;exact Ziy 19 D A E h.so I C N O P h.b0 F B K J;exact Ziy 18 D h.so A I C h.b0 P O K N her gr J F
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,W,f,j,uk,ur,ue,s,x,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.he.1
  have O:=h.so
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step V
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,N⟩|⟨F,N,U,Q⟩|⟨F,N,U,Q⟩|⟨F,N,U⟩:=eqn;obtain D|D:=nu;exact Zhz 4 D hk O j S A N hL F E J C P B s x V;exact Zqo 21 O hk N A S f W hL P D C B E F V;obtain D|D:=nu;exact Zhz 5 D hk O j S A Q N F E J C P B s x V;exact Zqo 22 O hk Q A S f W N P D C B E F V;obtain D|D:=nu;exact Zhz 6 D hk O j S A Q N F E J C P B s x V;obtain K|K:=step53 k (21);exact Zqo 27 h.q.hv.2 W f S O hk D Q A N P E K F V;obtain R|⟨R,n⟩:=h.cash67
  obtain m|⟨m,YD,YC,YB,YA,g⟩:=h.vCases;exact Zgy 7 Q A hk N W R E J D C K F V m;exact Zqo 23 O hk Q A N P E B S h.q.hv.2 D F C V g;exact ZoO 24 Q n j f S hs hk N R E D V F K C;obtain D|D:=nu;exact ZoO 17 hk lmu D O U A P W j d E J rv h.q.hr I C;obtain K|⟨K,YI⟩:=uca nuq;exact Zqo 24 O hk U A S f W F P D C B E K I;exact Ziy 17 O hk rv ur d U A F P E J B C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZoO 25 h.q.hs y lmu O F hs j A h.q.hr P B J C o d I;obtain D|⟨D,l⟩:=uca nuq;exact Zqo 20 O hk y A S f W lmu P F C B o D I;obtain K|K:=ubS h.q.hp (by decide) (0);obtain R|⟨R,n,YH,YG,YF,YE⟩:=h.vCases;exact Zgy 5 hs y A D F h.q.hK ur C B o I K h.q.hr R;exact gk 12 h.q.he.2 K rv R;exact Zqo 14 hk O W uk f S K y P A D l o I C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have D:=h.pay.pos
  have F:=h.q.he.1
  have J:=h.q.hi
  have K:=h.q.hv.1
  have N:=h.q.hL
  have Q:=h.pay.pole.1
  have U:=high.w2
  have j:=h.b0
  have o:=h.q.he.2
  have s:=h.so
  have YJ:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,YD⟩|⟨E,YD⟩|⟨E,YD⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,O,M,YC⟩|⟨C,O,M⟩|⟨C,O,M⟩|⟨C,O⟩|⟨C,O,M,YC⟩|⟨C,O,M⟩|⟨C,O,M,_⟩|⟨C,O⟩:=one;exact Zaa 8 K h.q.ha C A s YJ hw j hg;exact Zaa 15 K h.q.ha C A s YJ hw j hg;exact Zgy 0 hw d s C A M D O Q B j av hg K un;obtain P|P:=ubS h.q.hp (by decide) (57);exact ZoO 20 la s C P A O D N Q B av K j yn ya hg;exact Zqo 10 C s A av x O N D j d P F B E J;obtain P|P:=ubS h.q.hp (by decide) (51);obtain I|⟨I,R,m,f,YH,YM⟩:=h.vCases
  exact ZoO 13 C la d P A YC D O x av B K yn ya j hg;exact Zai 25 o C f A P R hg;obtain I|⟨I,R,m,f,YH,YM⟩:=h.vCases;exact Zqo 11 C s A av x YC D O j B J E P F I;exact Zgy 4 YC h.pay.floor O C B Q A R P d I YM J E;obtain P|⟨P,n,YS,YR,YN,YI⟩:=h.vCases;obtain I|⟨I,R⟩:=h.cash67;obtain S|S:=ubS h.q.hp (by decide) (44);exact ZoO 15 C la d S A M N D x I B K j yn ya hg;obtain V|V:=step53 k (83);exact Ziy 13 C s d S M N D x I B E j V K;obtain W|W:=ubS h.q.hp (by decide) (45);obtain g|g:=step53 e (0)
  exact Ziy 16 C M N D x I B V d S g E J;exact Ziy 15 C M N D x I B V E J P S g;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZoO 22 M N D C x I B A g ay J E P W F;exact ZoO 14 C A M N D hg x I B F g ya V J P;obtain S|S:=ubS h.q.hp (by decide) (44);exact ZoO 23 M D N s C A S o I B av K j yn ya hg;obtain V|⟨V,YA,YF,YE,YP⟩:=h.uCases;exact Ziy 14 C s M N D j B I E S F J P V;exact Zqo 13 C s A M D N F J j P I B hg YF um;obtain I|I:=ubS h.q.hp (by decide) (45)
  exact Zqo 12 C s A M d P D N j Q B J hg n YI;exact Zgy 3 M N h.pay.floor C B Q A n I d P YI J E;obtain P|⟨P,n,YS,YR,YN,YI⟩:=h.vCases;obtain ⟨I,R⟩|⟨I,R,m,f⟩|⟨I,R,m,f⟩|⟨I,R,m,f,YH⟩|⟨I,R,m,f,YH⟩:=h.ubv high;obtain S|⟨S,l⟩:=h.cash67;exact yk 6 I S;exact Zgy 13 U R l av C A lm M J O B P F E;obtain S|S:=ubS h.q.hp (by decide) (42);obtain V|V:=step53 p (373);exact ZbP 8 o f S C R A V YJ K E;exact ZoO 21 M V C O A lm S o x I B hg yn ya P;obtain V|V:=step53 p (399)
  obtain ⟨W,YG⟩|W|⟨W,YG,YO,YK⟩|⟨W,YG,YO,YK⟩:=h.ueM high;exact Zar 13 o R V YG C A S un I E;exact Zgy 12 f C d A S M O x I B V W K E;exact Zgy 10 YK m C R A V M O x I B YG E P;exact Zgy 11 YK C m R A V M O x I B YG E P;obtain W|W:=step53 k (107);exact Zqo 15 A C R M O V x I B S F J E P;exact ZoO 16 C f A M O x I B F yn ya E J P W;obtain S|S:=ubS h.q.hp (by decide) (42);exact Zal 13 o lm R P S h.q.ha hg;obtain ⟨V,YA⟩|V|⟨V,YA,YF,YE⟩|⟨V,YA,YF,YE⟩:=h.ueM high;exact yk 8 I V;exact ZaC 14 J R m A S E P V
  obtain W|W:=ubS h.q.hp (by decide) (43);exact Zqo 17 A YE C YF W R M O x I B E P YA;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zaq 3 J R m A W g ay E P;exact Zqo 16 A YE C YF M O x I B W R J E P;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay W YA;exact Zgy 2 M YE O C A lm S R J x I B E P;exact Zgy 8 R f C A lm M O x I B d F K E;exact Zgy 8 R f C A lm M O x I B d F K E;obtain ⟨I,R⟩|⟨I,R,m,f⟩|⟨I,R,m,f⟩|⟨I,R,m,f,YH⟩|⟨I,R,m,f,YH⟩:=h.ubv high
  exact yk 8 YN I;exact Zqo 18 A f C U M O n d J Q B E YI P;exact Zag 9 o m U J n P;exact Zad 0 d U R n P;exact Zad 0 d U R n P;obtain ⟨P,n⟩|P:=se E C;simp only at n;obtain I|⟨I,R⟩:=h.cash67;obtain ⟨S,l⟩|⟨S,l,YL,YB⟩|⟨S,l,YL,YB⟩|⟨S,l,YL,YB,YQ⟩|⟨S,l,YL,YB,YQ⟩:=h.ubv high;exact yk 8 I S;exact Zgy 1 l YB A C U n d N F x I B K E;exact Zgy 6 high.w5 lm YB C A U d YJ n N x I B E;exact Zgy 9 l YB C A lm n N x I B d F K E;obtain V|⟨V,YA,YF,YE,YP,YT⟩:=h.vCases;exact Zgy 9 l YB C A lm n N x I B d F K E
  exact Zad 0 d U l YA V;exact Zgy 14 U R av C A lm n N I B d F J E;exact Zqo 19 lm h.pay.floor x av A P U d F O N B E K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zqo 25 s la av U A lm y D N j Q F J YD E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zqo 26 s la av U A lm y D N j Q F J cm E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZoO 26 U s A y D N E j av yn ya Q F J K YD
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAw (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):qF3 z:=by
 have h:=pay ⟨23425142,23425142,-29461597,5323573,18027136,-23350570,-807869,0,8307097,29461627,530494,4780572,-13247008,0,915508,0,319502⟩ ⟨by decide,by decide,by decide,qjH⟩
 dsimp only [qF3,holds,coords,qNA,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem quB:JRulesB72 .e .psi 128 ⟨30501324,26876642,-38137423,5670548,20957227,-26627635,-4417271,0,4000000010,56725253,646768,1182851,-11629951,1908141,1098053,0,616551⟩ 0 422224:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hv.1
  have G:=h.q.hr
  have J:=h.cz
  have K:=h.bi
  have M:=h.limit
  have N:=h.q.hv.2
  have R:=h.pay.pos
  have m:=h.q.hi
  have d:=h.pay.pole.1
  have YD:=h.q.he.2
  have YG:=h.so
  have YJ:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,j,Q,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨F,I,YP,n⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩:=cost
  ·have V:0<=yJ:=by clear*-jet F h;have:=h.cz;omega
   obtain ⟨YF,YE,YN,YO⟩|⟨YF,YE,YN,YO,Yj⟩:=uqn (mix) F (by decide)
   ·obtain O|⟨O,YM,Yf,YW,YV,YU⟩:=h.vCases
    ·obtain ⟨f,s⟩|⟨f,s⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩:=h.ucJ
     ·obtain l|l:=ubS h.modT (by decide) (0)
      ·exact Zno 15 F YG K R n V I J j YD A m E l f B
      ·obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·obtain P|P:=step53 k (-1)
        ·exact Zno 21 V YG YJ R n J I l A uk G x kz E P B
        ·exact Zno 18 YL F Q ue K m V R n J I l un A O B
       ·exact ZdB 10 M S ya F Q j V R n J I l K A E m un B
     ·obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain S|S:=step53 i (0)
       ·exact Zno 26 h.q.hs F Q re V R n J I W f A K YJ O B
       ·obtain P|P:=step53 k (-1)
        ·exact ZdB 8 YG s l ay V R n J d I x E A uk G S P B
        ·exact Zno 23 V R n J I K W F f A x N G P S B
      ·obtain S|S:=step53 i (0)
       ·obtain P|P:=step53 e (0)
        ·exact ZdB 6 F YG R n V I J M K YJ W l ya f A O P B
        ·exact Zno 16 P F Q re V R n J I W f A K YJ O B
       ·obtain P|P:=step53 k (-1)
        ·exact Zno 20 V YG YJ R n J d I x E A uk G S P B
        ·exact Zno 23 V R n J I K W F f A x N G P S B
     ·exact Zeb 16 YB s F Q V R n J I K W f A YD m O B
     ·exact Zeb 16 YB s F Q V R n J I K W f A YD m O B
     ·exact Zeb 16 YB s F Q V R n J I K W f A YD m O B
     ·exact Zeb 17 YB YA s F Q V n J I K x O YD W f A B
     ·obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·exact Zeb 12 YG YB YA s F Q K x V n J I E W f A B
      ·exact ZdB 7 x YA Q YG F s YJ V n J I W l ya f A E B
    ·obtain f|⟨f,s⟩:=h.neg hz
     ·exact Zno 22 V R n J d I K Q j x kz A un m O B
     ·exact Zno 19 C F j V R n J d I K A O f m un B
   ·exact Zno 17 YG F Q j ue V R n d I YO K A m un B
  ·have V:-256<=yJ:=by clear*-jet F h;have:=h.cz;omega
   obtain ⟨YF,YE⟩|⟨YF,YE,YN⟩:=uhz (mix) F (by decide)
   ·obtain O|⟨O,YM⟩:=h.cash67
    ·obtain f|⟨f,s⟩|f:=h.noGPay
     ·exact Zae 8 C F f az YG hz.hw YJ N E
     ·exact yk 8 O f
     ·obtain ⟨l,g⟩|⟨l,g⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩|⟨l,g,YH,o⟩:=h.ucJ
      ·exact yk 8 O l
      ·exact Zeb 8 F f g I V D W K M j x m J uv un A B
      ·obtain S|S|S|S|⟨S,YK⟩|S|S|S:=h.ucM
       ·exact yk 8 O S
       ·exact gk 0 g S
       ·exact ZaM 6 V o I D K Q C J F YH E W O S A G B
       ·exact ZaM 3 V S I D J M F Q G K N W O A C E B
       ·exact ZaM 8 S K F Q M N V I D j G J W C A un B
       ·exact ZaM 1 V S I D J K F YH Q N E G W O A C B
       ·obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact ZdB 9 S K F Q x j I V D J P ay C W O A G B
        ·exact ZaM 12 S I V D M K F Q x E J C G W O A B
       ·exact ZaM 16 S I V D M J K F Q x C E G W O A B
      ·obtain S|S|S|S|⟨S,YK⟩|S|S|S:=h.ucM
       ·exact yk 8 O S
       ·exact gk 0 g S
       ·obtain P|P|P|⟨P,YC⟩|P|P|P:=h.zero67
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·exact Zrw 5 o P K F Q V I D J E W O S A C G B
        ·exact Zrw 4 o YC K F Q j C V I D J W O S A G B
        ·exact ZaM 9 P o K F Q j re V I D J W O S A G B
        ·exact ZaM 14 P o K F Q j C I V W O D J S A G B
        ·exact ZaM 19 P o K F Q j re V D I J W O S A G B
       ·exact ZaM 4 V S I D J M F Q G K W x O A C E B
       ·exact ZaM 8 S K F Q M N V I D j G J W C A un B
       ·exact Zrw 3 o S K F Q N j re V I D J W O A G B
       ·exact ZaM 11 S I V D F Q C M K N E J G W O A B
       ·exact ZaM 16 S I V D M J K F Q x C E G W O A B
      ·exact ZaM 5 V o I D K F YH Q x C J E G W O A B
      ·obtain S|⟨S,YK,YT,YS,YR,YQ⟩:=h.vCases
       ·obtain P|P|P|⟨P,YC⟩|P|P|P:=h.zero67
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·obtain U|U|U|U|⟨U,YI⟩|U|U|U:=h.ucM
         ·exact yk 8 O U
         ·exact gk 0 g U
         ·exact ZaM 25 o P K F Q V I D J E W O U A C G B
         ·exact ZaM 3 V U I D J M F Q G K N W O A C E B
         ·exact ZaM 7 YI F Q x V I D K M N E J W O A G B
         ·exact ZaM 23 o U I V D J F Q C K N E G W O A B
         ·exact ZaM 11 U I V D F Q C M K N E J G W O A B
         ·exact ZaM 15 U I V D M J F Q C K N E G W O A B
        ·obtain U|U|U|U|⟨U,YI⟩|U|U|U:=h.ucM
         ·exact yk 8 O U
         ·exact gk 0 g U
         ·exact ZaM 10 P YC K F hz.hw V I D J re G W O U A S B
         ·exact ZaM 3 V U I D J M F Q G K N W O A C E B
         ·exact Zeb 20 Q U K F hz.hw M x re V I D J W O A S B
         ·exact ZaM 23 o U I V D J F Q C K N E G W O A B
         ·exact ZaM 11 U I V D F Q C M K N E J G W O A B
         ·exact ZaM 15 U I V D M J F Q C K N E G W O A B
        ·exact ZaM 24 o P I V D J F Q C K N E G W O A B
        ·obtain U|U|U|U|⟨U,YI⟩|U|U|U:=h.ucM
         ·exact yk 8 O U
         ·exact gk 0 g U
         ·exact ZaM 26 o P K F Q I V D J re W O U A G S B
         ·exact ZaM 3 V U I D J M F Q G K N W O A C E B
         ·exact ZaM 7 YI F Q x V I D K M N E J W O A G B
         ·exact ZaM 23 o U I V D J F Q C K N E G W O A B
         ·exact ZaM 11 U I V D F Q C M K N E J G W O A B
         ·exact ZaM 15 U I V D M J F Q C K N E G W O A B
        ·obtain U|U|U|U|⟨U,YI⟩|U|U|U:=h.ucM
         ·exact yk 8 O U
         ·exact gk 0 g U
         ·exact ZaM 17 P o K F Q I V D J re W O U A G S B
         ·exact ZaM 3 V U I D J M F Q G K N W O A C E B
         ·exact ZaM 7 YI F Q x V I D K M N E J W O A G B
         ·exact ZaM 23 o U I V D J F Q C K N E G W O A B
         ·exact ZaM 11 U I V D F Q C M K N E J G W O A B
         ·exact ZaM 15 U I V D M J F Q C K N E G W O A B
       ·exact ZaM 20 f o F V I D d J K m A j C YK S un B
      ·obtain S|S|S|⟨S,YK⟩|S|S|S:=h.zero67
       ·exact yk 8 O S
       ·exact gk 0 g S
       ·obtain P|P|P|P|⟨P,YC⟩|P|P|P:=h.ucM
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·exact Zrw 2 o S K F Q V I D J E W O P A C G B
        ·exact Zeb 15 N P K M F Q hz.hw V I D J G W O A C B
        ·exact Zeb 19 Q YC K M F hz.hw x j V I D J W C un A B
        ·exact Zeb 26 Q o P K F hz.hw x j I V D W J un C A B
        ·exact Zeb 22 Q P M K F hz.hw x j I V D W J C un A B
        ·exact Zeb 23 Q P M K F hz.hw x j I V D W J C un A B
       ·obtain P|P|P|P|⟨P,YC⟩|P|P|P:=h.ucM
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·exact Zrw 1 o YK K F Q V j C I D J W O P A G B
        ·exact Zeb 21 Q P K M F hz.hw j x V I D J W O A C B
        ·exact Zeb 10 x P YC K M Q F V I D J C W O A G B
        ·exact ZaM 27 o P I V D J K F Q x C E G W O A B
        ·exact ZaM 12 P I V D M K F Q x E J C G W O A B
        ·exact ZaM 16 P I V D M J K F Q x C E G W O A B
       ·exact Zrw 0 o S I V D J K F Q x C E G W O A B
       ·obtain P|P|P|P|⟨P,YC⟩|P|P|P:=h.ucM
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·exact ZaM 13 S o K F Q V I j W O D C J P A G B
        ·exact Zeb 21 Q P K M F hz.hw j x V I D J W O A C B
        ·exact ZaM 2 V YC I D K M F Q x E J C W O A G B
        ·exact ZaM 27 o P I V D J K F Q x C E G W O A B
        ·exact ZaM 12 P I V D M K F Q x E J C G W O A B
        ·exact ZaM 16 P I V D M J K F Q x C E G W O A B
       ·obtain P|P|P|P|⟨P,YC⟩|P|P|P:=h.ucM
        ·exact yk 8 O P
        ·exact gk 0 g P
        ·exact ZaM 18 S o K F Q I V D j C W O J P A G B
        ·exact Zeb 21 Q P K M F hz.hw j x V I D J W O A C B
        ·exact ZaM 2 V YC I D K M F Q x E J C W O A G B
        ·exact ZaM 27 o P I V D J K F Q x C E G W O A B
        ·exact ZaM 12 P I V D M K F Q x E J C G W O A B
        ·exact ZaM 16 P I V D M J K F Q x C E G W O A B
    ·exact Zeb 11 x YM h.pay.floor az K j F Q hz.hw V I D re G J A B
   ·exact Zeb 25 Q rb h.pay.floor j x N az K F hz.hw I V D YE G A B
  ·have V:-512<=yJ:=by clear*-jet F h;have:=h.cz;omega
   obtain ⟨YF,YE⟩:=ugc (mix) F (by decide)
   obtain O|⟨O,YM⟩|O:=h.noGPay
   ·exact Zae 13 C F O az YG hz.hw YJ N E
   ·obtain f|⟨f,s⟩:=h.cash67
    ·exact yk 6 O f
    ·exact Zeb 13 N x s h.pay.floor az K j F Q hz.hw re V I D J A B
   ·obtain ⟨f,s⟩|⟨f,s⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩|⟨f,s,YB,YA⟩:=h.ucJ
    ·exact Zeb 18 Q s O az F j hz.hw re x N K I V D J A B
    ·exact Zeb 9 F O s I V D W K M j x m J uv un A B
    ·exact ZaM 0 V YA I D J M F Q G K C N W f A E B
    ·exact Zrw 6 YA K F Q M x V I D J W j E YD A un B
    ·exact Zeb 27 V YA I D K F YB Q x C J E G W f A B
    ·exact ZaM 21 O YA F V I D W J M j x uv K m un A B
    ·exact ZaM 22 O YA F V D I J W K M j x uv m A un B
  ·have V:-512<=yJ:=by clear*-jet F h;have:=h.cz;omega
   obtain ⟨YF,YE⟩:=ugT (mix) F (by decide)
   obtain O|⟨O,YM⟩|O:=h.noGPay
   ·exact Zaq 14 C F O az YG hz.hw YJ N E
   ·obtain f|⟨f,s⟩:=h.cash67
    ·exact yk 6 O f
    ·exact Zeb 14 N x s h.pay.floor az K j F Q hz.hw re V I D J A B
   ·exact Zeb 24 Q O j x N K az F hz.hw I V D d G J A B
  ·have V:-512<=yJ:=by clear*-jet F h;have:=h.cz;omega
   obtain ⟨YF,YE,YN⟩|⟨YF,YE,YN⟩|⟨YF,YE⟩:=uqo (mix) F (by decide)
   ·obtain O|O:=ubS h.q.hp (by decide) (15)
    ·exact Zai 1 E F YL x O
    ·exact Zno 27 uk I W YF kz uv x O R V D J K A m B
   ·exact Zno 24 kz I W F YL uk uv x V R D YE K A m B
   ·exact Zno 25 kz I W YF YL uk uv x V R D J K A m B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,o,uv,n,uk,ur,ue,s,x,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hL
  have C:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.pay.pole.1
  have J:=h.q.hi
  have K:=h.cz
  have O:=h.bi
  have U:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-512<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,m⟩|⟨D,E,m⟩|⟨D,E⟩:=cost
  obtain ⟨W,j⟩|⟨W,j,YB⟩:=ulh (ucN mix hp) D (by decide);obtain M|M:=hf;obtain V|V:=ubV hb0 (by decide) (-49);obtain N|N:=ubS h.q.hp (by decide) (127);obtain P|⟨P,YA⟩:=h.cash67;exact Zrx 21 lf E V R B K O h.q.hK f M N o A h.q.he.2 P S Q;exact Znp 17 YA h.pay.floor R E B K s x V O A uk f M N h.q.he.2 un S Q;exact Znq 27 V lf h.pay.floor E n R B K N f F uk h.q.hK O A J S Q;obtain N|N:=ubS h.q.hp (by decide) (127);exact Znp 26 N h.pay.floor E V O f h.q.hv.2 uk M R s x B K I un A S Q
  exact Znq 13 h.pay.floor E V R n B K I uk h.q.hK O N f F A J S Q;exact Znp 15 D E U M C R B I K n s x h.b0 J un A F S Q;obtain M|M:=hf;exact Zrx 22 W E U O C R B o K f F A l M J S Q;exact Znp 15 D E U M C R B I K n s x h.b0 J un A F S Q
  obtain ⟨W,j,YB⟩:=uet (ucN mix hp) D (by decide);obtain M|M:=hf;exact Zrx 17 D U O C E R B o K f F A l M J S Q;obtain V|V:=h.far1 Q more D;obtain N|N:=ubS h.q.hp (by decide) (70);obtain P|P:=step53 i (0);exact Znp 2 D U M N R B C E K I n A h.b0 P h.q.hv.1 s x S Q;exact Znp 0 D U M R B C E K I h.b0 n s x A f h.q.hv.1 P S Q;obtain P|⟨P,YA⟩:=h.cash67;exact Zrx 14 D U O C E R B K o P A N f F J S Q;obtain g|⟨g,YF,YC,YE,YD⟩:=h.uCases;exact Zrx 16 D U O C E R B P K A N g f F J S Q
  obtain d|d:=ubS h.q.hp (by decide) (71);exact Znq 15 f U D M d R C E B K P A h.b0 uv h.q.hv.1 YC S Q;exact Zrx 15 D U O C E R B P K uv g A J d F S Q;exact Znp 1 D U M C E R B I K n s x h.b0 J un A F S V;obtain ⟨W,j,YB⟩|⟨W,j⟩:=umh (ucN mix hp) D (by decide);exact Zrx 24 D m U O C R o j K f F A l gr J S Q;exact Znq 19 R h.pay.floor n m B K o O f uv l W A hw gr J S Q
  obtain ⟨W,j⟩:=uqh (ucN mix hp) D (by decide);exact Znq 18 R h.pay.floor n m B K o O D f uv l A hw gr J S Q
  obtain ⟨W,j⟩:=uqi (ucN mix hp) D (by decide);exact Znq 17 R h.pay.floor n E B K o O D f uv l A hw gr J S Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,o,n,uv,f,uk,g,ue,j,m,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.he.1
  have F:=h.q.hi
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 K;simp only[ubq,psiSpec] at eqn2;specialize eqn3 K;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;obtain V|⟨V,x,YC,YB,YA,s⟩:=h.vCases;exact Zqj 6 I N hs Q P B hL wx1 O C wx0 f V F j m A U E J;exact Znp 16 I N hs P B wx1 Q C hL O wx0 U x A S V s F J;exact Znq 23 B N hs wx1 Q P n hL O S E I wx0 A o F U J
  obtain I|I:=nu;exact Zqj 7 I N hs Q P B wx1 wx3 O C f S wx0 j m A F U E J;exact Znq 24 B N hs wx3 Q P n wx1 O S E I wx0 A o F U J;obtain I|I:=nu;exact Zqj 8 I N hs Q P B wx1 wx3 O C f S wx0 j m A F U E J;exact Znq 25 B N hs wx3 Q P n wx1 O S E I wx0 A o F U J;obtain I|I:=nu;exact Znp 23 h.q.hs lmu I f uk N hs rv B wx2 Q C O P K A F E J;exact Zrx 23 B N hs wx2 Q P C wx0 O ue h.q.hr A S E K F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain W|W:=nu;exact Zqj 5 y71 lmu N W hs h.q.hr Q P B O C f j m F A l E d K;exact Znq 22 B N hs y71 Q P C lmu O W g rv A S E F d K
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have M:=h.cz
  have O:=h.q.hi
  have P:=h.q.hL
  have Q:=h.bi
  have f:=high.w2
  have j:=h.pay.pole.1
  have s:=h.b0
  have l:=h.so
  have YJ:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YK⟩|⟨J,YK⟩|⟨J,YK⟩:=h.bucket hg
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   specialize jm J
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,N,U,d⟩|⟨C,N,U⟩|⟨C,N,U⟩|⟨C,N⟩|⟨C,N,U,d⟩|⟨C,N,U⟩|⟨C,N,U,_⟩|⟨C,N⟩:=one
   ·have m:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL,Ym⟩:=wcn (extra) C (by decide)
    exact Zaa 8 I h.q.ha C B l h.q.hv.2 hw s hg
   ·have m:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL⟩:=wco (extra) C (by decide)
    exact Zaa 15 I h.q.ha C B l h.q.hv.2 hw s hg
   ·have m:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL⟩:=uqj (extra) C (by decide)
    exact Znq 16 la av x l C B hw E U m j N M A s hg I D
   ·have m:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI⟩:=uqk (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (57)
    ·exact Znq 9 C la x B S m E N P M j A av s un I hg D
    ·obtain K|⟨K,V⟩:=h.cash67
     ·obtain ⟨R,YD⟩|R|⟨R,YD,YO,YR⟩|⟨R,YD,YO,YR⟩:=h.ueM high
      ·exact yk 8 K R
      ·obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
       ·exact Znq 20 m E N P M C Q ut K A B R x S F J O D
       ·exact Zac 4 ya W R
      ·exact Znq 7 C l B E N m P M s ut hg x K YD A F O D
      ·exact Zay 6 YJ C l YO B hw h.q.hv.2 s hg I
     ·obtain R|⟨R,YD,YO,YR,Yd⟩:=h.uCases
      ·obtain W|W:=ubS h.modT (by decide) (0)
       ·exact Zac 2 K W R
       ·exact Zrx 18 C l Q E N m P W M A J S R x F O D
      ·exact Znq 8 C l B E N m P K M s O uv I hg YO A F D
   ·have m:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL,Ym⟩:=uql (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (51)
    ·obtain K|K:=step53 i (0)
     ·obtain R|R:=step53 e (0)
      ·exact Zan 10 I la C B h.q.ha s hg S K R
      ·obtain W|W:=ubS h.q.hp (by decide) (50)
       ·exact Zar 3 YJ C la B W h.q.ha s I hg K
       ·obtain o|⟨o,YA⟩:=h.cash67
        ·obtain YE|⟨YE,YT,Ys,YS,Yo,Yn⟩:=h.vCases
         ·exact Zrx 19 C l E d m N M ut o A Q s J W YE R D
         ·exact Zai 25 YJ C YS B S YT hg
        ·exact Ziz 7 YA av la C B m E d N K o M S s A hg R D
     ·exact Znq 14 l C la B ut av m E N d M A s hg x I K D
    ·obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain W|⟨W,YB⟩:=h.cash67
       ·exact Znp 11 m E d M C N Q ut W A B R ay x S F J O D
       ·exact Znp 21 YB E m d M N Q av C A B R ay x S F O J D
      ·obtain W|⟨W,YB⟩:=h.cash67
       ·obtain o|o:=step53 k (77)
        ·exact ZaH 4 I l C x B S s K ay J o
        ·exact Znp 3 C B S x m E d M N Q J ut R ya W A o O D
       ·obtain o|⟨o,YA,YP,YN,Yx⟩:=h.uCases
        ·obtain YE|YE:=ubS h.modT (by decide) (0)
         ·exact Zac 2 W YE o
         ·obtain YG|YG:=step53 k (77)
          ·exact ZaH 4 I l C x B S s K ay J YG
          ·exact Znp 22 YB E m d M R ya N C S x F Q A J o YG O D
        ·obtain YE|YE:=ubS h.q.hp (by decide) (52)
         ·obtain YG|YG:=step53 i (0)
          ·obtain YM|YM:=step53 e (0)
           ·exact Zam 25 I l C s B YP YG hg YE YM
           ·exact Znp 19 YB E m d M N YF A B K ay uv o Q s S J YM D
          ·exact Znp 20 YB E m d M N Q YF A um B K ay S x I J YG D
         ·exact Znp 18 YB h.pay.floor m d M N Q C A O B K ay uv o YE F J D
     ·obtain R|R:=ubS h.q.hp (by decide) (52)
      ·exact Znp 9 x l C B R m E d M ut N A I s um K ya hg D
      ·exact Zrx 20 C l Q E d m ut N M A um J R x F O D
   ·have m:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL⟩:=uqm (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (44)
    ·exact Znq 10 C la x B S m E U P M j A av s un I hg D
    ·obtain K|K:=step53 k (83)
     ·exact Znq 11 C ut av B l S x E U m P M J A s K I D
     ·obtain R|⟨R,YD⟩:=h.cash67
      ·obtain W|⟨W,YB,YQ,YW,YV,YU⟩:=h.vCases
       ·exact Znp 4 C B m E U P M Q ut yn ya hg R A F O K W D
       ·exact Znq 26 m E U P M j C Q A B YB YU J S x W O D
      ·exact Znp 5 C YD B S av x E m U P M yn ya Q J A K O D
   ·have m:-256<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI,YL,_⟩:=uiO (extra) C (by decide)
    obtain S|⟨S,YC,Yl,Yg,Yj,Yf⟩:=h.vCases
    ·obtain ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩:=h.ubv high
     ·obtain R|R:=ubS h.q.hp (by decide) (42)
      ·obtain W|⟨W,YB⟩:=h.cash67
       ·exact yk 6 K W
       ·exact Znp 7 lm YB h.pay.floor Q C f x R av yn ya m U M N J A I D
      ·obtain W|⟨W,YB,YQ,YW,YV⟩:=h.uCases
       ·obtain o|⟨o,YA⟩:=h.cash67
        ·exact yk 6 K o
        ·exact Ziz 6 YA h.pay.floor Q C B lm x U m N M A R W J S F D
       ·obtain o|⟨o,YA⟩:=h.cash67
        ·exact yk 6 YB o
        ·exact Ziz 5 YA h.pay.floor U m N M Q C B lm x YQ A um F J S D
     ·obtain R|R:=ubS h.q.hp (by decide) (42)
      ·exact Znp 8 lm n Q C f x R m U M N yn ya ut K A J I D
      ·obtain W|W:=step53 p (399)
       ·obtain ⟨o,YA⟩|o|⟨o,YA,YP,YN⟩|⟨o,YA,YP,YN⟩:=h.ueM high
        ·exact Zar 13 YJ V W YA C B R un K J
        ·exact Ziz 10 n Q C x B R m U M N ut K A W I o D J
        ·exact Ziz 8 YN Q x C V B U m N W M ut K YA A J S D
        ·exact Ziz 9 YN Q C g V B m N U W M ut K A YA J S D
       ·obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Znp 12 m U W M C N Q ut K A B o ay O J R F S D
        ·exact Znp 6 B C V U m W N M Q ut J K A F o ya O S D
     ·exact Znp 25 n U m N M C B lm yn ya Q V O ut K A J S D
     ·exact Ziz 2 V n C B lm U m N M Q ut K A x I F J D
     ·exact Ziz 2 V n C B lm U m N M Q ut K A x I F J D
    ·obtain ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩:=h.ubv high
     ·exact yk 8 Yj K
     ·exact Znq 12 B n C f m U M j N Q YC A Yf x O J S D
     ·exact Zag 9 YJ g f O YC S
     ·exact Zad 0 x f V YC S
     ·exact Zad 0 x f V YC S
   ·have m:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YF,YI⟩:=ued (extra) C (by decide)
    obtain ⟨S,YC⟩|S:=se J C
    ·simp only at YC
     obtain ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩:=h.ubv high
     ·obtain R|⟨R,YD⟩:=h.cash67
      ·exact yk 6 K R
      ·exact Ziz 11 f YD h.pay.floor av C B lm YC m P M Q A x O F J D
     ·exact Znq 21 V n B C f Q x m YC P M ut K A I F J D
     ·exact Ziz 0 high.w5 V n lm C f x YC m P M Q ut K A O J D
     ·exact Ziz 3 V n C B lm YC m P M Q ut K A x I F J D
     ·exact Ziz 3 V n C B lm YC m P M Q ut K A x I F J D
    ·obtain ⟨K,V⟩|⟨K,V,g,n⟩|⟨K,V,g,n⟩|⟨K,V,g,n,YH⟩|⟨K,V,g,n,YH⟩:=h.ubv high
     ·obtain R|⟨R,YD⟩:=h.cash67
      ·exact yk 6 K R
      ·exact Ziz 12 f YD h.pay.floor av S B lm N m P M Q A x O F J D
     ·exact Znp 24 n S B lm x F m N P M Q ut yn ya K A O J D
     ·exact Ziz 1 high.w5 V n lm S f x N m P M Q ut K A O J D
     ·exact Ziz 4 V n S B lm N m P M Q ut K A x I F J D
     ·exact Ziz 4 V n S B lm N m P M Q ut K A x I F J D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   exact Znp 13 E la f av lm yn ya y m P j s M A x F O YK J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   exact Znp 14 E la f av lm yn ya y m P j s M A x F O cm J
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have m:=jr (by omega)
   norm_num[urn,eSpec] at m
   exact Znp 10 la f lm J E av yn ya y m P j s M A x F O YK
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xlR (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xFp z:=by
 have h:=pay ⟨30501324,26876642,-38137423,5670548,20957227,-26627635,-4417271,0,4000000010,56725253,646768,1182851,-11629951,1908141,1098053,0,616551⟩ (0) (422224) ⟨by decide,by decide,by decide,quB⟩
 dsimp only [xFp,holds,coords,xHk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWv:JRulesB72 .d .psi 1024 ⟨1796800322,1796800322,-1743856222,416085459,1000305845,-1416391163,-251009098,0,4000000010,4000000010,25752568,374648342,-589907756,1863738,55588527,122265,16327739⟩ 36706219 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hi
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.limit
  have O:=h.pay.pos
  have Q:=h.q.he.2
  have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,S,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨E,F,j,f⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩:=cost
  obtain ⟨l,N,YA,x⟩|⟨l,N,YA,x,YE⟩:=uqn (mix) E (by decide);obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩:=h.ucJ;exact Zry 8 h.q.hs E P S j J O f x F M A s D C B;obtain R|R:=ubS h.q.hp (by decide) (0);obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zry 10 h.q.hs E P S re j J O f x F V s A D B;exact ZkR 24 K m ya E P S re j J f O F x V s A D B;exact Zry 5 h.so M V E kz ez R j J f O x h.b0 F A D B;exact Zec 12 M n V U E P j J f O F x ez Q A D B
  exact Zec 12 M n V U E P j J f O F x ez Q A D B;exact Zec 12 M n V U E P j J f O F x ez Q A D B;exact Zec 13 M n V W U E P j J f F x C Q D A B;exact Zec 14 M n V W U E P j J f F x D Q C A B;exact Zry 9 h.q.hs E P S j x O f YE F h.pay.pole.1 A s D C B;obtain ⟨l,N⟩|⟨l,N,YA⟩:=uhz (mix) E (by decide);obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩|⟨M,U,n,W⟩:=h.ucJ;exact ZkR 21 P U h.pay.floor E hz.hw ez S I J F G N s yn ya A C B;exact Zpl 25 E rb U I J F N G V K S ez uv s A D B
  exact Zec 3 S W K E P hz.hw I J F G N D V s A C B;exact Zec 9 I J F W G N E K P S Q D V A C s B;exact ZkR 23 yn M ya W E n P re V I J F G N D C A B;obtain R|R:=step53 p (5176);obtain m|m|m|⟨m,YD⟩|m|m|m:=h.zero67;exact yk 8 M m;exact gk 0 U m;exact Zec 16 M V I J F m G N K E P D h.q.hr A o C B;exact Zec 8 I J F YD G N K E P D S o V A s C B;exact Zec 1 S W m E P hz.hw I J F N G C D V A s B;exact Zec 0 S m K E P hz.hw I J F N G D C A V s B;exact Zec 15 M V I m J F E P o K N G D C A h.q.hr B
  exact Zry 13 hz.hw E P S I J F R G N V A D C s B;obtain R|R|R|⟨R,d⟩|R|R|R:=h.zero67;exact yk 8 M R;exact gk 0 U R;exact Zec 16 M V I J F R G N K E P D h.q.hr A o C B;exact Zpl 27 S d K E P hz.hw I J F G N D C V A s B;exact Zec 2 S W R E P hz.hw I J F N G D C V A s B;exact Zec 0 S R K E P hz.hw I J F N G D C A V s B;exact Zec 15 M V I R J F E P o K N G D C A h.q.hr B;exact Zry 6 P rb E hz.hw S ez I N F YA G V um A C B
  obtain ⟨l,N⟩:=ugc (mix) E (by decide);obtain M|⟨M,U⟩|M:=h.noGPay;exact Zae 16 o E M az h.so hz.hw h.b0 h.q.hv.2 C;exact ZkR 22 P U h.pay.floor E hz.hw ez S I J F G N s yn ya A C B;obtain ⟨R,d⟩|⟨R,d⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩|⟨R,d,YB,g⟩:=h.ucJ;exact Zec 5 P d M az E hz.hw ez S I J F N G C s A B;exact Zpl 26 E M d I J F N G K S ez Q A D V s B;exact Zec 4 S g K E P hz.hw I J F G N D V s A C B;exact Zec 7 I J F g G N E K P S Q D V A C s B;exact Zec 11 hz.hw g E YB P ue re I J F G N V s C A B
  exact Zec 10 M g E I J F G N K S ez Q V A D s B;exact Zec 6 I J F g G N E P K S ez Q V A D s B
  obtain ⟨l,N⟩:=ugT (mix) E (by decide);exact Zry 7 o rb E P S I J F N G V um A h.q.hv.2 C B;obtain ⟨l,N,YA⟩|⟨l,N,YA⟩|⟨l,N⟩:=uqo (mix) E (by decide);exact Zry 11 uk V N J F O G YA E YC kz ez A Q D B;exact Zry 12 uk V I N F O G YA E YC kz ez A Q D B;obtain M|M:=ubS h.q.hp (by decide) (255);exact Zai 11 C l YC ez M;exact Zry 4 h.so uk V F N YC kz ez M I J O G h.b0 A D B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,W,x,f,uk,ur,ue,o,s,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.hL
  have O:=h.cz
  have m:=h.so
  have n:=h.b0
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,R⟩|⟨C,F,R⟩|⟨C,F⟩:=cost
  obtain ⟨Q,N⟩|⟨Q,N,P⟩:=ulh (ucN mix hp) C (by decide);obtain M|M:=hf;exact Zrz 2 J O F N h.pay.floor E o s K uk g D A V B M I U S;exact Zrz 3 C F N m M J O E K f d I n D o s A B U S;obtain M|M:=hf;exact ZrA 0 x Q F m W J O E P K n A V M I B U S;exact Zrz 1 f C W F m M J O E P K V n A I o s B U S
  obtain ⟨Q,N,P⟩:=uet (ucN mix hp) C (by decide);obtain M|M:=hf;exact ZrA 3 l C m W J O F E P K n A V M I B U S;obtain j|j:=h.far1 S more C;exact Zpp 20 C m M j O F E K P f d I n D o s A B U S;exact Zpp 21 C m M J O F E K P f d I n D o s A B U j;obtain ⟨Q,N,P⟩|⟨Q,N⟩:=umh (ucN mix hp) C (by decide);exact ZrA 1 x C R m W J O E P N n A V gr B I U S;exact ZiA 7 J O R h.pay.floor f K W D N Q A V B hw gr I U S
  obtain ⟨Q,N⟩:=uqh (ucN mix hp) C (by decide);exact ZiA 5 J O R h.pay.floor f K W D N C A V B hw gr I U S
  obtain ⟨Q,N⟩:=uqi (ucN mix hp) C (by decide);exact ZiA 4 J O F h.pay.floor f K W D N C A V B hw gr I U S
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,n,j,g,m,d,s,ue,W,f,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have Q:=h.q.hv.1
  have o:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;obtain U|U:=ubS h.q.hp (by decide) (537);exact Zru 6 P N hs F U hX K wx1 B wx3 hL O m A D wx0 Q W f I S;exact Zrz 5 wx0 F m j hX K N hs wx1 B wx3 hL O A J P U C E I
  exact ZiA 11 n j hX K N hs wx1 B wx3 hL O A F wx0 P E S C I;obtain F|F:=nu;exact Zru 7 hs N F wx2 K wx3 B wx1 wx7 m Q O wx0 E D W f A S I C;exact ZiA 12 n j wx2 K N hs wx3 B wx7 wx1 O A F wx0 P E S C I;obtain F|F:=nu;exact Zru 8 hs N F wx2 K wx3 B wx1 wx7 m Q O wx0 E D W f A S I C;exact ZiA 13 n j wx2 K N hs wx3 B wx7 wx1 O A F wx0 P E S C I;obtain F|F:=nu;exact Zru 5 hk xmu lmu F N K wx2 B wx5 J s o O W f A D P E C I;exact ZrA 2 wx1 K h.q.hs hs wx2 B wx5 wx0 A s o D J P C E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67;obtain V|V:=nu;exact Zru 9 V hk N hX K y71 B w71 lmu hL m Q E O D W f A C x J;exact ZiA 10 d j xmu K y71 B w71 hs lmu V A o h.q.hK P C E x J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hX
  have F:=h.q.hc
  have I:=h.q.hv.1
  have J:=h.pay.pos
  have M:=h.q.hi
  have N:=h.q.hL
  have P:=h.cz
  have R:=high.w2
  have W:=h.pay.pole.1
  have o:=h.b0
  have x:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YD⟩|⟨K,YD⟩|⟨K,YD⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY K;simp only[Main,ubq,psiSpec] at extra;obtain ⟨E,O,U,YF⟩|⟨E,O,U⟩|⟨E,O,U⟩|⟨E,O⟩|⟨E,O,U,YF⟩|⟨E,O,U⟩|⟨E,O,U,_⟩|⟨E,O⟩:=one
  obtain ⟨YB,m,j,YM⟩:=wcn (extra) E (by decide);exact Zaa 11 I h.q.ha E B x h.q.hv.2 hw o hg
  obtain ⟨YB,m,j⟩:=wco (extra) E (by decide);exact Zaa 18 I h.q.ha E B x h.q.hv.2 hw o hg
  obtain ⟨YB,m,j⟩:=uqj (extra) E (by decide);exact ZiA 0 x av E d la B hw s D P U J j O A o hg F I
  have ineq:=ex rfl rfl K E
  obtain ⟨YB,m⟩:=uqk (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (460);exact Zmw 20 E la s B S D P O J N ineq W A av o un F I hg;obtain Q|Q:=step53 k (563);exact ZiA 2 av E B d x S s D P O J N ineq A K F o Q I;exact Zpp 22 E B D P O J ineq N av yn ya hg A W s C Q F M
  obtain ⟨YB,m,j,YM⟩:=uql (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (409);exact Zmw 21 E x s B S U P YF J O YM W A o av F I hg un;exact ZiA 3 av E B x d U P YF J YM O o A K s S C M F
  obtain ⟨YB,m,j⟩:=uqm (extra) E (by decide);obtain S|S:=ubS h.q.hp (by decide) (358);exact Zmw 22 E x s B S O P U J N j W A o av F I hg un;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zrz 0 av d O P U J N j E A B Q ay s K S F C M;exact Zpp 27 av E d x B O P J U j N s o A M Q ya hg C F
  obtain ⟨YB,m,j,_⟩:=uiO (extra) E (by decide);obtain ⟨S,f⟩|⟨S,f,YH,YA⟩|⟨S,f,YH,YA⟩|⟨S,f,YH,YA,YP⟩|⟨S,f,YH,YA,YP⟩:=h.ubv high;exact ZiA 14 R f h.pay.floor av E B lm D P U j O s M A C K F;obtain Q|Q:=ubS h.q.hp (by decide) (341);exact Zpp 26 s S d YA E R B Q D P U O j hg A yn ya F I;obtain ⟨YE,YL⟩|YE|⟨YE,YL,YO,YK⟩|⟨YE,YL,YO,YK⟩:=h.ueM high;exact yk 8 S YE;exact ZiA 17 S d D P U YA O j E A B YE s F Q C M K;obtain YJ|YJ:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YJ YL
  exact Zpp 25 B S d YK E f Q s D P U O j A YJ ya K F M;exact Zmw 27 B S YO d YK E f Q s D P U O j A K F M;obtain Q|⟨Q,V,l,n,YG,YR⟩:=h.vCases;exact Zrz 4 S d D P YA U O j E B lm yn ya A f M K Q F;exact Zag 9 h.q.he.2 YH R M V Q;exact ZiA 18 S f d YA E B lm D P U j s I O A K F C;exact ZiA 18 S f d YA E B lm D P U j s I O A K F C
  obtain ⟨YB,m⟩:=ued (extra) E (by decide);obtain ⟨S,f⟩|S:=se K E;simp only at f;obtain ⟨Q,V⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n,YG⟩|⟨Q,V,l,n,YG⟩:=h.ubv high;exact ZiA 15 R V h.pay.floor av E B lm D P f m N s M A C K F;exact Zmw 25 B Q d n E V R D P f m N A M I K C F;exact ZiA 8 high.w5 Q V d n lm E R s D P f m N A K M F;exact ZiA 19 Q V d n E B lm D P f m N s I A K F C;exact ZiA 19 Q V d n E B lm D P f m N s I A K F C;obtain ⟨Q,V⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n⟩|⟨Q,V,l,n,YG⟩|⟨Q,V,l,n,YG⟩:=h.ubv high
  exact ZiA 16 R V h.pay.floor av S B lm D P O m N s M A C K F;exact Zmw 26 B Q d n S V R D P O m N A M I K C F;exact ZiA 9 high.w5 Q V d n lm S R s D P O m N A K M F;exact ZiA 20 Q V d n S B lm D P O m N s I A K F C;exact ZiA 20 Q V d n S B lm D P O m N s I A K F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zmw 23 B la R D P y J N y2 av d W o A M I C YD K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain ⟨g,YC⟩|⟨g,YC,YI,YN⟩|⟨g,YC,YI,YN⟩|⟨g,YC,YI,YN,YQ⟩|⟨g,YC,YI,YN,YQ⟩:=h.ubv high;exact ZiA 6 D P y J N x R y2 o lm av s g A M un C cm K;exact Zpp 24 B g d x R D P y J N y2 o I yn ya A M C cm K;exact ZiA 1 x g YI d la B R YC D P y J N y2 o A M cm K;exact Zmw 24 B g d x YC lm D P y J N y2 s M o A C cm K;exact Zmw 24 B g d x YC lm D P y J N y2 s M o A C cm K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zpp 23 B x R D P K y J y2 N av yn ya o A W M I C YD
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FrX (z:wb9) (J:ℚ) (b:J+2048<=(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 1024 d C E -> 0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xXQ z:=by
 have h:=pay ⟨1796800322,1796800322,-1743856222,416085459,1000305845,-1416391163,-251009098,0,4000000010,4000000010,25752568,374648342,-589907756,1863738,55588527,122265,16327739⟩ (36706219) (0) ⟨by decide,by decide,by decide,zWv⟩
 dsimp only [xXQ,holds,coords,jgo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zZK:Rules53 .a 256 ⟨74042434,74042434,-72919425,20257549,39043530,-44587617,1199557,0,4000000010,158930478,952898,20121512,-36444718,11654292,1978936,0,1901939⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hi
  have E:=h.pay.pos
  have F:=h.q.hL
  have G:=h.cz
  have I:=h.q.he.1
  have K:=h.q.hv.1
  have N:=h.limit
  have Q:=h.q.hr
  have f:=h.q.hv.2
  have j:=h.q.he.2
  have n:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,M,J,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,C,W,O⟩|⟨B,C,W,O,YD⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C,W⟩|⟨B,C⟩:=cost
  obtain ⟨S,V⟩|⟨S,V⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩|⟨S,V,x,l⟩:=h.ucJ;exact Znr 12 J B M E C O K G uk S D o A;obtain d|d:=ubS h.q.hp (by decide) (0);obtain R|⟨R,m⟩|R:=h.noGPay;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YC|YC:=step53 i (0);exact Znr 14 E C O B J M re Q G U h.bi h.b0 o A;exact Znr 15 E C O M g f G B hz.hw Q n YC A;exact Zbs 0 E C O B J M re N P ya G U D o A;exact yk 8 S R;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Znr 18 h.q.hs B J M re E C O G U D o A;exact Zbs 0 E C O B J M re N P ya G U D o A;exact Znr 11 g B kz M d E C O G U o D A;exact ZcF 7 x V B J M g E C O G U o D A;exact ZcF 7 x V B J M g E C O G U o D A;exact ZcF 7 x V B J M g E C O G U o D A;exact ZcF 8 x l V B J M g C O U o G D A;exact ZcF 16 S x U l V B J C O g j G D A;exact Znr 13 J M ue B E C YD uk O n D o A;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (128);obtain d|⟨d,YF⟩|d:=h.noGPay;exact Zaq 27 I ay S d az B hz.hw f K
  exact ZcF 6 YF F C B J f d av M Q G I K A;obtain ⟨R,m⟩|⟨R,m⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩|⟨R,m,YA,s⟩:=h.ucJ;exact ZcF 6 m F C B J f R av M Q G I K A;exact ZcF 5 B d m N M g j F C G U D o A;exact ZcF 18 R U s J re F C N B hz.hw G D Q A;exact ZcF 14 s F C N B J M Q K G D U o A;exact ZcF 17 R U s F C B J Q I D h.q.ha G K A;obtain P|P|P|⟨P,YE⟩|P|P|P:=h.zero67;exact yk 8 R P;exact gk 0 m P;exact ZcF 10 P F C N G B J D U M I K o A;exact ZcF 9 YE F C N G B J M I D U K o A
  exact ZcF 13 s P F C B J M I G U o D Q A;exact ZcF 11 P F C N B J M I D G U o Q A;exact ZcF 12 P F N C B J M I U o D G Q A;exact ZcF 15 re g J s B M N F C G D U o A;exact ZpL 27 uv U h.pay.floor F B J g j C N D G S ya A;exact Znr 16 rb B J M U F W I f n C K A;exact Znr 17 rb B J M U F C I f G n K A;exact Znr 21 uk U E F W B YB kz g j G D A;exact Znr 20 uk U E F W B YB kz g j C D A;exact Znr 19 uk U E F C B YB kz g j G D A
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,m,V,O,f,Q,W,j,n,S,U,x,N,s⟩:=h.basics
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have J:=h.q.hi
  have M:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact ZrB 20 h.pay.floor Q E M A W O R D P C F J N K;exact ZrC 7 B h.so F E M A Q h.q.hv.1 h.b0 R S U J D C N K;obtain F|F:=hf;exact Znd 3 V B h.so O E M I h.b0 R P C F J N K;exact ZrC 8 A h.so F E M I Q h.q.hv.1 h.b0 R S U J D C N K;exact Znd 2 V B h.so O E A I h.b0 R P C gr J N K;exact ZrB 19 h.pay.floor Q M O D A B R hw P C gr J N K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,j,m,V,g,n,l,W,f,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have Q:=h.so
  have R:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,P,O⟩|⟨F,K,P,O⟩|⟨F,K,P⟩:=eqn;obtain E|E:=nu;exact ZpO 10 hs E Q A hL K V s F R N W f D B S C I;exact ZrB 21 Q m hk j A hL K R N E F U C D S I;obtain E|E:=nu;exact ZpO 11 hs E Q A K O V s F R N W f D B S C I;exact ZrB 22 Q m hk j A K O R N E F U C D S I;obtain E|E:=nu;exact ZpO 12 hs E Q A K O V s F R N W f D B S C I;exact ZrB 23 Q m hk j A K O R N E F U C D S I;obtain E|E:=nu
  exact ZrC 2 Q lmu E hs V rv R A P j h.q.hK N B J D C I;exact Znd 1 A hk F P N n h.q.hr h.q.hK B U C J D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZpO 9 A lmu y F Q hs R N n V U B W f D C o J;exact ZiB 1 A hk lmu y F n h.q.hr N h.q.hK B U C D o J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hv.1
  have J:=h.q.hi
  have K:=h.pay.pos
  have M:=h.cz
  have P:=h.q.hL
  have R:=h.pay.pole.1
  have U:=h.b0
  have m:=h.so
  have s:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,I,O,YE⟩|⟨B,I,O⟩|⟨B,I,O⟩|⟨B,I⟩|⟨B,I,O,YE⟩|⟨B,I,O⟩|⟨B,I,O,_⟩|⟨B,I⟩:=one;exact Zaa 9 E h.q.ha B A m h.q.hv.2 hw U hg;exact Zaa 16 E h.q.ha B A m h.q.hv.2 hw U hg;exact ZrC 0 A f m B hw K I O M R d yn ya U hg E C;obtain Q|Q:=ubS h.q.hp (by decide) (115);exact ZrD 27 B m f A Q K P I M R d U yn ya E hg C;exact ZrB 26 d B A m j K P I U M f F Q D J C;exact ZrB 14 B la A K d E j I YE J M R hg U D C;obtain Q|Q:=ubS h.q.hp (by decide) (89)
  obtain N|N:=step53 i (0);exact Zar 7 h.q.he.2 B la A Q h.q.ha U E hg N;obtain S|S:=ubS h.q.hp (by decide) (88);exact Zah 24 h.q.he.2 B m U A S h.q.hv.2 h.q.ha E hg;exact ZrB 27 d B A m j K P O U M F S f E N C;obtain ⟨N,W⟩|N|⟨N,W,YA,n⟩|⟨N,W,YA,n⟩:=h.ueM high;exact ZrB 15 B m d A K P O U M F f Q N J D C;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZiB 0 d j K P O B M A N f Q D F J C;exact Zac 4 ya S N;obtain S|S:=ubS h.q.hp (by decide) (90)
  exact ZrB 16 B N j m f A S K P O M U E hg W C;exact Znd 0 B N m j K P O U M f F S D J C;exact ZrB 17 A N j h.pay.floor YA B m P O J M U h.q.he.2 E hg C;obtain ⟨Q,V⟩|⟨Q,V,YD,o⟩|⟨Q,V,YD,o⟩|⟨Q,V,YD,o,YG⟩|⟨Q,V,YD,o,YG⟩:=h.ubv high;exact ZrC 4 V I O d B A l yn ya Q M f D J F C;obtain N|N:=ubS h.q.hp (by decide) (85);exact ZrC 5 f Q j o B s A N I O M yn ya hg E C;obtain ⟨S,YC⟩|S|⟨S,YC,YB,x⟩|⟨S,YC,YB,x⟩:=h.ueM high;exact yk 8 Q S;exact ZiB 8 Q j o I O M B A S f J F N D C
  exact ZiB 5 Q V j x B A I O M N f D J F C;exact ZrB 18 A Q YB j x B V N f I O M F J C;obtain N|N:=ubS h.q.hp (by decide) (85);exact ZiB 4 s V o B l d A N I O M hg j un C;obtain ⟨S,YC⟩|S|⟨S,YC,YB,x⟩|⟨S,YC,YB,x⟩:=h.ueM high;exact yk 8 Q S;exact ZaC 26 J s V YD A N F S;exact ZiB 7 Q V YB j x B A N f I O M F J C;exact ZrB 24 f high.w5 Q j x l B s V I O M F J C;exact ZiB 9 Q V j o B A l I O f E M F D C;exact ZiB 9 Q V j o B A l I O f E M F D C;obtain ⟨Q,V⟩|Q:=se F B;simp only at V
  obtain ⟨N,W⟩|⟨N,W,YA,n⟩|⟨N,W,YA,n⟩|⟨N,W,YA,n,YF⟩|⟨N,W,YA,n,YF⟩:=h.ubv high;exact ZrC 3 W P I d B A l yn ya N M f D J F C;exact ZiB 6 N W j n A B s P I M J E F D C;exact ZrB 25 f high.w5 N j n l B s W P I M F J C;exact ZiB 10 N W j n B A l P I f E M F D C;exact ZiB 10 N W j n B A l P I f E M F D C;exact ZrC 1 h.pay.floor P I Q d A l yn ya M R F f D J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiB 2 K P y m A l d f U M R J un D g F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZiB 3 K P y la A l d un M U R f J D cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrC 6 K P la A l d yn ya y F U M R f J D g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VmU (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):xZe z:=by
 have h:=pay ⟨74042434,74042434,-72919425,20257549,39043530,-44587617,1199557,0,4000000010,158930478,952898,20121512,-36444718,11654292,1978936,0,1901939⟩ ⟨by decide,by decide,by decide,zZK⟩
 dsimp only [xZe,holds,coords,jkn,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
