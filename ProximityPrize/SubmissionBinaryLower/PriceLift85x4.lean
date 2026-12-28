import ProximityPrize.SubmissionBinaryLower.BinPack46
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
import ProximityPrize.SubmissionBinaryLower.BinPack48
import ProximityPrize.SubmissionBinaryLower.BinPack45
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteA32x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _lX {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfX hc h
private theorem _l0 {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _l0az {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0az hc ha hz h
private theorem _lCaz {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCaz hc ha hz h
private theorem _lCX {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCX hc h
private theorem _lXa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfXa hc ha h
private theorem _lCXa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCXa hc ha h
private theorem _lB {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0≤d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
theorem uCJv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F566 z:=
 let d:Line53:=⟨100000000,66363307,-100000000,23827585,26206548,-49317352,-15482704,19672211,2830843,99351484,0,100000000,-13554156,31332,1167561,179913,1421215⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDFq⟩)
theorem uCJw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F567 z:=
 let d:Line53:=⟨100000000,7384611,-100000000,26439918,24183242,-50582963,-8605240,3089244,11647625,100000000,0,100000000,-20442598,6263253,1004714,0,219058⟩
 _lCa 1 d 1003678 (by decide +kernel) ha (pay d 1003678 ⟨by decide,by decide,by decide,uBDT⟩)
theorem uCJx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F568 z:=
 let d:Line53:=⟨100000000,7384611,-100000000,26439918,24183242,-50582963,-8605240,3089244,11647625,100000000,0,100000000,-20442598,6263253,1004714,0,219058⟩
 _lC 1 d 1003678 (by decide +kernel) (pay d 1003678 ⟨by decide,by decide,by decide,uBDT⟩)
theorem uCJy (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F569 z:=
 let d:Line53:=⟨100000000,65765593,-100000000,26724574,23751849,-23843027,-16562122,0,3295330,0,0,100000000,-12546561,2030244,445585,1550657,1029918⟩
 _lX 1 d 7040766 (by decide +kernel) (pay d 7040766 (by decide) (by decide) (by decide) uDFQ)
theorem uAfp (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F570 z:=
 let d:Line53:=⟨100000000,93084925,-100000000,15137024,79415858,100000000,15066148,0,47503413,-12148001,3455523,5036262,-73354686,72620548,4114373,0,3864022⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDB⟩)
theorem uAwr (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F571 z:=
 let d:Line53:=⟨100000000,198080,-100000000,25981963,25404597,-50643760,-18580852,0,3461473,99257200,0,100000000,-10588189,2352121,163818,1300620,1054696⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDC1⟩)
theorem uCJz (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F572 z:=
 let d:Line53:=⟨100000000,59708598,-100000000,23484001,28844223,74404859,-19792440,-4894131,3011162,-63769683,0,100000000,-9395584,6759406,231380,1474866,757395⟩
 _l0az 1 d 9788262 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,uDDI⟩)
theorem uCJ0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F573 z:=
 let d:Line53:=⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDY⟩)
theorem uCJ1 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F574 z:=
 let d:Line53:=⟨100000000,64267001,-100000000,28176309,22133232,-50302258,-9455873,14089766,7422350,91159150,0,100000000,-19739421,4011838,1351735,1507127,661356⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDY⟩)
theorem uCJ2 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F575 z:=
 let d:Line53:=⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDZ⟩)
theorem uCJ3 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F576 z:=
 let d:Line53:=⟨100000000,67990244,-100000000,22356895,27646912,-50000000,-9952924,15572710,8452131,98709984,0,100000000,-19246287,0,1286210,3799,473475⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDZ⟩)
theorem uCJ4 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F577 z:=
 let d:Line53:=⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDM⟩)
theorem uCJ5 (z:Site74) (pay:∀ (d:Line53),ub6 .f 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F578 z:=
 let d:Line53:=⟨100000000,51972,-100000000,23998673,28210141,-52156841,-10988656,25986,7547637,-40540133,0,100000000,-18210116,0,1371322,96748,458195⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDM⟩)
theorem uCJ6 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F579 z:=
 let d:Line53:=⟨55578122,92946,-100000000,21684721,30515944,-50399703,-12293752,4460395,6814927,100000000,428365,-8329804,-16943310,0,1350662,47596,472875⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFo⟩)
theorem uCJ7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F580 z:=
 let d:Line53:=⟨65136461,63772822,-61216000,12780727,37219347,-49999925,-9718126,0,100000000,100000000,909092,100000000,-19966694,0,1899237,0,995118⟩
 _lC 1 d 569171 (by decide +kernel) (pay d 569171 ⟨by decide,by decide,by decide,uDDz⟩)
theorem uCJ8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F581 z:=
 let d:Line53:=⟨100000000,53335470,-100000000,23775440,29560029,27930864,-20035204,-4762413,3107444,-44866429,0,100000000,-9661785,142756,205327,1284661,673179⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDR⟩)
theorem uCJ9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F582 z:=
 let d:Line53:=⟨100000000,53335470,-100000000,23775440,29560029,27930864,-20035204,-4762413,3107444,-44866429,0,100000000,-9661785,142756,205327,1284661,673179⟩
 _lCaz 1 d 0 9524826 (by decide +kernel) ha hz (pay d 0 ⟨by decide,by decide,by decide,uBDR⟩)
theorem uCKA (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F583 z:=
 let d:Line53:=⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCgT⟩)
theorem uCKB (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F584 z:=
 let d:Line53:=⟨100000000,66813183,-100000000,28959362,23111084,-30630103,-11476904,0,876820,0,0,100000000,-18660330,134299,1704928,0,1327770⟩
 _lCX 1 d 0 6968741 (by decide +kernel) (pay d 0 6968741 ⟨by decide,by decide,by decide,uDC6⟩)
theorem uCKC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F585 z:=
 let d:Line53:=⟨100000000,40859986,-100000000,24954745,31661005,-56201932,-15905241,0,496686,0,0,100000000,-14316940,0,1166954,0,479856⟩
 _lC 1 d 935820 (by decide +kernel) (pay d 935820 ⟨by decide,by decide,by decide,uDEg⟩)
theorem uAfq (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F586 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,6518002,93467957,-99929795,6489920,0,29046041,99943836,3944592,5779356,-68405384,0,4998829,0,1641751⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDX⟩)
theorem uAfr (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F587 z:=
 let d:Line53:=⟨71046173,35513756,-62895223,13098325,36930819,-49970856,-4745431,0,10356297,100000000,1539966,2904717,-26311235,0,2262685,0,604494⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFE⟩)
theorem uCKD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F588 z:=
 let d:Line53:=⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩
 _lCa 2 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDI⟩)
theorem uAws (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F589 z:=
 let d:Line53:=⟨100000000,72391,-100000000,51876138,60228899,-3373106,-42984095,3850827,6428227,-31002930,0,100000000,-19426828,60735,320519,1925413,1446670⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDI⟩)
theorem uAwt (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F590 z:=
 let d:Line53:=⟨59791581,55231475,-64445593,22346732,29966911,-52296241,-31522997,1083253,10741052,100000000,1067278,-549563,17402,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDN⟩⟩)
theorem uCKE (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F591 z:=
 let d:Line53:=⟨100000000,61262782,-67349680,18889363,38189967,-6960213,-19847855,-9023230,1487591,0,0,100000000,-11718683,0,1388380,961524,133060⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDO⟩)
theorem uCKF (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F592 z:=
 let d:Line53:=⟨100000000,61262782,-67349680,18889363,38189967,-6960213,-19847855,-9023230,1487591,0,0,100000000,-11718683,0,1388380,961524,133060⟩
 _l0az 1 d 18046460 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,uBDO⟩)
theorem uCKG (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F593 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,25271515,24760803,-50000000,-8088722,1952683,3208911,-100000000,0,100000000,-23498557,1952683,4827088,88436,293978⟩
 _lXa 1 d 74508716 (by decide +kernel) ha (pay d 74508716 (by decide) (by decide) (by decide) uDDH)
theorem uCKH (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F594 z:=
 let d:Line53:=⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSj⟩⟩)
theorem uAwu (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F595 z:=
 let d:Line53:=⟨100000000,0,-100000000,9728234,90553559,-100000000,9446441,33560411,9528499,100000000,8960379,-56114112,-72835593,9451632,8020178,2681967,1752984⟩
 _lC 2 d 1391934 (by decide +kernel) (pay d 1391934 ⟨by decide,by decide,by decide,uDEZ⟩)
theorem uCKI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F596 z:=
 let d:Line53:=⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBCw⟩)
theorem uCKJ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F597 z:=
 let d:Line53:=⟨100000000,50743557,-100000000,28678930,31931054,-60521741,-22064627,-44037,3042120,-170,0,100000000,-10204130,0,44032,3474777,0⟩
 _lCaz 1 d 0 88074 (by decide +kernel) ha hz (pay d 0 ⟨by decide,by decide,by decide,uBCw⟩)
theorem uCKK (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F598 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,27158631,22933396,-50000000,-11723413,477490,100000000,-100000000,0,100000000,-20672424,7638224,4866922,35370,0⟩
 _lCXa 1 d 321145 73429136 (by decide +kernel) ha (pay d 321145 73429136 ⟨by decide,by decide,by decide,uDD9⟩)
theorem uCKL (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F599 z:=
 let d:Line53:=⟨100000000,71570432,-100000000,25103369,25308121,-50401808,-9000599,0,4817174,-100000000,0,100000000,-24316458,0,6004310,0,19656⟩
 _lX 1 d 100000000 (by decide +kernel) (pay d 100000000 (by decide) (by decide) (by decide) uDDh)
theorem uCKM (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F600 z:=
 let d:Line53:=⟨100000000,62874263,-88616083,36421098,22937475,-24831436,-33439586,-1927218,7520857,0,0,100000000,517,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDU⟩⟩)
theorem uCKN (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F601 z:=
 let d:Line53:=⟨100000000,62874263,-88616083,36421098,22937475,-24831436,-33439586,-1927218,7520857,0,0,100000000,517,0,0,0,0⟩
 _l0az 1 d 3854436 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDU⟩⟩)
theorem uCKO (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F602 z:=
 let d:Line53:=⟨100000000,82816890,-100000000,31240776,21442046,-52284240,-20438124,0,8500704,100000000,0,100000000,-13071817,360982,4164764,0,0⟩
 _lCX 1 d 0 71362555 (by decide +kernel) (pay d 0 71362555 ⟨by decide,by decide,by decide,uDFd⟩)
theorem uAwv (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=
 let d:Line53:=⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=1024) (by decide))⟩⟩)
theorem uAww (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F603 z:=
 let d:Line53:=⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBCE (P:=2048) (by decide))⟩⟩)
theorem uAwx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F604 z:=
 let d:Line53:=⟨70752826,60575198,-74220734,21888211,38230070,-60118032,-1922550,0,100000000,100000000,1462541,3338219,-34219065,6107794,2496353,2508664,160212⟩
 _lC 1 d 1017841 (by decide +kernel) (pay d 1017841 ⟨by decide,by decide,by decide,uDCz⟩)
theorem uCKP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F605 z:=
 let d:Line53:=⟨100000000,60234740,-100000000,28810005,34562045,20118256,-23807074,-6853866,4921883,-16980946,0,100000000,-12661929,0,1577479,121172,468855⟩
 _lCaz 1 d 553928 13707732 (by decide +kernel) ha hz (pay d 553928 ⟨by decide,by decide,by decide,uDC3⟩)
theorem uCKQ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F606 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,17392368,100000000,-78354044,7185539,0,19237113,100000000,4733856,100000000,-80499311,14257940,10257514,2951973,435139⟩
 _lB 2 d 1754832 0 (by decide +kernel) (pay d 1754832 0 ⟨by decide,by decide,by decide,uDCc⟩)
theorem uAwy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F607 z:=
 let d:Line53:=⟨100000000,100000000,-49054287,19142363,42957196,-62088700,-5712806,0,12600125,49043428,967965,100000000,-30998432,0,2200637,311915,714101⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDW⟩)
theorem uCKR (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F608 z:=
 let d:Line53:=⟨70445541,62240006,-76109653,21101026,40553861,-61654360,0,0,100000000,100000000,1497337,3755866,-37078777,8328436,2507060,2079115,1387809⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDC⟩)
theorem uAwz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F609 z:=
 let d:Line53:=⟨100000000,100000000,-50661113,25358173,38378251,-63695879,-2971593,0,16219711,54048235,856917,100000000,-34709934,8672181,2198342,284965,443267⟩
 _lC 1 d 1425091 (by decide +kernel) (pay d 1425091 ⟨by decide,by decide,by decide,uDCv⟩)
theorem uCKS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F610 z:=
 let d:Line53:=⟨100000000,47684265,-100000000,27080307,36251865,-54162041,-20259898,21504,5712636,69809949,0,100000000,-17699019,0,1505186,0,1294719⟩
 _lCa 1 d 17203 (by decide +kernel) ha (pay d 17203 ⟨by decide,by decide,by decide,uDDS⟩)
theorem uAw0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F611 z:=
 let d:Line53:=⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNV⟩)
theorem uAw1 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F612 z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=512) (by decide))⟩)
theorem uCKT (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F613 z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=1024) (by decide))⟩)
theorem uAw2 (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F614 z:=
 let d:Line53:=⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAaJ (P:=2048) (by decide))⟩)
theorem uCKU (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F615 z:=
 let d:Line53:=⟨72478262,66892258,-78029519,14539117,48858384,-63396948,-12254780,0,3375823,100000000,1475878,-14809225,-26161117,0,2412018,0,1478027⟩
 _lB 1 d 0 803943 (by decide +kernel) (pay d 0 803943 ⟨by decide,by decide,by decide,uDCf⟩)
theorem uCKV (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F616 z:=
 let d:Line53:=⟨72548211,68415507,-79667273,16635921,48098857,-64732044,-12828168,0,3137177,100000000,1504523,-17266983,-26155129,0,2492690,0,115018⟩
 _lB 1 d 1975247 830583 (by decide +kernel) (pay d 1975247 830583 ⟨by decide,by decide,by decide,uDCk⟩)
theorem uCKW (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F617 z:=
 let d:Line53:=⟨72666559,68221457,-79479617,16615683,47964736,-64548699,-12284346,0,3022513,100000000,1501619,-16713271,-26771354,0,2459990,0,1051652⟩
 _lB 1 d 1266380 5495 (by decide +kernel) (pay d 1266380 5495 ⟨by decide,by decide,by decide,uDCb⟩)
theorem uCKX (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F618 z:=
 let d:Line53:=⟨100000000,95032651,-83077903,19311800,45655824,-64917016,0,0,100000000,100000000,2294187,3349980,-39625100,6280015,3181002,4463715,925967⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDo⟩)
theorem uAw3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F619 z:=
 let d:Line53:=⟨87903612,86063341,-82612833,17765320,49711284,-67476043,-14596121,0,3163354,100000000,1226847,100000000,-25816710,0,2373143,0,1577761⟩
 _lC 1 d 354889 (by decide +kernel) (pay d 354889 ⟨by decide,by decide,by decide,uDCe⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
