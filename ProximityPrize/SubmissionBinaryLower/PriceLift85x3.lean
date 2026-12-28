import ProximityPrize.SubmissionBinaryLower.BinPack46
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
private theorem _l0 {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
private theorem _lX {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfX hc h
private theorem _lCX {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCX hc h
private theorem _lCXa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCXa hc ha h
theorem uATp (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F511 z:=
 let d:Line53:=⟨100000000,44647,-100000000,25312481,25022375,-50290209,-5914414,0,14259779,-7377442,0,100000000,-22445314,7344250,1333037,0,1186003⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEi⟩)
theorem uCJK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F512 z:=
 let d:Line53:=⟨100000000,66496656,-100000000,22066091,27982002,-50044886,-13525754,1603,861031,-2026831,0,100000000,-14840617,2529,1431234,7933,1013416⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDA⟩)
theorem uAwe (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F513 z:=
 let d:Line53:=⟨100000000,66496656,-100000000,22066091,27982002,-50044886,-13525754,1603,861031,-2026831,0,100000000,-14840617,2529,1431234,7933,1013416⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDA⟩)
theorem uCJL (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F514 z:=
 let d:Line53:=⟨100000000,20834,-100000000,23758710,26262124,65084147,-9869198,4460024,7978322,-15084147,0,100000000,-18502137,0,1301233,0,464074⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC2⟩)
theorem uCJM (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F515 z:=
 let d:Line53:=⟨100000000,20834,-100000000,23758710,26262124,65084147,-9869198,4460024,7978322,-15084147,0,100000000,-18502137,0,1301233,0,464074⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC2⟩)
theorem uAwf (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F516 z:=
 let d:Line53:=⟨100000000,65881604,-100000000,22938550,27066502,-49898953,-8646401,0,8540733,-106100,0,100000000,-19726262,0,1372475,472,479551⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEN⟩)
theorem uCJN (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F517 z:=
 let d:Line53:=⟨100000000,62845866,-100000000,25100427,25031281,-50114146,-5082327,13319159,14995857,-100000000,0,100000000,-23296430,7378581,1321769,0,1222960⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDEs⟩)
theorem uAwg (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F518 z:=
 let d:Line53:=⟨100000000,63750519,-100000000,21943175,28057232,-50000000,-13564067,0,14795354,0,0,100000000,-14818082,100000000,1419101,117,1016110⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEX⟩)
theorem uCJO (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F519 z:=
 let d:Line53:=⟨100000000,65498458,-100000000,22425252,27582607,-50000000,-17979715,3930,3298159,19420886,0,100000000,-10413234,0,54464,1425748,665430⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDB⟩)
theorem uCJP (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F520 z:=
 let d:Line53:=⟨100000000,65498458,-100000000,22425252,27582607,-50000000,-17979715,3930,3298159,19420886,0,100000000,-10413234,0,54464,1425748,665430⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDB⟩)
theorem uCJQ (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F521 z:=
 let d:Line53:=⟨67428004,33657206,-100000000,29218047,20916213,-49865740,-28527495,3872771,6979288,-7015,0,100000000,134260,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDH⟩⟩)
theorem uAwh (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F522 z:=
 let d:Line53:=⟨67428004,33657206,-100000000,29218047,20916213,-49865740,-28527495,3872771,6979288,-7015,0,100000000,134260,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDH⟩⟩)
theorem uCJR (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F523 z:=
 let d:Line53:=⟨100000000,63751234,-100000000,24613369,25387599,-50000000,-16088966,0,28804465,0,0,100000000,-12313745,100000000,508238,995872,1216497⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEk⟩)
theorem uAfl (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F524 z:=
 let d:Line53:=⟨100000000,65489244,-100000000,24606267,25393827,-50000000,-16086349,0,2365539,0,0,100000000,-12318642,91999083,507621,997306,1216133⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEc⟩)
theorem uCJS (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F525 z:=
 let d:Line53:=⟨60650596,119083,-100000000,27135504,24189864,-15896280,-9784265,0,5656232,0,378293,469845,-18628993,4337095,1792663,189146,391130⟩
 _lC 1 d 609677 (by decide +kernel) (pay d 609677 ⟨by decide,by decide,by decide,uDEm⟩)
theorem uAwi (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F526 z:=
 let d:Line53:=⟨100000000,65489195,-100000000,22356241,27643812,-50000000,-18099079,0,40305178,0,0,100000000,-10322122,172,70,1501567,646402⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEe⟩)
theorem uAwj (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F527 z:=
 let d:Line53:=⟨55001172,139126,-100000000,20982335,30324678,-19138103,-19932943,4403593,3107739,0,396897,-8240975,-8493674,132200,129189,462449,871301⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDCp⟩)
theorem uAwk (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F528 z:=
 let d:Line53:=⟨100000000,65631913,-100000000,24724354,25392410,-50102753,-15858627,0,2172001,0,0,100000000,-12574688,17064054,582264,935951,1240394⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDER⟩)
theorem uCJT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F529 z:=
 let d:Line53:=⟨100000000,64636869,-100000000,21998743,28005033,-50000000,-13674031,11898417,100000000,100000000,0,100000000,-14763228,0,1412294,1295,1012025⟩
 _lCa 1 d 5988 (by decide +kernel) ha (pay d 5988 ⟨by decide,by decide,by decide,uDEd⟩)
theorem uCJU (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F530 z:=
 let d:Line53:=⟨100000000,64695210,-100000000,29327983,20723200,-49948816,-28494094,11893289,6930362,0,0,100000000,51184,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEu⟩⟩)
theorem uCJV (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F531 z:=
 let d:Line53:=⟨100000000,65766768,-100000000,24787271,25443272,-50222310,-16042821,107038,2194995,-8234,0,100000000,-12406401,3356467,543210,944681,1241487⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC7⟩)
theorem uCJW (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F532 z:=
 let d:Line53:=⟨100000000,65766768,-100000000,24787271,25443272,-50222310,-16042821,107038,2194995,-8234,0,100000000,-12406401,3356467,543210,944681,1241487⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC7⟩)
theorem uCJX (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F533 z:=
 let d:Line53:=⟨100000000,64621082,-100000000,24637477,25369596,-50000000,-16244461,16260415,100000000,100000000,0,100000000,-12205767,0,506897,1017983,1194444⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDEl⟩)
theorem uCJY (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F534 z:=
 let d:Line53:=⟨76967550,30039549,-100000000,25056110,25056110,-19747986,-4694873,0,14595208,-65,0,100000000,-23760242,7053794,1561498,0,1171625⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFU⟩)
theorem uCJZ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F535 z:=
 let d:Line53:=⟨100000000,63763653,-100000000,22675322,27338199,-50009658,-17925868,48290,3411874,59785133,0,100000000,-10536083,3802,0,1428576,698347⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDCt⟩)
theorem uCJa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F536 z:=
 let d:Line53:=⟨100000000,68844247,-100000000,25636827,24376631,-50000000,-6309460,6729,11190581,0,0,100000000,-22164739,5815435,1337110,32805,267369⟩
 _lCa 1 d 967562 (by decide +kernel) ha (pay d 967562 ⟨by decide,by decide,by decide,uBC9⟩)
theorem uCJb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F537 z:=
 let d:Line53:=⟨100000000,68844247,-100000000,25636827,24376631,-50000000,-6309460,6729,11190581,0,0,100000000,-22164739,5815435,1337110,32805,267369⟩
 _lC 1 d 967562 (by decide +kernel) (pay d 967562 ⟨by decide,by decide,by decide,uBC9⟩)
theorem uAwl (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F538 z:=
 let d:Line53:=⟨100000000,63752246,-100000000,25001074,25000687,-50001561,-4708746,0,73577844,0,0,100000000,-23770899,9248818,1343101,0,1226667⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEQ⟩)
theorem uAwm (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F539 z:=
 let d:Line53:=⟨100000000,66843544,-100000000,25001897,25001214,-50002755,-4710770,0,15330474,0,0,100000000,-23769088,17613172,1343130,0,1226616⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEJ⟩)
theorem uCJc (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F540 z:=
 let d:Line53:=⟨100000000,63765313,-100000000,25641287,24370723,-49987990,-6279844,0,11186665,0,0,100000000,-22201646,100000000,1342328,37381,266808⟩
 _lC 1 d 966605 (by decide +kernel) (pay d 966605 ⟨by decide,by decide,by decide,uDD3⟩)
theorem uCJd (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F541 z:=
 let d:Line53:=⟨100000000,64723742,-100000000,25056706,25017663,-50064453,-4901061,11890781,15272932,0,0,100000000,-23596550,7438700,1318419,0,1229892⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDG⟩)
theorem uCJe (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F542 z:=
 let d:Line53:=⟨100000000,64723742,-100000000,25056706,25017663,-50064453,-4901061,11890781,15272932,0,0,100000000,-23596550,7438700,1318419,0,1229892⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDG⟩)
theorem uCJf (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F543 z:=
 let d:Line53:=⟨100000000,65498871,-100000000,23007573,27000634,-50000000,-8932784,4104,8506466,72083414,0,100000000,-19576527,0,1343993,0,481559⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC6⟩)
theorem uCJg (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F544 z:=
 let d:Line53:=⟨100000000,65498871,-100000000,23007573,27000634,-50000000,-8932784,4104,8506466,72083414,0,100000000,-19576527,0,1343993,0,481559⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC6⟩)
theorem uAfm (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F545 z:=
 let d:Line53:=⟨100000000,65661442,-100000000,22894090,27246823,-49976515,-8696765,0,8705205,0,0,100000000,-19820218,0,1338196,0,483541⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEp⟩)
theorem uCJh (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F546 z:=
 let d:Line53:=⟨100000000,63394088,-100000000,23103212,26905034,-50000000,-8882362,4931924,100000000,94079358,0,100000000,-19641515,0,1325365,0,486247⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDD1⟩)
theorem uCJi (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F547 z:=
 let d:Line53:=⟨100000000,64957745,-100000000,28542171,21489489,-21596752,-28638477,10286351,7176841,29,0,100000000,87849,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDw⟩⟩)
theorem uCJj (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F548 z:=
 let d:Line53:=⟨100000000,63750044,-100000000,24449033,25551001,-11308724,-13786817,0,2190331,0,0,100000000,-14764819,0,1163900,1684870,168521⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEO⟩)
theorem uAwn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F549 z:=
 let d:Line53:=⟨100000000,65586253,-100000000,25338800,24740625,-34792541,-6191317,0,11365501,0,0,100000000,-22371119,5871113,1335907,0,270534⟩
 _lC 1 d 975682 (by decide +kernel) (pay d 975682 ⟨by decide,by decide,by decide,uDDV⟩)
theorem uCJk (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F550 z:=
 let d:Line53:=⟨100000000,63541274,-100000000,28635045,21410577,-7177912,-28630165,3592280,7237519,0,0,100000000,45622,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDt⟩⟩)
theorem uAwo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F551 z:=
 let d:Line53:=⟨100000000,847455,-100000000,23236759,26800499,-49254850,-18804510,0,4046270,100000000,0,100000000,-9806463,3001320,0,784726,865289⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFf⟩)
theorem uCJl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F552 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,11992658,82783612,-94752752,-13300832,0,2621196,-15555810,2901167,4290151,-43921720,0,4378963,0,1622155⟩
 _lC 2 d 2011823 (by decide +kernel) (pay d 2011823 ⟨by decide,by decide,by decide,uDDy⟩)
theorem uAfn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F553 z:=
 let d:Line53:=⟨100000000,17995,-100000000,26085865,24418004,-19332746,-6883635,0,11183677,0,0,100000000,-21729520,5919568,1256319,2222,270947⟩
 _lC 1 d 968599 (by decide +kernel) (pay d 968599 ⟨by decide,by decide,by decide,uDDU⟩)
theorem uCJm (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F554 z:=
 let d:Line53:=⟨100000000,4063,-100000000,24928618,25477651,90812307,-16294021,22817925,2380839,-100000000,0,100000000,-12328216,100000000,531150,932643,1238344⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDE⟩)
theorem uCJn (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F555 z:=
 let d:Line53:=⟨100000000,4063,-100000000,24928618,25477651,90812307,-16294021,22817925,2380839,-100000000,0,100000000,-12328216,100000000,531150,932643,1238344⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDE⟩)
theorem uAwp (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F556 z:=
 let d:Line53:=⟨100000000,63923891,-100000000,25400049,24736337,-19641130,-6256331,0,11441071,0,0,100000000,-22375366,5921381,1327177,0,267704⟩
 _lC 1 d 982026 (by decide +kernel) (pay d 982026 ⟨by decide,by decide,by decide,uDDm⟩)
theorem uCJo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F557 z:=
 let d:Line53:=⟨100000000,63751310,-100000000,22540872,27460426,-50000927,-18349692,4634,3870753,99999629,0,100000000,-10302822,365,0,1579422,618655⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDC7⟩)
theorem uAwq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F558 z:=
 let d:Line53:=⟨100000000,65490126,-100000000,21680296,28320519,-49983710,-18608439,0,3993819,53712341,0,100000000,-10064943,789,0,1409974,649150⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFg⟩)
theorem uCJp (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F559 z:=
 let d:Line53:=⟨100000000,63423539,-100000000,24146071,25885407,-30142781,-15318750,4934215,2325630,50546391,0,100000000,-13405053,13850,1052964,300659,1409758⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDFp⟩)
theorem uAfo (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F560 z:=
 let d:Line53:=⟨100000000,25948,-100000000,23430194,27659621,-49818364,-9586565,0,8106462,-25462333,0,100000000,-19177178,0,1423412,0,474037⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEo⟩)
theorem uCJq (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 128 d E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F561 z:=
 let d:Line53:=⟨100000000,64252219,-100000000,26260695,23741686,-24551319,-16855969,0,3505357,0,0,100000000,-11959879,1049636,216709,1587340,1057551⟩
 _lX 1 d 7415666 (by decide +kernel) (pay d 7415666 (by decide) (by decide) (by decide) uDDJ)
theorem uCJr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F562 z:=
 let d:Line53:=⟨100000000,64303508,-100000000,27808729,22235069,-30180713,-11200650,0,749871,0,0,100000000,-17637837,0,1731340,0,1232011⟩
 _lCX 1 d 0 7406716 (by decide +kernel) (pay d 0 7406716 ⟨by decide,by decide,by decide,uDDG⟩)
theorem uCJs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F563 z:=
 let d:Line53:=⟨100000000,64797764,-100000000,28999931,21084323,-28935377,-13536560,6691481,2147575,0,0,100000000,-15329897,880891,972551,880891,1054959⟩
 _lCXa 1 d 0 7187473 (by decide +kernel) ha (pay d 0 7187473 ⟨by decide,by decide,by decide,uDFN⟩)
theorem uCJt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27):F564 z:=
 let d:Line53:=⟨100000000,64537916,-100000000,30473683,19631641,-29111540,-15874503,10637853,3493044,0,0,100000000,-13007299,1140797,179401,1307014,1035174⟩
 _lCXa 1 d 0 7219919 (by decide +kernel) ha (pay d 0 7219919 ⟨by decide,by decide,by decide,uDC9⟩)
theorem uCJu (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .aux 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F565 z:=
 let d:Line53:=⟨100000000,65579662,-100000000,27482723,22842799,-28657195,-10371075,0,534454,0,0,100000000,-18640243,552456,2058407,0,1086738⟩
 _lCX 1 d 65467 7073102 (by decide +kernel) (pay d 65467 7073102 ⟨by decide,by decide,by decide,uDFB⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
