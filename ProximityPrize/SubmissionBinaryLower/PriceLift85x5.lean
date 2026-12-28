import ProximityPrize.SubmissionBinaryLower.BinPack46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85StableP3263
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf
private theorem _l0 {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lB {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0≤d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _lCXaz {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCXaz hc ha hz h
private theorem _l0az {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0az hc ha hz h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
theorem uCKY (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F620 z:=
 let d:Line53:=⟨100000000,91193559,-86256564,35783859,35699559,-29036804,-7505870,1549426,21608069,0,0,-2412483,-33136928,10661545,1817193,0,1750734⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDE⟩)
theorem uCKZ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F621 z:=
 let d:Line53:=⟨79093719,70559115,-82484051,20125319,46883760,-67005235,-13888995,0,3981901,100000000,1563155,-16493538,-26893871,0,2810331,0,557214⟩
 _lB 1 d 1262421 770099 (by decide +kernel) (pay d 1262421 770099 ⟨by decide,by decide,by decide,uDFR⟩)
theorem uAfs (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F622 z:=
 let d:Line53:=⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE6⟩⟩)
theorem uCKa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F623 z:=
 let d:Line53:=⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩
 _lCa 1 d 798146 (by decide +kernel) ha (pay d 798146 ⟨by decide,by decide,by decide,uBDN⟩)
theorem uAw4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F624 z:=
 let d:Line53:=⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩
 _lC 1 d 798146 (by decide +kernel) (pay d 798146 ⟨by decide,by decide,by decide,uBDN⟩)
theorem uAw5 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F625 z:=
 let d:Line53:=⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYa⟩)
theorem uAw6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F626 z:=
 let d:Line53:=⟨100000000,100000000,-74782469,28784806,41028117,-4566343,-6371817,735362,12041679,-36581653,1852668,12130431,-35497400,7628398,3472375,840054,426395⟩
 _lC 1 d 1136320 (by decide +kernel) (pay d 1136320 ⟨by decide,by decide,by decide,uDFJ⟩)
theorem uCKb (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F627 z:=
 let d:Line53:=⟨80481694,72899346,-100000000,17008763,52353909,-69356381,-19931380,0,7596714,100000000,1621126,-16204973,-22632384,0,952537,584330,1899728⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDCm⟩)
theorem uCKc (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F628 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,40637815,37010600,-77522411,-11010344,46748943,19913514,0,0,-93245876,-32478809,11062013,1937861,135329,1746616⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDE3⟩)
theorem uAft (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F629 z:=
 let d:Line53:=⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDd6⟩)
theorem uAw7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F630 z:=
 let d:Line53:=⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDv⟩)
theorem uAfu (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F631 z:=
 let d:Line53:=⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDdz⟩)
theorem uAw8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F632 z:=
 let d:Line53:=⟨100000000,98099355,-45099348,19578967,51039916,-70543125,2380297,0,20955834,91672760,2671011,4800243,-46174641,10969506,3546329,1900645,1790372⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFG⟩)
theorem uAfv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F633 z:=
 let d:Line53:=⟨88954212,73964483,-89589506,18429767,54197995,-64746217,-18932102,0,6192422,100000000,1749749,2533170,-25031362,27582,1153703,1019579,2897565⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFi⟩)
theorem uAw9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F634 z:=
 let d:Line53:=⟨100000000,100000000,6850737,34206194,41801720,-76001975,-6282206,0,100000000,100000000,609550,2438201,-38081340,9214523,2381408,676752,403511⟩
 _lC 1 d 1529815 (by decide +kernel) (pay d 1529815 ⟨by decide,by decide,by decide,uDDR⟩)
theorem uCKd (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 16 d C E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F635 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,43166409,33643661,8432186,-16834593,-2003,2609114,-79152525,0,100000000,-27805211,1348032,3940391,1301874,941923⟩
 _lCXaz 1 d 67790 10627728 4006 (by decide +kernel) ha hz (pay d 67790 10627728 ⟨by decide,by decide,by decide,uDDL⟩)
theorem uAxA (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F636 z:=
 let d:Line53:=⟨100000000,100000000,-86602616,26636806,47500893,-25862287,-21264025,-639564,6016421,-14,1426157,14210278,-23389106,9453694,2478264,0,2369492⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFP⟩)
theorem uAxB (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F637 z:=
 let d:Line53:=⟨100000000,91261270,-93218092,13954377,59987183,-73888950,-15004896,0,4964278,100000000,2278173,8988877,-29991160,9807940,1870579,1171851,3218159⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDC0⟩)
theorem uAxC (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F638 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩)
theorem uAxD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F639 z:=
 let d:Line53:=⟨100000000,98730777,-92693139,24717120,51839141,-1897401,-20055277,-1082122,4634294,-26169628,1670779,13251502,-25861656,105816,3262737,18835,9330⟩
 _lC 1 d 2177020 (by decide +kernel) (pay d 2177020 ⟨by decide,by decide,by decide,uDDn⟩)
theorem uATq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F640 z:=
 let d:Line53:=⟨100000000,36321,-100000000,39222822,43421807,-24249544,-24515989,0,1206950,0,0,100000000,-21407886,0,2558809,0,1277727⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDE8⟩)
theorem uAfw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F641 z:=
 let d:Line53:=⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFe⟩)
theorem uCKe (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F642 z:=
 let d:Line53:=⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩
 _lB 1 d 1195931 771938 (by decide +kernel) (pay d 1195931 771938 ⟨by decide,by decide,by decide,uDFS⟩)
theorem uAxE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F643 z:=
 let d:Line53:=⟨100000000,79363769,-100000000,39840806,47594460,-87163031,-31728675,0,4671345,-124296,251429,230808,-15190473,56955,195029,5025361,0⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDD0⟩)
theorem uCKf (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F644 z:=
 let d:Line53:=⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩
 _lB 1 d 0 974948 (by decide +kernel) (pay d 0 974948 ⟨by decide,by decide,by decide,uDCl⟩)
theorem uCKg (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F645 z:=
 let d:Line53:=⟨100000000,96190011,-100000000,24683563,57356833,-81909713,-23203444,-30374,4708885,-7205231,1703873,-15493777,-23974506,0,164049,1427059,2050072⟩
 _lB 1 d 0 450596 (by decide +kernel) (pay d 0 450596 ⟨by decide,by decide,by decide,uDCn⟩)
theorem uCKh (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F646 z:=
 let d:Line53:=⟨100000000,100000000,-96644915,24091670,54846074,-59381537,-24007992,0,7511905,87305614,1435232,100000000,-23188017,0,475119,1981405,2594120⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFh⟩)
theorem uCKi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F647 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,44093359,38759206,-58519236,-14451793,8586676,16119957,100000000,0,-16964145,-32788107,9300712,2206456,1282871,1445515⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFk⟩)
theorem uCKj (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F648 z:=
 let d:Line53:=⟨96520867,79990604,-100000000,20254855,60692478,-80938562,-14371344,0,1983333,0,1961834,-23138638,-32919187,0,3133583,0,174468⟩
 _lB 1 d 2515895 949555 (by decide +kernel) (pay d 2515895 949555 ⟨by decide,by decide,by decide,uDCj⟩)
theorem uAxF (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F649 z:=
 let d:Line53:=⟨100000000,100000000,-97117569,27517431,51581859,-28126330,-23580264,-454040,6619328,-10,1548201,11358436,-23842682,7809102,2199803,0,2630251⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFc⟩)
theorem uAfx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F650 z:=
 let d:Line53:=⟨98390600,9398961,-100000000,-2466063,78692710,-76189888,-12872973,0,100000000,-100000000,3329032,5048770,-34585941,100000000,1850411,1931526,2413395⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEI⟩)
theorem uCKk (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F651 z:=
 let d:Line53:=⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩
 _lB 1 d 1610211 975989 (by decide +kernel) (pay d 1610211 975989 ⟨by decide,by decide,by decide,uDCh⟩)
theorem uCKl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F652 z:=
 let d:Line53:=⟨100000000,100000000,-99061122,20887467,59545996,-80432067,-15794174,0,2403230,99059726,1469008,100000000,-31988729,681,3102974,0,1648761⟩
 _lC 1 d 790712 (by decide +kernel) (pay d 790712 ⟨by decide,by decide,by decide,uDD7⟩)
theorem uAxG (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F653 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,30045186,51701168,-81718148,0,0,28501581,-100000000,1238667,100000000,-48052305,100000000,2814207,702877,2331188⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEf⟩)
theorem uCKm (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F654 z:=
 let d:Line53:=⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩
 _lB 1 d 2562020 726 (by decide +kernel) (pay d 2562020 726 ⟨by decide,by decide,by decide,uDD5⟩)
theorem uAxH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F655 z:=
 let d:Line53:=⟨100000000,82352644,-100000000,16885776,64160320,-81030031,-13596330,0,48057323,0,1956480,2934672,-34689281,100000000,3489613,127764,0⟩
 _lC 1 d 3399083 (by decide +kernel) (pay d 3399083 ⟨by decide,by decide,by decide,uDE1⟩)
theorem uAfy (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F656 z:=
 let d:Line53:=⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEq⟩)
theorem uAxI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F657 z:=
 let d:Line53:=⟨91206877,79870385,-100000000,28405858,52456001,-80822353,-2051525,0,14280111,100000000,2002763,2968897,-46377856,8178614,3519529,3618501,170256⟩
 _lC 1 d 1347215 (by decide +kernel) (pay d 1347215 ⟨by decide,by decide,by decide,uDD2⟩)
theorem uAfz (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F658 z:=
 let d:Line53:=⟨93674416,68728609,-100000000,17419649,62630161,-38402416,-18423255,0,6006348,-343,2210903,3280486,-30014411,15047714,1225904,2220077,3076061⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDi⟩)
theorem uAxJ (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F659 z:=
 let d:Line53:=⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩)
theorem uCKn (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F660 z:=
 let d:Line53:=⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩
 _l0az 1 d 1583910 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩)
theorem uAxK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F661 z:=
 let d:Line53:=⟨88934857,80049824,-100000000,14536047,66336103,-80872091,-13041863,0,29105635,0,1999272,2985270,-35424171,100000000,3447238,17,1456551⟩
 _lC 1 d 1421125 (by decide +kernel) (pay d 1421125 ⟨by decide,by decide,by decide,uDEW⟩)
theorem uAf0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F662 z:=
 let d:Line53:=⟨100000000,53730658,-100000000,12511696,66925658,-79348259,12422601,0,38541268,-35757805,2757805,4078690,-60962560,100000000,3521890,54652,3199667⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEh⟩)
theorem uCKo (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F663 z:=
 let d:Line53:=⟨99599660,84814770,-100000000,24014053,57181462,-81184793,-13183858,0,2184775,99989279,1909150,-13462547,-35374244,9264939,3478973,1212551,209192⟩
 _lB 1 d 2668388 12064 (by decide +kernel) (pay d 2668388 12064 ⟨by decide,by decide,by decide,uDD6⟩)
theorem uAxL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F664 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,28172611,53505503,-45212920,304995,0,23958896,0,1485057,100000000,-48866377,12811912,3162187,151809,562717⟩
 _lC 1 d 2087933 (by decide +kernel) (pay d 2087933 ⟨by decide,by decide,by decide,uDDP⟩)
theorem uCKp (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F665 z:=
 let d:Line53:=⟨95622417,84315658,-100000000,19416398,61747117,-81154035,-13874250,0,2990407,99990520,1918632,-10173546,-34729399,0,3429239,0,482133⟩
 _lB 1 d 2022163 1145732 (by decide +kernel) (pay d 2022163 1145732 ⟨by decide,by decide,by decide,uDEH⟩)
theorem uAxM (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F666 z:=
 let d:Line53:=⟨100000000,68924919,-100000000,20773763,59599984,-49510330,4618404,0,24847140,0,2265669,3457257,-53300919,13493999,3549753,811120,537975⟩
 _lC 1 d 2183737 (by decide +kernel) (pay d 2183737 ⟨by decide,by decide,by decide,uDDQ⟩)
theorem uCKq (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F667 z:=
 let d:Line53:=⟨100000000,79478420,-100000000,24675270,56209641,-35765325,-270422,0,14412435,0,2012600,31052107,-48445584,18310891,6368293,1673296,511507⟩
 _lB 1 d 408507 0 (by decide +kernel) (pay d 408507 0 ⟨by decide,by decide,by decide,uDFT⟩)
theorem uCKr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F668 z:=
 let d:Line53:=⟨100000000,79559802,-100000000,22164011,58725257,-34315948,-1524997,0,16098866,0,2010998,30804857,-47191154,18707223,6006468,4095662,127083⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDEB⟩)
theorem uCKs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F669 z:=
 let d:Line53:=⟨100000000,84553703,-100000000,26986859,54192963,-30622611,-5261576,0,12352561,0,1914179,-9489872,-43505221,10548622,5214489,3067352,438465⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDCr⟩)
theorem uCKt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F670 z:=
 let d:Line53:=⟨96064650,85561001,-100000000,25025867,56213915,-81219244,-15948623,0,3282438,91422519,1894739,-20081300,-32861697,0,3324608,16431,1094257⟩
 _lB 1 d 1641752 0 (by decide +kernel) (pay d 1641752 0 ⟨by decide,by decide,by decide,uDFL⟩)
theorem uCKu (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F671 z:=
 let d:Line53:=⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩)
theorem uCKv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F672 z:=
 let d:Line53:=⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩)
theorem uCKw (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F673 z:=
 let d:Line53:=⟨85737078,82376745,-100000000,16990421,64461035,-61030510,-13612817,0,100000000,100000000,2013109,-23740535,-35438766,0,3360333,0,1897772⟩
 _lB 1 d 48991 1192062 (by decide +kernel) (pay d 48991 1192062 ⟨by decide,by decide,by decide,uDED⟩)
theorem uAxN (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F674 z:=
 let d:Line53:=⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDC4⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
