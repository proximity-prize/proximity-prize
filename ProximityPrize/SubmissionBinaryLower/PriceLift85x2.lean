import ProximityPrize.SubmissionBinaryLower.BinPack46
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
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _l0 {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0 hc h
private theorem _lB {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0≤d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
private theorem _l0az {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0az hc ha hz h
private theorem _lCaz {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCaz hc ha hz h
private theorem _lXa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 E 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):holds (coords z) r:=Lift85.lfXa hc ha h
theorem uCIk (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F456 z:=
 let d:Line53:=⟨100000000,62094167,-100000000,45795518,39079658,-84761384,-16298649,0,6356848,-5498372,0,100000000,-28601835,5384580,1940443,1683161,638099⟩
 _lC 2 d 783638 (by decide +kernel) (pay d 783638 ⟨by decide,by decide,by decide,uDDZ⟩)
theorem uAwT (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F457 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,19579712,58823709,-38576477,-24422255,0,7352799,0,1425517,100000000,-22188473,0,108432,2997045,1418393⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDb⟩)
theorem uAfe (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F458 z:=
 let d:Line53:=⟨100000000,58156551,-100000000,7809884,68345888,-49755537,2974408,0,21654295,-1,2609226,3928601,-49676022,0,3381673,0,1218676⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDl⟩)
theorem uCIl (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F459 z:=
 let d:Line53:=⟨90249074,82105056,-95804925,19675076,58163586,-77835350,-14899985,0,3368318,100000000,1812613,-18481751,-31840321,0,2986327,0,666658⟩
 _lB 2 d 1672202 972922 (by decide +kernel) (pay d 1672202 972922 ⟨by decide,by decide,by decide,uDCi⟩)
theorem uAwU (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F460 z:=
 let d:Line53:=⟨100000000,22155040,-49574790,11240806,27269310,-38446794,-280739,0,100000000,100000000,1344810,2011020,-23134504,3724912,1917347,2630826,535628⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEP⟩)
theorem uAwV (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F461 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,3536076,71984647,-75436423,3493926,0,21573300,100000000,3321598,4650237,-50557610,0,3483605,174180,1245505⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFm⟩)
theorem uAff (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F462 z:=
 let d:Line53:=⟨100000000,92878313,-100000000,15762912,63777387,100000000,-16649770,0,5504806,-79540299,2373896,3520520,-31733609,9847383,1828959,1444399,3372603⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDC2⟩)
theorem uAfg (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F463 z:=
 let d:Line53:=⟨75226451,72100982,-100000000,44219726,46915135,-75528543,-27881255,0,1964740,-15606319,0,100000000,-20739263,0,1112071,1250640,2285185⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFW⟩)
theorem uCIm (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F464 z:=
 let d:Line53:=⟨100000000,0,-100000000,49167612,38239121,2530997,-50092072,13630357,12607075,-51042941,740316,-19853607,1188782,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDO⟩⟩)
theorem uATo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F465 z:=
 let d:Line53:=⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩
 _lC 1 d 157589 (by decide +kernel) (pay d 157589 ⟨by decide,by decide,by decide,uB7u⟩)
theorem uAwW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F466 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,20388320,63097618,-83465763,-16032849,0,2068809,-1970623,1569807,100000000,-33241781,0,3286557,0,1684620⟩
 _lC 2 d 853305 (by decide +kernel) (pay d 853305 ⟨by decide,by decide,by decide,uDDx⟩)
theorem uAwX (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F467 z:=
 let d:Line53:=⟨34078148,51390662,-34746608,8977641,31956161,-40874249,-9784514,0,100000000,100000000,1114969,100000000,-14984285,413453,610685,1219784,1509659⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEr⟩)
theorem uCIn (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F468 z:=
 let d:Line53:=⟨100000000,55441781,-87441830,19787537,23947554,-43720915,-15875362,4313252,100000000,100000000,0,100000000,-9034958,0,67129,1285750,559642⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDC⟩)
theorem uCIo (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F469 z:=
 let d:Line53:=⟨100000000,55441781,-87441830,19787537,23947554,-43720915,-15875362,4313252,100000000,100000000,0,100000000,-9034958,0,67129,1285750,559642⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDC⟩)
theorem uCIp (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F470 z:=
 let d:Line53:=⟨100000000,93265201,-100000000,49486812,37560828,-84859058,-50413707,11574580,13829515,100000000,0,100000000,99481,0,0,0,0⟩
 _l0a 2 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBC0⟩⟩)
theorem uCIq (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F471 z:=
 let d:Line53:=⟨100000000,93265201,-100000000,49486812,37560828,-84859058,-50413707,11574580,13829515,100000000,0,100000000,99481,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBC0⟩⟩)
theorem uAwY (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F472 z:=
 let d:Line53:=⟨100000000,87465163,-100000000,33581856,52013523,-85548359,-51101197,2355609,16476313,-18,2110486,-1799831,149829,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDM⟩⟩)
theorem uAfh (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F473 z:=
 let d:Line53:=⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDK⟩⟩)
theorem uAwZ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F474 z:=
 let d:Line53:=⟨100000000,91803283,-100000000,23254928,59867554,82281789,-6897549,-420346,16757321,0,1961617,3660517,-44687403,0,4189634,0,954162⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFC⟩)
theorem uCIr (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F475 z:=
 let d:Line53:=⟨100000000,57695968,-90911266,20084534,25428766,-45509455,-12367858,4488623,100000000,100000000,0,100000000,-13559669,3032,1346607,11546,908134⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uDD8⟩)
theorem uCIs (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F476 z:=
 let d:Line53:=⟨100000000,4697416,-91443938,22213619,23545688,-45104283,-16024688,7547871,3071100,100000000,0,100000000,-10193917,16429,461695,326843,1261917⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDX⟩)
theorem uCIt (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F477 z:=
 let d:Line53:=⟨100000000,4697416,-91443938,22213619,23545688,-45104283,-16024688,7547871,3071100,100000000,0,100000000,-10193917,16429,461695,326843,1261917⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDX⟩)
theorem uCIu (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F478 z:=
 let d:Line53:=⟨100000000,59180678,-92752444,23004024,23680485,-46647515,-15121788,4604130,100000000,100000000,0,100000000,-11495079,100000000,500669,961614,1103984⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDES⟩)
theorem uCIv (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F479 z:=
 let d:Line53:=⟨100000000,50694371,-100000000,10257534,39762095,70301269,-18761143,-10160449,2097337,-100000000,0,100000000,-8117670,0,1150435,5313,136296⟩
 _l0az 1 d 20320898 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,uDDg⟩)
theorem uCIw (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F480 z:=
 let d:Line53:=⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDQ⟩)
theorem uAfi (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F481 z:=
 let d:Line53:=⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDQ⟩)
theorem uAfj (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F482 z:=
 let d:Line53:=⟨100000000,808701,-100000000,-11973302,100000000,-61008879,-12782004,51312436,12170354,-960,10774954,-89789658,-42038779,404351,2234383,4654300,3998426⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFY⟩)
theorem uCIx (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F483 z:=
 let d:Line53:=⟨100000000,21846,-100000000,23853532,26168314,-49956308,-9141669,8301160,8146985,-16667858,0,100000000,-18528310,0,1291168,0,467301⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC1⟩)
theorem uCIy (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F484 z:=
 let d:Line53:=⟨100000000,21846,-100000000,23853532,26168314,-49956308,-9141669,8301160,8146985,-16667858,0,100000000,-18528310,0,1291168,0,467301⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC1⟩)
theorem uCIz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F485 z:=
 let d:Line53:=⟨62978071,105541,-100000000,21792847,28312694,-16166069,-14669782,0,882466,0,382066,472129,-13065934,103892,1687570,0,807280⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDFO⟩)
theorem uCI0 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F486 z:=
 let d:Line53:=⟨100000000,45051453,-100000000,23872828,26488182,34361528,-18415374,-4151829,2302113,-81120034,0,100000000,-9351081,698868,170655,1565982,544314⟩
 _lCaz 1 d 0 8303658 (by decide +kernel) ha hz (pay d 0 ⟨by decide,by decide,by decide,uDC8⟩)
theorem uCI1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F487 z:=
 let d:Line53:=⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBDJ⟩)
theorem uCI2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F488 z:=
 let d:Line53:=⟨100000000,464837,-100000000,22950753,27165456,-50000000,-14818469,58105,786710,-30857720,0,100000000,-13114496,100000000,1443969,0,935304⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBDJ⟩)
theorem uCI3 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F489 z:=
 let d:Line53:=⟨100000000,65149749,-100000000,23336015,26681877,-49803192,-7934164,1566094,7362618,-5420266,0,100000000,-20020703,0,2047866,11021,400341⟩
 _lXa 1 d 7765851 (by decide +kernel) ha (pay d 7765851 (by decide) (by decide) (by decide) uDFb)
theorem uCI4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F490 z:=
 let d:Line53:=⟨100000000,155621,-100000000,27344753,22810868,-46887587,-10096735,10600369,3639274,-18660645,0,100000000,-17926739,100000000,1747633,1022301,365622⟩
 _lCa 1 d 353081 (by decide +kernel) ha (pay d 353081 ⟨by decide,by decide,by decide,uBDK⟩)
theorem uCI5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F491 z:=
 let d:Line53:=⟨100000000,155621,-100000000,27344753,22810868,-46887587,-10096735,10600369,3639274,-18660645,0,100000000,-17926739,100000000,1747633,1022301,365622⟩
 _lC 1 d 353081 (by decide +kernel) (pay d 353081 ⟨by decide,by decide,by decide,uBDK⟩)
theorem uCI6 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F492 z:=
 let d:Line53:=⟨94498754,2633691,-100000000,27272493,22859191,-50000000,-7128005,100000000,13976890,-42423676,0,100000000,-20974010,9794378,1135576,21497,1128099⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDE4⟩)
theorem uAwa (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F493 z:=
 let d:Line53:=⟨100000000,85231226,-100000000,14503278,79140419,-93609635,1790674,0,24585123,-28057121,2856521,22527988,-58045554,0,4185489,0,1401116⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDY⟩)
theorem uCI7 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .a 32 d E → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23) (ha:z.x20=z.x8-z.x27):F494 z:=
 let d:Line53:=⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩
 _lXa 1 d 48697136 (by decide +kernel) ha (pay d 48697136 (by decide) (by decide) (by decide) uDFV)
theorem uCI8 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F495 z:=
 let d:Line53:=⟨100000000,53857816,-100000000,30540275,19734766,-19119861,-28428803,-2019476,6686945,-13,0,100000000,275042,0,0,0,0⟩
 _l0az 1 d 4038952 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEt⟩⟩)
theorem uAwb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F496 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,22156000,27868332,-50000000,-13922255,0,844992,-100000000,0,100000000,-14255028,0,1393978,15444,994378⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDEV⟩)
theorem uCI9 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F497 z:=
 let d:Line53:=⟨100000000,20891,-100000000,23906523,26114367,-49958218,-9571593,9836095,8057002,68468899,0,100000000,-18624176,0,1298960,0,468502⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC3⟩)
theorem uCJA (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F498 z:=
 let d:Line53:=⟨100000000,20891,-100000000,23906523,26114367,-49958218,-9571593,9836095,8057002,68468899,0,100000000,-18624176,0,1298960,0,468502⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC3⟩)
theorem uAfk (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F499 z:=
 let d:Line53:=⟨100000000,66947749,-100000000,24931691,25090412,-50000000,-16360983,0,2268370,-100000000,0,100000000,-11865791,0,476440,988766,1187725⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEb⟩)
theorem uAwc (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F500 z:=
 let d:Line53:=⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEM⟩)
theorem uCJB (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F501 z:=
 let d:Line53:=⟨100000000,50634902,-100000000,29973764,20293133,-8642174,-28504101,-1601569,9136082,0,0,100000000,266896,0,0,0,0⟩
 _l0az 1 d 3203138 (by decide +kernel) ha hz (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDu⟩⟩)
theorem uCJC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F502 z:=
 let d:Line53:=⟨100000000,63746741,-100000000,22264995,27740021,-7025547,-14790704,-331,1415468,-13088291,0,100000000,-13485812,0,1141498,5999,221779⟩
 _lCaz 1 d 1158492 662 (by decide +kernel) ha hz (pay d 1158492 ⟨by decide,by decide,by decide,uDDA⟩)
theorem uCJD (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F503 z:=
 let d:Line53:=⟨100000000,27894,-100000000,23870035,26157858,-49944212,-10132178,7713320,7758138,99944212,0,100000000,-18151166,0,1305234,0,458902⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uDDf⟩)
theorem uAwd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F504 z:=
 let d:Line53:=⟨100000000,9970,-100000000,22685518,27324452,-9839482,-17832317,0,3093512,-7370702,0,100000000,-10467176,9822,72632,1249836,723477⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDd⟩)
theorem uCJE (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F505 z:=
 let d:Line53:=⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC5⟩)
theorem uCJF (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F506 z:=
 let d:Line53:=⟨100000000,5036247,-100000000,23131731,26875538,-16481833,-8752543,8254097,8596936,0,0,100000000,-19576508,0,1306230,0,485655⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC5⟩)
theorem uCJG (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F507 z:=
 let d:Line53:=⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩
 _lCa 1 d 661304 (by decide +kernel) ha (pay d 661304 ⟨by decide,by decide,by decide,uBDF⟩)
theorem uCJH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F508 z:=
 let d:Line53:=⟨87518942,23762955,-100000000,27346407,22664565,-15482064,-8025200,112046,6996470,0,0,100000000,-20311952,4033656,1562843,462421,324261⟩
 _lC 1 d 661304 (by decide +kernel) (pay d 661304 ⟨by decide,by decide,by decide,uBDF⟩)
theorem uCJI (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F509 z:=
 let d:Line53:=⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBC8⟩)
theorem uCJJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F510 z:=
 let d:Line53:=⟨100000000,65493842,-100000000,22886218,27117752,-50000000,-8710245,1985,8497642,0,0,100000000,-19629336,0,1324647,37792,477883⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBC8⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
