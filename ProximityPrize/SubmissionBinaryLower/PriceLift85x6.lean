import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BinPack46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.BinPack43
import ProximityPrize.SubmissionBinaryLower.BinPack44
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableE6463
import ProximityPrize.SubmissionBinaryLower.Rates85StableF6463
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
private theorem _lC {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private theorem _lCX {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 E 0 0 false false=true) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):holds (coords z) r:=Lift85.lfCX hc h
private theorem _lCa {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCa hc ha h
private theorem _lCaz {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C cz:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 cz false true=true) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfCaz hc ha hz h
private theorem _l0a {z:Site74} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P 0 0 0 0 0 false true=true) (ha:z.x20=z.x8-z.x27) (h:0≤d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):holds (coords z) r:=Lift85.lf0a hc ha h
theorem uAxO (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F675 z:=
 let d:Line53:=⟨100000000,328975,-100000000,23843150,56367784,-79881959,-49398428,0,18786582,63899826,3828041,2917925,91303,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEY⟩⟩)
theorem uAxP (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F676 z:=
 let d:Line53:=⟨100000000,727431,-100000000,49072128,38876587,-87221284,-50200441,11687570,12803578,-15650869,619484,-16622066,794762,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEa⟩⟩)
theorem uCKx (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F677 z:=
 let d:Line53:=⟨100000000,97909256,-100000000,15409841,67921111,-83230531,-12498350,0,3676419,-100420,2441210,-24548141,-37093690,0,3739957,42668,164242⟩
 _lB 1 d 2632588 1296011 (by decide +kernel) (pay d 2632588 1296011 ⟨by decide,by decide,by decide,uDEG⟩)
theorem uCKy (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F678 z:=
 let d:Line53:=⟨100000000,772204,-100000000,48815459,39083261,-3076256,-50412337,12118163,13280072,-15814425,741762,-17413483,792560,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDs⟩⟩)
theorem uAxQ (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F679 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,43867111,43829952,-87643520,-9656401,7821091,25629361,0,0,-15537774,-39967011,100000000,2303099,0,2103032⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEj⟩)
theorem uAxR (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F680 z:=
 let d:Line53:=⟨96821898,100000000,-100000000,9894063,71550523,-81438261,2684769,0,22797583,-6324,2560360,100000000,-52494295,0,3624581,0,1269694⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEK⟩)
theorem uCKz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F681 z:=
 let d:Line53:=⟨100000000,94218796,-100000000,34825466,47039850,100000000,-8765326,0,11081194,-21603248,1734282,2368459,-41329069,6473618,4176767,3134746,44234⟩
 _lC 1 d 1045199 (by decide +kernel) (pay d 1045199 ⟨by decide,by decide,by decide,uDET⟩)
theorem uAxS (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F682 z:=
 let d:Line53:=⟨100000000,100000000,-92402743,19771647,64008631,-39302431,-3308854,0,20248920,0,1761683,100000000,-46842232,0,3259753,0,1131342⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDk⟩)
theorem uCK0 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F683 z:=
 let d:Line53:=⟨100000000,90242947,-100000000,17399041,66069361,-83442928,-13582396,0,2898957,97905504,2069021,-7975899,-36683710,0,3558242,0,1871117⟩
 _lB 1 d 172956 1171897 (by decide +kernel) (pay d 172956 1171897 ⟨by decide,by decide,by decide,uDEE⟩)
theorem uCK1 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F684 z:=
 let d:Line53:=⟨91478752,85832688,-100000000,25487503,55766433,81253936,-15968769,0,5213085,0,1889363,-23546379,-34327315,0,4053740,0,643325⟩
 _lB 1 d 2062217 0 (by decide +kernel) (pay d 2062217 0 ⟨by decide,by decide,by decide,uDFM⟩)
theorem uCK2 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F685 z:=
 let d:Line53:=⟨91180096,85847219,-100000000,25141289,56113404,81254693,-15912327,0,5327576,0,1889075,-23517493,-34422050,0,4052636,0,1110515⟩
 _lB 1 d 1349781 93636 (by decide +kernel) (pay d 1349781 93636 ⟨by decide,by decide,by decide,uDFK⟩)
theorem uCK3 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F686 z:=
 let d:Line53:=⟨100000000,1053745,-100000000,47521629,41791551,-88259436,-51424626,10795380,13889572,0,1006254,10093149,1053745,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE7⟩⟩)
theorem uCK4 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F687 z:=
 let d:Line53:=⟨100000000,89726325,-99807805,19725387,63917522,-83632500,-12786191,0,2338039,100000000,2120568,-10304318,-37674222,1281529,3618563,67535,1187193⟩
 _lB 1 d 2066508 3633 (by decide +kernel) (pay d 2066508 3633 ⟨by decide,by decide,by decide,uDD4⟩)
theorem uAxT (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F688 z:=
 let d:Line53:=⟨100000000,100000000,-11965247,-30099015,100000000,-21246892,-51345908,-23888315,33026611,-57935738,8747311,100000000,438731,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDr⟩⟩)
theorem uAxU (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F689 z:=
 let d:Line53:=⟨100000000,56422283,-100000000,10427584,73103301,-83445479,-20316797,0,7561144,100000000,2638520,3918726,-30662778,55230,1178023,2135534,2214268⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDC5⟩)
theorem uCK5 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F690 z:=
 let d:Line53:=⟨100000000,940887,-100000000,46873492,43318511,-89251116,-52185621,10669306,14558973,4283,1115206,-15493726,994106,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEy⟩⟩)
theorem uCK6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F691 z:=
 let d:Line53:=⟨100000000,70595673,-100000000,28144209,58212566,-86258691,857758,0,26010856,99901917,1764473,5544329,-52504358,46882157,3392826,0,643060⟩
 _lC 1 d 2258743 (by decide +kernel) (pay d 2258743 ⟨by decide,by decide,by decide,uDCx⟩)
theorem uCK7 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 16 d C E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23):F692 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,59826835,34060638,-93240710,-32438219,0,8334538,-100000000,0,100000000,-19773371,4821541,0,5404744,713424⟩
 _lCX 1 d 0 41557628 (by decide +kernel) (pay d 0 41557628 ⟨by decide,by decide,by decide,uDCg⟩)
theorem uAxV (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F693 z:=
 let d:Line53:=⟨100000000,97795011,-100000000,23365714,63104974,-86432641,-5891179,0,19244042,100000000,2111588,9864715,-46463300,0,3597474,0,1088137⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFD⟩)
theorem uCK8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F694 z:=
 let d:Line53:=⟨100000000,78100609,-100000000,43324651,56725751,-100000000,-34775958,6390534,4137479,-2196634,0,100000000,-18861262,47252,0,3067740,1123518⟩
 _lCa 1 d 0 (by decide +kernel) ha (pay d 0 ⟨by decide,by decide,by decide,uBCx⟩)
theorem uCK9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F695 z:=
 let d:Line53:=⟨100000000,78100609,-100000000,43324651,56725751,-100000000,-34775958,6390534,4137479,-2196634,0,100000000,-18861262,47252,0,3067740,1123518⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBCx⟩)
theorem uAf1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F696 z:=
 let d:Line53:=⟨100000000,72658500,-100000000,-105967,86169519,16967194,-15003073,0,7119007,-605,3561537,5260687,-38727699,0,2241687,1981598,2680559⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDc⟩)
theorem uCLA (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F697 z:=
 let d:Line53:=⟨100000000,90730590,-100000000,25546116,63203893,-39688365,3514697,-103867,20666319,-1272012,2524583,38731524,-57428132,18437222,7867227,2352644,584872⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDCq⟩)
theorem uCLB (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F698 z:=
 let d:Line53:=⟨100000000,99081695,-100000000,41641131,57746666,19698483,-38660386,-9543140,4645670,-100000000,0,100000000,-15491084,0,265701,1924801,1267643⟩
 _lCaz 1 d 0 19086280 (by decide +kernel) ha hz (pay d 0 ⟨by decide,by decide,by decide,uDFj⟩)
theorem uAxW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F699 z:=
 let d:Line53:=⟨100000000,99233472,-100000000,36408618,55093186,-53625075,-8718261,0,10038460,100000000,2299583,3226136,-46175750,7155198,3655144,5365919,0⟩
 _lC 1 d 1069690 (by decide +kernel) (pay d 1069690 ⟨by decide,by decide,by decide,uDFZ⟩)
theorem uAxX (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F700 z:=
 let d:Line53:=⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSk⟩⟩)
theorem uCLC (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F701 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,42168475,52176347,-80965429,-55762485,-937234,17271038,-100000000,1826165,100000000,97286,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEv⟩⟩)
theorem uCLD (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F702 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,27377887,64749047,-92033402,0,0,12735142,74417580,3247585,4752563,-56034388,8753537,4647593,6156069,1311820⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDDp⟩)
theorem uAxY (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F703 z:=
 let d:Line53:=⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd1⟩⟩)
theorem uAxZ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F704 z:=
 let d:Line53:=⟨100000000,100000000,100000000,58157888,41934507,-100000000,-22133791,0,6651175,100000000,0,192489,-33966214,5589338,2971767,4047233,0⟩
 _lC 1 d 754891 (by decide +kernel) (pay d 754891 ⟨by decide,by decide,by decide,uDDT⟩)
theorem uAxa (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F705 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,26435829,65109716,100000000,-23311793,0,8798055,-8454455,2089896,3076866,-33402536,0,2989289,0,3588223⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDFX⟩)
theorem uAxb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F706 z:=
 let d:Line53:=⟨100000000,0,-81058518,-6489831,100000000,-93241166,-6624332,0,2887819,-14030036,4587092,6642687,-51779427,100000000,5254313,0,1159518⟩
 _lC 1 d 3590635 (by decide +kernel) (pay d 3590635 ⟨by decide,by decide,by decide,uDE0⟩)
theorem uAxc (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F707 z:=
 let d:Line53:=⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNm⟩)
theorem uAxd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F708 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,-5929603,100000000,-93767334,-6081134,0,2823281,-100000000,4626890,100000000,-52757801,100000000,5273260,0,1019040⟩
 _lC 1 d 3856345 (by decide +kernel) (pay d 3856345 ⟨by decide,by decide,by decide,uDEz⟩)
theorem uAxe (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F709 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,5308927,91573639,-96749671,5242480,0,100000000,-67666656,3675540,5339371,-64707610,0,4567803,0,1616282⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEn⟩)
theorem uCLE (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F710 z:=
 let d:Line53:=⟨100000000,100000000,-72373264,39957391,59998472,-99751835,-59838580,3029310,19869080,-100000000,2121017,-3004697,204029,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEw⟩⟩)
theorem uAf2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F711 z:=
 let d:Line53:=⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩
 _lC 1 d 2677451 (by decide +kernel) (pay d 2677451 ⟨by decide,by decide,by decide,uDCw⟩)
theorem uCLF (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F712 z:=
 let d:Line53:=⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnr⟩⟩)
theorem uCLG (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F713 z:=
 let d:Line53:=⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnq⟩⟩)
theorem uAxf (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F714 z:=
 let d:Line53:=⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNj⟩)
theorem uATr (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F715 z:=
 let d:Line53:=⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChc⟩)
theorem uATs (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F716 z:=
 let d:Line53:=⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChb⟩)
theorem uCLH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F717 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDa⟩)
theorem uAxg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F718 z:=
 let d:Line53:=⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDd4⟩)
theorem uCLI (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F719 z:=
 let d:Line53:=⟨100000000,127177,-96594031,68186906,69671590,-100000000,-31558739,2280249,11597744,-100000000,0,100000000,-39714580,0,4246629,126681,936842⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDP⟩)
theorem uCLJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F720 z:=
 let d:Line53:=⟨100000000,127177,-96594031,68186906,69671590,-100000000,-31558739,2280249,11597744,-100000000,0,100000000,-39714580,0,4246629,126681,936842⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDP⟩)
theorem uCLK (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F721 z:=
 let d:Line53:=⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd0⟩⟩)
theorem uCLL (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F722 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,17268007,100000000,-32254546,14953491,0,54600985,-77262213,4368835,65677747,-87583625,0,11852426,4783159,687862⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDEA⟩)
theorem uCLM (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F723 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩
 _lB 1 d 1571394 0 (by decide +kernel) (pay d 1571394 0 ⟨by decide,by decide,by decide,uDCd⟩)
theorem uAxh (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F724 z:=
 let d:Line53:=⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQm⟩)
theorem uCLN (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F725 z:=
 let d:Line53:=⟨100000000,8313961,-89807558,74300491,64097917,-100000000,-25283811,6068198,31535995,-336,0,100000000,-50725563,18389357,3065555,55933,2935216⟩
 _l0a 1 d (by decide +kernel) ha (pay d ⟨by decide,by decide,by decide,uBDL⟩)
theorem uCLO (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F726 z:=
 let d:Line53:=⟨100000000,8313961,-89807558,74300491,64097917,-100000000,-25283811,6068198,31535995,-336,0,100000000,-50725563,18389357,3065555,55933,2935216⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBDL⟩)
theorem uAf3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F727 z:=
 let d:Line53:=⟨100000000,113446,-100000000,75149413,63038728,15470677,-24737141,0,22480372,-58671245,0,100000000,-52220003,12809969,4318379,0,702771⟩
 _lC 1 d 2021549 (by decide +kernel) (pay d 2021549 ⟨by decide,by decide,by decide,uDEF⟩)
theorem uwx (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F728 z:=
 let d:Line53:=⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSe⟩)
theorem uCLP (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F729 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,29343717,100000000,-20980801,11769031,0,55157819,-27738823,3719741,100000000,-91085278,0,12451885,4451227,740310⟩
 _lB 1 d 0 0 (by decide +kernel) (pay d 0 0 ⟨by decide,by decide,by decide,uDEC⟩)
end ProximityPrize.SubmissionBinaryLower.uga.Frame
