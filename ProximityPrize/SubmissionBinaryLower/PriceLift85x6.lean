import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.PriceMix74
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
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionEightB64
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaXPlus67
import ProximityPrize.SubmissionBinaryLower.Rates85H16PassF167
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableE6463
import ProximityPrize.SubmissionBinaryLower.Rates85StableF6463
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
private theorem _lB {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C E:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C E 0 0 0 true false=true) (h:0<=d.total P z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):holds (coords z) r:=Lift85.lfB hc h
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uAxO (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F675 z:=le_refl (0:ℚ)
theorem uAxP (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):F676 z:=le_refl (0:ℚ)
theorem uCKx (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F677 z:=
 let d:Line53:=⟨100000000,97909256,-100000000,15409841,67921111,-83230531,-12498350,0,3676419,-100420,2441210,-24548141,-37093690,0,3739957,42668,164242⟩
 _lB 1 d 2632588 1296011 (by decide +kernel) (pay d 2632588 1296011 ⟨by decide,by decide,by decide,uDEG⟩)
theorem uCKy (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F678 z:=le_refl (0:ℚ)
theorem uAxQ (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):F679 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,43867111,43829952,-87643520,-9656401,7821091,25629361,0,0,-15537774,-39967011,100000000,2303099,0,2103032⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDEj⟩)
theorem uAxR (z:wb9) (pay:∀ (d:Line53),ub6 .f 512 d -> 0<=T0 512 z d):F680 z:=le_refl (0:ℚ)
theorem uCKz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):F681 z:=le_refl (0:ℚ)
theorem uAxS (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):F682 z:=le_refl (0:ℚ)
theorem uCK0 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F683 z:=le_refl (0:ℚ)
theorem uCK1 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F684 z:=le_refl (0:ℚ)
theorem uCK2 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F685 z:=le_refl (0:ℚ)
theorem uCK3 (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F686 z:=le_refl (0:ℚ)
theorem uCK4 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F687 z:=
 let d:Line53:=⟨100000000,89726325,-99807805,19725387,63917522,-83632500,-12786191,0,2338039,100000000,2120568,-10304318,-37674222,1281529,3618563,67535,1187193⟩
 _lB 1 d 2066508 3633 (by decide +kernel) (pay d 2066508 3633 ⟨by decide,by decide,by decide,uDD4⟩)
theorem uAxT (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):F688 z:=
 let d:Line53:=⟨100000000,100000000,-11965247,-30099015,100000000,-21246892,-51345908,-23888315,33026611,-57935738,8747311,100000000,438731,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDr⟩⟩)
theorem uAxU (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F689 z:=
 let d:Line53:=⟨100000000,56422283,-100000000,10427584,73103301,-83445479,-20316797,0,7561144,100000000,2638520,3918726,-30662778,55230,1178023,2135534,2214268⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDC5⟩)
theorem uCK5 (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F690 z:=le_refl (0:ℚ)
theorem uCK6 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F691 z:=le_refl (0:ℚ)
theorem uCK7 (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 16 d C E -> 0<=T0 16 z d+C*z.mix+E*z.x23):F692 z:=le_refl (0:ℚ)
theorem uAxV (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F693 z:=le_refl (0:ℚ)
theorem uCK8 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F694 z:=le_refl (0:ℚ)
theorem uCK9 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F695 z:=
 let d:Line53:=⟨100000000,78100609,-100000000,43324651,56725751,-100000000,-34775958,6390534,4137479,-2196634,0,100000000,-18861262,47252,0,3067740,1123518⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBCx⟩)
theorem uAf1 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=T0 256 z d+C*z.mix):F696 z:=
 let d:Line53:=⟨100000000,72658500,-100000000,-105967,86169519,16967194,-15003073,0,7119007,-605,3561537,5260687,-38727699,0,2241687,1981598,2680559⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDc⟩)
theorem uCLA (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F697 z:=le_refl (0:ℚ)
theorem uCLB (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F698 z:=le_refl (0:ℚ)
theorem uAxW (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):F699 z:=le_refl (0:ℚ)
theorem uAxX (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):VXa z:=
 let d:Line53:=⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSk⟩⟩)
theorem uCLC (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F701 z:=le_refl (0:ℚ)
theorem uCLD (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F702 z:=le_refl (0:ℚ)
theorem uAxY (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):VKq z:=
 let d:Line53:=⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd1⟩⟩)
theorem uAxZ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):F704 z:=le_refl (0:ℚ)
theorem uAxa (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):F705 z:=le_refl (0:ℚ)
theorem uAxb (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=T0 2048 z d+C*z.mix):F706 z:=le_refl (0:ℚ)
theorem uAxc (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F707 z:=
 let d:Line53:=⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNm⟩)
theorem uAxd (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=T0 2048 z d+C*z.mix):F708 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,-5929603,100000000,-93767334,-6081134,0,2823281,-100000000,4626890,100000000,-52757801,100000000,5273260,0,1019040⟩
 _lC 1 d 3856345 (by decide +kernel) (pay d 3856345 ⟨by decide,by decide,by decide,uDEz⟩)
theorem uAxe (z:wb9) (pay:∀ (d:Line53),ub6 .f 1024 d -> 0<=T0 1024 z d):F709 z:=le_refl (0:ℚ)
theorem uCLE (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F710 z:=le_refl (0:ℚ)
theorem uAf2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):F711 z:=
 let d:Line53:=⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩
 _lC 1 d 2677451 (by decide +kernel) (pay d 2677451 ⟨by decide,by decide,by decide,uDCw⟩)
theorem uCLF (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F712 z:=
 let d:Line53:=⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnr⟩⟩)
theorem uCLG (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F713 z:=
 let d:Line53:=⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnq⟩⟩)
theorem quM (z:wb9) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):zHG z:=
 let d:Line53:=⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDNj⟩)
theorem VEs (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):Fd5 z:=
 let d:Line53:=⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChc⟩)
theorem XaB (z:wb9) (pay:∀ (d:Line53),ub6 .p 16 d -> 0<=T0 16 z d):Vb7 z:=
 let d:Line53:=⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uChb⟩)
theorem uCLH (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F717 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uDDa⟩)
theorem Xop (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):jsV z:=
 let d:Line53:=⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDd4⟩)
theorem uCLI (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F719 z:=le_refl (0:ℚ)
theorem uCLJ (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F720 z:=le_refl (0:ℚ)
theorem uCLK (z:wb9) (pay:∀ (d:Line53),ub6 .even 128 d -> 0<=T0 128 z d):F721 z:=
 let d:Line53:=⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd0⟩⟩)
theorem uCLL (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F722 z:=le_refl (0:ℚ)
theorem uCLM (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F723 z:=
 let d:Line53:=⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩
 _lB 1 d 1571394 0 (by decide +kernel) (pay d 1571394 0 ⟨by decide,by decide,by decide,uDCd⟩)
theorem uAxh (z:wb9) (pay:∀ (d:Line53),ub6 .a 256 d -> 0<=T0 256 z d):F724 z:=
 let d:Line53:=⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQm⟩)
theorem uCLN (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F725 z:=le_refl (0:ℚ)
theorem uCLO (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):F726 z:=le_refl (0:ℚ)
theorem uAf3 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):xh4 z:=
 let d:Line53:=⟨100000000,113446,-100000000,75149413,63038728,15470677,-24737141,0,22480372,-58671245,0,100000000,-52220003,12809969,4318379,0,702771⟩
 _lC 1 d 2021549 (by decide +kernel) (pay d 2021549 ⟨by decide,by decide,by decide,uDEF⟩)
theorem uwx (z:wb9) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):qp1 z:=
 let d:Line53:=⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSe⟩)
theorem uCLP (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F729 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qaE:MixRules62 .aux 32 ⟨20707640,14649461,-19130832,4942318,10514764,-15456942,-2383341,0,1052272,26030202,395858,3128617,-7140478,637363,650033,122534,286606⟩ 106226:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hX
  have I:=h.q.hr
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.limit
  have N:=h.pay.pos
  have Q:=h.cz
  have d:=h.q.hi
  have l:=h.q.he.2
  have YE:=h.so
  have YF:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,x,R,kz,YJ,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,G,n,m⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩:=cost
  obtain ⟨YB,S,g,s⟩|⟨YB,S,g,s,YD⟩:=uqn (mix) F (by decide);obtain f|⟨f,YI⟩:=h.cash67;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact yk 8 f P;obtain O|⟨O,YA⟩:=h.neg hz;obtain YH|YH:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YG|YG:=step53 i (0);exact Zhi 16 YE F R x n s N m Q G B j K h.b0 A un;obtain YC|YC:=step53 k (-1);exact Zhi 22 n s N m Q G B YF YE YB uk I o YG A YC;exact Zhi 24 n s N m Q G j f B o J K F O YC YG
  obtain YG|YG:=step53 i (0);obtain YC|YC:=step53 e (0);exact Zpi 22 n s N m Q G j f B YE F M K h.b0 YH ya O YC;obtain YK|YK:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhi 23 n s N m Q G j f B F R re o YC K h.b0;exact Zpi 21 n s N m Q G j f B F R o A M YK ya K h.b0;obtain YC|YC:=step53 k (-1);exact Zhi 22 n s N m Q G B YF YE YB uk I o YG A YC;exact Zhi 24 n s N m Q G j f B o J K F O YC YG;exact Zhi 20 YJ F x n s N m Q G B j K O d A un;exact Zio 27 W U F R n s N m Q G j f B o l K d
  exact Zio 27 W U F R n s N m Q G j f B o l K d;exact Zio 27 W U F R n s N m Q G j f B o l K d;exact ZaT 1 W V U F R o K N n s m B Q G j f A;exact Zio 25 YE W V U F R K o n s m Q G j f B A;exact Zhi 15 YE F R x ue n s N m Q G B K d un f;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact Zhi 21 C F R x ue n YD N m G s B K d un P;obtain O|O:=step53 i (0);exact Zhi 27 h.q.hK F R x n YD N m G s B j K h.b0 A un
  obtain YH|YH:=step53 k (-1);exact Zhi 25 n YD N m G s B YF YE YB uk I o O A YH;exact Zhi 26 n YD N m G s j P B o J F I K YH O;exact ZaT 0 W U F R n YD N m G s j P B o l K d;exact ZaT 0 W U F R n YD N m G s j P B o l K d;exact ZaT 0 W U F R n YD N m G s j P B o l K d;exact ZaT 2 W V U F R o K N n YD m B G s j P A;exact Zio 26 YE W V U F R K o n YD m G s j P B A;exact Zpi 23 n YD N m j x G s B F R M f ya o l K d;obtain ⟨YB,S⟩|⟨YB,S,g⟩:=uhz (mix) F (by decide);obtain f|⟨f,YI⟩|f:=h.noGPay
  obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact ZaT 11 S E U N G D Q av B x F R I K o C A;exact Zio 17 F f YE U M E S N G D Q j P B o J A;obtain O|O|O|O|⟨O,YA⟩|O|O|O:=h.ucM;exact yk 8 P O;exact gk 0 U O;exact Zio 24 o V K R E S G D Q j P B F W A O I;exact ZaT 17 E S O M F R I G D Q j P B K o C A;exact ZaT 16 E S YA G D Q j P B F R C M I K J A;exact ZaT 15 E S O G D Q j P B F W R I C K J A;exact ZaT 5 O E S G D Q B M j P F R C I K J A
  exact ZaT 7 O E S G D Q M B j P F R C I K J A;exact Zio 23 o f V F R x re M K E S G B D Q j un;exact ZaT 23 E S V G D Q j P B F W R I K o C A;obtain O|O|O|⟨O,YA⟩|O|O|O:=h.zero67;exact yk 8 P O;exact gk 0 U O;exact ZaT 22 E S O M F R I G D Q j P B K J C A;exact ZaT 19 E S YA G D Q j P B F R C M I K J A;exact Zjf 1 V O E S G D Q B j P F R C I K J A;exact ZaT 6 O E S G D Q B M j P F R C I K J A;exact ZaT 8 O E S G D Q M B j P F R C I K J A;obtain O|O|O|⟨O,YA⟩|O|O|O:=h.zero67;exact yk 8 P O;exact gk 0 U O
  exact ZaT 21 E S O M F R I G D Q j P B K o C A;exact ZaT 19 E S YA G D Q j P B F R C M I K J A;exact Zjf 2 V O E S G D Q B j P F R C I K J A;exact ZaT 6 O E S G D Q B M j P F R C I K J A;exact ZaT 8 O E S G D Q M B j P F R C I K J A;exact ZaT 11 S E YI N G D Q av B x F R I K o C A;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact ZaT 27 az U f av x F R E S G B D Q K o C A;exact Zio 19 F f U K M o x I E S C G D Q B j un;obtain O|O|O|O|⟨O,YA⟩|O|O|O:=h.ucM;exact yk 8 P O
  exact gk 0 U O;exact Zio 24 o V K R E S G D Q j P B F W A O I;exact ZaT 18 E S O M F R I G D Q j P B K J C A;exact ZaT 16 E S YA G D Q j P B F R C M I K J A;exact ZaT 15 E S O G D Q j P B F W R I C K J A;exact ZaT 5 O E S G D Q B M j P F R C I K J A;exact ZaT 7 O E S G D Q M B j P F R C I K J A;obtain O|O|O|O|⟨O,YA⟩|O|O|O:=h.ucM;exact yk 8 P O;exact gk 0 U O;exact ZaT 24 E S V G D Q B F R K ue x re j O I un;exact ZaT 18 E S O M F R I G D Q j P B K J C A;exact ZaT 4 O YA M F R o K E S G D Q B j P C I
  exact Zjf 3 V O E S G D Q j P B F K R o C A I;exact ZaT 5 O E S G D Q B M j P F R C I K J A;exact ZaT 7 O E S G D Q M B j P F R C I K J A;exact ZaT 23 E S V G D Q j P B F W R I K o C A;obtain O|O|O|⟨O,YA⟩|O|O|O:=h.zero67;exact yk 8 P O;exact gk 0 U O;exact ZaT 22 E S O M F R I G D Q j P B K J C A;exact ZaT 20 E S YA G D Q j P B M F R I K o C A;exact Zjf 1 V O E S G D Q B j P F R C I K J A;exact ZaT 6 O E S G D Q B M j P F R C I K J A;exact ZaT 8 O E S G D Q M B j P F R C I K J A
  obtain O|O|O|⟨O,YA⟩|O|O|O:=h.zero67;exact yk 8 P O;exact gk 0 U O;exact ZaT 21 E S O M F R I G D Q j P B K o C A;exact ZaT 20 E S YA G D Q j P B M F R I K o C A;exact Zjf 2 V O E S G D Q B j P F R C I K J A;exact ZaT 6 O E S G D Q B M j P F R C I K J A;exact ZaT 8 O E S G D Q M B j P F R C I K J A;obtain f|⟨f,YI⟩|f:=h.noGPay;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact ZaT 10 g E U N G D av S B x F R I K o C A;exact Zio 16 F f YE U M E g N G D S j P B o J A
  exact ZaT 14 E g V M F R I G D S j P B K o C A;exact Zio 22 o f V F R x re M K E g G B D S j un;exact ZaT 13 E g V G D S j P B F W R I K o C A;exact Zio 20 f V F E g G D S B j P K M o J A I;exact Zio 21 f V F R M x o J K E g G B D S j un;exact ZaT 10 g E YI N G D av S B x F R I K o C A;obtain ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩:=h.ucJ;exact ZaT 26 az U f av x F R E g G B D S K o C A;exact Zio 18 F f U K M o x I E g C G D S B j un;exact ZaT 14 E g V M F R I G D S j P B K o C A
  exact ZaT 3 ue o V F R x re M K E g G D S B j un;exact ZaT 13 E g V G D S j P B F W R I K o C A;exact Zjf 4 re f V F R M x o K E g G D S B j un;exact Zjf 5 re f V F R M x o K g E G D S B j un
  obtain ⟨YB,S⟩:=ugc (mix) F (by decide);obtain f|⟨f,YI⟩|f:=h.noGPay;exact ZaT 25 az f F R E S N G D Q B j um K C J A;exact ZaT 9 S E YI h.pay.floor G D Q B av x F R I K C J A;exact ZaT 12 E S f F R I G D C Q B av j YF K J A
  obtain ⟨YB,S⟩:=ugT (mix) F (by decide);exact Zjf 0 rb h.pay.floor az F R x C E S G D Q B K um J A;obtain ⟨YB,S,g⟩|⟨YB,S,g⟩|⟨YB,S⟩:=uqo (mix) F (by decide);obtain f|f:=ubS h.q.hp (by decide) (3);exact Zai 3 A F YJ o f;exact Zhi 19 uv G YB j uk kz o f S g N D Q B K d;exact Zhi 17 YE G j uk F YJ E g D N S B o l K d;exact Zhi 18 YE G j uk YB YJ E S D Q N B o l K d
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 m o hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,V,g,f,uk,ur,ue,x,d,ay,W,rb⟩:=h.basics
  have A:=h.pay.pos
  have C:=h.q.hL
  have D:=h.q.hi
  have E:=h.q.he.1
  have I:=h.q.hX
  have K:=h.cz
  have M:=h.bi
  have P:=h.so
  have R:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,U⟩|⟨B,F,U⟩|⟨B,F⟩:=cost
  obtain ⟨S,N⟩|⟨S,N,O⟩:=ulh (ucN mix hp) B (by decide);obtain J|J:=hf;obtain Q|⟨Q,YA⟩:=h.cash67;obtain n|n:=ubV hb0 (by decide) (-11);exact Zon 3 I N h.pay.floor F n f C K V M J h.q.hK o g l W h.q.he.2 m;exact Zon 4 I N F h.pay.floor A M J h.q.hK o h.q.he.2 f C K W V g l m;exact Zon 10 YA F f P o I N A C K W Q M uk l J D m;exact Zri 21 B F P J I N A C K M f V l W D x d m E;obtain J|J:=hf;exact Zpn 5 S F P I O C K A W V g o E M J D m;exact Zri 22 B F P J I O A C K M f V l W D x d m E
  obtain ⟨S,N,O⟩:=uet (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zpn 0 B P I O F C K A W V g o E M J D m;obtain Q|Q:=h.far1 m more B;obtain n|n:=ubS h.q.hp (by decide) (17);exact Zri 18 O Q F C K A P B J n h.q.he.2 h.b0 W f R x d h.q.hv.1 m;obtain j|⟨j,s⟩|⟨j,s⟩|⟨j,s⟩:=h.bucket m;exact Znb 14 B P J f V O Q A F C K h.q.hc M j o n E D;exact Zri 1 B P J O Q A F C K f V R M s D x d j E;exact Zri 2 B P J O Q A F C K f V R M W D x d j E;exact Zri 3 B P J O Q A V f o F C K s M D x d j E
  exact Zri 4 B P J I O A V f o F C K W M D x d Q E;obtain ⟨S,N,O⟩|⟨S,N⟩:=umh (ucN mix hp) B (by decide);obtain J|J:=hf;exact Zpn 6 B U P I O K A N W V g o E M J D m;exact Zri 5 S U P J I O A K N M f V l W D x d m E;exact Zon 5 I N h.pay.floor f U W S gr hw her o g l C K R M D
  obtain ⟨S,N⟩:=uqh (ucN mix hp) B (by decide);exact Zon 6 I N h.pay.floor f W B gr hw her U C K V g o h.q.hv.2 M D
  obtain ⟨S,N⟩:=uqi (ucN mix hp) B (by decide);exact Zon 7 I N h.pay.floor f W B gr hw her F C K V g o h.q.hv.2 M D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev S P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,g,Q,s,W,l,n,ue,m,f,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.q.hc
  have F:=h.so
  have I:=h.cz
  have K:=h.bi
  have O:=h.pay.pole.1
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;obtain N|N:=ubS h.q.hp (by decide) (16);exact Zih 0 hX wx3 wx1 I A Q W hL D F hs hk E N h.q.he.2 wx0 d m f S;exact Zri 10 hk F E W Q wx3 hX wx0 A wx1 I hL D K J P N B C
  exact Znb 17 hk F hX wx3 wx1 I A hL D Q s P B K E wx0 C S;obtain E|E:=nu;exact Zih 2 E hk F wx2 wx7 A wx3 I wx1 D K W Q o wx0 C m f S B;exact Znb 18 hk F wx2 wx7 wx3 I A wx1 D Q s P B K E wx0 C S;obtain E|E:=nu;exact Zih 3 E hk F wx2 wx7 A Q W P wx3 D I wx1 K wx0 C m f S B;obtain N|⟨N,YB⟩:=h.cash67;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain j|j:=step53 k (4);exact Zon 2 wx2 wx7 A wx3 I wx1 Q N D F hk E P h.q.he.2 wx0 d j S
  exact Znb 19 hk F wx2 wx7 wx3 I A wx1 D P B Q N K E wx0 C S;exact Znb 19 hk F wx2 wx7 wx3 I A wx1 D P B Q N K E wx0 C S;exact Znb 20 hk F wx2 wx7 wx3 I A wx1 D P B K E wx0 N C g S;obtain E|E:=nu;exact Zri 11 hk xmu lmu E F wx5 wx2 I A D W rv J K n C O B o;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain U|⟨U,YA⟩:=uca nuq;exact Zrh 27 hk F wx1 wx5 wx2 I A Q W N ay wx0 D P B K E U C J;exact Zpn 4 hk F wx1 wx5 wx2 I A wx0 D P B K O n C J o
  exact Zri 20 wx1 wx5 P F hk A l Q n wx2 I wx0 D K h.limit N f J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-128+2*U67<=yW:=Zaf 14 y2 ur67;obtain V|V:=nu;exact Zih 1 hs V F w71 y71 lmu hL hX A I x W d K C O m f J B;obtain E|⟨E,YC⟩:=uca nuq;exact Znb 22 hk F xmu w71 y71 I A lmu x V E J Q s P B K C;exact Znb 21 hk F xmu w71 y71 I A E P B x V J K O n C o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have D:=h.pay.pos
  have E:=h.q.he.1
  have F:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have P:=h.q.hi
  have Q:=h.bi
  have V:=h.so
  have f:=h.q.he.2
  have m:=high.w2
  have n:=h.q.hv.2
  have YA:=h.b0
  have YI:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨C,N,R,YK⟩|⟨C,N,R⟩|⟨C,N,R⟩|⟨C,N⟩|⟨C,N,R,YK⟩|⟨C,N,R⟩|⟨C,N,R,_⟩|⟨C,N⟩:=one
  obtain ⟨YG,x,j,YO⟩:=wcn (extra) C (by decide);exact Zaa 6 B YI C A V n hw YA hg
  obtain ⟨YG,x,j⟩:=wco (extra) C (by decide);exact Zaa 13 B YI C A V n hw YA hg
  obtain ⟨YG,x,j⟩:=uqj (extra) C (by decide);exact Zri 12 A g V C hw K j R O D N F av YA J yn ya hg B
  obtain ⟨YG,x⟩:=uqk (extra) C (by decide);obtain S|⟨S,s⟩:=h.cash67;obtain U|U:=ubS h.q.hp (by decide) (13);exact Zah 13 f C V YA A U n YI B hg;obtain W|W:=ubS h.q.hp (by decide) (14);exact Znb 26 la V C A W K x D N M O F YA ut av B hg un;exact Zpn 1 C V K x N M O D F ut S Q g I W E P;exact Zri 6 C V A K x D N F M O av B Q yn ya S P hg E
  obtain ⟨YG,x,j,YO⟩:=uql (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (12);exact Zri 15 R YO YK O D N F V C A S f YA av J yn ya B hg;exact Znb 15 C V A av ut YO R D YK O N F Q I g S E P
  obtain ⟨YG,x,j⟩:=uqm (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (11);obtain U|U:=ubS h.q.hp (by decide) (10);exact Zah 22 f C V YA A U n YI B hg;obtain W|⟨W,YC⟩:=h.cash67;obtain o|o:=step53 i (0);obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YM|YM:=step53 e (0);exact Zan 11 B la C A YI YA hg S o YM;obtain YQ|⟨YQ,YV,Ys,YU,Yo,Yn⟩:=h.vCases;exact Zri 16 N j D R M O ut W F C A l ay Q YA I U YM YQ;exact Zal 1 f C YU A S YV hg;exact ZaH 21 f C V YA A S l ya o B hg
  obtain ⟨l,YN⟩|l|⟨l,YN,YR,YW⟩|⟨l,YN,YR,YW⟩:=h.ueM high;exact yk 8 W l;exact Zon 0 N j D R M O ut W F C Q A l U g B I o;exact Zon 1 N j D R M O ut W F V C A S g B o hg YN;exact Zay 17 f C S V YR A YA B hg;obtain o|⟨o,Yg,Yf,Yd,Yx⟩:=h.uCases;obtain l|l:=ubS h.modT (by decide) (0);exact Zac 2 W l o;exact Zri 14 la V C A S N j D R M O F YA l o B yn ya hg;exact Zay 16 f C V YA A S n Yf B hg;obtain U|⟨U,YF⟩:=h.cash67;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zri 17 N j D R M O ut U F C Q A W ay g S E I P;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zpn 2 C V N j R M O D F ut U Q g I S E P;exact Zri 7 C V A N j D R M O F Q g ut U P o ya hg E;obtain W|⟨W,YC,YJ,YE,YS⟩:=h.uCases;exact Zpn 3 C V N j R M O D F Q U g I S W E P;exact Znb 16 C V A N j D R M O F Q U P hg YJ E uv B
  obtain ⟨YG,x,j,_⟩:=uiO (extra) C (by decide);obtain ⟨S,s⟩|⟨S,s,YH,YD⟩|⟨S,s,YH,YD⟩|⟨S,s,YH,YD,Yj⟩|⟨S,s,YH,YD,Yj⟩:=h.ubv high;exact Zon 11 m s h.pay.floor av C A lm K j R F O N Q g E B I;obtain ⟨U,YF⟩|U|⟨U,YF,YT,YL⟩|⟨U,YF,YT,YL⟩:=h.ueM high;exact yk 8 S U;obtain W|W:=step53 p (53);obtain o|o:=ubS h.q.hp (by decide) (10);exact ZbP 4 f YD o C s A W n B I;exact Zan 7 B n YD W g C A o U I;obtain o|o:=ubS h.q.hp (by decide) (10);exact Zon 8 K j R O N W F C Q m lm o f ut S hg B YI
  exact Znb 27 s YD C A o g K j R O N ut S F U Q P I;exact Znb 23 A s YL C YH g K j R O N F ut S Q YF P I;exact Znb 24 A s YL C YH g K j R O N F ut S Q YF P I;obtain U|⟨U,YF,YT,YL,Yq,Yl⟩:=h.vCases;exact Zri 19 K YD C A lm yn ya j R O N F Q s f ut S I U;exact Zag 9 f YH m P YF U;exact Zon 9 s YD C A lm K j R O N F ut S Q g E B I;exact Zon 9 s YD C A lm K j R O N F ut S Q g E B I
  obtain ⟨YG,x⟩:=ued (extra) C (by decide);obtain ⟨S,s⟩|S:=se I C;simp only at s;obtain U|U:=step53 p (365);obtain ⟨W,YC⟩|⟨W,YC,YJ,YE⟩|⟨W,YC,YJ,YE⟩|⟨W,YC,YJ,YE,YS⟩|⟨W,YC,YJ,YE,YS⟩:=h.ubv high;exact ZmV 0 m YC h.pay.floor av C Q g lm A K x s M O yn ya F E I;exact Znb 25 A YE C YC m K x s M O F Q g ut W E B I;exact Zon 12 m YC YE lm C high.w5 g K x s M O F ut W Q P I;exact Zam 19 B lm U YE A C high.w5 g n I;exact Zam 19 B lm U YE A C high.w5 g n I;exact Zon 13 m C A lm av g K x s U M O F J un Q I P
  exact Zri 26 m h.pay.floor av S Q g lm A K x N M O yn ya F E J I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain d|⟨d,YP⟩|d:=hb2 I;exact Zri 23 d V A K y2 D y M O YB av B Q J yn ya P I E;exact Zri 8 d V A K y2 D y O YB YP av B Q J yn ya P I E;exact Zon 14 m d av A lm K y2 y M O D YB J g I E Q P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain d|⟨d,YP,Ym⟩|d:=hb3 I;exact Zri 24 d V A K y2 D y M O cm av B Q J yn ya P I E;exact Zri 9 d V y2 Ym D y O YP cm lm I Q J av yn ya g E P;exact Zri 27 m h.pay.floor av d Q g lm A K y2 y M O yn ya cm E J I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain d|d:=ubV hb0 (by decide) (1744);exact Zri 13 V av m A lm cm K y2 y M O D YB yn ya Q P J E;exact Zri 25 d cm V A lm K y2 y M O D av yn ya g E Q J P
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDg (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):qHr z:=by
 have h:=pay ⟨20707640,14649461,-19130832,4942318,10514764,-15456942,-2383341,0,1052272,26030202,395858,3128617,-7140478,637363,650033,122534,286606⟩ (106226) ⟨by decide,by decide,by decide,qaE⟩
 dsimp only [qHr,holds,coords,qHQ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qb7:JRulesB72 .e .psi 256 ⟨2205553556,2205553556,-2292907242,463169412,1275536269,-1738705541,-328571808,0,4000000010,4000000010,31612829,473482199,-705392538,4000000002,66214330,0,35870966⟩ 5245448 21555985:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.hv.1
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.he.1
  have K:=h.limit
  have Q:=h.pay.pos
  have S:=h.pay.pole.1
  have W:=h.q.hr
  have l:=h.q.he.2
  have YC:=h.q.hv.2
  have YE:=h.so
  have YF:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,R,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  obtain ⟨D,G,YN,j⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩:=cost
  ·have U:0<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,N,YH,s⟩|⟨YD,N,YH,s,YM⟩:=uqn (mix) D (by decide)
   ·obtain P|P:=ubS h.q.hp (by decide) (10)
    ·obtain O|⟨O,f⟩:=h.neg hz
     ·obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain ⟨m,YA⟩|⟨m,YA⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩:=h.ucJ
       ·exact Zry 20 h.q.hs V D R re s Q U G j E m A C B I
       ·exact Zry 19 YF YE D R V s Q U G j n A C E x B I
       ·exact ZkR 27 R D m n ez YG YA s Q U G j M ay A B C I
       ·exact ZkR 27 R D m n ez YG YA s Q U G j M ay A B C I
       ·exact ZkR 27 R D m n ez YG YA s Q U G j M ay A B C I
       ·exact ZkR 25 ez m YG n YI R D YA s U G j M ay A C B I
       ·exact ZkR 26 ez m YG n YI R D YA s U G j A M ay C B I
      ·exact ZrX 2 K M ya D R V s Q U G j S A x C E B I
     ·exact Zry 18 YL D V ue s Q U G j S A O C x B I
    ·obtain ⟨O,f⟩|⟨O,f⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩:=h.ucJ
     ·exact Zec 19 D f az YE Q s j U ez P l G A E YF um B I
     ·exact Zec 18 D h.pay.floor f YE s U j G P ez uv n x C YF A B I
     ·exact Zec 17 D h.pay.floor az YE s U j G P ez C YF n uv x A B I
     ·exact Zec 22 D o f YE s U j G YF n P ez uv x A C B I
     ·exact Zec 17 D h.pay.floor az YE s U j G P ez C YF n uv x A B I
     ·exact Zec 20 D o h.pay.floor YE s U j G YF P ez uv n x A C B I
     ·exact Zec 21 D o h.pay.floor YE s j U G P ez C YF n uv x A B I
   ·exact Zry 21 uk D R V YM Q U G j S A x C E B s
  ·have U:-512<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,N⟩|⟨YD,N,YH⟩:=uhz (mix) D (by decide)
   ·obtain ⟨P,d⟩|⟨P,d⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩:=h.ucJ
    ·exact Zew 13 re d h.pay.floor az V D R hz.hw N U G F YC A E B I
    ·exact Zec 23 D rb d N U G F n K V ez uv x C A B I
    ·exact Zew 22 P n N g U F G D R J K C W A E B I
    ·obtain O|O|O|⟨O,f⟩|O|O|O:=h.zero67
     ·exact yk 8 P O
     ·exact gk 0 d O
     ·exact Zew 21 P n N O U F G K D R C W A J E B I
     ·exact Zew 8 N f U F G K D R V J C n A E x B I
     ·exact Zew 12 g O N U F G D R C n A V J E x B I
     ·exact Zew 1 O N U G F K D R C V J n A E x B I
     ·exact Zew 18 P n O D R J N U G F K E C W A B I
    ·exact ZrX 0 yn ya g YK D R ue re N U F G E n x A B I
    ·obtain O|⟨O,f,YB,o,YP,YO⟩:=h.vCases
     ·obtain M|M|M|⟨M,YJ⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 d M
      ·exact Zew 21 P n N M U F G K D R C W A J E B I
      ·exact Zew 20 P n N YJ U F G D R O K re C W A B I
      ·exact Zew 23 P g M n N U G F D R J E C W A B I
      ·exact Zew 17 P n M N U G F D R O K re C W A B I
      ·exact Zew 18 P n M D R J N U G F K E C W A B I
     ·obtain M|⟨M,YJ⟩|M:=h.noGPay
      ·exact Zap 6 J M D YK f YB YC O
      ·exact yk 8 P M
      ·obtain m|m|m|⟨m,YA⟩|m|m|m:=h.zero67
       ·exact yk 8 P m
       ·exact gk 0 d m
       ·exact Zec 27 m g D N U F G S A V J C f B I O x
       ·exact Zec 26 YA g D N U F G S A V J C f B I O x
       ·exact Zec 25 m g D N U F G S A V J C f B I O x
       ·exact Zew 2 m g D N U F G S A V J C f B I O x
       ·exact Zew 4 m g D N G U F S A V J f C B I x O
    ·obtain O|⟨O,f⟩:=h.neg hz
     ·obtain M|M|M|⟨M,YJ⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 d M
      ·exact Zew 21 P n N M U F G K D R C W A J E B I
      ·exact Zew 8 N YJ U F G K D R V J C n A E x B I
      ·exact Zew 11 g M N U G F D R C A V J n E x B I
      ·exact Zew 1 M N U G F K D R C V J n A E x B I
      ·exact Zew 18 P n M D R J N U G F K E C W A B I
     ·obtain M|M|M|⟨M,YJ⟩|M|M|M:=h.zero67
      ·exact yk 8 P M
      ·exact gk 0 d M
      ·exact Zew 9 N M U F G K V J n D A W C O B I x
      ·exact Zew 7 N YJ U F G V E K D W n A C O B I x
      ·exact ZrX 1 N M U F G V J D W n yn ya A C O B I x
      ·exact Zew 0 M N U G F V E K D W n A C O x B I
      ·exact Zew 3 M N U G F K V ue D W n A C O x B I
   ·exact Zry 22 hz.hw rb D R V n um YH U G F A YC E B N
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,N⟩:=ugc (mix) D (by decide)
   obtain P|⟨P,d⟩|P:=h.noGPay
   ·exact Zae 14 J D P az YE hz.hw YF YC E
   ·exact Zew 14 re d h.pay.floor az V D R hz.hw N U G F YC A E B I
   ·obtain ⟨O,f⟩|⟨O,f⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩:=h.ucJ
    ·exact Zew 15 re f P az V D R hz.hw N G U F YC A E B I
    ·exact Zec 24 D P f N U K V ez l G F n A C x B I
    ·exact Zew 19 O n N o U F G D R J K C W A E B I
    ·exact Zew 6 N o U F G K D R V l n A C E x B I
    ·exact Zew 16 hz.hw O o YB D R re n N U F G E C A B I
    ·exact Zew 10 P o D K V ez l N U F G n A C x B I
    ·exact Zew 5 N o U F G D R K V ez l n A C x B I
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,N⟩:=ugT (mix) D (by decide)
   exact Zry 17 R rb D hz.hw V ez n um N U G F E A B I
  ·have U:-1024<=yJ:=by clear*-jet D h;have:=h.cz;omega
   obtain ⟨YD,N,YH⟩|⟨YD,N,YH⟩|⟨YD,N⟩:=uqo (mix) D (by decide)
   ·obtain P|P:=ubS h.q.hp (by decide) (31)
    ·exact Zai 0 E D YL ez P
    ·exact Zry 15 YE uk n G YD kz ez P YH U YF Q F A C B I
   ·exact Zry 16 YE uk n G D YL YH Q U F YF ez l A C B N
   ·exact Zry 14 YE uk n N G YD YL Q U F YF ez l A C B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R W hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,n,uv,f,uk,ur,ue,d,g,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hi
  have N:=h.cz
  have Q:=h.q.hv.1
  have m:=h.b0
  have s:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,S⟩|⟨C,F,S⟩|⟨C,F⟩:=cost
  obtain ⟨P,M⟩|⟨P,M,O⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZiA 27 M F h.pay.floor D f W E U I uk h.q.hK B A K J N V R;exact Zrz 22 C M F s K D U I f Q m B d g A J E N V R;obtain K|K:=hf;exact ZrA 7 l P F s n O D U I m A W E K J N V R;exact Zrz 21 C F s K O D U I f Q m B d g A J E N V R
  obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZrA 6 l C s n O D U I F m A W E K J N V R;obtain x|x:=h.far1 R more C;obtain j|j:=ubS h.q.hp (by decide) (140);exact Zrz 7 C s W K j O U D F I f B A m Q d g N V R;obtain o|o:=step53 k (115);exact Zjp 2 f C K n s j W O D U I F A m N V R o Q;exact Zjp 9 O U D F I f K C j W E B A o J N V R;exact Zrz 6 C s K O D U I f Q F m B d g A J E N V x;obtain ⟨P,M,O⟩|⟨P,M⟩:=umh (ucN mix hp) C (by decide)
  exact ZrA 8 l C S ef n O D U M m A W E gr J N V R;exact Zjp 8 M h.pay.floor f W E U I n B S P A hw gr J N V R
  obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide);exact Zjp 7 M h.pay.floor f W E U I n B S C A hw gr J N V R
  obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide);exact Zjp 6 M h.pay.floor f W E U I n B F C A hw gr J N V R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,o,f,uv,n,x,s,ue,j,W,ay,d,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have K:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;specialize eqn3 J;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain I|I:=nu;exact Zru 11 hs P I wx3 B O n g hL wx1 Q wx0 E j W A F U C K N;exact Zjp 11 o f wx3 B P hs O hL wx1 Q A S C I wx0 F U K N;obtain I|I:=nu;exact Zru 12 hs P I wx7 B O n g wx1 wx3 Q wx0 E j W A F U C K N
  exact Zjp 12 o f wx7 B P hs O wx1 wx3 Q A S C I wx0 F U K N;obtain I|I:=nu;exact Zru 13 hs P I wx7 B O n g wx1 wx3 Q wx0 E j W A F U C K N;exact Zjp 13 o f wx7 B P hs O wx1 wx3 Q A S C I wx0 F U K N;obtain I|I:=nu;exact Zru 14 wx5 O B wx2 lmu I P hs J Q j W E s l A S C F K N;obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrA 5 wx5 B h.q.hs hs O wx0 wx2 S C E s A h.q.hr J K F N;exact Zrz 23 x f wx5 B P hs O wx0 wx2 Q A S C h.limit m W J F K N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have O:=rest3 (by omega);norm_num[urn,eSpec] at O;obtain V|V:=nu;exact Zru 10 n V P hs f w71 y71 lmu hL O B Q S A j W F C N d J;exact Zjp 0 P w71 lmu y71 hs V rv B O Q x f E A F C N d J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.he.1
  have I:=h.q.hi
  have J:=h.pay.pos
  have K:=h.q.hv.1
  have N:=h.cz
  have O:=h.q.hL
  have V:=high.w2
  have j:=h.pay.pole.1
  have o:=h.b0
  have d:=h.so
  have YF:=h.q.he.2
  have YK:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,YG⟩|⟨M,YG⟩|⟨M,YG⟩:=h.bucket hg
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,eSpec] at jm
   obtain ⟨C,P,R,YB⟩|⟨C,P,R⟩|⟨C,P,R⟩|⟨C,P⟩|⟨C,P,R,YB⟩|⟨C,P,R⟩|⟨C,P,R,_⟩|⟨C,P⟩:=one
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m,YI⟩:=wcn (extra) C (by decide)
    exact Zaa 9 K YK C B d h.q.hv.2 hw o hg
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m⟩:=wco (extra) C (by decide)
    exact Zaa 16 K YK C B d h.q.hv.2 hw o hg
   ·have f:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m⟩:=uqj (extra) C (by decide)
    exact Zrz 11 B l d C hw m f J R P av j A yn ya o hg D N K
   ·have f:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n⟩:=uqk (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (115)
    ·obtain F|F:=step53 i (0)
     ·obtain U|U:=step53 e (0)
      ·exact Zan 3 K d C o B YK F hg S U
      ·exact Zjp 4 av la C B n J f O P S g h.bi j A hg o D N U
     ·exact Zrz 16 av C g d B n f J P O A o yn ya hg l K F D N
    ·obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zrz 19 av g n J f O P C A B F ay D l S E N M I
     ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
      ·obtain x|x:=step53 k (141)
       ·exact ZaH 2 K d C l B S o U ay M x
       ·exact Zrz 15 av C g B S l n J f O P hg F ya A x D N I
      ·obtain x|⟨x,YH,YM,YJ,YR,YQ⟩:=h.vCases
       ·exact Zrz 24 um C g d B n f J P O x A I o U ya hg E D N
       ·exact Zac 6 ya U YH
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m,YI⟩:=uql (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (102)
    ·obtain F|F:=step53 i (0)
     ·exact ZiA 21 C la B S YI J f P YB j A av D K o N un F hg
     ·exact Zrz 18 av C g d B YI f J YB P A o yn ya hg l K F D N
    ·obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Zrz 20 av g YI J f P YB C A B F ay D l S E N M I
     ·exact Zrz 17 av C g d B YI f J YB P l A o F ya hg I E D N
   ·have f:0<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m⟩:=uqm (extra) C (by decide)
    obtain S|S:=ubS h.q.hp (by decide) (89)
    ·obtain F|F:=step53 i (0)
     ·exact Zar 7 YF C la B S YK o K hg F
     ·obtain U|U:=ubS h.q.hp (by decide) (88)
      ·exact Zah 24 YF C d o B U h.q.hv.2 YK K hg
      ·exact Zjp 3 av C B d g m J f O R o A M U D l K N F
    ·obtain ⟨F,Q⟩|F|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩:=h.ueM high
     ·exact ZiA 22 C d av B m f J R O M o F A l S I E D N
     ·obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zjp 5 av g m J f O R C A B F D l S E N M I
      ·exact Zac 4 ya U F
     ·obtain U|U:=ubS h.q.hp (by decide) (90)
      ·exact Zjp 1 l F g d C B U m J f O R A o K Q D N hg
      ·obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
       ·exact Zrz 27 F g m J f O R C A B x ay D l U E N M I
       ·exact ZrA 4 C F d g m J f O R o A M l U D E I N
     ·exact ZiA 24 B F g h.pay.floor s C d m f O R I A D o N YF K hg
   ·have f:-512<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n,m,_⟩:=uiO (extra) C (by decide)
    obtain S|⟨S,YA,Yf,YW,YP,YO⟩:=h.vCases
    ·obtain ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩:=h.ubv high
     ·exact Zjp 14 V Q h.pay.floor av C B lm m R f P l A S M D E N
     ·obtain U|U:=ubS h.q.hp (by decide) (85)
      ·obtain x|x:=step53 i (0)
       ·exact Zrz 13 B F g W C s U m f P R A D K N hg yn ya x
       ·exact Zjp 17 F Q g W C B V m f R P A l M x D K N
      ·obtain ⟨x,YH⟩|x|⟨x,YH,YM,YJ⟩|⟨x,YH,YM,YJ⟩:=h.ueM high
       ·exact yk 8 F x
       ·obtain YC|YC:=step53 p (839)
        ·exact Zjp 24 F W g C l B U m f P R A D N YC x K M
        ·exact Zjp 20 F g m f YC P R C A B x D I N M S U E
       ·obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
        ·exact Zac 13 ay YC YH
        ·obtain YL|YL:=step53 p (829)
         ·exact Zjp 19 F Q YJ g C B U l m f P R YL A S D N M
         ·exact Zrz 12 B F g C Q m f R YL P M A E YC ya I S D N
       ·exact ZiA 26 B F YM g YJ C Q U m f R P A M D I N S
     ·exact Zrz 26 F g m f W R P C B lm yn ya A Q I M S D N
     ·exact Zjp 21 F Q g W C B lm m f P R l S A D E N M
     ·exact Zjp 21 F Q g W C B lm m f P R l S A D E N M
    ·obtain ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩:=h.ubv high
     ·exact yk 8 YP F
     ·exact ZiA 23 B W C V m f R P YA j A YO l I M D N S
     ·exact Zag 9 YF s V I YA S
     ·exact Zad 0 l V Q YA S
     ·exact Zad 0 l V Q YA S
   ·have f:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨YE,n⟩:=ued (extra) C (by decide)
    obtain ⟨S,YA⟩|S:=se M C
    ·simp only at YA
     obtain ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩:=h.ubv high
     ·exact Zjp 15 V Q h.pay.floor av C B lm n YA f O A l I E M D N
     ·obtain U|U:=ubS h.q.hp (by decide) (85)
      ·exact Zrz 14 l F g W C V B U n f O YA M yn ya A D N K
      ·exact ZiA 25 B F g W C Q n f O YA A U l E D I N M
     ·obtain U|⟨U,YN,YV,YU,YT,YS⟩:=h.vCases
      ·exact Zrz 25 F g n f W YA O C B lm yn ya A Q I M U D N
      ·exact Zag 9 YF s V I YN U
     ·exact Zjp 22 F Q g W C B lm n f O l I YA A D E N M
     ·exact Zjp 22 F Q g W C B lm n f O l I YA A D E N M
    ·obtain ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩:=h.ubv high
     ·exact Zjp 16 V Q h.pay.floor av S B lm n P f O A l I E M D N
     ·exact Zjp 18 F Q g W S B V n f P O I A K E M D N
     ·exact Zjp 10 high.w5 F Q g W lm S V l n f P O A I M D N
     ·exact Zjp 23 F Q g W S B lm n f O l I P A D E N M
     ·exact Zjp 23 F Q g W S B lm n f O l I P A D E N M
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zrz 8 B d V y2 f J y O av yn ya o j A I K E N YG M
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zrz 9 B d V y2 f J y O av yn ya o j A I K E N cm M
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zrz 10 B d V y2 M f J y O av yn ya o j A I K E N YG
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qa6 (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jr4 z:=by
 have h:=pay ⟨2205553556,2205553556,-2292907242,463169412,1275536269,-1738705541,-328571808,0,4000000010,4000000010,31612829,473482199,-705392538,4000000002,66214330,0,35870966⟩ (5245448) (21555985) ⟨by decide,by decide,by decide,qb7⟩
 dsimp only [jr4,holds,coords,qQ8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (86223940:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zYb:MixRules62 .aux 256 ⟨31849779,26426918,-32445239,7316285,18961386,-26277532,1177681,0,12614462,26486553,640403,4172759,-17106478,4606872,1066927,66544,184975⟩ 731631:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.hX
  have G:=h.q.hv.2
  have I:=h.bi
  have J:=h.cz
  have M:=h.pay.pos
  have N:=h.q.he.1
  have O:=h.q.hr
  have U:=h.limit
  have n:=h.q.hi
  have YA:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,V,R,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,m,j⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨d,P,l,x⟩|⟨d,P,l,x,YF⟩:=uqn (mix) B (by decide);obtain W|⟨W,YE⟩:=h.cash67;obtain ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩:=h.ucJ;exact yk 8 W Q;obtain K|K:=step53 k (-1);exact Zsk 0 m j M x C h.so J B s W A O g kz K D;obtain YD|YD:=step53 i (0);exact Zlp 24 K B R V m j M x C s J A D I h.b0 un;exact Zlp 27 m j M x B C g G I J s W K A O YD;exact Ziw 25 B S o R V g m j M x C I J s W A n;exact Ziw 25 B S o R V g m j M x C I J s W A n
  exact Ziw 25 B S o R V g m j M x C I J s W A n;obtain K|K:=ubS h.q.hp (by decide) (0);exact Zab 21 YA o K B S;exact Zks 4 m j f I S B R n x K N C uv s W J A;exact Ziw 27 o f S B R m j x I g D C YA J s W A;exact Zlp 25 h.so B R V ue m j M x C W I J A n un;exact Zlp 26 h.so B R V ue m j M YF C h.pay.pole.1 I x A n un;obtain ⟨d,P⟩|⟨d,P,l⟩:=uhz (mix) B (by decide);obtain W|⟨W,YE⟩|W:=h.noGPay;exact Zae 9 N B W az h.so hz.hw h.b0 G D;exact Zks 0 R YE h.pay.floor az I B V g hz.hw F C P E re O J A
  obtain ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩:=h.ucJ;exact Zks 1 R S W az I V B g hz.hw F C E re P O J A;exact Ziw 26 B W S F C E P I U g V YA D J s A un;exact Zks 10 F C f B R N P E U I G O J s Q A D;exact Zks 14 W f B F C P E U V YA I n J s D A un;exact Zks 9 F C f P E I B o R g D re O J s Q A;obtain K|K|K|⟨K,YC⟩|K|K|K:=h.zero67;exact yk 8 Q K;exact gk 0 S K;exact Zks 8 F C K P E U I B R G O J s Q A N D;exact Zks 6 F C YC P E B R V s Q U I G D J A O
  exact Zks 15 f K F C I B R G V P E N J s Q A O;exact Zks 5 F K C E P U I B R G V D J s Q O A;exact Zks 3 K F U I B R g V C E P N J s Q A O;obtain K|K|K|⟨K,YC⟩|K|K|K:=h.zero67;exact yk 8 Q K;exact gk 0 S K;exact Zks 8 F C K P E U I B R G O J s Q A N D;exact Zks 7 F C YC U I B R g V N P E s Q J A O;exact Zks 16 f K F C P E B R N I G D J s Q A O;exact Zks 5 F K C E P U I B R G V D J s Q O A;exact Zks 2 K F C E U B R V P I G D J s Q A O;exact Zks 13 F rb h.pay.floor az C E B R V N l I um P A G D
  obtain ⟨d,P⟩:=ugc (mix) B (by decide);exact Zks 12 F rb h.pay.floor az C E B R V N P I J um A G D
  obtain ⟨d,P⟩:=ugT (mix) B (by decide);exact Zks 11 F rb h.pay.floor az C E B R V N P I J um A G D;obtain ⟨d,P,l⟩|⟨d,P,l⟩|⟨d,P⟩:=uqo (mix) B (by decide);exact Zsk 1 kz C s B YB uk uv g P M E l I J A n;exact Zsk 2 kz C s B YB uk uv g F M E l I P A n;exact Zsk 3 kz C s d YB uk uv g F M E P I J A n
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R V hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,j,U,W,g,l,ue,m,n,ay,Q,rb⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hX
  have E:=h.pay.pole.1
  have F:=h.q.hL
  have I:=h.pay.pos
  have O:=h.cz
  have S:=h.q.hv.2
  have f:=h.bi
  have o:=h.so
  have x:=h.q.hv.1
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩:=cost
  obtain ⟨M,J⟩|⟨M,J,N⟩:=ulh (ucN mix hp) A (by decide);obtain K|K:=hf;exact Zta 23 lf B h.pay.floor D W j g U V J F f K S C O Q R;exact Zqu 10 A B o K D d W x I F h.b0 J O E m n C Q R;obtain K|K:=hf;exact Zpn 9 M B o D V f K C I F N O E U s Q R;exact Zqu 11 A B o K D d W x I F h.b0 N O E m n C Q R
  obtain ⟨M,J,N⟩:=uet (ucN mix hp) A (by decide);obtain K|K:=hf;exact Zpn 7 A o D V B f K C I F N O E U s Q R;exact Zqu 2 A o K D d W x B I F h.b0 N O E m n C Q R;obtain ⟨M,J,N⟩|⟨M,J⟩:=umh (ucN mix hp) A (by decide);exact Zpn 11 A P o D I J N f O j U V her gr Q R C;exact Zia 7 D P h.pay.floor W J F j M Q gr U hw her V S f O C
  obtain ⟨M,J⟩:=uqh (ucN mix hp) A (by decide);exact Zia 5 D P h.pay.floor W J F j A Q gr U hw her V S f O C
  obtain ⟨M,J⟩:=uqi (ucN mix hp) A (by decide);exact Zia 4 D B h.pay.floor W J F j A Q gr U hw her V S f O C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O f hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,g,W,V,j,x,m,l,S,U,ay,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hi
  have I:=h.q.hc
  have J:=h.cz
  have K:=h.bi
  have Q:=h.so
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step O
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;exact Zqr 2 hs Q C hX D j d wx1 A hL wx3 K J B wx0 E S U O I;exact Zta 19 Q hk hX f wx1 K C E A hL wx3 J B V n wx0 I O;obtain C|C:=nu;exact Zqr 3 hs Q C wx2 D j d wx3 A wx1 wx7 K J B wx0 E S U O I
  exact Zta 20 Q hk wx2 f wx3 K C E A wx1 wx7 J B V n wx0 I O;obtain C|C:=nu;exact Zqr 4 hs Q C wx2 D j d wx3 A wx1 wx7 K J B wx0 E S U O I;obtain P|P:=ubS h.q.hp (by decide) (63);exact Zta 21 Q hk wx2 wx3 A wx1 wx7 K J W I V f C wx0 P h.q.he.2 O;exact Zpn 10 wx2 wx3 A wx1 wx7 hk hs K J W V f P D I F E;obtain C|C:=nu;exact Zqr 1 m xmu lmu C hs x j rv D wx2 A S U wx5 K J B F I E;exact Zpn 12 wx1 D wx2 A wx5 hk rv m x W B wx0 K J I E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-1024+2*U67<=yW:=Zaf 5 y2 ur67;obtain N|N:=nu;exact Zqr 0 Q xmu y71 w71 lmu N hk D h.b0 A m B J j n S U E o F;obtain C|⟨C,s⟩:=uca nuq;exact Zia 19 xmu f y71 A lmu w71 hk hs K N h.q.hv.2 J W V n C o F;exact Zia 18 xmu y71 w71 hk hs W m rv N s D A C K J E o F
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hX
  have F:=h.pay.pos
  have J:=h.q.hL
  have M:=h.cz
  have N:=h.q.hv.2
  have P:=h.q.he.1
  have Q:=h.bi
  have S:=high.w2
  have U:=h.q.hi
  have f:=h.q.he.2
  have n:=h.pay.pole.1
  have l:=h.so
  have YD:=h.b0
  have YJ:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YG⟩|⟨I,YG⟩|⟨I,YG⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨D,O,R,YF⟩|⟨D,O,R⟩|⟨D,O,R⟩|⟨D,O⟩|⟨D,O,R,YF⟩|⟨D,O,R⟩|⟨D,O,R,_⟩|⟨D,O⟩:=one
  obtain ⟨g,m,W,YA⟩:=wcn (extra) D (by decide);exact Zaa 9 B h.q.ha D A l N hw YD hg
  obtain ⟨g,m,W⟩:=wco (extra) D (by decide);exact Zaa 16 B h.q.ha D A l N hw YD hg
  obtain ⟨g,m,W⟩:=uqj (extra) D (by decide);exact Zqu 8 hw ie l D A E R F O W YD M n av yn ya C B hg
  obtain ⟨g,m⟩:=uqk (extra) D (by decide);exact Zqu 3 D l A E P av B O F J YD m M n yn ya hg C U
  obtain ⟨g,m,W,YA⟩:=uql (extra) D (by decide);obtain V|V:=ubS h.q.hp (by decide) (102);obtain K|K:=step53 i (0);exact Zqu 6 D la V A R YF F O YA K M n av yn ya B YD C hg;exact Zqu 5 D la A R YF F YA O ut av ie B yn ya YD M C hg K;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zqu 9 R YF F YA D O ut av A ie V P Q M C K ay I U;exact Zqu 4 D l ut av A ie V R YF F YA Q O K ya M I C U
  obtain ⟨g,m,W⟩:=uqm (extra) D (by decide);obtain V|V:=ubS h.q.hp (by decide) (89);obtain K|K:=step53 i (0);exact Zar 7 f D la A V h.q.ha YD B hg K;obtain o|o:=ubS h.q.hp (by decide) (88);exact Zah 24 f D l YD A o N h.q.ha B hg;obtain YC|⟨YC,YK⟩:=h.cash67;exact Zta 22 l la D A O o ie N R F W J M ut YC C I K;exact Zta 25 la l D av A O R F J W I o ie B M YC C K;obtain ⟨K,j⟩|K|⟨K,j,d,s⟩|⟨K,j,d,s⟩:=h.ueM high;obtain o|⟨o,YS,YL,YR,YQ⟩:=h.uCases;exact Zta 14 D j A l ie V O R F W J Q K M C I o U
  obtain YC|YC:=ubS h.q.hp (by decide) (90);exact Zta 15 D YC l A O R F W J YD M K C U hg uv B YL;exact Zpn 8 D l O R F J W Q M K uv o C U I YC P;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YC|⟨YC,YK⟩:=h.cash67;exact Zia 0 O D A ie V P R F W J Q M K ut YC C I U;exact Zia 1 O R F J W D Q M YC av A ie V P C K I U;exact Zac 4 ya o K;exact Zta 13 D l A O ie R F W J YD uv ut K M C U hg j;exact Zta 17 A h.pay.floor d D l O R W J N M ut K C YD B hg f
  obtain ⟨g,m,W,_⟩:=uiO (extra) D (by decide);obtain ⟨V,x⟩|⟨V,x,YH,YE⟩|⟨V,x,YH,YE⟩|⟨V,x,YH,YE,YM⟩|⟨V,x,YH,YE,YM⟩:=h.ubv high;obtain K|⟨K,j⟩:=h.cash67;exact yk 6 V K;exact Zia 23 S x j av D A lm E R W O Q M C ie P U I;obtain K|K:=ubS h.q.hp (by decide) (85);obtain o|o:=step53 i (0);exact Zqu 7 A YE D YH K E R W O Q M ut V C B hg yn ya o;exact Zta 27 x YE A D S E R f O W Q N M ut V C B I;exact Zta 26 x YH YE D A ie K E R W O Q M ut V C U I;obtain ⟨K,j⟩|K|⟨K,j,d,s⟩|⟨K,j,d,s⟩:=h.ueM high;exact yk 8 V K
  exact Zia 3 x YE D Q S lm A E R O W K M f ut V C I;obtain o|o:=ubS h.q.hp (by decide) (85);exact Zch 14 f x d A o hg j;exact Zia 2 x d s D A ie o E R W O Q M ut V C U I;obtain o|o:=ubS h.q.hp (by decide) (85);exact Zaj 20 f N x lm o j hg;exact Zta 24 N s A Q S YJ D E R W O o f M ut V C I;exact Zia 11 x YE D A lm E R O W Q M ie P ut V C B I;obtain K|K:=ubS h.q.hp (by decide) (85);exact Zak 24 B A x lm K ie N hg;exact Zia 6 E R W YE O Q D A lm ie U M ut V C K P I
  obtain ⟨g,m⟩:=ued (extra) D (by decide);obtain ⟨V,x⟩|V:=se I D;simp only at x;obtain ⟨K,j⟩|⟨K,j,d,s⟩|⟨K,j,d,s⟩|⟨K,j,d,s,YI⟩|⟨K,j,d,s,YI⟩:=h.ubv high;exact Zia 20 S j h.pay.floor D av A lm E x J m M Q ie N B C I;exact Zia 15 d s A D S E x J ie Q N m M ut K C B I;exact Zia 8 YJ lm s D A S N Q E x J m f M ut K C I;exact Zia 12 j s D A lm E x J m Q M ie P ut K C B I;exact Zia 12 j s D A lm E x J m Q M ie P ut K C B I;obtain ⟨K,j⟩|⟨K,j,d,s⟩|⟨K,j,d,s⟩|⟨K,j,d,s,YI⟩|⟨K,j,d,s,YI⟩:=h.ubv high
  exact Zia 21 S j h.pay.floor V av A lm E O J m M Q ie N B C I;exact Zia 16 d s A V S E O J ie Q N m M ut K C B I;exact Zia 9 YJ lm s V A S N Q E O J m f M ut K C I;exact Zia 13 j s V A lm E O J m Q M ie P ut K C B I;exact Zia 13 j s V A lm E O J m Q M ie P ut K C B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zqu 13 S l A E P y F J y2 Q M n av yn ya B U YG I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain YB|⟨YB,YP,YO⟩|YB:=hb3 I;exact Zqu 12 YB l A E P av B y F J YD y2 M n yn ya U cm I;exact Zta 16 A YB S lm av YO y un F y2 YP P M n Q cm I U;obtain ⟨g,m⟩|⟨g,m,W,YA⟩|⟨g,m,W,YA⟩|⟨g,m,W,YA,YN⟩|⟨g,m,W,YA,YN⟩:=h.ubv high;exact Zia 22 S m h.pay.floor YB av A lm E y J y2 M Q ie N B cm I;exact Zia 17 W YA A YB S E y J ie Q N y2 M ut g cm I B;exact Zia 10 YJ lm YA YB A S N Q E y J y2 f M ut g cm I;exact Zia 14 m YA YB A lm E y J y2 Q M ie P ut g cm B I
  exact Zia 14 m YA YB A lm E y J y2 Q M ie P ut g cm B I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain YB|YB:=ubV hb0 (by decide) (26);exact Zqu 14 S l A E P y F J y2 Q I M n av yn ya B U YG;exact Zta 18 A cm lm ut av h.pay.floor YB S E F y ie Q N y2 J M B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAh (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):qJ3 z:=by
 have h:=pay ⟨31849779,26426918,-32445239,7316285,18961386,-26277532,1177681,0,12614462,26486553,640403,4172759,-17106478,4606872,1066927,66544,184975⟩ (731631) ⟨by decide,by decide,by decide,zYb⟩
 dsimp only [qJ3,holds,coords,qPv,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem quR:Rules53 .a 128 ⟨20219315,20219315,-16333687,3035510,14791089,-17826459,3035463,0,12961189,16333717,634509,5347948,-14070834,4320395,817494,0,720064⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.hL
  have E:=h.q.hv.1
  have F:=h.q.he.1
  have G:=h.cz
  have J:=h.pay.pos
  have K:=h.q.hi
  have M:=h.pay.pole.1
  have O:=h.q.hr
  have P:=h.q.hv.2
  have R:=h.limit
  have x:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,j,V,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,D,f,m⟩|⟨B,D,f,m,YD⟩|⟨B,D⟩|⟨B,D,f⟩|⟨B,D⟩|⟨B,D,f⟩|⟨B,D,f⟩|⟨B,D⟩:=cost
  obtain U|⟨U,YA,YN,YM,YG,YL⟩:=h.vCases;obtain ⟨I,S⟩|⟨I,S⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩:=h.ucJ;exact Zje 24 uk g B j re J D m E G I A K;exact Zje 22 h.q.hs g B ue J D m K G o un A U;exact ZhF 22 V B n S J D m o I G A U x K;exact ZhF 22 V B n S J D m o I G A U x K;exact ZhF 22 V B n S J D m o I G A U x K;exact ZhF 20 n W S B V D m o I d E G A K;exact ZhF 21 n W S B V D m d K o I G A E;obtain I|⟨I,S⟩|I:=h.noGPay;exact Zje 20 F kz B j J D m G M A K un U;exact yk 8 YG I
  exact Zje 20 F kz B j J D m G M A K un U;exact Zje 18 h.b0 g h.so B j ue J D YD M m K un A;obtain U|⟨U,YA⟩|U:=h.noGPay;exact Zae 8 F B U az h.so hz.hw h.b0 P E;obtain I|⟨I,S⟩:=h.cash67;exact yk 6 U I;exact ZhE 10 YA S C D B V ur av yn ya O G A F E;obtain ⟨I,S⟩|⟨I,S⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩:=h.ucJ;exact ZhF 18 S U C D av j B V O G A F P E;exact ZhF 11 B U S C D R j d P G o A E un;exact ZgY 10 W C D B V F R P o I O G A E;obtain N|N|N|⟨N,s⟩|N|N|N:=h.zero67;exact yk 8 I N
  exact gk 0 S N;exact ZhF 24 N C D R B V d o I O G A F E;exact ZgY 11 W s R hz.hw B C D j O G o A E un;exact ZhE 11 W N B V yn ya C j re D o I G A O;exact ZhF 27 N C R B hz.hw P j E D O G o un A;exact ZgY 2 N C D R B V d F E o I G A O;exact ZgY 9 W C D B n V d re O o I E G A;obtain N|⟨N,s,YK,YJ,YI,YH⟩:=h.vCases;obtain Q|Q|Q|⟨Q,l⟩|Q|Q|Q:=h.zero67;exact yk 8 I Q;exact gk 0 S Q;exact ZhF 25 Q C D R B V P o I O G A F E;exact ZhF 12 d l R V hz.hw B C D o I N G A O;exact ZhF 15 d W Q V hz.hw B D C G o I O N A
  exact ZhF 13 d Q R V hz.hw B C D o I G N A O;exact ZhF 14 d Q R V hz.hw B C D o I G N A O;obtain Q|Q|Q|⟨Q,l⟩|Q|Q|Q:=h.zero67;exact yk 8 I Q;exact gk 0 S Q;exact ZgY 8 W Q B C D G M A K s j F un N;exact ZgY 7 W l B C D G M A K s j F un N;exact ZgY 6 W Q B C D G K M s A j F un N;exact ZgY 0 Q W B C D G K M s A j F un N;exact ZgY 3 Q W B C D K G M A s j F un N;obtain N|N|N|⟨N,s⟩|N|N|N:=h.zero67;exact yk 8 I N;exact gk 0 S N;exact ZhF 25 N C D R B V P o I O G A F E;exact ZhF 23 s R B V d j C D F o I G A O
  exact ZhF 19 P W N V hz.hw B C F D G o I A O;exact ZhF 26 N C B V j R P E D o I G A O;exact ZgY 1 N C D B V F R P E o I G A O;obtain U|⟨U,YA⟩|U:=h.noGPay;exact Zae 8 F B U az h.so hz.hw h.b0 P E;exact ZhF 17 YA h.pay.floor C f av j B V O D A F P E;exact ZgY 5 U av j B V F C O f M D A P E;exact Zje 21 F rb B V j o C D G A um P E;obtain U|U:=ubS h.q.hp (by decide) (15);exact Zad 7 E B g d U;obtain I|⟨I,S⟩:=h.neg hz;obtain N|⟨N,s⟩:=h.cash67;obtain Q|⟨Q,l,YC,YF,YE,YB⟩:=h.vCases
  exact Zje 19 h.b0 I h.so B U C J f o N G A Q K;exact Zje 16 C J f B G M A d kz K I YB Q;obtain Q|⟨Q,l,YC⟩:=h.fix;exact yk 6 N Q;exact ZhF 16 YC B av uk J C f N U x K G A l;obtain N|⟨N,s⟩:=h.cash67;obtain Q|⟨Q,l,YC,YF,YE,YB⟩:=h.vCases;exact Zje 17 g I B U C J f o N G A Q K;exact Zje 26 I B S C J f G M A d Q YB K;exact ZgY 4 s U B C f av um N G A S E K I;exact Zje 23 uk B g C J f o uv D A d x K;exact Zje 25 uk B g C J D G o uv A d x K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I U hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,m,W,M,P,O,f,j,n,R,S,x,N,s⟩:=h.basics
  have E:=h.pay.pos
  have F:=h.q.he.2
  have J:=h.q.hi
  have K:=h.q.hL
  have Q:=h.cz
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩:=ucN cost hp
  obtain C|C:=hf;exact Zhi 0 lf h.pay.floor O M f W K F A Q C h.q.hv.2 V N I;exact Zio 9 B h.so C M O V K E A F h.b0 Q R S J N I;obtain C|C:=hf;exact Zmq 6 h.b0 h.so B E K D F Q M P h.q.hv.2 C J N I;exact Zio 10 A h.so C M O V K E D F h.b0 Q R S J N I;exact Zmq 7 h.b0 ef B E A D Q M P U her gr N I J;exact Zhi 2 K h.pay.floor O A B M P hw U her gr N I Q J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,S,um,R,W,f,l,o,s,m,n,ay,j,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hi
  have C:=h.q.he.2
  have I:=h.q.hc
  have J:=h.cz
  have K:=h.pay.pole.1
  have d:=h.q.hr
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=d;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step U
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,N⟩|⟨E,N,Q,P⟩|⟨E,N,Q,P⟩|⟨E,N,Q⟩:=eqn;obtain D|D:=nu;exact Zpi 18 hs h.so D R f g A hL N C h.b0 J E m n U I B;exact Zhi 3 hs hk A hL N C D B J R W S E I U;obtain D|D:=nu;exact Zpi 19 hs h.so D R f g A N P C h.b0 J E m n U I B;exact Zhi 4 hs hk A N P C D B J R W S E I U;obtain D|D:=nu;exact Zpi 20 hs h.so D R f g A N P C h.b0 J E m n U I B;exact Zhi 5 hs hk A N P C D B J R W S E I U;obtain D|D:=nu
  exact Zio 6 h.so hk lmu D A h.b0 Q s f o rv d J K F I B;obtain O|⟨O,YF⟩:=uca nuq;exact Zhi 6 hs hk A E Q C D B J R W S O I F;exact Zmq 8 S hs hk s o rv A E Q J K B I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Zio 7 h.so h.q.hs lmu y E hs f h.b0 s d A J K B S j F;obtain D|⟨D,x⟩:=uca nuq;exact Zhi 7 hs hk A lmu y C E B J R W S D j F;obtain O|O:=ubS h.q.hp (by decide) (0);obtain V|⟨V,YE,YD,YC,YB,YA⟩:=h.vCases;exact Zhi 8 h.q.hK hk A y D re E o d J K j F B V;exact gk 12 C O rv V;exact Zhi 12 l hk A y D x R W ie O h.q.he.1 J j F B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have J:=h.pay.pos
  have K:=h.cz
  have M:=h.q.hL
  have N:=h.q.he.2
  have R:=high.w2
  have S:=h.q.he.1
  have U:=h.q.hi
  have f:=h.q.hv.2
  have o:=h.b0
  have YC:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,P,YE⟩|⟨C,I,P⟩|⟨C,I,P⟩|⟨C,I⟩|⟨C,I,P,YE⟩|⟨C,I,P⟩|⟨C,I,P,_⟩|⟨C,I⟩:=one;exact Zaa 8 B h.q.ha C A YC f hw o hg;exact Zaa 15 B h.q.ha C A YC f hw o hg;exact Zhi 1 l la YC C av A hw J I P K E D o hg B;exact Zio 1 C la YC A M J I av yn ya B o K E D U hg;obtain W|W:=ubS h.q.hp (by decide) (51);obtain O|O:=step53 e (0);exact Zam 16 B C YC l o A h.q.ha hg W O;exact Zio 2 C la A J I YE av yn ya O U B K E D o hg
  exact Zmr 19 C YC A av g o J I YE l W S K D F U;obtain W|W:=ubS h.q.hp (by decide) (44);exact Zio 8 M J P la C A W N av yn ya K E D B o hg;obtain O|⟨O,V,s,n,YD,YF⟩:=h.vCases;obtain Q|⟨Q,m⟩:=h.cash67;obtain j|j:=step53 k (83);exact Zmq 4 C YC l W M J P g Q K D F o j B;exact Zio 3 C W A M J P hg g Q K yn ya j D O U;obtain j|⟨j,YN,YH,YM,YL⟩:=h.uCases;exact Zmq 5 o YC C J M P K Q D W S U F O j;exact Zmr 20 C YC A M J P N O o K Q D U hg YH um;exact Zmr 21 A O V C l W M J P K E D F YF U
  obtain W|⟨W,YB,YP,YO,YK,YJ⟩:=h.vCases;obtain ⟨O,V⟩|⟨O,V,s,n⟩|⟨O,V,s,n⟩|⟨O,V,s,n,YD⟩|⟨O,V,s,n,YD⟩:=h.ubv high;obtain Q|⟨Q,m⟩:=h.cash67;exact yk 6 O Q;exact Zhi 14 R m av C A lm I P B K O D S U F;obtain Q|Q:=ubS h.q.hp (by decide) (42);obtain j|j:=step53 p (373);exact ZbP 8 N n Q C V A j f B F;exact Zio 12 R C s A Q I P j B K g O D hg yn ya;obtain j|j:=step53 p (399);exact Zmr 26 A n C V l Q I P j K g O D W F;exact Zmr 24 A V C I P j g O K D Q S F W U
  obtain ⟨Q,m⟩|Q|⟨Q,m,YA,x⟩|⟨Q,m,YA,x⟩:=h.ueM high;exact yk 8 O Q;obtain j|j:=ubS h.q.hp (by decide) (42);exact Zal 13 N lm V W j h.q.ha hg;exact ZaC 14 U V s A j F W Q;exact Zmr 25 A x C YA V N I P K g O m D F W;obtain j|j:=ubS h.q.hp (by decide) (42);exact Zaj 19 N f V lm j m hg;exact Zhi 11 x lm C high.w5 V j N I P K g O D F W;exact Zhi 9 V n C A lm I P l S K g O D B F;exact Zhi 9 V n C A lm I P l S K g O D B F;obtain ⟨O,V⟩|⟨O,V,s,n⟩|⟨O,V,s,n⟩|⟨O,V,s,n,YD⟩|⟨O,V,s,n,YD⟩:=h.ubv high;exact yk 8 YK O
  exact Zmr 27 A n C R YB I P N f K E D F YJ W;exact Zag 9 N s R U YB W;exact Zad 0 l R V YB W;exact Zad 0 l R V YB W;obtain ⟨W,YB⟩|W:=se F C;simp only at YB;obtain O|⟨O,V,s,n,YD,YF⟩:=h.vCases;obtain ⟨Q,m⟩|⟨Q,m,YA,x⟩|⟨Q,m,YA,x⟩|⟨Q,m,YA,x,YI⟩|⟨Q,m,YA,x,YI⟩:=h.ubv high;exact Zhi 13 R m h.pay.floor av C A lm M I K l f D B F;exact Zio 4 A x C R yn ya M I N f K g Q D F B;exact Zio 11 x M I C A lm yn ya m K g Q D N F O;exact Zhi 10 m x C A lm M I l S K g Q D B F;exact Zhi 10 m x C A lm M I l S K g Q D B F
  exact Zmr 22 A h.pay.floor C R M N I K E V f F D YF O;exact Zio 5 h.pay.floor M I W A lm av yn ya l f B K E F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zio 13 R la A S J av yn ya M y o K E U B d F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zio 14 R la A S J av yn ya M y o K E U B cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YG|YG:=ubV hb0 (by decide) (26);exact Zio 15 R la A S J av yn ya M y F o K E U B d;exact Zmr 23 A h.pay.floor YG R M N av g E y K cm d f B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xaX (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):xlo z:=by
 have h:=pay ⟨20219315,20219315,-16333687,3035510,14791089,-17826459,3035463,0,12961189,16333717,634509,5347948,-14070834,4320395,817494,0,720064⟩ ⟨by decide,by decide,by decide,quR⟩
 dsimp only [xlo,holds,coords,xjm,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTN (z:wb9) (pay:∀ (d:Line53),ub6 .p 1024 d -> 0<=T0 1024 z d):joR z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qlz:JRulesB72 .z .skip 64 ⟨24550880,24550880,-30674540,7108822,17711658,-24820340,1631836,22152,11779851,44141650,610243,9616340,-17093258,0,2443403,373818,145723⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,f,uv,av,uk,ur,d,n,l,o,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.hL
  have V:=h.limit
  have W:=h.q.he.1
  have s:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,N,O,kz,x,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨D,C,U,S⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩:=cost
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨M,G⟩|⟨M,G⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩:=h.ucJ;exact ZoU 2 x n D O N d S U E C A B I m M;exact ZoU 3 x n D O N S U E C A B f I F m;exact Zhz 23 D n G Q O N j S U E f m C A B I;exact Zhz 23 D n G Q O N j S U E f m C A B I;exact Zhz 23 D n G Q O N j S U E f m C A B I;exact Zhz 27 O Q P j D G f M S U C R o A B I;exact ZoU 0 O Q P j D G f M S U C R o A B I;obtain M|⟨M,G⟩:=h.cash67
  exact ZoU 12 V l R D O N S U E C A B f I F m;exact ZoU 11 V l R D O N d S U E C A B I m M;obtain R|⟨R,g⟩|R:=h.noGPay;exact ZoU 10 az R D O o f um C J E K A B j W F;exact ZoU 4 n g h.pay.floor C J N D O s K h.q.ha B A j W F;obtain ⟨M,G⟩|⟨M,G⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩:=h.ucJ;exact ZoU 5 n G R N D O s C J K h.q.ha A B j W F;exact Zhz 24 D R G o C J K V j N h.q.he.2 F f A B m;exact ZoU 13 o f M C J P D O W K V h.q.hv.2 s A B F;exact Zhz 26 j R P D V d N o C J K h.q.he.2 B f A m
  exact ZoU 7 n C J P K D Q O j N s A B F f m;exact Zhz 25 j R P D N d V o C J K I f A B m;exact ZoU 1 d R P D V N j o C J K I A B f m;exact ZoU 9 W n rb D O N C J f h.pay.pole.1 K A B h.q.hv.2 F;exact ZoU 6 n C rb J f D N O s K A B j W F;exact ZoU 8 n f uk C J E K D x kz j h.q.he.2 A B I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 K O hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,n,R,N,W,P,f,m,o,Q,j,S,M,x⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have U:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩:=cost
  obtain I|I:=hf;exact Znt 24 lf h.pay.floor C Q P E N f O h.q.hv.2 h.q.hK I D F A M K;exact Ztg 8 B C h.so I Q P N E U F D h.q.ha h.b0 h.pay.pole.1 M A h.q.he.1 K;exact Ztg 9 R B h.so P N S C E U h.b0 F O her A M gr K D;exact Ztg 10 R ef J B P N S E U h.b0 F O her A M gr K D;exact Znt 26 Q J E h.pay.floor P N h.pay.pole.1 B hw O her gr M K F A D;obtain I|⟨I,V⟩:=h.cash67;exact Ztg 0 Q N I C E h.pay.floor h.q.ha B hw O her gr M K F A D;exact Ztg 12 S C E V M gr B hw her P O W R F I A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,Q,W,V,uk,ur,o,P,l,ay,f,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.hi
  have I:=h.q.he.1
  have K:=h.q.hc
  have R:=h.pay.pole.1
  have n:=h.q.ha
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step U
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,N,O⟩|⟨E,J,N,O⟩|⟨E,J,N⟩:=eqn
  have lh:=(logs rfl F).1 hL;obtain D|D:=nu;exact ZoS 26 D hk hs Q V P J hX B E lh S K I C n U A;exact ZoS 21 P Q W J hX B hk hs S s lh A K D E C U;obtain D|D:=nu;exact ZoS 27 D hk hs Q V P O N B E J S K I C n U A;exact ZoS 22 P Q W O N B hk hs S s J A K D E C U;obtain D|D:=nu;exact ZoX 0 D hk hs Q V P O N B E J S K I C n U A;exact ZoS 23 P Q W O N B hk hs S s J A K D E C U
  have lz:=(logs rfl F).2 E;exact Ztg 2 P N J B hk hs lz rv o Q R A K C I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;obtain D|⟨D,m,g,d,x,j⟩:=h.vCases;exact ZoS 25 E hk h.so Q V P y lmu xmu hX B C h.b0 D n f A I F;exact ZoS 24 E hk h.so P y lmu xmu hX B h.b0 R f S D m A C F j;exact ZoS 20 P y xmu B hk hs lmu E rv o Q R f F A C I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,m,uk,ur,ue,j,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=high.eq
  have F:=h.q.hv.1
  have I:=h.q.he.1
  have J:=h.q.hL
  have M:=h.q.hX
  have N:=h.q.hc
  have O:=h.q.ha
  have Q:=h.b0
  have S:=h.q.hi
  have s:=h.so
  have x:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,U⟩|⟨D,U⟩|⟨D,U⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,K,P,d⟩|⟨E,K,P⟩|⟨E,K,P⟩|⟨E,K⟩|⟨E,K,P,d⟩|⟨E,K,P⟩|⟨E,K,P,_⟩|⟨E,K⟩:=one
  have lz:=(logs rfl D).1 K;exact Zaa 7 F O E C s h.q.hv.2 hw Q hg;exact Zaa 14 F O E C s h.q.hv.2 hw Q hg
  have lz:=(logs rfl D).1 K;exact Znt 25 hw E C la V f m j P M B O lz A N hg Q F;obtain R|R:=ubS h.q.hp (by decide) (28);exact Znt 15 E la V R C f m j K M B J A N O F Q hg;exact Znt 16 E j s C m f K M B Q J A N V R I D S
  have lz:=(logs rfl D).1 K;obtain R|R:=ubS h.q.hp (by decide) (25);exact Znt 17 E la V R C f m j d P B lz A N O F Q hg;exact Znt 20 C E s m f ay d P B Q lz A N V R I D S;obtain R|R:=ubS h.q.hp (by decide) (22);obtain o|o:=step53 i (0);exact Znt 19 E la C R j P K B J A N h.pay.pole.1 Q m o F un hg;exact Znt 18 E s C f m j P K B J Q N V F O hg A o;exact Znt 21 C E s m f ay P K B Q J A N V R I D S
  have lz:=(logs rfl D).1 K;exact Ztg 5 f m j P M h.pay.floor E x g O lz A N V I D F;obtain ⟨R,YA⟩|R:=se D E;simp only at YA;obtain o|⟨o,YD,YH,YG,YF,YC⟩:=h.vCases;exact Ztg 4 f m j YA M h.pay.floor E x g J O A N V I D F;exact Znt 22 C h.pay.floor E x j YA M YD J A N V S h.pay.pole.1 D YC o;exact Ztg 3 f m j K M h.pay.floor R x g J O A N V I D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨W,n⟩|⟨W,n,l,YB⟩|⟨W,n,l,YB⟩|⟨W,n,l,YB,YE⟩|⟨W,n,l,YB,YE⟩:=h.ubv high;exact Znt 27 j y M B la C g J Q m un A V I S U D W;exact Ztg 1 j f W y M B s C g J Q V I A O U D S;exact Ztg 11 x l la C j m n y M B J Q A f un U D S;exact Znt 23 C s n g ay f W y M B J Q A V F U D I;exact Znt 23 C s n g ay f W y M B J Q A V F U D I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Ztg 6 f m j y M B la C g J O Q A V I cm D S
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Ztg 7 f m j y M B la C g D J O Q A V I U S
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xal (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 64 d C E -> 0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jc0 z:=by
 have h:=pay ⟨24550880,24550880,-30674540,7108822,17711658,-24820340,1631836,22152,11779851,44141650,610243,9616340,-17093258,0,2443403,373818,145723⟩ (0) (0) ⟨by decide,by decide,by decide,qlz⟩
 dsimp only [jc0,holds,coords,xB0,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fo7 (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):VCl z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem zXX:EvenRules53 256 ⟨140180745,73185740,-113233344,32780178,23836619,-56616657,-32420185,13473442,8223695,74979938,0,-17765254,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,O,uv,av,m,n,ue,Q,l,P,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.q.hc
  have C:=h.q.hi
  have G:=h.bi
  have N:=h.pay.pole.1
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,R,L,o,W,U,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain J|⟨J,g,d,x,s,f⟩:=h.vCases;obtain ⟨D,E⟩|⟨D,E⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩:=h.ucJ;exact Zcq 3 m J R L K B U G C Q P D;obtain F|F:=ubS h.q.hp (by decide) (0);obtain S|S:=step53 i (0);exact Zcq 1 h.q.hr D O Q K L F B G h.b0 h.q.hv.1;exact ZcD 23 K j Q R h.q.hr B N V h.q.hv.1 G S;exact ZcD 26 K D O E j B P F A G C J;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F K E;exact ZcD 24 K D O j U B G C P F A J;exact ZcD 25 K D O E I L B A P J G C
  exact ZcD 25 K D O E I L B A P J G C;exact ZcD 25 K D O E I L B A P J G C;obtain F|F:=ubS h.q.hp (by decide) (0);exact Zab 21 A I F K E;exact ZcD 24 K D O j U B G C P F A J;exact Zcq 0 Q B K j N f G V o J C;exact Zcq 2 h.q.he.1 n hz.hw O L K B U G C Q P;exact ZcD 27 W K j m Q B V A N G C
 ·intro k r e w a H G c b v i p T u h lev hb0 C D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,O,P,I,M,W,J,N,Q,B,L,V,U,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|⟨F,m,K,j,f,E⟩:=h.vCases
  exact Zfq 2 h.so J C I B h.q.hs hw h.q.hc h.bi h.q.hi h.q.he.1 F;obtain A|A:=ubV hb0 (by decide) (0);exact Zfq 10 A C h.so B h.q.hc D h.q.hv.2 h.pay.pole.1 K E h.bi h.q.hi;exact Zfq 11 A C B h.so hw h.q.hc h.pay.pole.1 D E h.q.hv.2 h.bi h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,P,uv,W,uk,ur,ue,U,ya,m,x,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.pay.pole.1
  have L:=h.bi
  have M:=h.q.hv.1
  have S:=high.w2
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have Q:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high.toHigh53
  obtain O|O:=ubV hb0 (by decide) (2)
  obtain D|D:=ubS h.q.hp (by decide) (102);exact Zfq 9 C la O A D U W P h.b0 J x M s;obtain F|⟨F,R⟩|⟨F,R⟩|⟨F,R⟩:=h.bucket s;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain K|K:=ubV hb0 (by decide) (1);exact ZqI 27 A la j Q K hw U W l E J s M;exact Zfq 7 W P E K A Q D B L I m F C;exact Zfq 3 W A O s P I j D Q B E L C;exact Zfq 0 A la j Q O hw U W l J R F M;exact Zaa 26 M h.q.ha j A h.q.hv.2 O hw h.b0 F;exact Zaa 27 M h.q.ha j A h.q.hv.2 O hw h.b0 F
  obtain D|⟨D,f⟩|⟨D,f⟩|⟨D,f⟩:=h.bucket s;obtain F|⟨F,R,YC,YB,YA,g⟩:=h.vCases;obtain ⟨I,N⟩|⟨I,N,o,n⟩|⟨I,N,o,n⟩|⟨I,N,o,n,d⟩|⟨I,N,o,n,d⟩:=h.ubv high.toHigh53;exact Zfq 8 W O A V U E L C m I B D F;obtain K|K:=ubS h.q.hp (by decide) (85);exact Zfq 12 S I P O L V A K E U h.q.ha D F;exact Zfq 13 I N P O A E m K B L C D F;exact Zfq 14 I P O A V U m E N L C D F;obtain K|K|K:=high.step66 (0) C B J;exact ZqI 26 A V O N K L Q E P m I D F;exact Zap 23 M Q V A N K;exact Zfq 15 I P O high.w5 V L C E m K B D F
  exact Zfq 16 I N P O A V E m L Q B D F;exact Zfq 1 A O S E J U Q R g L C D F;exact Zfq 5 W A P j S V U f D Q B L C;exact Zfq 6 W A P j S V U x D Q B L C;exact Zfq 4 W A P j S V Q U ya x f L C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xPZ (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xIZ z:=by
 have h:=pay ⟨140180745,73185740,-113233344,32780178,23836619,-56616657,-32420185,13473442,8223695,74979938,0,-17765254,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zXX⟩⟩
 dsimp only [xIZ,holds,coords,xB3,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qiV:EvenRules53 1024 ⟨6637718,6637718,3988455,1178241,5756617,-5605238,-4427069,-332368,11609091,756801529,327317,2875942,445,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,M,f,J,W,x,j,O,P,V,I,s,n,R⟩:=h.basics
  have A:=h.q.hv.1
  have C:=h.q.hc
  have F:=h.limit
  have K:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨N,S,D,m,L,o,d⟩:=h.noG hz
  obtain B|B|B:=cost
  obtain G|⟨G,U⟩:=h.cash67;obtain E|E:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhj 13 h.q.hs E B D P h.q.hr K J M C A;exact Zhj 11 h.b0 h.so B D F h.q.hi K E I J M C A;exact Zhj 14 h.q.hs F B D Q O h.q.hi K I G C A;exact Zhj 12 R h.pay.floor F B hz.hw J I h.pay.pole.1 N h.q.hv.2 C A;exact Zhj 10 h.pay.floor F B L J I h.pay.pole.1 N h.q.hK h.q.hv.2 C A
 ·intro k r e w a H G c b v i p T u h lev hb0 B I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,D,K,S,N,E,O,J,A,R,Q,F⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain C|C:=ubV hb0 (by decide) (0)
  exact Zey 19 B h.q.hs h.limit E hw h.q.hi h.pay.pos A h.q.hr h.q.hv.1 h.pay.pole.1 h.q.hc h.q.he.1;exact Zey 22 F h.pay.floor h.limit C hw B D A h.pay.pole.1 h.q.hc I h.q.hv.1 h.q.he.1
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,O,m,R,f,V,n,j,o,W,J,d,L,x⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have F:=h.q.he.1
  have I:=h.pay.pos
  have Q:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have P:=high.hi
  have K:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  obtain M|M:=ubV hb0 (by decide) (2)
  obtain E|E:=ubV hb0 (by decide) (1);exact Zey 15 h.so A E hw K I V J h.pay.pole.1 L h.q.ha h.b0 P B;exact Zey 16 h.so M A I V J h.q.ha K h.b0 h.pay.pole.1 L B P F;obtain ⟨E,D⟩|⟨E,D,N,C⟩|⟨E,D,N,C⟩|⟨E,D,N,C,U⟩|⟨E,D,N,C,U⟩:=h.ubv high.toHigh53;exact Zey 20 Q D h.pay.floor M A S L P O J K B F;exact Zey 18 D C M A high.w2 L P J R K O B F;exact Zey 17 K C h.pay.floor A M Q D J R O L P h.q.hi;exact Zey 21 Q C M A S L I J R O K B F;exact Zey 21 Q C M A S L I J R O K B F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xne (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):xfL z:=by
 have h:=pay ⟨6637718,6637718,3988455,1178241,5756617,-5605238,-4427069,-332368,11609091,756801529,327317,2875942,445,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qiV⟩⟩
 dsimp only [xfL,holds,coords,xfr,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem quY:JRulesB72 .z .skip 16 ⟨4000000500,2000000500,-1065658988,651670238,920941727,-1273851245,-147574065,0,535767451,-2690708,0,386683800,-778240114,0,113726195,0,12297838⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,U,l,av,n,ur,o,g,d,f,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.pay.pole.1
  have P:=h.q.hv.1
  have m:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,R,Q,s,j,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,B,x,F⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩:=cost
  obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩:=h.ucJ;exact ZfJ 6 Q C o F s B n V E K D G;exact ZfJ 5 Q C o F B E s K D P U V;exact Zis 20 C G U I N F B W J E O f K D;exact Zis 20 C G U I N F B W J E O f K D;exact Zis 20 C G U I N F B W J E O f K D;exact Zis 20 C G U I N F B W J E O f K D;exact Zis 20 C G U I N F B W J E O f K D;exact Zis 21 F B C Q R h.limit V O d E M K D P;exact ZfJ 7 Q C hz.hw R B m E M V K D P
  exact ZfJ 8 Q C hz.hw R B m E M V K D P;exact ZfJ 9 Q C hz.hw R B m E M V K D P;exact ZfJ 10 n U B h.so C j m E K D J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 O V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,Q,U,N,M,W,j,f,m,R,S,s,K,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hL
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩:=cost
  obtain J|J:=hf;exact ZmH 1 h.so M C N F K h.q.hK V J P E O D;exact Zjq 0 W B N C h.so J F K P E h.q.hv.1 R S O D;exact ZmH 4 h.q.hv.1 U h.so B N C F K gr her D P E;exact ZmH 2 M ef I h.so B N F K gr her D P E;exact ZmH 7 I F K gr B h.pay.pole.1 M Q hw her D P E;exact ZmH 6 C F K gr B h.pay.pole.1 M Q hw her D P E
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,d,j,U,s,f,g,x,m,V,W,ay,n,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have N:=h.q.hc
  have O:=h.so
  have P:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step R
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,K⟩|⟨E,K,S,Q⟩|⟨E,K,S,Q⟩|⟨E,K,S⟩:=eqn
  have lh:=(logs rfl J).1 hL;obtain I|I:=nu;exact ZaS 17 I hk O K lh f E N D V W R P F B C;exact Zos 8 B j O hk U K lh N I P F E C R;obtain I|I:=nu;exact ZaS 18 I hk O Q K f E N D V W R P F B C;exact Zos 9 B j O hk U Q K N I P F E C R;obtain I|I:=nu;exact ZaS 19 I hk O Q K f E N D V W R P F B C;exact Zos 10 B j O hk U Q K N I P F E C R
  have lz:=(logs rfl J).2 E;exact ZmH 3 B m O hk U S lz o C N J P F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact ZaS 16 O y lmu E hk m D f V W n C P F B J;exact Zos 7 B O hk y lmu E m U C P F D n J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,f,uv,V,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hv.1
  have K:=h.q.hL
  have M:=h.q.hc
  have P:=h.bi
  have o:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have l:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,W⟩|⟨F,W⟩|⟨F,W⟩:=h.bucket x
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,N,O,s⟩|⟨E,N,O⟩|⟨E,N,O⟩|⟨E,N⟩|⟨E,N,O,s⟩|⟨E,N,O⟩|⟨E,N,O,_⟩|⟨E,N⟩:=one
  have lz:=(logs rfl F).1 N;exact Zaa 5 J h.q.ha E B h.so h.q.hv.2 hw h.b0 x;exact Zaa 12 J h.q.ha E B h.so h.q.hv.2 hw h.b0 x
  have lz:=(logs rfl F).1 N;exact Zos 5 h.so V f la E B hw O lz h.q.hv.2 C M x J;exact Zos 3 E B la N K V f D M C x P I J
  have lz:=(logs rfl F).1 N;exact Zos 4 E B la s V f lz D M C x P I J;obtain S|S:=ubS h.q.hp (by decide) (5);exact Zjq 1 h.b0 la O K V E M D B yn ya S C J x;obtain ⟨Q,R⟩|Q|⟨Q,R,U,n⟩|⟨Q,R,U,n⟩:=h.ueM high;exact Zos 14 O K h.so B V um M S C J F Q P I;exact Zos 6 V f O E l B S h.q.he.1 K M Q P F I;exact ZmH 5 J Q h.so E f O K S C M F P I;exact ZmH 5 J Q h.so E f O K S C M F P I
  have lz:=(logs rfl F).1 N;exact Zos 15 o E V B m O d lz M D C P I F;obtain ⟨S,j⟩|S:=se F E;simp only at j;obtain ⟨Q,R⟩|⟨Q,R,U,n⟩|⟨Q,R,U,n⟩|⟨Q,R,U,n,YA⟩|⟨Q,R,U,n,YA⟩:=h.ubv high;exact Zos 17 o E V B m j K d M Q C P I F;exact ZdC 27 m E U B j K V yn ya M P I f F d;exact Zos 18 o E V B m j K M f C P I d F;exact Zos 20 Q R U f E B m l j K P I M F;exact Zos 20 Q R U f E B m l j K P I M F;exact Zos 19 o S V B m N K d M D C P I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zos 11 y la B m V f K D J W F C P I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zos 12 y la B m V f K D J cm F C P I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain g|g:=ubV hb0 (by decide) (26);exact Zos 13 y la B m V f F K D J W C P I;exact Zos 16 o la g B m V cm y K d D C P I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAL (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 16 d C E -> 0<=d.total 16 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):xXu z:=by
 have h:=pay ⟨4000000500,2000000500,-1065658988,651670238,920941727,-1273851245,-147574065,0,535767451,-2690708,0,386683800,-778240114,0,113726195,0,12297838⟩ (0) (0) ⟨by decide,by decide,by decide,quY⟩
 dsimp only [xXu,holds,coords,qJY,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zOy:MixRules62 .aux 64 ⟨34301449,6250500,-99999980,25185549,24814566,-49999975,-9115447,0,11282403,93750010,0,9350319,-19682842,4456151,1317589,0,435705⟩ 699416:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pole.1
  have E:=h.bi
  have F:=h.cz
  have G:=h.q.hv.1
  have I:=h.q.hL
  have J:=h.q.hv.2
  have M:=h.q.hr
  have d:=h.q.he.1
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,U,Q,kz,YA,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,YH,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨f,O,o,S⟩|⟨f,O,o,S,YB⟩:=uqn (mix) C (by decide);obtain P|⟨P,l,YG,YF,YE,YD⟩:=h.vCases;obtain ⟨N,R⟩|⟨N,R⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩:=h.ucJ;exact Zem 6 C g Q E W U K S D F A N G m;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain x|x:=step53 i (0);exact Zem 16 h.q.hK C Q re K S D j m F A E P x;obtain s|s:=step53 k (-1);exact Zem 12 K S D F A uk g W J B f M s G;exact Zem 13 K S D j m F A C M E W J s x;obtain x|x:=step53 i (0)
  exact Zgi 0 h.limit YC ya C Q re K S D j m F A E P x;obtain s|s:=step53 k (-1);exact Zem 12 K S D F A uk g W J B f M s G;exact Zem 13 K S D j m F A C M E W J s x;exact ZbX 15 g C R V Q E W K S D j m F A P;exact ZbX 15 g C R V Q E W K S D j m F A P;exact ZbX 15 g C R V Q E W K S D j m F A P;exact ZbX 15 g C R V Q E W K S D j m F A P;exact ZbX 15 g C R V Q E W K S D j m F A P;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zem 11 K S D C U E W kz h.q.hi F A B m P;exact Zac 3 ya N l
  obtain P|⟨P,l,YG,YF,YE,YD⟩:=h.vCases;obtain N|N:=step53 i (0);exact Zem 17 h.q.hK U P Q C K YB D S A B m E N;exact Zem 7 C g K D YB S B E U W N A G m;exact Zem 14 K YB D C U E W kz h.q.hi S A B m P;obtain ⟨f,O⟩|⟨f,O,o⟩:=uhz (mix) C (by decide);obtain P|⟨P,l⟩|P:=h.noGPay;exact ZbX 16 az P C Q D O I j B F A E W d G;exact Zem 15 D O I U C Q M F W A E J G P;obtain ⟨N,R⟩|⟨N,R⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩:=h.ucJ;exact Zem 15 D O I U C Q M F W A E J G N
  exact ZbX 14 C R D O I h.limit U E W h.q.hi F A j uv m;exact Zem 9 M C Q U D O I F A j E J G m;exact Zem 9 M C Q U D O I F A j E J G m;exact Zem 9 M C Q U D O I F A j E J G m;exact Zem 9 M C Q U D O I F A j E J G m;exact Zem 10 d C Q U D O I F A j E J G m;exact Zem 21 hz.hw U C E Q W D o I M O A d B
  obtain ⟨f,O⟩:=ugc (mix) C (by decide);exact Zem 22 hz.hw U C E Q W D O I M F A d B
  obtain ⟨f,O⟩:=ugT (mix) C (by decide);exact Zem 23 hz.hw U C E Q W D O I M F A d B;obtain ⟨f,O,o⟩|⟨f,O,o⟩|⟨f,O⟩:=uqo (mix) C (by decide);obtain P|⟨P,l⟩:=h.neg hz;exact Zem 19 uk D C YA E kz W o I h.q.he.2 F j B A;exact Zem 8 YA D C W l o I j B F A E h.q.hi P;exact Zem 18 uk D C YA E kz W o I h.q.he.2 j B O A;exact Zem 20 uk D f YA E kz W O I h.q.he.2 F j B A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,n,x,f,U,j,o,s,d,V,W,ay,Q,l⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hL
  have I:=h.q.hi
  have M:=h.cz
  have N:=h.bi
  have S:=h.so
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩:=cost
  obtain ⟨J,E⟩|⟨J,E,K⟩:=ulh (ucN mix hp) B (by decide);obtain F|F:=hf;exact ZpW 14 C E D S M o n A Q N F R P h.q.hv.2 I;exact Zth 10 B C S F j N P m E D M h.q.he.1 A V W Q R;obtain F|F:=hf;exact ZpW 17 I J C S N P F D K U f M A Q R;exact Zth 11 B C S F K D M j N P I m A V W Q R
  obtain ⟨J,E,K⟩:=uet (ucN mix hp) B (by decide);obtain F|F:=hf;exact ZpW 16 I B S N P F C D K U f M A Q R;exact Zqw 27 B S F j N P m C K D M h.q.he.1 A V W Q R;obtain ⟨J,E,K⟩|⟨J,E⟩:=umh (ucN mix hp) B (by decide);exact ZpW 20 B O S E K f A M P her Q gr R N I;exact ZpW 22 O E D M J Q gr hw her A U P h.q.hv.2 N I
  obtain ⟨J,E⟩:=uqh (ucN mix hp) B (by decide);exact ZpW 19 O E D M B Q gr hw her A U P h.q.he.2 N I
  obtain ⟨J,E⟩:=uqi (ucN mix hp) B (by decide);exact ZpW 18 C E D M B Q gr hw her A U P h.q.he.2 N I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,l,Q,o,n,uk,j,x,W,f,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.so
  have F:=h.cz
  have J:=h.bi
  have K:=h.q.hi
  have N:=h.q.he.1
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain C|C:=h.step U
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;obtain I|I:=ubS h.q.hp (by decide) (33);exact Zli 22 E hk D J I O wx1 wx3 hL F n wx0 B A S W f U;exact ZpW 12 hk E wx1 hL wx3 Q A F B I O N J C K;exact Zti 20 K hk E J D O wx1 hL wx3 o Q F A B wx0 U;obtain D|D:=nu
  exact Zli 23 D hk E n J O S wx3 wx7 wx1 F wx0 B N A W f U;exact Zti 21 K hk E J D O wx3 wx1 wx7 o Q F A B wx0 U;obtain D|D:=nu;exact Zli 24 D hk E n J O S wx3 wx7 wx1 F wx0 B N A W f U;obtain I|I:=ubS h.q.hp (by decide) (15);exact Zti 15 hk I E O h.q.hv.2 J D wx3 wx1 wx7 Q A F B wx0 U;obtain V|V:=step53 k (10);exact ZpW 15 E hk I O wx3 wx7 wx1 Q s F B h.b0 C V S;exact ZpW 21 hs E I O wx3 wx7 Q A wx1 F B V J C K;obtain D|D:=nu;exact Zli 21 hk lmu D E wx2 wx5 O rv F W f J j K A C B s
  obtain I|⟨I,d⟩:=uca nuq;exact Zti 22 K hk E J D O wx2 wx0 wx5 o Q F A B I C;exact ZpW 13 hk E wx2 wx0 wx5 O x j F A B h.q.hr J C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-192+3*U67<=yT:=Zaf 13 y um67
  have w71:-256+2*U67<=yW:=Zaf 11 y2 ur67;obtain P|P:=nu;exact Zli 20 hk y71 w71 lmu P E j n J O K F N A W f m C;obtain D|⟨D,g⟩:=uca nuq;obtain I|I:=ubS h.q.hp (by decide) (15);exact Zti 14 hk I E O h.q.hv.2 J P y71 lmu w71 Q A F m D C;exact Zti 13 hk E y71 lmu w71 Q A F P I O N m C J K;exact Zti 12 hk E y71 w71 D P j J O rv h.q.hr F A m C N
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have J:=h.q.hv.1
  have M:=h.cz
  have P:=h.q.hi
  have Q:=h.bi
  have U:=h.q.hL
  have V:=h.so
  have W:=high.w2
  have f:=h.q.hv.2
  have YD:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨C,F,K,YA⟩|⟨C,F,K⟩|⟨C,F,K⟩|⟨C,F⟩|⟨C,F,K,YA⟩|⟨C,F,K⟩|⟨C,F,K,_⟩|⟨C,F⟩:=one
  obtain ⟨g,m,R,YC⟩:=wcn (extra) C (by decide);exact Zaa 7 J h.q.ha C A V f hw h.b0 hg
  obtain ⟨g,m,R⟩:=wco (extra) C (by decide);exact Zaa 14 J h.q.ha C A V f hw h.b0 hg
  obtain ⟨g,m,R⟩:=uqj (extra) C (by decide);exact Zth 4 A la V C hw j K F R M av B D yn ya hg J
  obtain ⟨g,m⟩:=uqk (extra) C (by decide);exact Zth 0 C V A av Q j J F m U M D E B yn ya hg
  obtain ⟨g,m,R,YC⟩:=uql (extra) C (by decide);obtain O|⟨O,s,YL,YK,YH,YG⟩:=h.vCases;obtain N|N:=ubS h.q.hp (by decide) (25);exact Zth 5 la V C A N j YA YC l B F M D J yn ya hg;exact ZpW 11 C V YA F YC l B M D Q j I O N E;exact Zti 10 C V A YA YC F M D Q B hg j O P s YG
  obtain ⟨g,m,R⟩:=uqm (extra) C (by decide);obtain O|O:=ubS h.q.hp (by decide) (22);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain n|⟨n,YJ,YO,YI,YN,YM⟩:=h.vCases;obtain x|x:=step53 i (0);exact Zti 11 C la A O K R U l B M D J h.q.ha h.b0 hg x;obtain YE|YE:=ubS h.q.hp (by decide) (21);exact Zah 23 YD C V h.b0 A YE f h.q.ha J hg;exact Zth 8 K R U l un M C D A YE j J Q N ay I x;exact Zal 2 YD C YI A O YJ hg;exact ZaH 22 YD C V h.b0 A O f N ya J hg
  obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zth 9 K R U l B M C D A j O E Q N ay P I;exact Zth 1 C V A K R U l B Q j P M D E hg N ya
  obtain ⟨g,m,R,_⟩:=uiO (extra) C (by decide);obtain O|⟨O,s,YL,YK,YH,YG⟩:=h.vCases;obtain ⟨N,S⟩|⟨N,S,o,d⟩|⟨N,S,o,d⟩|⟨N,S,o,d,YF⟩|⟨N,S,o,d,YF⟩:=h.ubv high;exact Zti 27 W av C A lm K F R M N D Q j E I O;obtain n|n:=ubS h.q.hp (by decide) (21);obtain x|x:=step53 i (0);exact Zth 3 A C o n K R F l un M D J Q yn ya hg x;exact Zth 2 A C S K F R M l un D yn ya j Q I f x;exact Zti 16 A C S K R F l un Q P M D n E I O;exact Zth 6 K R F C A lm Q S P l un M D yn ya I O;obtain n|n:=ubS h.q.hp (by decide) (21)
  exact Zak 22 J A S lm n j f hg;exact Zti 23 K F R M l un C D A lm n Q j E I O;exact Zti 26 S C A lm K F R M l un D Q j E I O;obtain ⟨N,S⟩|⟨N,S,o,d⟩|⟨N,S,o,d⟩|⟨N,S,o,d,YF⟩|⟨N,S,o,d,YF⟩:=h.ubv high;exact yk 8 YH N;exact Zti 17 A C W K F R M B s D Q j P YG I O;exact Zag 9 YD o W P s O;exact Zad 0 j W S s O;exact Zad 0 j W S s O
  obtain ⟨g,m⟩:=ued (extra) C (by decide);obtain ⟨O,s⟩|O:=se I C;simp only at s;exact Zti 18 lm C A W s U m l B M Q j P D E I;exact Zti 19 lm O A W F U m l B M Q j P D E I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zti 24 y U y2 M V A lm Q av j P B E YB I un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zti 25 y U y2 M V A lm Q av j P B E cm I un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zth 7 y U y2 V A lm I av j E M B yn ya Q P YB
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem wvY (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):zgj z:=by
 have h:=pay ⟨34301449,6250500,-99999980,25185549,24814566,-49999975,-9115447,0,11282403,93750010,0,9350319,-19682842,4456151,1317589,0,435705⟩ (699416) ⟨by decide,by decide,by decide,zOy⟩
 dsimp only [zgj,holds,coords,zhe,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qsI:JRulesB72 .d .psi 128 ⟨1402091,808453,-4058196,838920,1630662,-2469442,-512432,0,71850,4888659,37783,273812,-944775,2124,87570,1918,29540⟩ 53832 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hv.2
  have E:=h.q.hL
  have G:=h.q.hX
  have J:=h.q.hr
  have K:=h.bi
  have M:=h.limit
  have O:=h.cz
  have Q:=h.pay.pos
  have S:=h.q.he.1
  have YB:=h.q.hi
  have YC:=h.pay.pole.1
  have YK:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,W,U,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,I,m,j⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩:=cost
  obtain ⟨YA,R,g,d⟩|⟨YA,R,g,d,YM⟩:=uqn (mix) F (by decide);obtain ⟨P,V⟩|⟨P,V⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩:=h.ucJ;exact Ziu 4 YK K F U n W re m O j Q d B I un P A;obtain N|N:=ubS h.q.hp (by decide) (0);obtain l|⟨l,YE⟩:=h.neg hz;obtain YG|YG:=step53 i (0);exact Ziu 8 J F U W re m O j Q d B I f A K un YG;obtain YJ|YJ:=step53 k (-1);obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ziu 10 m O j Q d B I YK YA YC A n C uk YG J YJ
  exact Ziu 10 m O j Q d B I YK YA YC A n C uk YG J YJ;exact Ziu 11 m O j Q d B I YC F A W n D J K YJ YG;exact Ziu 9 J W re F m O j Q d B I f A K YB l un;exact Ziu 2 W U kz n N m O j f P Q d B I K YB A;exact Zit 21 F V x U W n m O j Q d f P B I K YB A;exact Zit 21 F V x U W n m O j Q d f P B I K YB A;exact Zit 22 F x U V av n m O j Q d B I f P K YB A;exact Zit 26 YK F s V x U n K O m Q j d B I f P A;exact Zit 27 YK x s V F U K n m O j d B I f P A C;obtain P|P:=step53 k (-1)
  exact Ziu 12 m d j Q YM B YK F I f A n C J uk un P;exact Ziu 3 n K U F W m d j Q YM B I YC P A C un;obtain ⟨YA,R⟩|⟨YA,R,g⟩:=uhz (mix) F (by decide);obtain ⟨P,V⟩|⟨P,V⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩:=h.ucJ;exact Zhl 3 G O V h.pay.floor I R B E az F W U hz.hw J K A D C;exact Zit 24 F rb V G O I B K M W n uv R E f P A S;obtain N|N|N|N|⟨N,o⟩|N|N|N:=h.ucM;exact yk 8 P N;exact gk 0 V N;exact Zhl 19 G O I s R B E F U S N f P A J K D C;exact Zhl 15 G O I N R B E M F U J f P A S K D C
  exact Zhl 14 G O I o R B E M F U re f P A J K D C;exact Zhl 13 G O I N R B E F x U S J f P A K D C;exact Zhl 4 G O N I B R E M F U re f P J K A D C;exact Zhl 6 G O N F U S I B M R E f P K A J D C;exact Zhl 20 G O I s R B E f F M U W n A K D C un;exact Zhl 18 G O I s R B E F x U J n f P A K D C;obtain N|N|N|⟨N,o⟩|N|N|N:=h.zero67;exact yk 8 P N;exact gk 0 V N;exact Zhl 17 G O I N R B E M F U J f P A S K D C;exact Zhl 16 G O I o R B E M F U n f P A J K D C;exact Zrd 0 s N G O I B E R F U S f P J K A D C
  exact Zhl 5 G O N I B R E M F U n f P K A D C J;exact Zhl 7 G O N F U S I B M R E f P K A J D C;obtain N|N|N|⟨N,o⟩|N|N|N:=h.zero67;exact yk 8 P N;exact gk 0 V N;exact Zhl 17 G O I N R B E M F U J f P A S K D C;exact Zhl 16 G O I o R B E M F U n f P A J K D C;exact Zrd 1 s N G O I B E R F U S f P J K A D C;exact Zhl 5 G O N I B R E M F U n f P K A D C J;exact Zhl 7 G O N F U S I B M R E f P K A J D C;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (63);obtain N|⟨N,o⟩|N:=h.noGPay
  exact Zaq 26 S ay P N az F hz.hw D C;exact Zhl 21 G R o h.pay.floor I g B E az F W U hz.hw J K A D C;obtain ⟨l,YE⟩|⟨l,YE⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩:=h.ucJ;exact Zhl 22 G R YE N I B g E az W F U hz.hw J K A D C;exact Zit 23 F N YE G R I B g E f K M W n D uv A un;exact Zhl 26 G R I YD g B E F U S M J f l A K D C;exact Zhl 27 G R I YD g B E f F M U W n A K D C un;exact Zhl 24 G R I YD g B E F YH U J n f l A K D C;exact Zhl 23 G R I YD g B E F U K M W n D f uv A un
  exact Zhl 25 G R I YD g B E F K U M W n D C f A un;exact Zna 4 hz.hw G h.pay.floor YK K U M n R I g B E f A C um P ya
  obtain ⟨YA,R⟩:=ugc (mix) F (by decide);obtain P|⟨P,V⟩|P:=h.noGPay;exact Zae 13 S F P az YK hz.hw h.b0 D C;exact Zhl 2 G O V h.pay.floor I R B E az F W U hz.hw J K A D C;obtain ⟨N,o⟩|⟨N,o⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩:=h.ucJ;exact Zhl 0 U o P az K W F hz.hw n G O I B R E J A S;exact Zit 25 F P o G O I B R E f K M W n uv S A un;exact Zhl 11 G O I YF R B E F U S M J f N A K D C;exact Zhl 12 G O I YF R B E f F M U W n A K D C un;exact Zhl 9 G O I YF R B E F YI U J n f N A K D C
  exact Zhl 8 G O I YF R B E F U K M W n D f uv A un;exact Zhl 10 G O I YF R B E F K U M W n D C f A un
  obtain ⟨YA,R⟩:=ugT (mix) F (by decide);exact Zhl 1 U rb h.pay.floor az F K hz.hw W n D G O I B R E um A;obtain ⟨YA,R,g⟩|⟨YA,R,g⟩|⟨YA,R⟩:=uqo (mix) F (by decide);exact Ziu 6 uv I f F uk YL kz n O R Q B g E K A YB;exact Ziu 7 uv I f F uk YL kz n G R Q B g E K A YB;exact Ziu 5 uv I R f YA uk YL kz n G O Q B E K A YB
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,g,o,f,uk,ur,ue,x,d,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have F:=h.q.hX
  have I:=h.q.he.1
  have K:=h.q.hL
  have N:=h.cz
  have Q:=h.q.hi
  have S:=h.q.hv.1
  have j:=h.so
  have m:=h.q.hv.2
  have s:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩:=cost
  obtain ⟨P,M⟩|⟨P,M,O⟩:=ulh (ucN mix hp) C (by decide);obtain J|J:=hf;exact ZlG 2 F N E M h.pay.floor f D K V B uk l A s U m J Q W;exact ZpR 14 C E M j J F N D K V f U S h.b0 B A x d W I;obtain J|J:=hf;exact Ztf 3 P E j F N s g o U J Q D V O K A I W;exact ZpR 15 C E j J F N D O K V f U S h.b0 B A x d W I
  obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide);obtain J|J:=hf;exact Ztf 1 C j F N s g o U J Q D E V O K A I W;obtain n|n:=h.far1 W more C;exact ZpR 4 C j J N n E D O K V f U S h.b0 B A x d W I;exact ZpR 5 C j J F N E D O K V f U S h.b0 B A x d n I;obtain ⟨P,M,O⟩|⟨P,M⟩:=umh (ucN mix hp) C (by decide);obtain J|J:=hf;exact Ztf 6 C R j F N s g o U J Q D V O M A I W;exact ZpR 6 P R j J F N D O V M f U S h.b0 B A x d W I;exact ZlG 7 F N R h.pay.floor f M K V P gr hw her o U m B A s Q
  obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide);exact ZlG 5 F N R h.pay.floor f M K V C gr hw her o U m B A s Q
  obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide);exact ZlG 4 F N E h.pay.floor f M K V C gr hw her o U m B A s Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S O hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,n,W,s,f,g,x,l,j,m,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have I:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have Q:=h.q.hv.1
  have U:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact ZhS 7 E J hs K hX wx1 B wx3 I hL N C wx0 f O Q A j m S D;exact Zte 26 K hX B J hs wx1 I wx3 O D N hL W E U n A wx0 S;obtain E|E:=nu;exact ZhS 8 E J hs K wx2 wx3 B wx7 I wx1 N C wx0 f O Q A j m S D
  exact Zte 27 K wx2 B J hs wx3 I wx7 O D N wx1 W E U n A wx0 S;obtain E|E:=nu;exact ZhS 9 E J hs K wx2 wx3 B wx7 I wx1 N C wx0 f O Q A j m S D;obtain V|V:=ubS h.q.hp (by decide) (31);exact Zte 18 hk J K wx2 B wx3 I wx7 N wx1 W O E V h.q.he.2 n A wx0 S;exact Ztf 4 K wx2 B J hs wx3 I wx7 N wx1 W s A F O V D U;obtain E|E:=nu;exact ZpR 18 xmu K lmu E f x wx2 B wx5 I J N hs F O rv h.q.hr C A D;exact Ztf 5 K wx1 B J hs wx2 I wx5 O D N wx0 C x U A F d
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-256+2*U67<=yW:=Zaf 12 y2 ur67;obtain P|P:=nu;exact ZhS 6 P J hs K hX y71 B w71 lmu hL o N C f O Q A j m F D;obtain E|⟨E,YA⟩:=uca nuq;exact ZlG 0 K xmu J hs N W P O s n B y71 o w71 lmu E F A D;exact Zte 24 J xmu y71 w71 hs P l O K B o E C F N g d A U
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.q.hX
  have F:=h.q.hv.1
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.pay.pole.1
  have N:=h.pay.pos
  have O:=h.cz
  have R:=h.bi
  have U:=high.w2
  have j:=h.q.hi
  have x:=h.so
  have YC:=h.b0
  have YG:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,P,S,YH⟩|⟨D,P,S⟩|⟨D,P,S⟩|⟨D,P⟩|⟨D,P,S,YH⟩|⟨D,P,S⟩|⟨D,P,S,_⟩|⟨D,P⟩:=one
  obtain ⟨o,f,W,YA⟩:=wcn (extra) D (by decide);exact Zaa 8 F h.q.ha D B x h.q.hv.2 hw YC hg
  obtain ⟨o,f,W⟩:=wco (extra) D (by decide);exact Zaa 15 F h.q.ha D B x h.q.hv.2 hw YC hg
  obtain ⟨o,f,W⟩:=uqj (extra) D (by decide);exact ZpR 11 hw D x B n E O N S J W P M YC av A yn ya hg F
  have ineq:=ex rfl rfl I D
  obtain ⟨o,f⟩:=uqk (extra) D (by decide);obtain V|V:=ubS h.q.hp (by decide) (57);obtain Q|Q:=step53 i (0);exact Zar 0 YG D la B V h.q.ha YC F hg Q;exact ZpR 7 D x B E O N P J K ineq YC ut av yn ya A n F hg Q;obtain Q|⟨Q,YF⟩:=h.cash67;exact Ztf 2 D x E O N P J ineq K R ut Q A I n V C j;exact Zte 15 D av B x E O R N P ineq J K I Q A n j V C
  obtain ⟨o,f,W,YA⟩:=uql (extra) D (by decide);exact ZpR 8 D x B O S YH N YA J P av n F YC M A yn ya hg C
  obtain ⟨o,f,W⟩:=uqm (extra) D (by decide);obtain V|V:=ubS h.q.hp (by decide) (44);exact Zte 16 D x n V B P O S N W J K YC M A av hg F un;obtain Q|Q:=step53 k (83);exact Zte 17 D ut av B x V n P O S N W J K A I YC Q F;obtain g|⟨g,l⟩:=h.cash67;obtain YI|⟨YI,YM,YT,YS,YR,YL⟩:=h.vCases;exact ZpR 9 D B P O S N W J K hg ut g A R j yn ya Q C YI;exact ZlG 1 P O S N W J K D M A R B YM YL I V n YI j;exact Zte 23 x l av B D V n O P S J K W g R I A Q j
  obtain ⟨o,f,W,_⟩:=uiO (extra) D (by decide);obtain ⟨V,m⟩|⟨V,m,YE,YB⟩|⟨V,m,YE,YB⟩|⟨V,m,YE,YB,YO⟩|⟨V,m,YE,YB,YO⟩:=h.ubv high;exact ZpR 21 U m h.pay.floor av R D n lm B E O yn ya S J P W C A I;obtain Q|Q:=ubS h.q.hp (by decide) (42);exact ZpR 12 E O S YB W J P yn ya D ut V A R I U n Q YG F;obtain g|g:=step53 p (399);exact Zte 25 m YE YB D B Q n E O S W J P ut V A R j I;exact Zte 20 B YE D m Q n E O S W g J P ut V A R I j;obtain Q|⟨Q,YF,Yf,YW,YV,YU⟩:=h.vCases
  exact ZpR 13 E O YB S J W P D B lm yn ya ut V R m YG A I Q;exact Zag 9 YG YE U j YF Q;exact ZlG 10 m YB D B lm E O S W J P ut V A R n F C I;obtain Q|Q:=ubS h.q.hp (by decide) (43);exact ZlG 13 m YB R D B lm Q n E O S W J P ut V A F I;exact ZlG 6 E O S YB J P W B ut V R D high.w5 n j A Q C I
  obtain ⟨o,f⟩:=ued (extra) D (by decide);obtain ⟨V,m⟩|V:=se I D;simp only at m;obtain Q|⟨Q,YF⟩:=h.cash67;obtain ⟨g,l⟩|⟨g,l,YJ,YD⟩|⟨g,l,YJ,YD⟩|⟨g,l,YJ,YD,YN⟩|⟨g,l,YJ,YD,YN⟩:=h.ubv high;exact yk 8 Q g;exact Zte 21 B YD D l U E O m J f K ut Q R A n C F I;exact ZlG 8 high.w5 l YD lm D U n E O m J f K R j ut Q A I;exact ZlG 11 l YD D B lm E O m f J K ut Q A R n F C I;exact ZlG 11 l YD D B lm E O m f J K ut Q A R n F C I;exact ZlG 15 U YF av D B lm E O m f J K Q A n C R j I
  exact ZpR 19 U h.pay.floor av V R B lm n yn ya E O P J K f M C A I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YK⟩|d:=hb2 I;exact ZpR 16 d x B E O y N y2 K s av n F YC M A yn ya I C;exact ZpR 10 d x B E O y N y2 s YK av n F YC M A yn ya I C;obtain ⟨o,f⟩|⟨o,f,W,YA⟩|⟨o,f,W,YA⟩|⟨o,f,W,YA,YP⟩|⟨o,f,W,YA,YP⟩:=h.ubv high;exact ZlG 14 U f h.pay.floor R d B lm av n E O un y s y2 K A C I;exact Zte 22 B YA d f U E O y s y2 K ut o R A n C F I;exact ZlG 9 high.w5 f YA lm d U n E O y s y2 K R j ut o A I;exact ZlG 12 f YA d B lm E O y y2 K s ut o A R n F C I
  exact ZlG 12 f YA d B lm E O y y2 K s ut o A R n F C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain d|⟨d,YK,YQ⟩|d:=hb3 I;exact ZpR 17 d x B E O y N y2 K cm av n F YC M A yn ya I C;exact Zte 19 B x R U lm av n O YQ N y cm y2 I YK M A un C;exact ZpR 20 U h.pay.floor av d R B lm n yn ya E O y K cm y2 M C A I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZlG 3 E O x B lm I N y s y2 K R M A av n C j un
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qYP (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xEk z:=by
 have h:=pay ⟨1402091,808453,-4058196,838920,1630662,-2469442,-512432,0,71850,4888659,37783,273812,-944775,2124,87570,1918,29540⟩ (53832) (0) ⟨by decide,by decide,by decide,qsI⟩
 dsimp only [xEk,holds,coords,xK1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zRL:MixRules62 .psi 512 ⟨175518765,155528756,-245700226,54123016,68727222,-122850098,-33259943,0,4722173,280310723,0,17733608,-36739465,4000000002,3627068,34637,2458600⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have E:=h.q.hL
  have F:=h.pay.pole.1
  have G:=h.bi
  have I:=h.q.he.1
  have J:=h.q.hX
  have K:=h.cz
  have O:=h.q.he.2
  have S:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,W,U,kz,YB,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,D,R,Q⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩:=cost
  obtain ⟨n,f,YA,YD⟩|⟨n,f,YA,YD,YL⟩:=uqn (mix) C (by decide);obtain M|⟨M,g,YK,YJ,YI,YH⟩:=h.vCases;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩:=h.ucJ;exact Zkg 13 h.q.hs m ue C U R D Q B G A N M K;exact Zkg 12 h.q.hs C U ue R D Q B G A o m M K;exact ZbD 19 N j o C V R D Q B G O P ay A M K;exact ZbD 19 N j o C V R D Q B G O P ay A M K;exact ZbD 19 N j o C V R D Q B G O P ay A M K
  exact ZbD 19 N j o C V R D Q B G O P ay A M K;exact ZbD 19 N j o C V R D Q B G O P ay A M K;exact ZbD 20 h.limit o P ya ue C U R D Q B G A F M K;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zkg 11 R D Q B G F C W m ez kz M A K;exact Zac 3 ya P g;exact Zkg 0 h.so W YB U C R D Q B G F m A YD;obtain ⟨n,f⟩|⟨n,f,YA⟩:=uhz (mix) C (by decide);obtain M|⟨M,g⟩|M:=h.noGPay;exact Zae 10 I C M az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zkg 5 I S C U W J E D B G M m A K
  obtain ⟨P,s⟩|⟨P,s⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩:=h.ucJ;exact Zkg 5 I S C U W J E D B G P m A K;exact ZbY 19 C s J E D B G o h.limit W ez uv A m K;exact Zkg 6 I S C U W J E D B G o A m K;exact Zkg 6 I S C U W J E D B G o A m K;obtain N|⟨N,V,j,x,YF,YE⟩:=h.vCases;obtain YC|⟨YC,YG⟩:=h.neg hz;exact Zkg 17 hz.hw C U ue J E D B G A o m N K;exact Zkg 2 S C ue J E D B G A o m YC N K;exact ZbY 20 J E D B C G F d W I N V A m K;obtain N|⟨N,V,j,x,YF,YE⟩:=h.vCases
  exact Zkg 1 S C U ue J E D B G A o m N K;exact ZbY 20 J E D B C G F d W I N V A m K;exact Zkg 3 I ue C U W J E D B G o A m K;exact Zkg 4 I S C U W J E D B G F m A f
  obtain ⟨n,f⟩:=ugc (mix) C (by decide);obtain M|⟨M,g⟩|M:=h.noGPay;exact Zae 15 I C M az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Zkg 8 I S C U W J E D B G M m A K;exact Zkg 7 I S C U W J E D B G F m A K
  obtain ⟨n,f⟩:=ugT (mix) C (by decide);exact Zkg 9 I S C U W J E D B G F m A K;obtain ⟨n,f,YA⟩|⟨n,f,YA⟩|⟨n,f⟩:=uqo (mix) C (by decide);obtain M|⟨M,g⟩:=h.neg hz;exact Zkg 10 F uk o D C kz f E B G A M O K;exact Zkg 16 O uv o D C ez g f E B G M A K;exact Zkg 14 uk o J E D B C G YB kz ez O A f;exact Zkg 15 uk o J E D B n G YB kz ez O A K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 R P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,j,n,W,V,m,o,d,g,s,x,ay,Q,rb⟩:=h.basics
  have C:=h.q.hX
  have D:=h.pay.pole.1
  have E:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.he.1
  have N:=h.cz
  have S:=h.so
  have U:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩:=cost
  obtain ⟨K,M⟩|⟨K,M,f⟩:=ulh (ucN mix hp) A (by decide);obtain F|F:=hf;exact Ztj 23 C E B S Q h.bi D o j F R P h.q.hv.2 I N;exact Zot 13 A B S F C E Q U D m R P I j J N;obtain F|F:=hf;exact Ztj 19 V K B S W C E Q U P J F R I N;exact Zot 13 A B S F C E Q U D m R P I j J N
  obtain ⟨K,M,f⟩:=uet (ucN mix hp) A (by decide);obtain F|F:=hf;exact Ztj 27 n A S W C E B Q U P J F R I N;exact Zot 0 A S F C B E Q U D m R P I j J N;obtain ⟨K,M,f⟩|⟨K,M⟩:=umh (ucN mix hp) A (by decide);exact Ztj 20 V A O S W C M Q P J gr R h.bi U N;exact Ztj 24 C E O Q gr K hw her D V P h.q.hv.2 h.bi U N
  obtain ⟨K,M⟩:=uqh (ucN mix hp) A (by decide);exact Ztj 21 V W C E Q A gr hw her O h.bi P h.q.he.2 I N
  obtain ⟨K,M⟩:=uqi (ucN mix hp) A (by decide);exact Ztj 22 V W C E Q A gr hw her B h.bi P h.q.he.2 I N
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,m,V,x,W,s,j,d,f,U,ay,n,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hc
  have F:=h.q.hi
  have I:=h.cz
  have J:=h.b0
  have K:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;obtain N|N:=ubS h.q.hp (by decide) (268);exact Zpl 9 O K hs D N hX wx1 C hL J A W wx0 h.q.hv.1 f U P I;obtain Q|Q:=step53 k (179);exact ZsW 1 K wx0 D W V hk N O hX hL wx1 C E J Q h.q.hv.1 I
  exact Ztk 27 hk wx0 D W V hs N O hX wx1 C hL E Q h.bi J I;exact Zot 15 m V hX K hs hL wx1 C J O B D wx0 P F I;obtain D|D:=nu;exact Zpl 10 hs D K wx2 wx1 wx3 C J A W wx0 f U P O B F I;exact Zot 16 m V wx2 K hs wx1 wx3 C J O B D wx0 P F I;obtain D|D:=nu;exact Zpl 11 hs D K wx2 wx1 wx3 C J A W wx0 f U P O B F I;exact Zot 17 m V wx2 K hs wx1 wx3 C J O B D wx0 P F I;obtain D|D:=nu;exact Zpl 13 xmu wx2 C lmu D K J hs E A f U j O B o F I;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Ztj 25 wx1 K hs wx0 wx2 C J O B A j h.q.hr E F I;exact ZsW 6 s V wx1 K hs wx0 wx2 C J O B h.limit N U E F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain S|S:=nu;exact Zpl 12 S hk K hX y71 lmu hL n A W J f U O E B F I;exact Zot 14 xmu K hs lmu y71 J n S E A j rv O B F I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have F:=h.q.hi
  have J:=h.q.hX
  have M:=h.cz
  have N:=h.q.he.1
  have O:=h.q.hL
  have P:=h.q.hv.1
  have Q:=h.pay.pole.1
  have S:=h.bi
  have U:=high.w2
  have f:=h.so
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have m:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,D,I,YC⟩|⟨B,D,I⟩|⟨B,D,I⟩|⟨B,D⟩|⟨B,D,I,YC⟩|⟨B,D,I⟩|⟨B,D,I,_⟩|⟨B,D⟩:=one
  obtain ⟨g,d,YB,YI⟩:=wcn (extra) B (by decide);exact Zaa 10 P h.q.ha B A f h.q.hv.2 hw j hg
  obtain ⟨g,d,YB⟩:=wco (extra) B (by decide);exact Zaa 17 P h.q.ha B A f h.q.hv.2 hw j hg
  obtain ⟨g,d,YB⟩:=uqj (extra) B (by decide);exact Zot 5 A m f B hw J D I C Q j s hg un P M
  obtain ⟨g,d⟩:=uqk (extra) B (by decide);obtain K|K:=ubS h.q.hp (by decide) (230);exact Zot 6 m f B A K J O D C Q j s P hg un M;exact Zot 7 s B A f o J O D C j E K m N F M
  obtain ⟨g,d,YB,YI⟩:=uql (extra) B (by decide);exact Zot 1 B f A I YC C D j Q s hg m F un N M
  obtain ⟨g,d,YB⟩:=uqm (extra) B (by decide);obtain K|K:=ubS h.q.hp (by decide) (179);obtain R|R:=step53 e (0);exact Zam 18 P B f m j A h.q.ha hg K R;obtain V|⟨V,YG,YP,YF,YO,YN⟩:=h.vCases;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YA|YA:=ubS h.q.hp (by decide) (178);exact Zah 25 h.q.he.2 B f j A YA h.q.hv.2 h.q.ha P hg;exact ZsW 4 s o D O I C B S A n ay F E V YA R M;exact ZsW 5 s o D O I C f B V j A n ya K R hg M;exact Zal 3 h.q.he.2 B YF A K YG hg
  obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain V|V:=step53 k (335);exact ZsW 3 s o D O I C B S A m K N R ay E F M;exact ZsW 2 s B o A K m D O I C S R ay V E F M;obtain V|V:=step53 k (333);exact Ztj 17 uv B o f K m D O I C E j V P M;obtain n|n:=ubS h.q.hp (by decide) (180);obtain YA|⟨YA,YE,YM,YL,YK,YJ⟩:=h.vCases;exact Zot 8 s A o D O I C B S E K V N F YA M;exact Zac 3 ya R YE;exact Ztj 18 uv B o f n m D I C O S E V F M
  obtain ⟨g,d,YB,_⟩:=uiO (extra) B (by decide);obtain ⟨K,W⟩|⟨K,W,x,YD⟩|⟨K,W,x,YD⟩|⟨K,W,x,YD,YH⟩|⟨K,W,x,YD,YH⟩:=h.ubv high;exact Zot 11 N U s B A lm m J I C D S K E F M;obtain R|R:=ubS h.q.hp (by decide) (170);exact ZsW 8 K x o S B U A R J I C D yn ya hg P M;obtain V|V:=step53 p (1694);exact Zot 18 K W x o B A R m J D I C S E F M;obtain n|n:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsW 7 K W o B A R m J D I C S n ay E F M;exact ZsW 0 A K W o B x m J I C D S n ya E F M
  exact Ztj 26 high.w5 K W o B U m J I C D S E F M;exact Zot 12 N K W o B A lm m J I C D S E F M;obtain R|R:=ubS h.q.hp (by decide) (171);exact Zot 19 K W o B S A lm R m J D I C hg P M;exact ZmJ 0 K x o B high.w5 R m J I C D S E F M
  obtain ⟨g,d⟩:=ued (extra) B (by decide);obtain ⟨K,W⟩|K:=se E B;simp only at W;exact Zot 9 s lm o B A U J W C O S m N E F M;exact Zot 10 s lm o K A U J D C O S m N E F M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zot 2 A f U J O y j l E Q s un m F N M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zot 3 A f U J O y j cm E Q s un m F N M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zot 4 A f U J E O y j l Q s un m F N M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTX (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=T0 512 z d+C*z.mix):xzX z:=by
 have h:=pay ⟨175518765,155528756,-245700226,54123016,68727222,-122850098,-33259943,0,4722173,280310723,0,17733608,-36739465,4000000002,3627068,34637,2458600⟩ (0) ⟨by decide,by decide,by decide,zRL⟩
 dsimp only [xzX,holds,coords,xvu,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qvG:Rules53 .a 1024 ⟨99875345,97895237,-95070155,25178775,52014323,-77192957,3297622,0,46236624,10,1403510,12942513,-49196010,15586602,2668340,0,2571279⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.q.hi
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have G:=h.bi
  have I:=h.q.he.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.he.1
  have f:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,U,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  obtain ⟨B,D,o,O⟩|⟨B,D,o,O,n⟩|⟨B,D⟩|⟨B,D,o⟩|⟨B,D⟩|⟨B,D,o⟩|⟨B,D,o⟩|⟨B,D⟩:=cost
  obtain Q|Q:=ubS h.q.hp (by decide) (6);obtain R|R:=ubS h.q.hp (by decide) (0);obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩:=h.ucJ;exact Ztl 14 h.q.hs B P U re E G D O F N K A C;obtain YE|YE:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztl 15 h.q.hs B P U re E G D O V K g A C;obtain YD|YD:=step53 e (0);exact Zfn 7 h.so E D O K V B hz.hw A U g ar YE ya R YD;exact Ztl 16 G E D O K V N B P A re l YD C;exact Zab 21 I W R B S;exact Zab 21 I W R B S;exact Zab 21 I W R B S
  exact Zab 21 I W R B S;exact Zab 21 I W R B S;obtain ⟨N,S⟩|⟨N,S⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩:=h.ucJ;exact Ztl 17 uk B P U R G E um D O K N A C;exact Ztl 9 kz B P U R G E D O K V g A C;exact Ztl 3 l h.so B P U R E D O K V g A C;exact Ztl 10 kz B P R G E D O K V uv g A C;exact Ztl 4 h.so B P R G E D O K V uv g A C;exact Zez 19 h.so m S B P R G uv V N D O K A C;exact Zez 17 B m S av P G D O R M V N K C A;exact Ztl 5 h.so B E D O h.b0 V uv l Q M K A C
  obtain ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩:=h.ucJ;exact Ztl 8 kz B P U ue G E D n O Q g A C;exact Ztl 13 h.q.hK B P U G E D n V O A F C g;exact Zez 21 d j B P G E l I D n O V Q A C;exact Zez 21 d j B P G E l I D n O V Q A C;exact Zez 21 d j B P G E l I D n O V Q A C;exact Zez 22 d YA j B P G D n l I O V Q A C;exact Zez 23 d YA j B P G D n l O V Q I A C;obtain Q|⟨Q,j⟩|Q:=h.noGPay;exact Zae 11 M B Q az h.so hz.hw h.b0 h.q.hv.2 F
  exact Zez 20 j h.pay.floor G J B P ur D av U M K h.q.hr A F;obtain ⟨R,x⟩|⟨R,x⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩:=h.ucJ;exact Zfn 8 x Q G B P l J U h.q.hr D yn ya K M A F;exact Zez 18 B Q x J G D f U l I K V C A g;exact ZiC 2 s G J D f K B P re V R C F h.q.hr A;exact ZiC 3 s G J D B P f U I K V F A C g;exact Zfn 9 re yn ya s B YB P U ue G J D V g K A;obtain N|N|N|⟨N,S⟩|N|N|N:=h.zero67;exact yk 8 R N;exact gk 0 x N;exact Zez 25 N G J D f K B V R P M C F h.q.hr A
  exact Zez 24 S G J D f K V B P U M C A F g;exact ZiC 1 s N J G D K V B A P U M C F g;exact Zez 26 N J G D f K V B P U M C A F g;exact Zez 27 N J G f D K V B P U M C A F g;exact ZiC 0 Q s B G J D K V f U l I A C g;exact Ztl 6 M rb B P U J G V o um D h.q.hv.2 A F;exact Ztl 7 M rb B P U J G V D um K h.q.hv.2 A F;obtain Q|Q:=ubS h.q.hp (by decide) (127);exact Zad 4 F B YC l Q;exact Ztl 18 uk B V kz uv l Q J G E o K A C;exact Ztl 11 kz l uv V uk B YC J G E o D A C;exact Ztl 12 kz l uv V uk B YC J G E D K A C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,j,m,O,R,Q,W,f,n,U,V,x,M,s⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have K:=h.q.hL
  have S:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zfx 17 h.pay.floor D Q h.bi K W O J A S M E P I N C;exact ZrF 3 B h.so E D K Q h.q.hv.1 A J h.b0 S U V I M C N;obtain E|E:=hf;exact Zse 9 B h.so K D F h.b0 S O R P E I M C N;exact ZrF 4 A h.so E D K Q h.q.hv.1 F J h.b0 S U V I M C N;exact Zse 5 B h.so D A F h.b0 M gr S O R P her C I;exact ZrG 1 h.bi h.pay.floor Q K M gr A S O B R hw her P C I
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,S,um,o,V,W,uk,l,n,j,m,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,P⟩|⟨F,P,R,Q⟩|⟨F,P,R,Q⟩|⟨F,P,R⟩:=eqn;obtain E|E:=nu;exact ZgB 13 E hk K B W d hL P A F O N j m U I D C;exact Zfx 18 K hk B hL P O V S E D N A F I C U;obtain E|E:=nu;exact ZgB 14 E hk K B W d P Q A F O N j m U I D C;exact Zfx 19 K hk B P Q O V S E D N A F I C U;obtain E|E:=nu;exact ZgB 15 E hk K B W d P Q A F O N j m U I D C;exact Zfx 20 K hk B P Q O V S E D N A F I C U;obtain E|E:=nu;exact ZrF 2 hk lmu E K W rv n S B R O N A D J I C
  obtain f|⟨f,g⟩:=uca nuq;exact Zfx 21 K hk B F R O V S E D N A f I C J;exact Zse 8 K hk rv n o A B F R O N I C D J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZgB 12 hk lmu y F K B n W j m O N o D C S s J;obtain E|⟨E,x⟩:=uca nuq;exact Zfx 22 K hk B lmu y O V h.q.hv.2 N A F D E s J C;exact Zfx 23 K hk o rv n S B y E O x N s J C D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=high.eq
  have C:=h.pay.pos
  have F:=h.q.hc
  have J:=h.q.hv.2
  have K:=h.q.hv.1
  have M:=h.cz
  have O:=high.w2
  have P:=h.pay.pole.1
  have Q:=h.q.hi
  have R:=h.q.hL
  have U:=h.b0
  have d:=h.bi
  have YA:=h.q.ha
  have YB:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨o,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩:=h.bucket g
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,I,N,YE⟩|⟨D,I,N⟩|⟨D,I,N⟩|⟨D,I⟩|⟨D,I,N,YE⟩|⟨D,I,N⟩|⟨D,I,N,_⟩|⟨D,I⟩:=one;exact Zaa 11 K YA D B YB J hw U g;exact Zaa 18 K YA D B YB J hw U g;exact Zfx 25 hw la D B C I N x m P M K g F A U;exact Zfx 10 D la B C x m R K I P Q M g F U A;obtain S|S:=ubS h.q.hp (by decide) (409);obtain V|V:=step53 i (0);exact Zar 4 A D la B S YA U K g V;exact ZrF 0 D la B C I YE m x J yn ya M g V F U A;exact Zse 6 D YB C I YE U M m uv ie F S A E Q
  obtain S|S:=ubS h.q.hp (by decide) (357);exact Zah 26 A D YB U B S J YA K g;obtain V|V:=ubS h.q.hp (by decide) (358);exact Zfx 11 D la x B R C m N S P Q M U g F A;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zse 7 D YB R C N U V A M m uv J F E Q;exact ZrF 1 D YB B C R N m U M uv um g F Q W ya A;obtain ⟨S,j⟩|⟨S,j,YC,n⟩|⟨S,j,YC,n⟩|⟨S,j,YC,n,YJ⟩|⟨S,j,YC,n,YJ⟩:=h.ubv high;exact ZrG 2 O j h.pay.floor d D B o J x uv I N M F A E;obtain V|V:=step53 p (3394)
  obtain W|W:=ubS h.q.hp (by decide) (340);exact Zaj 8 A o W J K YA g;exact ZrG 8 O n d D YC B x I N W A M m F un E;exact ZrG 7 O n d D YC B x V I N A M m F E un;obtain ⟨V,YF⟩|V|⟨V,YF,YI,YG⟩|⟨V,YF,YI,YG⟩:=h.ueM high;exact yk 8 S V;obtain W|W:=ubS h.q.hp (by decide) (340);exact Zaj 27 A J j o W YA g;exact ZrG 0 n D O B o V d I N M m S Q F E A;exact Zfx 16 B YG D YI d I N ie J m uv un M YF F E;obtain W|W:=ubS h.q.hp (by decide) (341);exact Zaj 22 A J j o W YF g
  exact Zfx 27 YG d I N B D O high.w5 W Q M m S F A E;exact Zfx 26 j n D B o d I N M m S ie J K F E;exact Zfx 26 j n D B o d I N M m S ie J K F E;obtain ⟨S,j⟩|S:=se E D;simp only at j;exact Zfx 12 B h.pay.floor D O o x d Q R m I P M F E A;exact Zfx 13 B h.pay.floor S O o x d Q R m I P M F E A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrG 4 O la B o x m R C y M P Q U A f E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrG 5 O la B o x m R C y M P Q U A cm E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨s,l⟩|⟨s,l,YD,YH⟩|⟨s,l,YD,YH⟩|⟨s,l,YD,YH,YK⟩|⟨s,l,YD,YH,YK⟩:=h.ubv high;exact Zfx 24 YB x la O B o R C y E M s Q U A f;exact ZrG 6 O YD la B x R C y E M m Q U A un f;exact ZrG 3 O la B o x R C y E M m Q U un A f;exact Zfx 15 B YD YB l o ie R C y U E M m s f K;exact Zfx 14 B YB l o R C y U E ie K M m s A f
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xOY (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):xD7 z:=by
 have h:=pay ⟨99875345,97895237,-95070155,25178775,52014323,-77192957,3297622,0,46236624,10,1403510,12942513,-49196010,15586602,2668340,0,2571279⟩ ⟨by decide,by decide,by decide,qvG⟩
 dsimp only [xD7,holds,coords,xIG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zOj:MixRules62 .psi 256 ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,4000000002,4432790,0,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,n,x,av,uk,ur,ue,yn,S,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.limit
  have I:=h.q.hv.2
  have K:=h.cz
  have O:=h.bi
  have j:=h.so
  have g:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,V,l,o,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨C,N,YD,YC⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩:=cost
  obtain ⟨W,R,s,YA⟩|⟨W,R,s,YA,YK⟩:=uqn (mix) C (by decide);obtain J|⟨J,M,Q,m,YJ,YI⟩:=h.vCases;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zbp 4 P h.q.hs ur N D O B V E A h.q.hr J K;obtain d|d:=ubS h.q.hp (by decide) (0);exact Zbp 5 O V j C U d G N D B P S J K;exact Zbp 0 g j C n N D G E B S d A J K;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zbp 3 P N D O B C l E U A J f K;exact Zac 3 S P M;exact Zbp 1 N j D O B G V U f I S A E YA
  obtain ⟨W,R⟩|⟨W,R,s⟩:=uhz (mix) C (by decide);obtain J|⟨J,M⟩|J:=h.noGPay;exact Zae 9 A C J az j hz.hw g I h.q.hv.1;exact ZqL 21 F C G V U f D O J I E S A K;obtain P|⟨P,YB,YH,YG,YF,YE⟩:=h.vCases;exact ZqL 18 C O G V ur U F h.q.hr D B S A P K;exact ZqL 19 F C D O B V E S YB U P A f K;exact ZqL 20 F C G V U f D O B I E S A R
  obtain ⟨W,R⟩:=ugc (mix) C (by decide);exact ZqL 22 F C G V U f D O B I E S A K
  obtain ⟨W,R⟩:=ugT (mix) C (by decide);exact ZqL 26 F C G V U f D O B I E S A K;obtain ⟨W,R,s⟩|⟨W,R,s⟩|⟨W,R⟩:=uqo (mix) C (by decide);obtain ⟨J,M⟩|⟨J,M⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩:=h.ucJ;exact ZqL 23 F x G C o D A O J l I E S K;exact ZqL 27 F G C o O l I D A n S x f K;exact Zbp 2 C Q M j F g D A n E S x f K;exact Zbp 2 C Q M j F g D A n E S x f K;exact Zbp 2 C Q M j F g D A n E S x f K;exact Zbp 2 C Q M j F g D A n E S x f K;exact Zbp 2 C Q M j F g D A n E S x f K
  exact ZqL 24 F n G C o D A O B S l I E R;exact ZqL 25 F n G W o D A O B S l I E K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 M O hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,f,s,R,n,j,x,o,d,m,N,ay,P,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.limit
  have D:=h.q.hi
  have F:=h.q.hL
  have J:=h.q.he.1
  have Q:=h.cz
  have W:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,K⟩|⟨B,K⟩|⟨B,K,V⟩|⟨B,K,V⟩|⟨B,K⟩:=cost
  obtain ⟨E,I⟩|⟨E,I,U⟩:=ulh (ucN mix hp) B (by decide);obtain S|S:=hf;exact ZqN 25 h.b0 h.so B F R P A C N S O J M D Q;exact ZmG 2 B h.so S F j O D h.b0 P A N f J M Q;exact ZqN 26 h.b0 h.so B F R P A C N gr M O J D Q
  obtain ⟨E,I,U⟩:=uet (ucN mix hp) B (by decide);exact ZqN 23 h.b0 h.so B F R P A C N gr M O J D Q;obtain ⟨E,I,U⟩|⟨E,I⟩:=umh (ucN mix hp) B (by decide);exact ZqN 24 h.b0 h.so E R I P A C N gr M O J D Q;exact ZqN 27 M P F R E C hw her h.bi A O W N D Q
  obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide);exact ZmG 0 M P F R B C hw her h.bi A O W N D Q
  obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide);exact ZmG 1 M P F R B C hw her h.bi A O W N D Q
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,j,s,U,o,V,x,W,m,n,O,l,f,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hi
  have F:=h.q.hc
  have I:=h.limit
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;exact ZhM 7 D J hs V hL F wx0 N P C h.q.ha A O Q B K;exact ZhM 4 U hL J F N hs I D wx0 A O P B Q C K;obtain D|D:=nu;exact ZhM 8 D J hs V wx1 F wx0 N P C h.q.ha A O Q B K;exact ZhM 5 U wx1 J F N hs I D wx0 A O P B Q C K
  obtain D|D:=nu;exact ZhM 9 D J hs V wx1 F wx0 N P C h.q.ha A O Q B K;exact ZhM 6 U wx1 J F N hs I D wx0 A O P B Q C K;exact ZmG 3 wx0 J F N hs E A I m j O P B C K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain S|S:=nu;exact ZhM 2 W lmu S J N I f hs rv P C A O E B K;exact ZhM 3 W lmu S J N f hs E A I O rv P C B K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,n,uv,av,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=high.eq
  have D:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hi
  have K:=h.cz
  have M:=h.q.hL
  have O:=high.w2
  have Q:=h.so
  have R:=h.bi
  have S:=h.q.hv.1
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have V:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩:=h.bucket x
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,I,f,YG⟩|⟨B,I,f⟩|⟨B,I,f⟩|⟨B,I⟩|⟨B,I,f,YG⟩|⟨B,I,f⟩|⟨B,I,f,_⟩|⟨B,I⟩:=one
  obtain ⟨m,j,g,YJ⟩:=wcn (extra) B (by decide);exact Zaa 9 S h.q.ha B C Q h.q.hv.2 hw o x
  obtain ⟨m,j,g⟩:=wco (extra) B (by decide);exact Zaa 16 S h.q.ha B C Q h.q.hv.2 hw o x
  obtain ⟨m,j,g⟩:=uqj (extra) B (by decide);exact ZqN 19 C V Q B hw I E A U av o l x S K
  obtain ⟨m,j⟩:=uqk (extra) B (by decide);exact ZqN 11 B Q C M E av V F o A U l D x K
  obtain ⟨m,j,g,YJ⟩:=uql (extra) B (by decide);obtain N|⟨N,P,YB,YA,YF,YI⟩:=h.vCases;exact ZqN 12 B C la Q n I E A V N o U x D K;exact ZqN 13 B Q C I YI E o A U P x V N F K
  obtain ⟨m,j,g⟩:=uqm (extra) B (by decide);obtain N|N:=ubS h.q.hp (by decide) (89);exact ZqN 15 B Q V C N M E A o U av S l x K;obtain ⟨W,d⟩|W|⟨W,d,YD,YE⟩|⟨W,d,YD,YE⟩:=h.ueM high;exact ZqN 16 B av Q C M o E W U x N V F D K;exact ZqN 22 M n B E R A U C W V N D J F K;exact ZqN 14 B Q C M E o V F n l U d D x K;exact ZqN 20 C YD B Q M E n F l U h.q.he.2 o S x K
  obtain ⟨m,j,g,_⟩:=uiO (extra) B (by decide);obtain ⟨N,P⟩|⟨N,P,YB,YA⟩|⟨N,P,YB,YA⟩|⟨N,P,YB,YA,YF⟩|⟨N,P,YB,YA,YF⟩:=h.ubv high;exact ZmG 9 O av B C lm I E V D R U J N F K;obtain W|⟨W,d,YD,YE,YK,YH⟩:=h.vCases;obtain YC|YC:=ubS h.q.hp (by decide) (85);exact ZqN 21 lm B R O V YC I E n h.q.ha l U x S K;exact ZqN 17 C B P I E R n l U F J YC D W K;exact ZqN 18 C B O I YH E R A U J d V F W K;exact ZmG 4 high.w5 P B lm O V I E R n U J l F K;exact ZmG 5 P B C lm I E V D R n U J l F K
  exact ZmG 5 P B C lm I E V D R n U J l F K
  obtain ⟨m,j⟩:=ued (extra) B (by decide);obtain ⟨N,P⟩|N:=se J B;simp only at P;exact ZmG 10 O B C lm M n E V D R A U J F K;exact ZmG 11 O N C lm M n E V D R A U J F K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZmG 7 O Q C lm M n R s J A U V D F K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZmG 8 O Q C lm M n R cm J A U V D F K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZmG 6 O Q C lm M n cm R s A U V D F K
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem FWQ (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):jil z:=by
 have h:=pay ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,4000000002,4432790,0,0⟩ (0) ⟨by decide,by decide,by decide,zOj⟩
 dsimp only [jil,holds,coords,jy8,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qdj:MixRules62 .aux 128 ⟨29112449,3077024,-93096959,22263522,24285083,-46548464,-6848475,8165723,17637758,93096989,0,552552,-19746221,6081042,1194213,0,110243⟩ 931819:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,W,uv,av,uk,ur,ue,n,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.bi
  have E:=h.cz
  have F:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.q.hv.2
  have K:=h.q.hr
  have N:=h.pay.pole.1
  have f:=h.q.he.1
  have d:=h.q.he.2
  have g:=h.q.hi
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,S,P,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,YG,O⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨m,M,s,V⟩|⟨m,M,s,V,YF⟩:=uqn (mix) B (by decide);obtain R|⟨R,YD,YK,YJ,YI,YH⟩:=h.vCases;obtain ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩:=h.ucJ;exact ZjU 26 B n YA P D j S O C V E A G l J;obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain x|x:=step53 i (0);exact Zdp 13 h.q.hK J n B P re W O V C E A D x R;obtain YB|YB:=step53 k (-1);exact Zdp 6 n O V C E A YA N m uk j I K G YB;exact Zdp 18 J n W O V C E B A K D YB j I x;obtain x|x:=step53 i (0)
  exact Zdp 17 h.limit ya J YC B P re W O V C E A D x R;exact ZjU 27 B J YC YA W O V C j I E D A K x;exact Zdp 0 B J W Q U P O V C D j g E ay A R;exact Zdp 0 B J W Q U P O V C D j g E ay A R;exact Zdp 1 B J W Q U P O V C D j d E ay A R;exact Zdp 1 B J W Q U P O V C D j d E ay A R;exact Zdp 1 B J W Q U P O V C D j d E ay A R;exact Zdp 5 n O V B S l C D j kz g E A N R;exact Zdp 16 re B n YA P S j D O l C YF V A N;obtain ⟨m,M⟩|⟨m,M,s⟩:=uhz (mix) B (by decide);obtain R|⟨R,YD⟩|R:=h.noGPay
  exact Zae 8 f B R az YA hz.hw h.b0 I G;exact Zdp 10 n C B S P K M F E A D j f G R;obtain ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩:=h.ucJ;exact Zdp 9 n C B S P K j M F E A D I G J;exact Zdp 2 B Q C M F D h.limit j S f E uv ay A W l;exact Zdp 12 K n B P S C M F E A D I G W l;exact Zdp 12 K n B P S C M F E A D I G W l;exact Zdp 12 K n B P S C M F E A D I G W l;exact Zdp 12 K n B P S C M F E A D I G W l;exact Zdp 12 K n B P S C M F E A D I G W l;exact Zdp 11 n C s F B D P j S W N M f K A
  obtain ⟨m,M⟩:=ugc (mix) B (by decide);exact Zdp 8 n C M F E B D P j S W N f K A
  obtain ⟨m,M⟩:=ugT (mix) B (by decide);exact Zdp 7 n C M F E B D P j S W N f K A;obtain ⟨m,M,s⟩|⟨m,M,s⟩|⟨m,M⟩:=uqo (mix) B (by decide);obtain R|⟨R,YD⟩:=h.neg hz;exact Zdp 14 uk n W C s F B YA D j d E A G R;exact Zdp 15 d av ay n W C B j YD F s E A D R g;exact Zdp 3 YA uk n W C B YE kz j s F D g M A;exact Zdp 4 YA uk n W C m YE kz j M F D g E A
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U P hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,o,s,O,f,V,x,n,d,R,m,W,Q,l⟩:=h.basics
  have C:=h.q.hi
  have E:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have S:=h.q.hv.2
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩:=cost
  obtain ⟨F,D⟩|⟨F,D,K⟩:=ulh (ucN mix hp) A (by decide);obtain I|I:=hf;exact ZlH 3 B D E j M V O W P S h.q.hK h.pay.pole.1 N I C Q U;exact ZlH 12 V A O B j I D E N P C M R h.q.he.1 h.q.ha Q U;obtain I|I:=hf;exact ZlH 21 F B j P V R K E N I C M O W h.pay.pole.1 Q U;exact ZlH 13 V A O B j I K E N P C M R h.q.he.1 h.q.ha Q U
  obtain ⟨F,D,K⟩:=uet (ucN mix hp) A (by decide);exact ZlH 14 V W A j R O B E K M P her N Q gr U C;obtain ⟨F,D,K⟩|⟨F,D⟩:=umh (ucN mix hp) A (by decide);exact ZlH 17 V W A J j R O D K M P her N Q gr U C;exact ZlH 20 f R O J D E Q gr M F hw her P S N C
  obtain ⟨F,D⟩:=uqh (ucN mix hp) A (by decide);exact ZlH 19 f R O J D E Q gr M A hw her P S N C
  obtain ⟨F,D⟩:=uqi (ucN mix hp) A (by decide);exact ZlH 18 f R O B D E Q gr M A hw her P S N C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U Q hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,S,x,V,uk,f,l,P,ya,j,d,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.so
  have F:=h.cz
  have I:=h.bi
  have J:=h.q.he.1
  have N:=h.q.hi
  have s:=h.q.ha
  have g:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain C|C:=h.step U
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 C;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;obtain K|⟨K,o,YG,YF,YE,n⟩:=h.vCases;obtain O|O:=ubS h.q.hp (by decide) (67);exact ZjY 19 E V S hk D I O Q wx1 hL wx3 F wx0 h.q.hv.1 P B s U;exact ZlH 15 V j hk E P S wx1 hL wx3 F B I Q C K O J
  exact ZjY 23 D hk E wx1 hL wx3 F wx0 I P U B Q N A K o n;exact ZjY 21 x hk P E S wx1 wx3 hL Q g F I D N wx0 B U;obtain D|D:=nu;exact ZjY 24 D hk E wx3 wx1 wx7 F I Q V wx0 P s S A U B J;exact ZjY 22 x hk P E S wx3 wx7 wx1 Q g F I D N wx0 B U;obtain D|D:=nu;exact ZjY 25 D hk E wx3 wx1 wx7 F I Q V wx0 P s S A U B J;obtain K|K:=ubS h.q.hp (by decide) (31);exact ZjY 20 V j hk K E P S Q g I D wx3 wx1 wx7 F B wx0 U;obtain O|⟨O,YD,YC,YB,YA,m⟩:=h.vCases;exact ZlH 16 V j hk E P S wx3 wx1 wx7 F B I Q C K O J
  exact ZjX 24 hk P E wx3 wx7 wx1 F I B A C K Q O N m;obtain D|D:=nu;exact ZjY 18 hk lmu D E wx2 wx5 P V Q J F I f N h.q.hr C B A;exact ZjX 25 hk P E wx2 wx5 wx0 Q l f h.q.hr F I B N A C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-384+3*U67<=yT:=Zaf 10 y um67
  have w71:-512+2*U67<=yW:=Zaf 8 y2 ur67;obtain W|W:=nu;exact ZjY 16 hk y71 w71 lmu W E f I V Q h.q.hv.1 P s F J A d C;exact ZjY 17 hk P E y71 w71 lmu Q rv W f S I N F A d C
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,d,uk,ur,ue,o,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have F:=h.q.he.1
  have J:=h.cz
  have K:=h.q.hv.1
  have M:=h.pay.pole.1
  have P:=h.bi
  have Q:=h.q.ha
  have S:=h.q.hL
  have V:=h.q.hi
  have m:=h.so
  have YE:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,E,I,g⟩|⟨B,E,I⟩|⟨B,E,I⟩|⟨B,E⟩|⟨B,E,I,g⟩|⟨B,E,I⟩|⟨B,E,I,_⟩|⟨B,E⟩:=one
  obtain ⟨s,W,O,YD⟩:=wcn (extra) B (by decide);exact Zaa 8 K Q B A m h.q.hv.2 hw h.b0 hg
  obtain ⟨s,W,O⟩:=wco (extra) B (by decide);exact Zaa 15 K Q B A m h.q.hv.2 hw h.b0 hg
  obtain ⟨s,W,O⟩:=uqj (extra) B (by decide);exact ZlH 7 d A la j m B hw f I E O J o C Q hg K
  obtain ⟨s,W⟩:=uqk (extra) B (by decide);exact ZjX 23 B m A E S W J P f d o Q j M hg C F
  obtain ⟨s,W,O,YD⟩:=uql (extra) B (by decide);obtain N|N:=ubS h.q.hp (by decide) (51);exact ZlH 8 d la j m B f N A g E YD J o C K Q hg;exact ZlH 4 d B m A j g YD E J ay C N f F P V D
  obtain ⟨s,W,O⟩:=uqm (extra) B (by decide);obtain N|N:=ubS h.q.hp (by decide) (44);exact ZlH 9 d la j m B f N A I S O J o C K Q hg;obtain R|R:=step53 k (83);exact ZlH 6 d B j A m N f I S O J ay C h.b0 D R K;obtain U|⟨U,YG,YL,YK,YJ,YF⟩:=h.vCases;exact ZlH 5 d B A j I S O D P V o Q J C R F U;exact ZlH 24 I O S J o B C P M A N f U YG YF V D
  obtain ⟨s,W,O,_⟩:=uiO (extra) B (by decide);obtain N|⟨N,YA,YO,YN,YM,YI⟩:=h.vCases;obtain ⟨R,n⟩|⟨R,n,YC,YB⟩|⟨R,n,YC,YB⟩|⟨R,n,YC,YB,YH⟩|⟨R,n,YC,YB,YH⟩:=h.ubv high;exact ZlH 22 I E O B d A l o ay J C R P f F D N;obtain U|U:=ubS h.q.hp (by decide) (42);exact ZlH 2 l R j B P YE f U I O E o Q J D C K;exact ZlH 1 A R o B n j I O E P V J C U F D N;exact ZlH 26 R j I O E B A l P n V J o Q C D N;obtain U|U:=ubS h.q.hp (by decide) (43);exact ZlH 27 R n j B P A l U f I O E J ay D C K
  exact ZlH 25 R j I E O J B A high.w5 ay C P f D U F N;obtain U|U:=ubS h.q.hp (by decide) (43);exact ZlH 27 R n j B P A l U f I O E J ay D C K;exact ZlH 25 R j I E O J B A high.w5 ay C P f D U F N;exact ZjX 26 A B YE I E O o YA J C M P f V D YI N
  obtain ⟨s,W⟩:=ued (extra) B (by decide);obtain ⟨N,YA⟩|N:=se D B;simp only at YA;exact ZjX 27 A B YE l o d P f YA j M S W J C F D;exact ZlH 0 A N YE l o d P f E j M S W J C F D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZlH 10 d j y S m A l f F y2 J o P V Q x D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZlH 11 d j y S m A l f F y2 J o P V Q cm D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZlH 23 y S y2 m A l D o P d f V J un F M x
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWA (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):xDZ z:=by
 have h:=pay ⟨29112449,3077024,-93096959,22263522,24285083,-46548464,-6848475,8165723,17637758,93096989,0,552552,-19746221,6081042,1194213,0,110243⟩ (931819) ⟨by decide,by decide,by decide,qdj⟩
 dsimp only [xDZ,holds,coords,xvq,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qf2:JRulesB72 .z .psi 256 ⟨30409480,26907273,-32899672,8182003,18469618,-26651481,1716665,0,12156142,10,647202,2924940,-17877597,0,2530319,460039,153925⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have E:=h.pay.pos
  have F:=h.q.hi
  have G:=h.q.hv.1
  have I:=h.bi
  have K:=h.q.he.2
  have P:=h.q.hL
  have S:=h.q.hX
  have n:=h.q.hr
  have l:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,f,Q,kz,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,D,N,M⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩:=cost
  obtain ⟨W,V,g,YA⟩|⟨W,V,g,YA,YG⟩:=uqn (mix) B (by decide);obtain J|⟨J,d,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨O,R⟩|⟨O,R⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩:=h.ucJ;obtain s|⟨s,YB⟩:=h.cash67;exact yk 6 O s;exact Zhm 14 h.q.hs x B Q ue M I F E N D O A C J;obtain s|s:=ubS h.q.hp (by decide) (0);exact Zhm 13 h.q.hs B Q re M N E I D m O A C F J;exact Zhm 8 h.so B M E N I D s K m O A C F J;exact Zfg 2 B R U Q M N E I D m O A C K F J;exact Zfg 2 B R U Q M N E I D m O A C K F J
  exact Zfg 2 B R U Q M N E I D m O A C K F J;exact Zfg 5 U j R B Q M I F N D J m O A C K;exact Zfg 6 U j R B Q M N I D o F G m O A C;exact Zhm 9 M N E B I h.pay.pole.1 D f o kz A C F un J;exact Zhm 7 h.so B Q f ue M N E I h.pay.pole.1 D A C F un;obtain ⟨W,V⟩|⟨W,V,g⟩:=uhz (mix) B (by decide);obtain J|⟨J,d⟩|J:=h.noGPay;exact Zae 9 l B J az h.so hz.hw h.b0 h.q.hv.2 G;exact Zfg 3 o d h.pay.floor av I B f Q hz.hw D S P G n A C;exact Zfg 4 o J I m av f B Q hz.hw D S P n A C G;obtain J|⟨J,d⟩|J:=h.noGPay
  exact Zae 9 l B J az h.so hz.hw h.b0 h.q.hv.2 G;exact Zfg 3 o d h.pay.floor av I B f Q hz.hw D S P G n A C;exact Zfg 4 o J I m av f B Q hz.hw D S P n A C G
  obtain ⟨W,V⟩:=ugc (mix) B (by decide);exact Zfg 8 rb D S h.pay.floor av I B f hz.hw o l n P G A C
  obtain ⟨W,V⟩:=ugT (mix) B (by decide);exact Zfg 7 rb D S h.pay.floor av I B f hz.hw o l n P G A C;obtain ⟨W,V,g⟩|⟨W,V,g⟩|⟨W,V⟩:=uqo (mix) B (by decide);exact Zhm 10 D V E m B x uk uv o K P I A C F;exact Zhm 11 D S E m B x uk uv o K P I A C F;exact Zhm 12 D S E m W x uk uv o K P I A C F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,s,n,S,U,x,d,g,j,m,ay,R,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.q.hv.2
  have K:=h.pay.pos
  have N:=h.q.hi
  have V:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩:=cost
  obtain ⟨M,P⟩|⟨M,P,f⟩:=ulh (ucN mix hp) C (by decide);obtain O|O:=hf;exact ZlI 27 n lf E h.pay.floor F U V O x J S s I A R D W;exact Zgv 16 C E h.so O U h.q.hv.1 F K I h.b0 B j m N R A D W;obtain O|O:=hf;exact ZqG 17 h.so E M F K V I S J O N B A R D W;exact Zgv 16 C E h.so O U h.q.hv.1 F K I h.b0 B j m N R A D W
  obtain ⟨M,P,f⟩:=uet (ucN mix hp) C (by decide);exact ZqG 13 C h.so E F K V I S J B R gr her D A N;obtain ⟨M,P,f⟩|⟨M,P⟩:=umh (ucN mix hp) C (by decide);exact ZqG 19 h.so Q C F K V P B S o R gr her D A N;exact Znm 5 Q F h.pay.floor U I B M R gr A hw her D S J V h.b0
  obtain ⟨M,P⟩:=uqh (ucN mix hp) C (by decide);exact ZlI 25 Q F h.pay.floor U I V B C R gr A hw her D S J N
  obtain ⟨M,P⟩:=uqi (ucN mix hp) C (by decide);exact ZlI 24 E F h.pay.floor U I V B C R gr A hw her D S J N
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev O g hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,W,o,f,Q,V,s,n,j,S,U,l,m,d⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have K:=h.so
  have N:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step O
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl F).1 hL;obtain I|I:=nu;exact Zqq 10 I hk K wx1 V N C hX h.b0 B wx0 lh S U J E O A D;exact ZlI 18 K hk wx1 h.bi I E C hX lh B Q W wx0 A J D O;obtain I|I:=nu;exact Zqq 11 I hk K wx3 V N C wx2 h.b0 B wx0 wx1 S U J E O A D;exact ZlI 19 K hk wx3 h.bi I E C wx2 wx1 B Q W wx0 A J D O;obtain I|I:=nu;exact Zqq 12 I hk K wx3 V N C wx2 h.b0 B wx0 wx1 S U J E O A D;exact ZlI 20 K hk wx3 h.bi I E C wx2 wx1 B Q W wx0 A J D O
  have lz:=(logs rfl F).2 wx0;exact ZqG 18 K Q hk f rv j wx2 C wx1 h.bi lz E A J D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67;obtain P|P:=nu;exact Zqq 9 hs P K y71 lmu xmu hX V N h.b0 C B S U E m A D F;exact ZlI 21 Q y71 xmu hk hs lmu f P j rv C h.bi E m F A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have E:=h.pay.pole.1
  have I:=h.q.hv.2
  have J:=h.q.hv.1
  have K:=h.q.hc
  have M:=h.q.hX
  have N:=h.pay.pos
  have Q:=h.q.hL
  have S:=high.w2
  have U:=h.bi
  have V:=h.q.hi
  have YA:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,O,P,d⟩|⟨D,O,P⟩|⟨D,O,P⟩|⟨D,O⟩|⟨D,O,P,d⟩|⟨D,O,P⟩|⟨D,O,P,_⟩|⟨D,O⟩:=one
  have lz:=(logs rfl F).1 O
  obtain ⟨x,s,YB,YL⟩:=wcn (extra) D (by decide);exact Zaa 9 J h.q.ha D B h.so I hw YA hg
  obtain ⟨x,s,YB⟩:=wco (extra) D (by decide);exact Zaa 16 J h.q.ha D B h.so I hw YA hg
  have lz:=(logs rfl F).1 O
  obtain ⟨x,s,YB⟩:=uqj (extra) D (by decide);exact ZlI 22 hw la D B P M N av ut J E lz A K YA hg C
  obtain ⟨x,s⟩:=uqk (extra) D (by decide);exact Zgv 12 D la B av yn ya O J M N Q E V K YA hg A C
  have lz:=(logs rfl F).1 O
  obtain ⟨x,s,YB,YL⟩:=uql (extra) D (by decide);obtain R|R:=ubS h.q.hp (by decide) (102);exact Zgv 13 D la B av yn ya d J N P E lz V K YA hg A C;obtain W|⟨W,YF,YJ,YI,YH,YE⟩:=h.vCases;exact ZqG 14 D h.so d N P U lz R C ut A K um F V W;exact ZlI 26 d P N D U E lz B R ie YF A K I F YE V
  obtain ⟨x,s,YB⟩:=uqm (extra) D (by decide);obtain R|R:=ubS h.q.hp (by decide) (90);obtain W|W:=ubS h.q.hp (by decide) (89);exact Zgv 15 P O N la D av B yn ya Q E J W A K YA hg C;exact ZqG 15 D h.so P N O U Q W C ut uv I A K F V;exact ZqG 16 D h.so P N O U Q R C uv I E A K F V
  have lz:=(logs rfl F).1 O
  obtain ⟨x,s,YB,_⟩:=uiO (extra) D (by decide);obtain ⟨R,f⟩|⟨R,f,YC,o⟩|⟨R,f,YC,o⟩|⟨R,f,YC,o,YK⟩|⟨R,f,YC,o,YK⟩:=h.ubv high;exact Znm 7 S f h.pay.floor av D B l P M U lz K I J A C F;exact Znm 4 YC o B D S P M lz U I ut R A K C J F;exact Znm 0 high.w5 l o D B S I U P M lz ut R A K C F;exact Znm 2 f o D B l P M lz U ut R A K ie C J F;exact Znm 1 f o D B l P M lz U ut R A K ie I J F
  obtain ⟨x,s⟩:=ued (extra) D (by decide);obtain ⟨R,f⟩|R:=se F D;simp only at f;exact Znm 6 S h.pay.floor D B l av f M Q U E I J A K C F;obtain W|⟨W,YF,YJ,YI,YH,YE⟩:=h.vCases;obtain ⟨m,j⟩|⟨m,j,YD,n⟩|⟨m,j,YD,n⟩|⟨m,j,YD,n,YG⟩|⟨m,j,YD,n,YG⟩:=h.ubv high;exact Znm 8 S j h.pay.floor av R B l O M Q U K I J A C F;exact ZlI 23 j n B R S O M U I Q ut m A K C J F;exact Zgv 14 O n M Q U R B l yn ya j ut m A K C F W;exact Znm 3 j n R B l O M Q U ut m A K ie I J F;exact Znm 3 j n R B l O M Q U ut m A K ie I J F
  exact ZlI 17 B h.pay.floor R S O M Q YF U E I A K F YE C W
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znm 9 S la B l av y M un N Q YA E V A g F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znm 10 S la B l av y M un N Q YA E V A cm F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Znm 11 S la B l av y M un N F Q E U A YA g C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qyy (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jdd z:=by
 have h:=pay ⟨30409480,26907273,-32899672,8182003,18469618,-26651481,1716665,0,12156142,10,647202,2924940,-17877597,0,2530319,460039,153925⟩ (0) (0) ⟨by decide,by decide,by decide,qf2⟩
 dsimp only [jdd,holds,coords,qNJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qsD:JRulesB72 .z .skip 128 ⟨752551461,752551461,-837010705,271642304,404699505,-609589581,-40185355,-16688020,261748656,1030830192,0,198945066,-356318951,4000000002,54385073,0,3348778⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,V,um,j,uv,av,uk,ur,o,yn,S,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.limit
  have E:=h.q.hi
  have F:=h.q.hc
  have G:=h.pay.pole.1
  have I:=h.q.hL
  have J:=h.cz
  have M:=h.q.hv.1
  have N:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,K,O,g,x,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,C,l,U⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain Q|⟨Q,n,YD,YC,YB,YA⟩:=h.vCases;obtain P|P:=ubS h.q.hp (by decide) (0);obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbV 26 h.q.hs m K B O d U Q C G F E J;exact ZbV 19 U K B O d D m S C M F G E J;exact ZbV 18 K B h.so j U D S C h.b0 F P h.q.he.2 E Q J;exact ZbV 20 U S n B C F G K s V g E Q J;obtain Q|⟨Q,n⟩|Q:=h.noGPay;exact Zae 8 h.q.he.1 B Q az h.so hz.hw h.b0 h.q.hv.2 M;exact ZbV 23 C D S B O K o N I V F E Q J
  obtain ⟨P,R⟩|⟨P,R⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩:=h.ucJ;exact ZbV 23 C D S B O K o N I V F E P J;exact ZbV 17 B R C S I D K s h.q.he.2 F j E V J;exact ZbV 24 C D S B O K N I F j E M V J;exact ZbV 24 C D S B O K N I F j E M V J;exact ZbV 24 C D S B O K N I F j E M V J;exact ZbV 24 C D S B O K N I F j E M V J;exact ZbV 24 C D S B O K N I F j E M V J;exact ZbV 22 C D S B O K o N I V F E G J;exact ZbV 21 C D S B O K o N I V F E G J;exact ZbV 25 C D S I s g B x uk j G F E J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,U,S,O,Q,W,V,j,m,f,K,s,N,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hL
  have F:=h.limit
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩:=cost
  obtain J|J:=hf;exact Ztm 3 h.b0 h.so C F K E h.pay.pole.1 N V M J D Q U P R;exact Ztm 0 W B O C h.so J K E M D h.q.ha h.b0 N h.q.he.1 P R;exact Ztm 4 h.q.he.1 S B h.so O M C F K E h.b0 N gr P D R;exact Ztm 7 S B I ef O F K M her E h.b0 N gr P D R;exact Ztm 2 Q O I F K E N gr B hw her M h.q.he.2 D R;exact Ztm 1 Q O C F K E N gr B hw her M h.q.he.2 D R
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,f,m,j,x,n,ue,d,R,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have D:=h.q.hi
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  have Q:=h.limit
  have S:=h.pay.pole.1
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step V
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,W,P⟩|⟨C,I,W,P⟩|⟨C,I,W⟩:=eqn
  have lh:=(logs rfl F).1 hL;obtain E|E:=nu;exact Zsh 16 j E hk K f I R U C lh J D o O V B N;exact Zsh 19 B m hk K f U I Q R lh O J E C D V N;obtain E|E:=nu;exact Zsh 17 j E hk K f P R U C I J D o O V B N;exact Zsh 20 B m hk K f U P Q R I O J E C D V N;obtain E|E:=nu;exact Zsh 18 j E hk K f P R U C I J D o O V B N;exact Zsh 21 B m hk K f U P Q R I O J E C D V N
  have lz:=(logs rfl F).2 C;exact Ztm 6 h.q.hs K hk Q n rv W R O lz S J B D F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zsh 23 x y lmu C K hs n j R D o O S s B F N;exact Zsh 22 h.q.hs K hk y Q lmu C n rv U R O S s F D N
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,m,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.q.hc
  have F:=h.q.he.1
  have J:=h.q.hv.1
  have M:=h.q.hi
  have N:=h.cz
  have O:=h.q.ha
  have Q:=high.w2
  have R:=h.q.hL
  have f:=h.so
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have o:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩:=h.bucket d
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,P,I,s⟩|⟨C,P,I⟩|⟨C,P,I⟩|⟨C,P⟩|⟨C,P,I,s⟩|⟨C,P,I⟩|⟨C,P,I,_⟩|⟨C,P⟩:=one
  have lz:=(logs rfl D).1 P;exact Zaa 8 J O C B f h.q.hv.2 hw j d;exact Zaa 15 J O C B f h.q.hv.2 hw j d
  have lz:=(logs rfl D).1 P;exact ZlJ 21 m hw W o f C B I V lz E O j d J N;exact ZlJ 17 m C W f B P V R o E M O j d F N
  have lz:=(logs rfl D).1 P;obtain K|K:=ubS h.q.hp (by decide) (51);exact ZlJ 20 m o W f C B K s V lz E J j O d N;exact ZlJ 18 m C B f W s V lz j E o K F D M N;obtain K|K:=ubS h.q.hp (by decide) (44);exact ZlJ 16 o f C B K I V R m E h.pay.pole.1 J O j d N;obtain S|S:=step53 k (83);exact ZlJ 19 m C W B f K o I V R E D j S J N;obtain l|⟨l,YC,YH,YG,YF,YB⟩:=h.vCases;exact ZlJ 27 m W I V B C R E D K S F M l N;exact Ztm 5 I V R C E h.pay.pole.1 B YC YB D K o l M N
  have lz:=(logs rfl D).1 P;obtain ⟨K,U⟩|⟨K,U,g,YA⟩|⟨K,U,g,YA⟩|⟨K,U,g,YA,YE⟩|⟨K,U,g,YA,YE⟩:=h.ubv high;exact Ztm 8 Q C m B x I V lz K E o F D M N;obtain S|S:=ubS h.q.hp (by decide) (42);exact Ztm 10 K W I V lz C E Q x S h.q.he.2 d J O N;exact ZlJ 15 B K g W C U S o I V lz E D M N;exact ZlJ 14 B C Q x m U I V lz W un E D M N;obtain S|⟨S,YD,YL,YK,YJ,YI⟩:=h.vCases;exact Ztm 11 K U W C B x I V lz E o D S F N;exact Zad 0 o Q U YD S;obtain S|S:=ubS h.q.hp (by decide) (43)
  exact Ztm 12 K U W C B x S o I V lz d E J N;exact Ztm 9 K W I V B C high.w5 lz S o F E D M N;obtain ⟨K,U⟩|K:=se D C;simp only at U;exact ZlJ 23 m W U C Q x O V R E D F M J N;exact ZlJ 22 m W P K Q x O V R E D F M J N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlJ 24 m W y V f Q B x R j M O n D F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlJ 25 m W y V f Q B x R j M O cm D F N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlJ 26 m W y V f Q B x D R j M O n F N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDx (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 128 d C E -> 0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jkU z:=by
 have h:=pay ⟨752551461,752551461,-837010705,271642304,404699505,-609589581,-40185355,-16688020,261748656,1030830192,0,198945066,-356318951,4000000002,54385073,0,3348778⟩ (0) (0) ⟨by decide,by decide,by decide,qsD⟩
 dsimp only [jkU,holds,coords,zRp,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end uga.Frame
section
namespace ube.ubf
theorem zY0:JRulesB72 .z .psi 512 ⟨161848465,159375500,-249999980,54554393,70445722,-124999975,-5380437,0,49879341,295086967,0,32532612,-67817815,317703,10225544,809784,448369⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.he.1
  have G:=h.q.hL
  have I:=h.bi
  have J:=h.q.hX
  have K:=h.cz
  have R:=h.pay.pole.1
  have W:=h.q.hr
  have o:=h.q.hv.2
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,Q,N,l,g,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨B,E,V,U⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩:=cost
  obtain ⟨m,f,d,YB⟩|⟨m,f,d,YB,YG⟩:=uqn (mix) B (by decide);obtain P|⟨P,YA,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩:=h.ucJ;exact Zjr 6 uk Q B N re K U V I E M D P C;exact Zjr 5 h.q.hs M n B N re K U V I E D C P;exact ZaK 19 M S n O B N K U V I E D s C P;exact ZaK 19 M S n O B N K U V I E D s C P;exact ZaK 19 M S n O B N K U V I E D s C P;exact ZaK 19 M S n O B N K U V I E D s C P;exact ZaK 19 M S n O B N K U V I E D s C P
  exact Zjr 4 K U V I B E R D Q x ez l P C;exact Zhe 25 ue Q l N B U YB V I E R D x C;obtain ⟨m,f⟩|⟨m,f,d⟩:=uhz (mix) B (by decide);obtain P|⟨P,YA⟩|P:=h.noGPay;exact Zae 10 F B P az h.so hz.hw h.b0 o h.q.hv.1;exact Zhe 27 F W B N Q K E J I G P D x C;exact Zhe 26 F W B N Q K E J I G R D x C;exact Zjr 0 F W B N Q E f J I G R D x C
  obtain ⟨m,f⟩:=ugc (mix) B (by decide);obtain P|⟨P,YA⟩|P:=h.noGPay;exact Zae 15 F B P az h.so hz.hw h.b0 o h.q.hv.1;exact Zjr 1 F W B N Q K E J I G P D x C;obtain ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩:=h.ucJ;exact Zjr 1 F W B N Q K E J I G M D x C;exact ZaK 18 B O K E J I G n D h.limit Q ez uv C x;exact Zjr 2 F W B N Q K E J I G n D C x;exact Zjr 2 F W B N Q K E J I G n D C x;exact Zjr 2 F W B N Q K E J I G n D C x;exact Zhe 24 ue B N Q F K E J I G n D C x
  exact Zhe 24 ue B N Q F K E J I G n D C x
  obtain ⟨m,f⟩:=ugT (mix) B (by decide);exact Zjr 3 F W B N Q K E J I G R D x C;obtain ⟨m,f,d⟩|⟨m,f,d⟩|⟨m,f⟩:=uqo (mix) B (by decide);exact Zhe 21 uv n K E f I B g l ez o G D C;exact Zhe 23 uv n E f J I B g l ez o G D C;exact Zhe 22 uv n K E J I m g l ez o G D C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R M hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,f,V,P,S,j,s,o,x,m,n,l,N,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hi
  have E:=h.q.hX
  have I:=h.q.hL
  have O:=h.cz
  have W:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩:=cost
  obtain ⟨F,J⟩|⟨F,J,U⟩:=ulh (ucN mix hp) B (by decide);obtain Q|Q:=hf;exact ZlK 3 h.so S C P O E h.bi I h.q.hK N Q M h.q.he.2 R D;exact Zmv 22 B C h.so Q O E I h.pay.pole.1 h.b0 j N M W D f R;exact ZlK 6 W S F C h.so P M O E I h.b0 N gr R D
  obtain ⟨F,J,U⟩:=uet (ucN mix hp) B (by decide);exact ZlK 7 W V B h.so P M O C E I h.b0 N gr R D;obtain ⟨F,J,U⟩|⟨F,J⟩:=umh (ucN mix hp) B (by decide);exact ZlK 9 V B K ef P O E M her h.b0 J N gr R D;exact ZlK 8 O K E h.bi I F N gr hw her M S P h.pay.pole.1 D
  obtain ⟨F,J⟩:=uqh (ucN mix hp) B (by decide);exact ZlK 5 S P O K E h.bi I B N gr hw her M h.q.hv.2 D
  obtain ⟨F,J⟩:=uqi (ucN mix hp) B (by decide);exact ZlK 4 S P O C E h.bi I B N gr hw her M h.q.hv.2 D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P K hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,S,W,V,o,U,s,f,x,m,n,l,j,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have J:=h.cz
  have N:=h.so
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide)
  have lh:=(logs rfl E).1 hL;obtain F|F:=nu;exact Zpm 17 hs F N J wx1 hX wx0 lh O C I U P K B D S;exact Zmv 19 B N W hk V K J wx1 hX lh O F wx0 I P D;obtain F|F:=nu;exact Zpm 18 hs F N J wx3 wx2 wx0 wx1 O C I U P K B D S;exact Zmv 20 B N W hk V K J wx3 wx2 wx1 O F wx0 I P D;obtain F|F:=nu;exact Zpm 19 hs F N J wx3 wx2 wx0 wx1 O C I U P K B D S;exact Zmv 21 B N W hk V K J wx3 wx2 wx1 O F wx0 I P D
  have lz:=(logs rfl E).2 wx0;exact ZlK 2 N hk J wx2 wx1 lz O C f I rv K E B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-1536+3*U67<=yT:=Zaf 4 y um67
  have w71:-1024+2*U67<=yW:=Zaf 6 y2 ur67;obtain Q|Q:=nu;exact Zpm 16 J y71 xmu h.bi lmu Q hk hs rv C U S j K E B D;exact Zmv 12 N hk J y71 xmu lmu O Q C f rv j E K B D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,o,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.q.hi
  have M:=h.q.hL
  have N:=h.q.hX
  have Q:=h.cz
  have R:=high.w2
  have U:=h.b0
  have V:=h.q.hv.1
  have YA:=h.so
  have YB:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have W:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩:=h.bucket hg
  specialize one D;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY D;simp only[Main,ubq,psiSpec] at extra;obtain ⟨C,K,P,s⟩|⟨C,K,P⟩|⟨C,K,P⟩|⟨C,K⟩|⟨C,K,P,s⟩|⟨C,K,P⟩|⟨C,K,P,_⟩|⟨C,K⟩:=one
  have lz:=(logs rfl D).1 K
  obtain ⟨n,m,g,YE⟩:=wcn (extra) C (by decide);exact Zaa 10 V h.q.ha C B YA h.q.hv.2 hw U hg
  obtain ⟨n,m,g⟩:=wco (extra) C (by decide);exact Zaa 17 V h.q.ha C B YA h.q.hv.2 hw U hg
  have lz:=(logs rfl D).1 K
  obtain ⟨n,m,g⟩:=uqj (extra) C (by decide);exact Zmv 18 o la f W YA C B hw Q P N lz I hg U V
  obtain ⟨n,m⟩:=uqk (extra) C (by decide);exact Zmv 8 C B la Q K N M o f F I hg W E J U
  have lz:=(logs rfl D).1 K
  obtain ⟨n,m,g,YE⟩:=uql (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (204);exact Zmv 9 C la W B S Q s P lz F I U o V un hg;obtain O|O:=step53 k (307);exact Zmv 16 o C B f YA S W Q s P lz I D U O V;exact Zmv 15 o C B f YA S W Q U s P lz I D O J
  obtain ⟨n,m,g⟩:=uqm (extra) C (by decide);obtain S|S:=ubS h.q.hp (by decide) (179);obtain O|O:=step53 e (0);exact Zam 18 V C YA W U B h.q.ha hg S O;exact Zmv 13 YA la C o B Q P K M F I U S un hg O;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpm 15 o f Q P K YB M C I B O ay W S E D J;exact Zmv 17 o C B YA f Q P K M U I S W E D J
  have lz:=(logs rfl D).1 K
  obtain ⟨n,m,g,_⟩:=uiO (extra) C (by decide);exact Zmv 10 B C R Q P N YB o f F W lz I D E J
  obtain ⟨n,m⟩:=ued (extra) C (by decide);obtain ⟨S,d⟩|S:=se D C;simp only at d;obtain ⟨O,j⟩|⟨O,j,l,YC⟩|⟨O,j,l,YC⟩|⟨O,j,l,YC,YD⟩|⟨O,j,l,YC,YD⟩:=h.ubv high;exact Zmv 23 R o C B lm Q d N YB M O I W E D J;exact Zpm 14 B O f C R Q d N YB yn ya W M I D E J;exact Zmv 14 W B O f l C R j Q d N YB M I D J;exact Zmv 27 O j f C B lm Q d N YB M I W E D J;exact Zmv 27 O j f C B lm Q d N YB M I W E D J;exact Zmv 11 B S R Q K N YB o f F W M I D E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zmv 24 R la B Q y N M o f F U W x D E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zmv 25 R la B Q y N M o f F U cm W D E J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zmv 26 R la B Q y N D M o f F U W x E J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qCB (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 512 d C E -> 0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jlX z:=by
 have h:=pay ⟨161848465,159375500,-249999980,54554393,70445722,-124999975,-5380437,0,49879341,295086967,0,32532612,-67817815,317703,10225544,809784,448369⟩ (0) (0) ⟨by decide,by decide,by decide,zY0⟩
 dsimp only [jlX,holds,coords,qKD,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qwv:uAos .skip 512 ⟨25977126,25881213,-32565626,8274195,17578653,-25852708,-6764305,0,4000000010,76499571,632679,954799,-9016594,2655813,1258251,0,0⟩ 0 1327904:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,S,g,m,uk,ur,ue,yn,ya,ay,cm,j⟩:=h.basics
  have B:=h.pay.pos
  have C:=h.q.hc
  have E:=h.cz
  have G:=h.q.hv.1
  have K:=h.bi
  have M:=h.q.hi
  have U:=h.q.he.1
  have V:=h.q.hL
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨Q,R,I,f,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  obtain ⟨A,F,x,s⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩:=cost
  ·have O:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain ⟨D,J⟩|⟨D,J⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩:=h.ucJ
   ·exact Zoi 26 E f O A I R ue K B D M l F C
   ·obtain W|W:=ubS h.q.hp (by decide) (0)
    ·exact ZkD 0 h.q.hs E O A I R re K B F S D M C
    ·obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1)
     ·exact Zoi 27 E f O A I Q W K B F S D M C
     ·exact Zoi 27 E f O A I Q W K B F S D M C
   ·exact Zjs 18 E A O J N I K B F Q d S D M C
   ·exact Zjs 18 E A O J N I K B F Q d S D M C
   ·exact Zjs 18 E A O J N I K B F Q d S D M C
   ·exact Zjs 19 E N P O J A I K Q B F S D G C
   ·exact Zjs 20 E N P O h.so J A I Q B F S D G C
  ·have O:-1024<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,J⟩:=h.cash67
   ·exact Zjs 17 h.pay.floor az j A I K V O E S D Q U G C
   ·exact Zjs 23 K J h.pay.floor V m R O A I h.q.hr E U h.q.hv.2 G C
  ·have O:-1024<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zjs 21 j K h.pay.floor m V O R A I h.q.hr E Q U G C
  ·have O:-1024<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact Zjs 22 j K h.pay.floor m V O R A I h.q.hr E Q U G C
  ·have O:-1024<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|D:=ubS h.q.hp (by decide) (63)
   ·exact Zad 27 G A n Q D
   ·exact Zoi 25 g S A uk f D Q K B V O E M C
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 F K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,W,R,J,O,Q,f,V,j,S,U,o,M,n⟩:=h.basics
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hL
  have P:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  have I:-1024<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,C⟩|⟨A,C⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩:=cost
  exact ZqV 1 A h.so P E J I h.cz h.b0 O K D gr B M F;exact ZsU 27 A h.so P E J I h.cz h.b0 O K D gr B M F;exact ZqV 3 h.bi P J E A I h.cz O hw gr K B D M F;exact Zfy 19 h.bi h.pay.floor J Q E I h.cz A O hw gr K B D M F;exact Zfy 20 h.bi h.pay.floor J Q E I h.cz A R hw gr K B D M F
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,m,j,f,W,d,o,ue,g,l,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have J:=h.q.hc
  have O:=h.q.hi
  have P:=h.cz
  have Q:=h.bi
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step R
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 I;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨E,K⟩,N⟩|⟨⟨E,K,U,n⟩,N⟩|⟨⟨E,K,U,n⟩,N⟩|⟨⟨E,K,U⟩,N⟩:=wms eqn lo eqn3 ud (by decide);obtain F|F:=nu;exact Ztn 11 F hk hs Q A O C hL N P E W x R V B J;exact Zfy 22 Q A j hk hs F S f m hL N P E R B J;obtain F|F:=nu;exact Ztn 12 F hk hs Q A O C K N P E W x R V B J;exact Zfy 23 Q A j hk hs F S f m K N P E R B J;obtain F|F:=nu;exact Ztn 13 F hk hs Q A O C K N P E W x R V B J;exact Zfy 24 Q A j hk hs F S f m K N P E R B J
  exact ZqV 2 Q A C h.q.hs hs E N P o rv I S O B J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have N:=rest3 (by omega);norm_num[urn,urj] at N;obtain E|E:=nu;exact Ztn 14 h.q.hs lmu E hk hs W rv Q A C N P V O B s I;exact Zfy 21 Q A C d o lmu N E P hs rv S O B s I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,d,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.hv.1
  have I:=h.q.hL
  have J:=h.pay.pos
  have M:=h.cz
  have N:=h.q.hi
  have O:=h.pay.pole.1
  have Q:=high.w2
  have W:=h.bi
  have m:=h.b0
  have n:=h.so
  have YC:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have j:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket hg
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   obtain ⟨C,R,o,YD⟩|⟨C,R,o⟩|⟨C,R,o⟩|⟨C,R⟩|⟨C,R,o,YD⟩|⟨C,R,o⟩|⟨C,R,o,_⟩|⟨C,R⟩:=one
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    exact Zaa 10 E h.q.ha C B n h.q.hv.2 hw m hg
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    exact Zaa 17 E h.q.ha C B n h.q.hv.2 hw m hg
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    exact Ztn 7 B C n hw j J O R V M d yn ya m hg E D
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    exact Ztn 3 C n B J O I N V d E M m yn ya hg A D
   ·have V:-512<=yJ:=by clear*-jm C;omega
    obtain U|U:=ubS h.q.hp (by decide) (204)
    ·exact Ztn 4 C n j B U J O R V M d m yn ya E hg D
    ·exact Zfy 11 C s d B n J R V M F m j N U A D
   ·have V:512<=yJ:=by clear*-jm C;omega
    obtain U|U:=ubS h.q.hp (by decide) (179)
    ·obtain K|K:=step53 i (0)
     ·exact Zfy 12 C la B U J O I V M d m K E un hg D
     ·exact Ztn 6 C n B J O I V M d m yn ya hg j E K D
    ·obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
     ·exact Ztn 15 W J s I C V M d B K ay j U A N F D
     ·obtain YB|YB:=step53 k (333)
      ·exact ZqV 0 C n U j J s I V M um F m YB E D
      ·exact Ztn 5 C B W J s I hg V M d K ya j A YB N D
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    obtain U|⟨U,YA⟩:=h.cash67
    ·obtain ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩:=h.ubv high
     ·exact yk 8 U K
     ·exact Zfy 13 B S C P Q W R V N M s U E A F D
     ·exact ZmX 0 Q P S x C YC j W R V M s U N F D
     ·exact Zfy 16 P S C B x W R V M s U j E A F D
     ·exact Zfy 16 P S C B x W R V M s U j E A F D
    ·obtain K|K:=ubS h.q.hp (by decide) (171)
     ·exact ZmX 3 Q YA h.pay.floor d C B x W R V M j N A F D
     ·exact Zfy 25 W YA h.pay.floor B R V M C YC uv j N K F A D
   ·have V:-1024<=yJ:=by clear*-jm C;omega
    obtain ⟨U,YA⟩|U:=se F C
    ·simp only at YA
     obtain ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩:=h.ubv high
     ·exact Zfy 26 Q P h.pay.floor d C B x W j N I V M F A D
     ·exact Zfy 14 B S C P Q W I V N M s K E A F D
     ·exact ZmX 1 Q P S x C YC j W I V M s K N F D
     ·exact Zfy 17 P S C B x W I V M s K j E A F D
     ·exact Zfy 17 P S C B x W I V M s K j E A F D
    ·obtain ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩:=h.ubv high
     ·exact Zfy 27 Q P h.pay.floor d U B x W j N I V M F A D
     ·exact Ztn 8 B S U Q P W I V M N s yn ya K A F D
     ·exact ZmX 2 Q P S x U YC j W I V M s K N F D
     ·exact Zfy 18 P S U B x W I V M s K j E A F D
     ·exact Zfy 18 P S U B x W I V M s K j E A F D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   exact Ztn 9 J n Q x d yn ya I O V M N m un A g F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   exact Ztn 10 J n Q x d yn ya I O V M N m un A cm F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   exact Zfy 15 n Q x d E J I O cm V M N m un A g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zks (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 512 d C E -> 0<=T0 512 z d+C*z.mix+E*J):jvo z:=by
 have h:=pay ⟨25977126,25881213,-32565626,8274195,17578653,-25852708,-6764305,0,4000000010,76499571,632679,954799,-9016594,2655813,1258251,0,0⟩ (0) (1327904) ⟨by decide,by decide,by decide,qwv⟩
 dsimp only [jvo,holds,coords,qim,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1327904:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zCn:EvenRules53 512 ⟨5882098,5882098,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,J,N,M,j,E,I,P,K,L,f,V,R⟩:=h.basics
  have F:=h.q.hv.1
  have G:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,C,D,S,B,W,m⟩:=h.noG hz
  obtain A|A|A:=cost
  ·linarith only[h.q.hc,G,h.q.hi,F,h.q.hr,E,I,A]
  ·linarith only[h.q.hc,G,h.q.hi,F,h.q.hr,C,D,A]
  ·linarith only[h.q.hc,G,h.q.hi,F,J,E,B,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 C O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨M,J,K,I,F,R,B,A,L,D,E,Q,P,N⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,B,A,C,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,J,I,F,N,K,O,A,B,S,E,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have R:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,F,A,B,E,D,high.eq,C]
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VCe (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):jtJ z:=by
 have h:=pay ⟨5882098,5882098,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zCn⟩⟩
 dsimp only [jtJ,holds,coords,jAE,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zNR:MixRules62 .aux 256 ⟨213094242,141389797,-238109886,24425162,199760872,29189594,-97833106,-45417759,14709665,134541392,0,121246449,-23127202,849101,5826185,0,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,W,uv,av,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.q.hv.2
  have C:=h.pay.pole.1
  have D:=h.limit
  have E:=h.q.hc
  have G:=h.q.hL
  have I:=h.q.hr
  have J:=h.bi
  have K:=h.cz
  have P:=h.q.hv.1
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,f,O,l,x,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,M,YB,YA⟩|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=cost
  obtain ⟨S,R,s,g⟩|⟨S,R,s,g,YD⟩:=uqn (mix) F (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (0);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdL 19 N K j O f m M E J h.q.hi C Q I;obtain d|d:=step53 k (-1);exact ZdL 18 K M E W j O D m U Q B d P I;exact ZdL 16 O F J D f Q K M E C N m U d;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZdL 11 j N l O K W M E J h.q.hi C Q A;exact ZdL 9 j F K M E uv A J C D N B h.q.hi U;exact ZdL 10 j F g M E J D h.q.hi f I C A m U
  obtain ⟨S,R⟩|⟨S,R,s⟩:=uhz (mix) F (by decide);obtain Q|⟨Q,YC⟩|Q:=h.noGPay;exact Zae 9 A F Q az j hz.hw h.b0 B P;exact ZdL 15 B f F O hz.hw D J K G I E Q U A;obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩:=h.ucJ;exact ZdL 15 B f F O hz.hw D J K G I E N U A;exact ZdL 8 F V K G E D f J B W A U uv m;exact ZdL 17 K G F E D O I J B P W m U A;exact ZdL 17 K G F E D O I J B P W m U A;exact ZdL 17 K G F E D O I J B P W m U A;exact ZdL 17 K G F E D O I J B P W m U A
  exact ZdL 17 K G F E D O I J B P W m U A;exact ZdL 20 hz.hw F O B D J R G W E I C U A
  obtain ⟨S,R⟩:=ugc (mix) F (by decide);exact ZdL 21 hz.hw F O B D J K G W E I C U A
  obtain ⟨S,R⟩:=ugT (mix) F (by decide);exact ZdL 22 hz.hw F O B D J K G W E I C U A;obtain ⟨S,R,s⟩|⟨S,R,s⟩|⟨S,R⟩:=uqo (mix) F (by decide);exact ZdL 12 j D F x l B J K G W E A C U;exact ZdL 13 j D F x l B J R G W E A C U;exact ZdL 14 j D S x l B J K G W E A C U
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 U R hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,Q,n,j,d,o,g,m,M,ay,N,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.limit
  have E:=h.q.hi
  have F:=h.q.hL
  have J:=h.q.he.1
  have O:=h.cz
  have P:=h.bi
  have f:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  obtain ⟨B,K⟩|⟨B,K⟩|⟨B,K,W⟩|⟨B,K,W⟩|⟨B,K⟩:=cost
  obtain ⟨D,I⟩|⟨D,I,V⟩:=ulh (ucN mix hp) B (by decide);obtain S|S:=hf;exact ZsQ 0 B h.so O F Q N A C S R P h.b0 M J U;exact ZnZ 27 B h.so S O P E F j N h.q.hv.1 h.q.ha A M J U;exact ZsQ 1 B h.so O F Q N P A C M gr U R J E
  obtain ⟨D,I,V⟩:=uet (ucN mix hp) B (by decide);exact ZnZ 5 B h.so O F Q N P A C M gr U R J E;obtain ⟨D,I,V⟩|⟨D,I⟩:=umh (ucN mix hp) B (by decide);exact ZnZ 6 D ef O Q I N A C gr U P M R J E;exact ZnZ 23 O D N gr C hw her F Q A M R f P E
  obtain ⟨D,I⟩:=uqh (ucN mix hp) B (by decide);exact ZnZ 24 O B N gr C hw her F Q A M R f P E
  obtain ⟨D,I⟩:=uqi (ucN mix hp) B (by decide);exact ZnZ 25 O B N gr C hw her F Q A M R f P E
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev P O hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,V,s,f,g,W,l,o,N,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.limit
  have J:=h.cz
  have K:=h.bi
  have U:=h.so
  have j:=h.q.hr
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=j;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step P
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain C|C:=nu;obtain Q|Q:=ubS h.q.hp (by decide) (134);exact ZlC 0 hs U O hk C Q J f hL D A N wx0 h.q.ha n P;exact ZsJ 22 U C hs O K F J V hL D wx0 A N Q P B;exact ZsJ 24 J V hL D U hs I C K O F A wx0 N B P;obtain C|C:=nu
  exact ZlC 1 C U hs J f wx1 D wx0 h.q.ha A N K O n B P;exact ZsJ 25 J V wx1 D U hs I C K O F A wx0 N B P;obtain C|C:=nu;exact ZlC 2 C U hs J f wx1 D wx0 h.q.ha A N K O n B P;exact ZsJ 26 J V wx1 D U hs I C K O F A wx0 N B P;exact ZnZ 26 J h.q.hs W wx0 D A hs E O B I j N K F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-1024+2*U67<=yW:=Zaf 5 y2 ur67;obtain S|S:=nu;exact ZsJ 23 J W h.q.hs lmu S I m A hs E O B K F j N;exact ZsJ 27 J h.q.hs W lmu S m E hs I j A O B N K F
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,uv,av,uk,ur,ue,yn,S,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have J:=h.cz
  have K:=h.q.hv.1
  have M:=h.q.hL
  have N:=h.q.hi
  have P:=h.bi
  have R:=high.w2
  have W:=h.so
  have f:=h.b0
  have YB:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have U:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩:=h.bucket x
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,F,m,YG⟩|⟨B,F,m⟩|⟨B,F,m⟩|⟨B,F⟩|⟨B,F,m,YG⟩|⟨B,F,m⟩|⟨B,F,m,_⟩|⟨B,F⟩:=one
  obtain ⟨o,n,d,YJ⟩:=wcn (extra) B (by decide);exact Zaa 9 K YB B A W h.q.hv.2 hw f x
  obtain ⟨o,n,d⟩:=wco (extra) B (by decide);exact Zaa 16 K YB B A W h.q.hv.2 hw f x
  obtain ⟨o,n,d⟩:=uqj (extra) B (by decide);exact ZnZ 16 W la B A hw U J j F E C S f x K
  obtain ⟨o,n⟩:=uqk (extra) B (by decide);exact ZnZ 18 la A B W J M j E C f S U K D x
  obtain ⟨o,n,d,YJ⟩:=uql (extra) B (by decide);obtain O|O:=ubS h.q.hp (by decide) (102);exact ZnZ 8 B la U O A J j F E YB C S f K x;exact ZnZ 7 B W A J j F E U C P f S O x D
  obtain ⟨o,n,d⟩:=uqm (extra) B (by decide);obtain O|O:=ubS h.q.hp (by decide) (89);exact ZnZ 11 B la U O A J M j E YB C S f K x;obtain ⟨Q,YD⟩|Q|⟨Q,YD,YF,YH⟩|⟨Q,YD,YF,YH⟩:=h.ueM high;exact ZnZ 10 B av W A J M U E P f Q S O x D;exact ZnZ 22 J M j B E C S A U I Q O D P f;obtain YC|YC:=ubS h.q.hp (by decide) (90);exact ZnZ 17 U W B YC A J M E f j l S YD K x;exact ZnZ 9 B W A J M E U j P f l S YC x D;exact ZnZ 12 A YF B W J M E j P l S h.q.he.2 f K x
  obtain ⟨o,n,d,_⟩:=uiO (extra) B (by decide);obtain ⟨O,V⟩|⟨O,V,YA,YE⟩|⟨O,V,YA,YE⟩|⟨O,V,YA,YE,YI⟩|⟨O,V,YA,YE,YI⟩:=h.ubv high;exact ZnZ 20 D R av B A g U J F E O S I P N;obtain Q|Q:=ubS h.q.hp (by decide) (85);exact ZnZ 14 g B P R U Q J F E YB j l S x K;exact ZnZ 13 A YA B V Q U J F E j l S P I N;exact ZsQ 4 R V B g high.w5 U J F E j l S I P N;obtain Q|Q:=ubS h.q.hp (by decide) (86);exact ZnZ 19 D V B A g U J F E j l S I P N;exact ZnZ 21 J B F E A high.w5 Q U D j l S P I N
  exact ZnZ 19 D V B A g U J F E j l S I P N
  obtain ⟨o,n⟩:=ued (extra) B (by decide);obtain ⟨O,V⟩|O:=se I B;simp only at V;exact ZsQ 5 R B A g J M j E U D C S I P N;exact ZsQ 6 R O A g J M j E U D C S I P N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZsQ 2 R W A g J j M s I C P U N S D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZsQ 3 R W A g J j M cm I C P U N S D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact ZnZ 15 W av la A g J cm M s U D C P S N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDV (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):zRe z:=by
 have h:=pay ⟨213094242,141389797,-238109886,24425162,199760872,29189594,-97833106,-45417759,14709665,134541392,0,121246449,-23127202,849101,5826185,0,0⟩ (0) ⟨by decide,by decide,by decide,zNR⟩
 dsimp only [zRe,holds,coords,zRK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qhF:EvenRules53 512 ⟨73987,73987,-2362986,-865039,2046657,-1181478,-938573,0,4202012,186164770,182962,276311,7301,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,U,O,L,S,av,l,g,P,d,R,ay,cm,V⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hc
  have F:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨M,D,G,W,N,f,ar⟩:=h.noG hz
  obtain E|E|E:=cost
  obtain C|⟨C,x,s,o,n,m⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (1);obtain J|⟨J,j⟩:=h.neg hz;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZsP 16 h.q.hs P G E D Q A F C B;exact Zau 20 E G A L D h.limit M h.q.he.2 I R C B;exact ZsP 14 h.q.hr P D Q E J A F C B;exact ZsP 13 h.q.hi h.so E h.b0 K h.q.he.2 A L O C B;exact ZsP 12 h.so E h.b0 D M h.q.hi C A F U B;exact Zdf 2 V h.pay.floor f E G D h.q.he.1 O B h.q.hv.2 h.q.hv.1;exact ZsP 15 E N W A L S M h.q.hv.2 h.q.hi B
 ·intro k r e w a H G c b v i p T u h lev hb0 B A hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,D,O,I,R,E,S,M,N,W,V,F⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain C|⟨C,L,K,j,f,J⟩:=h.vCases
  exact Zmm 17 F h.pay.floor D I E hw B h.pay.pos A h.q.hv.1 h.q.hc h.q.he.1;exact Zmm 13 B h.pay.floor h.pay.pos L h.pay.pole.1 hw K J h.q.hc A h.q.hi C
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,j,R,l,W,uk,ur,ue,n,o,ay,L,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.1
  have D:=h.pay.pos
  have E:=h.q.hv.1
  have P:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have N:=high.hi
  have M:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high.toHigh53
  obtain O|⟨O,m⟩:=h.cash67
  obtain I|⟨I,U,g,d,x,S⟩:=h.vCases;obtain B|B:=ubV hb0 (by decide) (2);obtain F|F:=ubS h.q.hp (by decide) (204);exact ZfN 14 h.so B M A F D R O L h.b0 n o E N;exact Znx 0 h.so B P h.b0 D R O F I L N C;obtain ⟨F,J⟩|⟨F,J,Q,K⟩|⟨F,J,Q,K⟩|⟨F,J,Q,K,f⟩|⟨F,J,Q,K,f⟩:=h.ubv high.toHigh53;exact yk 8 O F;exact Zmm 11 J K B A high.w2 L N R O M E C;exact Zmm 18 K h.pay.floor A B high.w5 R O L N J I P;exact Zmm 16 J K B A V L D R O M E C;exact Zmm 16 J K B A V L D R O M E C;obtain B|B:=ubV hb0 (by decide) (2)
  exact Zmm 10 h.so B A D h.b0 h.pay.pole.1 U S L N M P I;exact Zmm 9 A h.pay.floor B high.w2 h.pay.pole.1 U S L N M P I;obtain I|I:=ubV hb0 (by decide) (2);exact Zmm 12 P h.so I A W M D h.b0 O s L N C;obtain B|B:=ubV hb0 (by decide) (3);exact Zmm 14 N m h.pay.floor I A V L W j M E C;exact Zmm 15 N m h.pay.floor B A V L W j M E C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTg (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):xDG z:=by
 have h:=pay ⟨73987,73987,-2362986,-865039,2046657,-1181478,-938573,0,4202012,186164770,182962,276311,7301,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qhF⟩⟩
 dsimp only [xDG,holds,coords,xFl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zZD:Rules53 .g 16 ⟨27524514,18651860,-18618860,5140651,10250590,-15391101,-3732050,37799,904246,12130902,272682,1554525,-5591493,0,732133,0,295898⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,S,uv,av,uk,ur,ue,V,ya,W,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have G:=h.limit
  have I:=h.bi
  have J:=h.q.hr
  have Q:=h.q.hi
  have R:=h.pay.pos
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,f,N,kz,YC,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨F,E,YD,m⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩:=cost
  obtain ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩:=h.ucJ;exact Zbk 16 YC V F N f ue R d m B E K I Q;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain M|M:=step53 i (0);obtain P|⟨P,YA,YH,YG,YF,YE⟩:=h.vCases;exact ZbN 16 h.q.hK V F N re R m B E P S K I h.b0;exact Zbk 5 F U V R m B E h.pay.pole.1 f C YA I h.b0 P d;exact Zbk 4 F V h.so R m B E S K I l A J M;obtain M|⟨M,x,YL,YK,YJ,YI⟩:=h.vCases;exact ZbN 24 G ya O F N ue R m B E M S I Q d;exact Zac 3 ya O x
  obtain O|⟨O,o⟩:=h.neg hz;exact Zbk 3 F U n N W R m B l E S K s I Q;exact ZbN 13 V j m B E S l av F U h.q.ha I d Q O;exact Zbk 3 F U n N W R m B l E S K s I Q;exact Zbk 3 F U n N W R m B l E S K s I Q;exact Zbk 15 n j U F N W m B E I Q S K s A;exact ZbN 15 Q n j U F N I W m B E s S K A;obtain ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩:=h.ucJ;exact Zbk 19 V U R az E B D F I N ue f d C A;exact ZbN 17 rb F h.pay.floor U G f l W E S d B D I Q;obtain O|O|O|O|⟨O,o⟩|O|O|O:=h.ucM;exact yk 8 K O
  exact gk 0 U O;exact ZbN 14 V j E B D F I N Q S K O C J A;exact Zbk 23 V O G F I N W E B D J S K C A;exact Zbk 21 V o G F I N W C E B D S K J A;exact Zbk 20 V O n F I N h.q.hv.2 E B D J S K C A;exact ZbN 0 V O G F I N W E B D C S K J A;exact ZbN 4 V O G F I N W E B D C S K J A;obtain O|⟨O,o⟩|O:=h.noGPay;obtain M|M|M|⟨M,x⟩|M|M|M:=h.zero67;exact yk 8 K M;exact gk 0 U M;exact Zbk 27 V M G F I N W E B D J S K C A;exact Zbk 25 V x G F I N W C E B D S K J A;exact ZbN 23 j M F N V h.q.ha E B D I Q S K A J
  exact ZbN 2 V M G F I N W E B D C S K J A;exact ZbN 6 V M G F I N W E B D C S K J A;exact yk 8 K O;obtain M|M|M|⟨M,x⟩|M|M|M:=h.zero67;exact yk 8 K M;exact gk 0 U M;exact Zbk 27 V M G F I N W E B D J S K C A;exact Zbk 25 V x G F I N W C E B D S K J A;exact ZbN 23 j M F N V h.q.ha E B D I Q S K A J;exact ZbN 2 V M G F I N W E B D C S K J A;exact ZbN 6 V M G F I N W E B D C S K J A;exact ZbN 11 V j n F I N l re J E B D S K A;obtain O|⟨O,o⟩|O:=h.noGPay;obtain M|M|M|⟨M,x⟩|M|M|M:=h.zero67;exact yk 8 K M
  exact gk 0 U M;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 K P;exact gk 0 U P;exact Zbk 26 V M E B D F I N Q S K P J C A;exact Zbk 23 V P G F I N W E B D J S K C A;exact Zbk 21 V YA G F I N W C E B D S K J A;exact ZbN 19 j V P F I N Q E D B C S K J A;exact ZbN 0 V P G F I N W E B D C S K J A;exact ZbN 4 V P G F I N W E B D C S K J A;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 K P;exact gk 0 U P;exact Zbk 24 V x F N C E B D I Q S K P A J;exact Zbk 23 V P G F I N W E B D J S K C A
  exact Zbk 21 V YA G F I N W C E B D S K J A;exact ZbN 19 j V P F I N Q E D B C S K J A;exact ZbN 0 V P G F I N W E B D C S K J A;exact ZbN 4 V P G F I N W E B D C S K J A;exact Zbk 12 f j V M F N hz.hw I Q E D B A S d;exact Zbk 17 V f M G F N hz.hw I W E B D S A d;exact Zbk 18 V f M G F N hz.hw I W E B D S A d;exact yk 8 K O;obtain M|M|M|⟨M,x⟩|M|M|M:=h.zero67;exact yk 8 K M;exact gk 0 U M;exact Zbk 27 V M G F I N W E B D J S K C A;obtain P|P|P|P|⟨P,YA⟩|P|P|P:=h.ucM;exact yk 8 K P;exact gk 0 U P
  exact Zbk 24 V x F N C E B D I Q S K P A J;exact Zbk 23 V P G F I N W E B D J S K C A;exact Zbk 22 V YA G F I N W E B D S f C d A;exact ZbN 20 j V P F I N Q E D B S f d C A;exact ZbN 1 V P G F I N W E B D S f C d A;exact ZbN 5 V P G F I N W E B D S f C d A;exact ZbN 21 j V M F I N Q E D B S f d C A;exact ZbN 3 V M G F I N W E B D S f C d A;exact ZbN 7 V M G F I N W E B D S f C d A;obtain O|O|O|⟨O,o⟩|O|O|O:=h.zero67;exact yk 8 K O;exact gk 0 U O;exact Zbk 27 V O G F I N W E B D J S K C A
  obtain M|M|M|M|⟨M,x⟩|M|M|M:=h.ucM;exact yk 8 K M;exact gk 0 U M;exact Zbk 24 V o F N C E B D I Q S K M A J;exact Zbk 23 V M G F I N W E B D J S K C A;exact Zbk 21 V x G F I N W C E B D S K J A;exact ZbN 22 j M F I N V W E B D C S K J A;exact ZbN 0 V M G F I N W E B D C S K J A;exact ZbN 4 V M G F I N W E B D C S K J A;exact Zbk 13 f j O F N hz.hw I V W E B D A S d;exact Zbk 17 V f O G F N hz.hw I W E B D S A d;exact Zbk 18 V f O G F N hz.hw I W E B D S A d;obtain K|⟨K,U⟩|K:=h.noGPay
  obtain ⟨O,o⟩|⟨O,o⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩:=h.ucJ;exact Zbk 7 K o F I N V R E av B D f C J A;exact Zbk 6 F K h.so o G W R E B D S O l C A;exact Zbk 10 K g G F I N W E B D J C S O A;exact Zbk 14 l K g F N f G re I W S O E B D;exact ZbN 12 V g YB F I N l re J E B D S O A;exact Zbk 8 K g F N G f I l W E B D S A d;exact Zbk 9 K g F G N f I l W E B D S A d;exact Zbk 11 h.pay.floor U F I N V R E h.q.ha B D f J C A;exact ZbN 10 V K az F N f C E B D d h.pay.pole.1 I h.q.hv.2 A
  exact ZbN 18 rb V h.pay.floor az S F f N E B D I l C A;obtain K|K:=ubS h.modT (by decide) (232);obtain O|O:=ubS h.q.hp (by decide) (1);exact Zai 4 A F YC l O;exact ZbN 9 V E h.so R B D S uk kz l O s I Q;exact ZbN 8 V R E B D F K uk YC kz l s I Q
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 R ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,l,f,S,U,n,g,ue,O,d,ay,P,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.q.hL
  have J:=h.q.hi
  have M:=h.bi
  have Q:=h.q.hv.2
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨C,E⟩|⟨C,E⟩|⟨C,E,K⟩|⟨C,E,K⟩|⟨C,E⟩:=cost
  obtain I|I:=hf;obtain N|N:=ubV hb0 (by decide) (-49);exact Zto 9 h.pay.floor lf E N P I O U A F B M n Q S W;exact Zto 26 O E V D F P A B n I M J R S W;exact Zjt 9 C E V I O D F A P B U h.q.hv.1 h.q.ha M R J;obtain I|I:=hf;exact Zni 24 C O V S W D E F P A B M I J R;exact Zni 23 C V I O D E F A P B U h.q.hv.1 h.q.ha M R J;obtain I|I:=hf;exact Zjt 6 C O K V S W D F P A B M I J R;obtain N|⟨N,m,x,s,o,j⟩:=h.vCases;exact Zjt 7 C O K f U I V D F P gr her h.q.he.1 M N J
  exact Zjt 14 ef K V I O D F P B Q A M R m j J;exact Zto 25 O h.pay.floor U K F P C gr hw her f B S Q M J;exact Zto 24 O h.pay.floor U E F P C gr hw her f B S Q M J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W d hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,V,m,U,uk,x,n,S,ya,s,o,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have I:=h.q.he.2
  have K:=h.so
  have N:=h.bi
  have f:=h.q.hv.1
  have j:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step W
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,P⟩|⟨E,P,R,Q⟩|⟨E,P,R,Q⟩|⟨E,P,R⟩:=eqn;obtain D|D:=nu;obtain O|O:=ubS h.q.hp (by decide) (8);exact Znj 26 D K hs S A P hL F B E I U f N C j W;exact Zsn 1 s V U D K hs d O h.q.he.1 A E P F hL J N C;exact Znj 21 S K hs m l A P F hL B I N D C E W;obtain D|D:=nu;exact Znj 27 D K hs S A Q P F B E I U f N C j W;exact Znj 22 S K hs m l A Q F P B I N D C E W;obtain D|D:=nu;exact Zsn 0 D K hs S A Q F V U P f E I N C j W
  obtain O|O:=ubS h.q.hp (by decide) (3);exact Znj 19 hk K U s A Q F P V m h.q.hv.2 N D E O I W;exact Zto 20 U s A K hs Q F O d m P V um N J C;obtain D|D:=nu;exact Znj 24 x hs n U K rv D lmu S A W R F j B N C;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zto 27 S K hs rv n V A R F E B h.q.he.1 N C J;exact Zjt 8 V n x A K hs R F E rv h.limit O ya N C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Znj 25 E hk K S y lmu hL A B o I U f j N J C;obtain D|⟨D,g⟩:=uca nuq;obtain O|O:=ubS h.q.hp (by decide) (3);exact Znj 18 hk K U s A y o lmu V m h.q.hv.2 N E D J O I;exact Znj 20 S K hs y lmu V E m O d h.q.hv.2 A o J N C;exact Znj 23 S A K hs y n x rv E g o D B J N C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.q.hi
  have J:=h.q.hL
  have K:=h.q.he.2
  have N:=h.bi
  have O:=h.pay.pole.1
  have R:=high.w2
  have V:=h.q.he.1
  have m:=h.q.ha
  have n:=h.so
  have x:=h.q.hv.2
  have YF:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,Q,U,YM⟩|⟨E,Q,U⟩|⟨E,Q,U⟩|⟨E,Q⟩|⟨E,Q,U,YM⟩|⟨E,Q,U⟩|⟨E,Q,U,_⟩|⟨E,Q⟩:=one;exact Zaa 5 C m E A n x hw YF hg;exact Zaa 12 C m E A n x hw YF hg;exact Zto 21 hw la n E A yn B U D Q av m O YF C hg;obtain S|S:=ubS h.q.hp (by decide) (7);obtain M|⟨M,j⟩:=h.cash67;obtain P|P:=step53 e (0);exact Zam 14 C E n ie YF A m hg S P;obtain W|⟨W,l,YH,YG,YO,YK⟩:=h.vCases;obtain o|o:=ubS h.q.hp (by decide) (6);exact Zah 12 K E n YF A o x m C hg
  exact Zjt 5 YF yn la E A B Q D J W g M o hg P F;exact Zai 21 K E YG A S l hg;exact Zto 19 n S la E A yn av N B Q D J M C hg F;exact Zni 25 E g av A n ay ie S V B Q D J I N F;exact Zto 14 n la E A yn av m B YM N Q D O C hg F;obtain S|S:=ubS h.q.hp (by decide) (5);obtain M|M:=step53 i (0);exact Zar 5 K E la A S m YF C hg M;obtain P|⟨P,f⟩:=h.cash67;obtain W|W:=ubS h.q.hp (by decide) (4);exact Zaj 5 K lm W x C m hg;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zto 17 n yn la E A B U D J g P W ie C hg M;exact ZaH 20 K E n YF A S x o ya C hg;exact Zto 18 n yn la E av A S K B U D J P C hg M;obtain M|⟨M,j⟩:=h.cash67;obtain ⟨P,f⟩|P|⟨P,f,d,s⟩|⟨P,f,d,s⟩:=h.ueM high;exact yk 8 M P;obtain W|⟨W,l,YH,YG,YO,YK⟩:=h.vCases;exact Zjt 0 yn B U D J E g M N A P S V F I W;exact Zjt 1 yn B U D J O E A S ie W YK N P I F;obtain W|⟨W,l,YH,YG,YO,YK⟩:=h.vCases;obtain o|o:=ubS h.q.hp (by decide) (6);obtain YJ|YJ:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact Zac 13 ay YJ f;obtain YI|YI:=step53 e (0);exact Zam 7 C E n ie YF A f hg o YI;exact Zto 2 A E d ay B U D J g M N F I S W YI;exact Zni 26 E A n ay B U D J g M o V N I W F;exact yk 5 f l;exact Zto 1 E n d A ay B U J D g M S K N hg F;obtain P|⟨P,f,d,s,YL⟩:=h.uCases;obtain W|⟨W,l,YH⟩:=h.fix;exact yk 6 M W;obtain o|o:=ubS h.modT (by decide) (0);exact Zac 2 M o P;exact Zni 27 E A n ay B U D J o P S V N I l F;exact Zto 0 E n A ay B U J D M K N uv hg d F C;obtain S|⟨S,YB,YU,YT,YS,YQ⟩:=h.vCases
  obtain ⟨M,j⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA,YP⟩|⟨M,j,YE,YA,YP⟩:=h.ubv high;obtain P|⟨P,f⟩:=h.cash67;exact yk 6 M P;exact Zjt 15 R yn f av E A lm U M D Q V N F I S;obtain P|P:=ubS h.q.hp (by decide) (4);exact Zaj 5 K lm P x C m hg;obtain W|W:=step53 i (0);obtain o|o:=ubS h.q.hp (by decide) (5);exact Zto 7 A YA E YE o yn U D Q g M C N hg m W;exact Zto 6 A YA E j ay U D o V Q g M N YF I S;exact Zto 3 A yn E j B U D Q g M P ie x N I W;obtain P|P:=ubS h.q.hp (by decide) (4)
  exact Zaj 24 K x j lm P m hg;obtain ⟨W,l⟩|W|⟨W,l,YH,YG⟩|⟨W,l,YH,YG⟩:=h.ueM high;exact yk 8 M W;obtain o|o:=step53 i (0);obtain YJ|YJ:=ubS h.q.hp (by decide) (5);obtain YI|YI:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YN|YN:=step53 k (13);exact Zae 3 A R YJ j lm E I o YN;exact Zjt 3 yn YA U D Q A E g M P I K N YF S YN;exact Zac 4 ya YI W;exact ZaC 10 F j YE A YJ I S W;exact gk 8 K j S o;exact Zto 5 A YG E YH ay U D Q g M j N F l I S;exact Zjt 13 YG E N lm A B ay U D Q l K g M I S
  exact Zjt 10 j YA E A lm N ie C ay U D Q g M V I;exact Zjt 10 j YA E A lm N ie C ay U D Q g M V I;obtain ⟨M,j⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA,YP⟩|⟨M,j,YE,YA,YP⟩:=h.ubv high;exact yk 8 YS M;exact Zto 8 A YA E R yn U D Q O K N F YB YQ I S;exact Zag 9 K YE R F YB S;exact Zad 0 ie R j YB S;exact Zad 0 ie R j YB S;obtain ⟨S,YB⟩|S:=se I E;simp only at YB;obtain M|⟨M,j⟩:=h.cash67;obtain ⟨P,f⟩|⟨P,f,d,s⟩|⟨P,f,d,s⟩|⟨P,f,d,s,YL⟩|⟨P,f,d,s,YL⟩:=h.ubv high;exact yk 8 M P
  exact Zto 22 f d s lm E R A yn N F YB J D g M I;obtain W|⟨W,l,YH,YG,YO,YK⟩:=h.vCases;exact Zjt 2 yn s YB E N A lm f m D J g M K I W;exact Zag 9 K d R F l W;exact Zjt 11 f s E A lm N ie C ay YB D J g M V I;exact Zjt 11 f s E A lm N ie C ay YB D J g M V I;exact Zjt 17 R j E A lm av uv ie ay YB M D J N F I;obtain M|⟨M,j⟩:=h.cash67;obtain ⟨P,f⟩|⟨P,f,d,s⟩|⟨P,f,d,s⟩|⟨P,f,d,s,YL⟩|⟨P,f,d,s,YL⟩:=h.ubv high;exact yk 8 M P;exact Zto 23 f d s lm S R A yn N F Q J D g M I
  exact Zjt 4 F R s A S high.w5 N ay Q D J g uv un K I;exact Zjt 12 f s S A lm N ie C ay Q D J g M V I;exact Zjt 12 f s S A lm N ie C ay Q D J g M V I;exact Zjt 18 R j S A lm av uv ie ay Q M D J N F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YC|⟨YC,YR⟩|YC:=hb2 I;exact Zto 15 n la YC A yn av m B y J N O YD C I F;exact Zto 11 n YC A la yn av V B y N YR O YD C I F;obtain S|⟨S,YB,YU,YT,YS,YQ⟩:=h.vCases;exact Zjt 16 R YC lm A yn B y J g av m YD N F I S;exact Zto 4 A YC R yn B y J YD YB O K N F I YQ S
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YC|⟨YC,YR,YV⟩|YC:=hb3 I;exact Zto 16 n la YC A yn B y J N av un O cm C I F;exact Zto 12 n A la R lm yn av B y g O cm I YR N F;exact Zto 10 h.pay.floor uv g av YC R A lm N ay B y K J cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zto 13 n A la R lm yn av B cm y J g O YD N F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAI (z:wb9) (pay:∀ (d:Line53),ub6 .g 16 d -> 0<=T0 16 z d):qOf z:=by
 have h:=pay ⟨27524514,18651860,-18618860,5140651,10250590,-15391101,-3732050,37799,904246,12130902,272682,1554525,-5591493,0,732133,0,295898⟩ ⟨by decide,by decide,by decide,zZD⟩
 dsimp only [qOf,holds,coords,qOr,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qaw:JRulesB72 .d .psi 32 ⟨25384434,22969155,-27861933,7202040,15383064,-22584964,-4517753,0,1462122,45169989,544827,1015504,-9450299,0,1108650,0,29001⟩ 792465 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.q.hL
  have E:=h.q.he.1
  have J:=h.q.hr
  have K:=h.limit
  have M:=h.bi
  have Q:=h.pay.pos
  have S:=h.q.hv.2
  have m:=h.q.hi
  have x:=h.q.he.2
  have YB:=h.pay.pole.1
  have YC:=h.so
  have YF:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,n,R,kz,YL,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  obtain ⟨I,G,YU,YA⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩:=cost
  obtain ⟨l,N,YK,YE⟩|⟨l,N,YK,YE,YP⟩:=uqn (mix) I (by decide);obtain f|⟨f,YO⟩:=h.cash67;obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩:=h.ucJ;exact yk 8 f O;obtain P|P:=step53 i (0);obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zes 13 kz I R n YA Q U YE B G A M YF un C;obtain g|g:=step53 e (0);exact ZmQ 4 I YC YA Q U G YE B n K un F ya M YF A g;exact Zes 11 YA Q YE B G U I R j f re g A M YF;obtain F|F:=step53 k (-1)
  exact Zes 9 YA Q YB YE B G YC YF A j C J uk F P;exact Zes 12 YA Q YE B G M j S U I f A J F P;exact Zbh 12 I W d R YA Q YE B G M j x U f A m;exact Zbh 12 I W d R YA Q YE B G M j x U f A m;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zbh 12 I W d R YA Q YE B G M j x U f A m;exact ZmQ 6 YC I W YA j Q YE B G m YF U f P ya A x;exact Zbh 22 d V W I R M j YA Q G YE B U f A C;exact Zbh 21 YC d V W I R M j YA YE B G U f A C;exact Zes 8 E I R n ue YA Q YE f B G M m un A;obtain f|f:=step53 i (0)
  exact Zes 5 YC I R n YA Q YB YP B G A M YF un C;exact Zes 10 YA Q YB YP B G YC I h.q.hK A n un j C f;obtain ⟨l,N⟩|⟨l,N,YK⟩:=uhz (mix) I (by decide);obtain f|⟨f,YO⟩|f:=h.noGPay;obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩:=h.ucJ;obtain P|⟨P,s⟩:=h.cash67;exact yk 6 O P;exact Zbh 16 f s M I R G Q B D av N n J E A C;exact Zbh 13 I f YC W K G Q N B D U O A j S C;obtain P|P|P|P|⟨P,s⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 W P;exact Zax 25 G V N B D M R E I d U O P A C J
  exact Zax 0 P K I R Q G N B D M U O j A E C;exact Zax 15 G P U N B D K I R n E M S A C un;exact Zax 12 G P N B D d I R J M S U O A E C;exact Zax 16 G P N B D K I R E M S J U O A C;exact Zax 21 G P K N B D M I R E S J U O A C;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67;exact yk 8 O P;exact gk 0 W P;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zbh 18 f V M I R G B D U N n un re F A J;exact Zby 20 V F K I R G N B D M U O j A E C;exact Zax 14 G F U N B D M K I R j n E A C un
  exact Zby 18 V F G N B D M I R j E J U O A C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zbh 15 f P M I R G n re B D U N un F A J;exact Zby 20 V F K I R G N B D M U O j A E C;exact Zax 13 G o U N B D K I R n un M j A E C;exact Zby 19 V F G U N B D M I R n un j A E C;exact Zax 19 G F U N B D K I R n un M j A E C;exact Zax 20 G F K N B D M I R J U j O A E C
  exact Zby 21 V P G U N B D M I R n un j A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zbh 18 f V M I R G B D U N n un re F A J;exact Zby 20 V F K I R G N B D M U O j A E C;exact Zax 13 G o U N B D K I R n un M j A E C;exact Zby 19 V F G U N B D M I R n un j A E C;exact Zax 19 G F U N B D K I R n un M j A E C;exact Zax 20 G F K N B D M I R J U j O A E C;exact Zax 22 G P K N B D M I R J U j O A E C;exact Zax 24 G V N B D d I R J M j E U O A C;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67
  exact yk 8 O P;exact gk 0 W P;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 5 P V M f I G U N B D n re A J un F;exact Zby 8 V F K I R G N B D M U O j A E C;exact Zbh 23 R o M K I hz.hw j n G U N B D un E A;exact Zby 6 V F G B D N M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 4 P V M f I G N B D U n re A J un F
  exact Zbh 25 R P F K I hz.hw M j G N B D U O E A;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 6 V F G B D N M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;exact Zby 10 V P G B D N M I R hz.hw S C J U O A;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 8 P V M f I G D U N B n re A J un F;exact Zax 6 P F K I R G D N B M U O j A E C;exact Zbh 27 F o M I K R j G D N B E U O J A
  exact Zby 7 V F G B D N M I R hz.hw S C J U O A;exact Zax 18 G F N B D K M I R hz.hw S C J U O A;exact Zax 21 G F K N B D M I R E S J U O A C;exact Zax 23 G P K N B D M I R E S J U O A C;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67;exact yk 8 O P;exact gk 0 W P;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zbh 17 f V M R I G B D U N n re un A F J;exact Zby 14 V F K I R G N B D M U O j A E C;exact Zbh 24 R F M K I hz.hw j n G E U N B D A un;exact Zby 12 V F G N B D M I R J U O j A E C
  exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zbh 17 f V M R I G B D U N n re un A F J;exact Zbh 25 R P F K I hz.hw M j G N B D U O E A;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 12 V F G N B D M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;exact Zby 15 V P G N B D M I R hz.hw S C J U O A;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM
  exact yk 8 O F;exact gk 0 W F;exact Zbh 17 f V M R I G B D U N n re un A F J;exact Zax 6 P F K I R G D N B M U O j A E C;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 13 V F G N B D M I R hz.hw S C J U O A;exact Zax 18 G F N B D K M I R hz.hw S C J U O A;exact Zax 21 G F K N B D M I R E S J U O A C;exact Zax 23 G P K N B D M I R E S J U O A C;obtain O|⟨O,W⟩:=h.cash67;exact yk 6 f O;exact Zbh 19 h.pay.floor W M I R G Q B D av N n J E A C
  obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩:=h.ucJ;obtain P|⟨P,s⟩:=h.cash67;exact yk 6 O P;exact Zby 5 az s f av n I R G D N B M j A E C;exact Zbh 14 I f W G U K n j uv N B D M m un A;obtain P|P|P|P|⟨P,s⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 W P;exact Zax 25 G V N B D M R E I d U O P A C J;exact Zax 1 P K I R Q G N B D M U O S A E C;exact Zax 15 G P U N B D K I R n E M S A C un;exact Zax 12 G P N B D d I R J M S U O A E C;exact Zax 16 G P N B D K I R E M S J U O A C
  exact Zax 21 G P K N B D M I R E S J U O A C;obtain P|P|P|P|⟨P,s⟩|P|P|P:=h.ucM;exact yk 8 O P;exact gk 0 W P;obtain F|F|F|⟨F,o⟩|F|F|F:=h.zero67;exact yk 8 O F;exact gk 0 W F;exact Zby 23 V F M I R G N B D E C U O P A J;exact Zby 22 V o M I R G U N B D n un C P A J;exact Zax 2 F V M I R G N B D n U O re P A J;exact Zax 10 F V M I R G D N B n U O re P A J;exact Zax 11 F V M I R G N B D n U O re P A J;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZmQ 10 V P M I R G N B D E C U F ay O A J
  exact Zby 20 V P K I R G N B D M U O j A E C;exact Zax 13 G s U N B D K I R n un M j A E C;exact Zby 19 V P G U N B D M I R n un j A E C;exact Zax 19 G P U N B D K I R n un M j A E C;exact Zax 20 G P K N B D M I R J U j O A E C;exact Zax 24 G V N B D d I R J M j E U O A C;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67;exact yk 8 O P;exact gk 0 W P;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zby 11 V P M I R G N B D E C U O F A J;exact Zby 9 V F K I R G N B D M U O S A E C
  exact Zbh 23 R o M K I hz.hw j n G U N B D un E A;exact Zby 6 V F G B D N M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 3 P s M I R G n re N B D U O F A J;exact Zbh 25 R P F K I hz.hw M j G N B D U O E A;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 6 V F G B D N M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C
  exact Zax 20 G F K N B D M I R J U j O A E C;exact Zby 10 V P G B D N M I R hz.hw S C J U O A;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 7 P V M I R G D N B n re U O F A J;exact Zax 6 P F K I R G D N B M U O j A E C;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 7 V F G B D N M I R hz.hw S C J U O A;exact Zax 18 G F N B D K M I R hz.hw S C J U O A;exact Zax 21 G F K N B D M I R E S J U O A C;exact Zax 23 G P K N B D M I R E S J U O A C;obtain P|P|P|⟨P,s⟩|P|P|P:=h.zero67
  exact yk 8 O P;exact gk 0 W P;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zby 17 V P M I R G D N B E U O C F A J;exact Zby 14 V F K I R G N B D M U O j A E C;exact Zbh 23 R o M K I hz.hw j n G U N B D un E A;exact Zby 12 V F G N B D M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zby 16 V s M I R G D U N B n un C F A J
  exact Zbh 25 R P F K I hz.hw M j G N B D U O E A;exact Zbh 27 F o M I K R j G D N B E U O J A;exact Zby 12 V F G N B D M I R J U O j A E C;exact Zax 17 G F N B D K M I R J U j O A E C;exact Zax 20 G F K N B D M I R J U j O A E C;exact Zby 15 V P G N B D M I R hz.hw S C J U O A;obtain F|F|F|F|⟨F,o⟩|F|F|F:=h.ucM;exact yk 8 O F;exact gk 0 W F;exact Zax 9 P V M I R G N B D n U O re A F J;exact Zax 6 P F K I R G D N B M U O j A E C;exact Zbh 27 F o M I K R j G D N B E U O J A
  exact Zby 13 V F G N B D M I R hz.hw S C J U O A;exact Zax 18 G F N B D K M I R hz.hw S C J U O A;exact Zax 21 G F K N B D M I R E S J U O A C;exact Zax 23 G P K N B D M I R E S J U O A C;exact ZmQ 5 h.pay.floor M I R G Q yn ya B D YB YK n J un A C
  obtain ⟨l,N⟩:=ugc (mix) I (by decide);obtain f|⟨f,YO⟩|f:=h.noGPay;exact Zby 4 az f I hz.hw G Q U N B D M A um j E C;obtain O|⟨O,W⟩:=h.cash67;exact yk 6 f O;exact Zbh 20 j W h.pay.floor az M n I R hz.hw G N B D J A C;exact Zby 3 f az I R n U G YB N B D M A j E C
  obtain ⟨l,N⟩:=ugT (mix) I (by decide);exact Zbh 26 R rb h.pay.floor az M I n j hz.hw G C D N B J A;obtain ⟨l,N,YK⟩|⟨l,N,YK⟩|⟨l,N⟩:=uqo (mix) I (by decide);obtain f|f:=ubS h.q.hp (by decide) (3);exact Zai 3 C I YL j f;exact Zes 21 I G U YC uk uv j f YF Q YK B D A m;exact Zes 7 YC G U I uk YL kz j Q YK B D M A m;obtain f|f:=ubS h.q.hp (by decide) (7);exact Zai 6 C l YL j f;obtain O|O:=ubV hb0 (by decide) (-3);exact Zes 6 YC G U N O uk YL kz j Q B D M A m
  obtain ⟨P,s⟩|⟨P,s⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩:=h.ucJ;obtain F|⟨F,o,YT,Ym,Yj⟩:=h.uCases;obtain g|g:=ubS h.modT (by decide) (0);exact Zac 2 P g F;obtain YD|YD:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain YG|⟨YG,YM,YR⟩:=h.fix;exact yk 6 P YG;obtain YI|YI:=step53 e (0);exact Zes 15 G N l Q g B D M A h.q.hK m f F YI YM;exact ZmQ 7 G Q N g B D M O az YD ay A F j f YI m;obtain YG|YG:=step53 k (0);exact Zes 23 O G N YC j f Q g B D YF A C F YG
  obtain YI|⟨YI,YQ⟩:=h.neg hz;exact Zes 19 G Q N g B D M j kz l A F YI YG m;exact ZmQ 8 l G s N f j YQ YD ya Q B D M A F YI m;obtain g|⟨g,YS⟩:=h.cash67;exact yk 6 o g;exact Zax 26 G YS Q N B D l YT M uk m f A x uv F;obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain g|g:=step53 e (0);obtain YD|⟨YD,YN⟩:=h.neg hz;exact Zes 18 G Q N kz l B D M YD U P A m f g;exact Zes 16 G Q N B D l YN uv U P M A YD m g;exact ZmQ 9 O G N s Q B D M U P A F ay j m f g;obtain g|g:=step53 k (0)
  obtain YD|YD:=step53 i (0);exact Zes 20 G Q YB N B D f O A YC YF uk C YD g;exact Zes 14 G N YC O Q B D h.q.hK U P A f j S YD;obtain YD|⟨YD,YN⟩:=h.neg hz;obtain YG|⟨YG,YM,YR,Yf,YW,YV⟩:=h.vCases;exact Zes 17 G Q N B D M l U P A YD x m g YG;exact Zac 3 ya F YM;exact Zes 22 l G N f j YN Q B D M U P A YD m;exact Zax 27 l G N YH s YC Q D B YF U P j x A m;exact Zby 2 l G YJ N YH s YC D B YF U P j m A x;exact Zax 27 l G N YH s YC Q D B YF U P j x A m;exact Zby 0 l G YJ N YH s YC D B j m YF U P A x
  exact Zby 1 l G YJ N YH s YC D B j C YF U P A x
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 Q V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,f,U,m,W,d,g,l,n,o,ay,R,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.pay.pos
  have D:=h.q.hi
  have I:=h.q.he.1
  have K:=h.q.hL
  have M:=h.pay.pole.1
  have S:=h.so
  have j:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  obtain ⟨B,E⟩|⟨B,E⟩|⟨B,E,P⟩|⟨B,E,P⟩|⟨B,E⟩:=cost
  obtain ⟨N,J⟩|⟨N,J,O⟩:=ulh (ucN mix hp) B (by decide);obtain F|F:=hf;exact Zoj 12 E J S U d m C K V h.q.he.2 h.bi R A F Q D;exact ZsV 12 B E J S F C K M R W s j D n o A Q I;obtain F|F:=hf;exact Zoj 14 B E S C K U O j R V I F D f A Q;exact ZsV 13 B E S F C K M O R W s j D n o A Q I
  obtain ⟨N,J,O⟩:=uet (ucN mix hp) B (by decide);obtain F|F:=hf;exact Zoj 9 B S E C K U O j R V I F D f A Q;exact Ztp 25 B S F E C K M O R W s j D n o A Q I;obtain ⟨N,J,O⟩|⟨N,J⟩:=umh (ucN mix hp) B (by decide);obtain F|F:=hf;exact Zoj 10 N P S C U J O j R V I F D f A Q;exact Ztq 25 N P S W F C M J O R j D x gr Q A I;exact Zfz 25 P h.pay.floor U W R N hw gr Q J K h.bi V m f A D
  obtain ⟨N,J⟩:=uqh (ucN mix hp) B (by decide);exact Zfz 13 P h.pay.floor U W R B hw gr Q J K h.bi V m f A D
  obtain ⟨N,J⟩:=uqi (ucN mix hp) B (by decide);exact Zfz 9 E h.pay.floor U W R B hw gr Q J K h.bi V m f A D
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev P S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,m,j,g,f,l,n,ue,V,W,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have Q:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain J|J:=h.step P
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 J;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain F|F:=nu;exact Zna 26 F K hs wx1 B D hL wx3 I N wx0 f Q E V W P A C;exact Zfz 12 wx1 K hs B N j hL wx3 I S C F E m wx0 A P;obtain F|F:=nu;exact Zna 27 F K hs wx3 B D wx1 wx7 I N wx0 f Q E V W P A C
  exact Zfz 18 wx3 K hs B N j wx1 wx7 I S C F E m wx0 A P;obtain F|F:=nu;exact ZdV 0 F K hs wx3 B D wx1 wx7 I N wx0 f Q E V W P A C;obtain U|⟨U,x⟩:=h.cash67;exact Zfz 20 wx3 K hs B N wx1 wx7 I j U S C F E wx0 A P;exact Zfz 21 wx3 K hs B N wx1 wx7 U I S C F E m wx0 A P;obtain F|F:=nu;exact Zna 24 f lmu F K hs n rv wx2 B J N D wx5 I E V W A C;exact Zoj 15 wx2 K hs B N D wx0 wx5 I S C n E J A s
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67;obtain O|O:=nu;exact Zna 25 O K hs y71 B w71 lmu D hL N o f Q E V W A J C;obtain F|⟨F,d⟩:=uca nuq;exact Zfz 0 hk K y71 B j lmu w71 N o O F J S C E m A;exact Zfz 6 y71 K hs B N D w71 F o O J S C n E A s
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.he.1
  have I:=h.pay.pos
  have K:=h.q.hL
  have M:=h.q.hi
  have Q:=h.bi
  have R:=h.pay.pole.1
  have W:=high.w2
  have j:=h.b0
  have n:=h.so
  have YA:=h.q.he.2
  have YE:=high.w5
  have YL:=h.q.hv.2
  have YR:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have x:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,psiSpec] at extra;obtain ⟨D,S,O,YQ⟩|⟨D,S,O⟩|⟨D,S,O⟩|⟨D,S⟩|⟨D,S,O,YQ⟩|⟨D,S,O⟩|⟨D,S,O,_⟩|⟨D,S⟩:=one
  obtain ⟨d,f,V,YH⟩:=wcn (extra) D (by decide);exact Zaa 6 C YR D B n YL hw j hg
  obtain ⟨d,f,V⟩:=wco (extra) D (by decide);exact Zaa 13 C YR D B n YL hw j hg
  obtain ⟨d,f,V⟩:=uqj (extra) D (by decide);exact ZsV 4 B x n D hw O I R S V E av yn ya A j hg C
  have ineq:=ex rfl rfl J D
  obtain ⟨d,f⟩:=uqk (extra) D (by decide);obtain U|U:=ubS h.q.hp (by decide) (14);exact ZsV 5 x n D B U S I K R ineq E av j A C yn ya hg;exact Ztq 26 D ut av B n S I ineq E K j J x A U F M
  obtain ⟨d,f,V,YH⟩:=uql (extra) D (by decide);exact Ztp 26 D n B YQ I R S YH E av C j M yn ya hg A F
  obtain ⟨d,f,V⟩:=uqm (extra) D (by decide);obtain U|U:=ubS h.q.hp (by decide) (11);obtain P|⟨P,YD⟩:=h.cash67;obtain N|N:=ubS h.q.hp (by decide) (10);exact Zah 22 YA D n j B N YL YR C hg;obtain m|m:=step53 e (0);exact Zam 17 C D n x j B YR hg U m;obtain o|⟨o,YV,YU,YT,Yf,Yo⟩:=h.vCases;exact Ztq 27 D la B O I V E K M hg ut P N o A j m;exact Zal 1 YA D YT B U YV hg;obtain N|⟨N,YB,YN,YM,Yj⟩:=h.uCases;obtain m|m:=ubS h.modT (by decide) (0);exact Zac 2 P m N;obtain o|o:=step53 i (0)
  obtain YF|YF:=step53 e (0);exact Zan 4 C n D j B YR o hg U YF;exact Ztp 27 D B la O av I V E K yn ya m o j hg N A YF;exact ZsV 0 D B la O I V E K m yn ya j hg N A x C o;exact Zay 16 YA D n j B U YL YN C hg;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsV 7 O I K ut V E Q D av A B N ay x U F J M;obtain m|⟨m,YI⟩:=h.cash67;obtain o|o:=step53 k (21);exact ZaH 6 C n D x B U j P ay J o
  exact Zoj 13 O I V E K D Q U x F ut m A J o M;obtain o|⟨o,YV,YU,YT,Yf⟩:=h.uCases;obtain YF|YF:=ubS h.modT (by decide) (0);exact Zac 2 m YF o;obtain YJ|YJ:=step53 k (21);exact ZaH 6 C n D x B U j P ay J YJ;exact ZsV 10 O YI I V E K D U x F N ya Q o A J YJ M;obtain YF|YF:=ubS h.q.hp (by decide) (12);obtain YJ|YJ:=step53 i (0);obtain YO|YO:=step53 e (0);exact Zam 26 C n D j B YU YJ hg YF YO;exact ZsV 9 O YI I V E K d A uv B P ay o Q j J U YO;exact ZsV 11 O YI I V E K Q um d A B P ay U x C J YJ
  exact ZsV 8 O YI h.pay.floor V E K Q D A M uv B P ay o YF F J;obtain N|N:=ubS h.q.hp (by decide) (12);exact ZsV 1 D n x B N O I ut V E K j A um C P ya hg;exact Zoj 11 D n O I K ut V E j um J A x N F M
  obtain ⟨d,f,V,_⟩:=uiO (extra) D (by decide);obtain ⟨U,s⟩|⟨U,s,YK,YG⟩|⟨U,s,YK,YG⟩|⟨U,s,YK,YG,Ym⟩|⟨U,s,YK,YG,Ym⟩:=h.ubv high;obtain P|P:=ubS h.q.hp (by decide) (10);obtain N|⟨N,YB⟩:=h.cash67;exact yk 6 U N;exact ZsV 6 O YB I V E S Q av D W B yn ya hg A P YA C;obtain N|⟨N,YB,YN,YM,Yj⟩:=h.uCases;obtain m|⟨m,YI⟩:=h.cash67;exact yk 6 U m;exact Zfz 15 O YI h.pay.floor S V E Q D B lm P N A x F M J;obtain m|⟨m,YI⟩:=h.cash67;exact yk 6 YB m;obtain o|o:=ubS h.q.hp (by decide) (11)
  exact Zfz 7 x YI Q D lm B o O I V E S J A uv N YN;exact Zfz 16 O YI h.pay.floor V E B S Q D YE x A uv N o F J;obtain P|P:=ubS h.q.hp (by decide) (10);obtain N|N:=step53 p (53);exact ZbP 4 YA YG P D s B N YL C J;exact ZsV 16 YK Q D W B P O V N E S ut U yn ya hg A C;obtain ⟨N,YB⟩|N|⟨N,YB,YN,YM⟩|⟨N,YB,YN,YM⟩:=h.ueM high;exact yk 8 U N;obtain m|m:=step53 p (79);exact Zfz 26 YG O Q D x B P V E S ut U A m C N J;exact Zfz 1 B D s O V m E S Q P x F ut U A J M;exact Zfz 3 B YK YM D s x O S V E Q ut U YB A M J
  exact Zfz 2 B s YM D YK x O S V E Q ut U YB A M J;obtain P|⟨P,YD,YP,YC,YW,Ys⟩:=h.vCases;exact Zfz 19 YE YG D B lm O V E S Q s M ut U A J P;exact Zag 9 YA YK W M YD P;obtain P|P:=ubS h.q.hp (by decide) (11);exact Zfz 23 s YG Q D B lm P x O V E S ut U A J C;exact Zfz 14 O V YG E S Q B D YE x C ut U A P F J;obtain P|P:=ubS h.q.hp (by decide) (11);exact Zfz 23 s YG Q D B lm P x O V E S ut U A J C;exact Zfz 14 O V YG E S Q B D YE x C ut U A P F J
  obtain ⟨d,f⟩:=ued (extra) D (by decide);obtain ⟨U,s⟩|U:=se J D;simp only at s;obtain ⟨P,YD⟩|⟨P,YD,YP,YC⟩|⟨P,YD,YP,YC⟩|⟨P,YD,YP,YC,YW⟩|⟨P,YD,YP,YC,YW⟩:=h.ubv high;obtain N|⟨N,YB⟩:=h.cash67;exact yk 6 P N;exact ZsT 3 W YB h.pay.floor av D B lm s K f E Q x M A F J;obtain N|N:=ubS h.q.hp (by decide) (10);exact Zfz 11 s YC Q B D W x N YA f E K ut P A J C;exact Zfz 4 B YC D YD s N x F f E K Q ut P A M J;exact ZsT 2 W YD YC lm D YE x s K f E Q ut P A M J;obtain N|N:=ubS h.q.hp (by decide) (11)
  exact Zfz 24 YD YC Q D B lm N x s f E K ut P A J C;exact Zfz 10 s f YC E K Q B D YE x C ut P A N F J;obtain N|N:=ubS h.q.hp (by decide) (11);exact Zfz 24 YD YC Q D B lm N x s f E K ut P A J C;exact Zfz 10 s f YC E K Q B D YE x C ut P A N F J;exact Zfz 27 W h.pay.floor av U B lm S K Q x C R f E A F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YS⟩|l:=hb2 J;exact ZsV 14 l n B y I K R y2 g av C j M yn ya A J F;exact ZsV 2 l n B y I R y2 YS g av C j M yn ya A J F;obtain ⟨d,f⟩|⟨d,f,V,YH⟩|⟨d,f,V,YH⟩|⟨d,f,V,YH,Yn⟩|⟨d,f,V,YH,Yn⟩:=h.ubv high;exact ZsT 1 W f l av B lm y I K y2 Q g A x F M J;exact Zfz 8 f YH l B W y K Q M y2 g ut d A F C J;exact Zfz 5 lm YH l B W f y I y2 K g Q ut d A J M;exact Zfz 22 f YH l B lm y K y2 Q g ut d A x C F J;exact Zfz 22 f YH l B lm y K y2 Q g ut d A x C F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YS,Yx⟩|l:=hb3 J;exact ZsV 15 l n B y I K R y2 cm av C j M yn ya A J F;exact Zfz 17 y I n l R y2 YS W lm av un cm J C M A F;exact ZsT 0 W h.pay.floor Q l B lm av x y un K R y2 cm A F J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZsV 3 B n W y I cm K j R av yn ya g y2 M A C F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xkD (z:wb9) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):xAa z:=by
 have h:=pay ⟨25384434,22969155,-27861933,7202040,15383064,-22584964,-4517753,0,1462122,45169989,544827,1015504,-9450299,0,1108650,0,29001⟩ (792465) (0) ⟨by decide,by decide,by decide,qaw⟩
 dsimp only [xAa,holds,coords,xAl,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qi3:EvenRules53 64 ⟨9285157,6842259,1366864,3260805,2357204,-5617869,-3243387,3176815,868885,7698095,0,-6291238,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,Q,uv,n,m,ur,ue,S,l,N,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.2
  have D:=h.bi
  have J:=h.q.hi
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,P,M,kz,o,W,ar⟩:=h.noG hz
  obtain K|K|K:=cost
  obtain I|⟨I,g⟩:=h.cash67;obtain ⟨G,F⟩|⟨G,F⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩:=h.ucJ;exact yk 8 I G;obtain O|O:=step53 i (0);obtain E|E:=ubS h.q.hp (by decide) (0);exact Zdf 17 h.q.hr K M E S D h.b0 B Q I A;exact Zdf 15 V F K B E h.q.he.1 Q I D h.b0 N A;obtain E|E:=step53 k (-1);exact Zdf 18 h.pay.pole.1 B V N F m f O K h.q.hr A E;exact Zdf 12 K F S N B D Q I f A E O;exact Zdf 11 K F L M B C D J Q N I A;exact Zdf 11 K F L M B C D J Q N I A;exact Zdf 11 K F L M B C D J Q N I A
  exact Zdf 11 K F L M B C D J Q N I A;exact Zdf 11 K F L M B C D J Q N I A;obtain G|G:=ubS h.modT (by decide) (0);exact Zdf 13 V W K P C D J B G N I A;obtain O|O:=step53 i (0);obtain E|⟨E,d,x,s,j⟩:=h.uCases;obtain U|U:=ubS h.q.hp (by decide) (0);exact Zdf 16 h.q.hr K M U S G D h.b0 B E A;exact Zdf 14 V W K G U C D h.b0 B A N E;exact Zdf 20 G W K P C j D h.b0 B N E A;obtain E|E:=ubS h.modT (by decide) (2);exact Zdf 9 K V G D B P n S N f O A;exact Zdf 10 K V E D B P n S N f O A
  exact Zdf 21 hz.hw Q K P M W D J B S N A;exact Zdf 19 Q K m V W D J S N B A C
 ·intro k r e w a H G c b v i p T u h lev hb0 I d hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,m,n,O,R,Q,P,j,o,L,f,M,g,x⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=ubV hb0 (by decide) (0)
  obtain K|K:=ubS h.modT (by decide) (1);obtain C|⟨C,W⟩:=h.cash67;exact Zsp 9 F I h.q.hs L h.q.hr h.bi D E B A O C;obtain J|⟨J,V,N,U,S⟩:=h.uCases;exact Zsp 10 F I h.q.hs L C h.q.hr h.bi D E B A J;exact Zsp 7 I C E F h.so B h.bi P D R M N A;exact Zsp 8 I K F h.so P Q L M E h.bi D B A;exact ZnF 23 h.so I F hw O E h.bi D Q L B M A
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,x,ya,j,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.bi
  have M:=h.so
  have O:=h.q.hv.2
  have R:=h.q.he.2
  have W:=high.toHigh53
  have o:=h.b0
  have s:=h.q.ha
  have YE:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak W
  obtain U|U:=ubV hb0 (by decide) (2)
  obtain I|I:=ubS h.q.hp (by decide) (25);obtain D|D:=step53 b (0);obtain K|⟨K,YF⟩:=h.cash67;obtain L|L:=step53 i (0);exact Zar 10 R la U B I s o A n L;exact ZnF 13 B la U M x o cm m n ie K L A;obtain L|⟨L,d,S,YA,YC⟩:=h.uCases;exact ZnF 26 la M U B I K o cm x ya n L A;exact Zar 20 R o M U B I O S A n;exact Zsp 11 U av x la B h.pay.pole.1 cm I R O D n A;obtain D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩:=h.bucket n;obtain K|⟨K,YF⟩:=h.cash67;obtain ⟨L,d⟩|L|⟨L,d,S,YA⟩|⟨L,d,S,YA⟩:=h.ueM W;exact yk 8 K L
  obtain P|P:=ubV hb0 (by decide) (1);exact ZnF 11 B ie M P hw F x s o m n K A;exact Zsp 0 F A P J m x K E B L I C D;exact ZnF 15 B U M J F n C E m j K d A;exact ZnF 20 B S U M F m j K E o n R A;obtain L|⟨L,d,S,YA,YC⟩:=h.uCases;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 K P L;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain Q|Q:=ubV hb0 (by decide) (1);exact ZnF 12 B ie M Q hw P F x s o n L A;exact Zsp 14 P F A Q J B V E j L I C D;exact ZnF 17 B U M J P V ya F n C E L A
  exact ZnF 16 B U M J K F n C E j uv S A;exact ZnF 24 M m av x B U hw N ie O o D A;exact Zaa 21 A s M B O U hw o D;exact Zaa 22 A s M B O U hw o D;obtain I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩:=h.bucket n;obtain ⟨D,N⟩|⟨D,N,l,g⟩|⟨D,N,l,g⟩|⟨D,N,l,g,YD⟩|⟨D,N,l,g,YD⟩:=h.ubv W;obtain K|⟨K,YF⟩:=h.cash67;exact yk 6 D K;obtain L|⟨L,d,S,YA,YC⟩:=h.uCases;obtain P|P:=ubS h.q.hp (by decide) (20);exact Zaj 6 R f P O A s n;obtain V|V:=ubS h.q.hp (by decide) (21);obtain Q|Q:=ubS h.modT (by decide) (0);exact Zac 2 D Q L
  exact ZnF 22 f U J YE V B Q x ya F I L A;exact Zsp 3 D F A U B f J E j L V C I;obtain P|P:=ubS h.q.hp (by decide) (22);obtain V|V:=step53 i (0);obtain Q|Q:=step53 e (0);exact Zab 8 n f S V P Q;exact ZnF 19 B U high.w5 J o D F j S uv A I Q;obtain Q|Q:=ubS h.q.hp (by decide) (21);exact Zal 17 R f Q O A S n;exact Zsp 5 D U B high.w5 F J j um Q ie A I V;exact Zsp 4 D U B high.w5 F J j E uv P C A I;obtain K|K:=ubS h.q.hp (by decide) (21);exact ZnF 21 f U J YE K B x ya F m I D A
  exact ZnF 27 N U B F A J m j D K C E I;exact Zsp 16 YE N f U B x j F J E m D I;obtain K|K:=ubS h.q.hp (by decide) (21);exact Zak 22 A B N f K ie O n;exact Zsp 1 F A U B f J m D E j K C I;exact Zsp 15 N U B f F J m D ie C j I A;exact Zsp 12 m M B f YB I J C E av x j A;obtain ⟨D,N⟩|⟨D,N,l,g⟩|⟨D,N,l,g⟩|⟨D,N,l,g,YD⟩|⟨D,N,l,g,YD⟩:=h.ubv W;obtain K|K:=ubV hb0 (by decide) (8);obtain L|⟨L,d,S,YA,YC⟩:=h.uCases;obtain P|P:=ubS h.q.hp (by decide) (63);exact Zal 26 R f P O A s I
  exact Zsp 2 D M B f cm I x ya J C E L A;exact ZnF 18 B K M J D cm C E j I uv S A;exact Zsp 6 D J K B f E av x cm j C A I;exact ZnF 14 B N YE M x cm I J C E m D A;exact ZnF 25 la M B f x J cm I N E m D A;exact ZnF 10 B M N f cm I J m D ie C j A;exact ZnF 10 B M N f cm I J m D ie C j A;exact Zsp 13 m M B f cm YB J C E av x j A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vue (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):jpg z:=by
 have h:=pay ⟨9285157,6842259,1366864,3260805,2357204,-5617869,-3243387,3176815,868885,7698095,0,-6291238,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qi3⟩⟩
 dsimp only [jpg,holds,coords,jbw,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
