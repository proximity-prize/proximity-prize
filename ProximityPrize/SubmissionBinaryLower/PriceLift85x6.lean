import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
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
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uAxO (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F675 z:=by
 exact (le_refl (0:ℚ))
theorem uAxP (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F676 z:=by
 exact (le_refl (0:ℚ))
theorem uCKx (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F677 z:=by
 have h:=pay ⟨100000000,97909256,-100000000,15409841,67921111,-83230531,-12498350,0,3676419,-100420,2441210,-24548141,-37093690,0,3739957,42668,164242⟩ (2632588) (1296011) ⟨by decide,by decide,by decide,uDEG⟩
 dsimp only [F677,holds,coords,R677,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKy (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F678 z:=by
 exact (le_refl (0:ℚ))
theorem uAxQ (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F679 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,43867111,43829952,-87643520,-9656401,7821091,25629361,0,0,-15537774,-39967011,100000000,2303099,0,2103032⟩ ⟨by decide,by decide,by decide,uDEj⟩
 dsimp only [F679,holds,coords,R679,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxR (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F680 z:=by
 exact (le_refl (0:ℚ))
theorem uCKz (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F681 z:=by
 exact (le_refl (0:ℚ))
theorem uAxS (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F682 z:=by
 exact (le_refl (0:ℚ))
theorem uCK0 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F683 z:=by
 exact (le_refl (0:ℚ))
theorem uCK1 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F684 z:=by
 exact (le_refl (0:ℚ))
theorem uCK2 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F685 z:=by
 exact (le_refl (0:ℚ))
theorem uCK3 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F686 z:=by
 exact (le_refl (0:ℚ))
theorem uCK4 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F687 z:=by
 have h:=pay ⟨100000000,89726325,-99807805,19725387,63917522,-83632500,-12786191,0,2338039,100000000,2120568,-10304318,-37674222,1281529,3618563,67535,1187193⟩ (2066508) (3633) ⟨by decide,by decide,by decide,uDD4⟩
 dsimp only [F687,holds,coords,R687,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxT (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F688 z:=by
 have h:=pay ⟨100000000,100000000,-11965247,-30099015,100000000,-21246892,-51345908,-23888315,33026611,-57935738,8747311,100000000,438731,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDr⟩⟩
 dsimp only [F688,holds,coords,R688,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxU (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F689 z:=by
 have h:=pay ⟨100000000,56422283,-100000000,10427584,73103301,-83445479,-20316797,0,7561144,100000000,2638520,3918726,-30662778,55230,1178023,2135534,2214268⟩ (0) ⟨by decide,by decide,by decide,uDC5⟩
 dsimp only [F689,holds,coords,R689,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCK5 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F690 z:=by
 exact (le_refl (0:ℚ))
theorem uCK6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F691 z:=by
 exact (le_refl (0:ℚ))
theorem uCK7 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .skip 16 d C E → 0≤T0 16 z d+C*z.mix+E*z.x23):F692 z:=by
 exact (le_refl (0:ℚ))
theorem uAxV (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F693 z:=by
 exact (le_refl (0:ℚ))
theorem uCK8 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F694 z:=by
 exact (le_refl (0:ℚ))
theorem uCK9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F695 z:=by
 have h:=pay ⟨100000000,78100609,-100000000,43324651,56725751,-100000000,-34775958,6390534,4137479,-2196634,0,100000000,-18861262,47252,0,3067740,1123518⟩ (0) ⟨by decide,by decide,by decide,uBCx⟩
 dsimp only [F695,holds,coords,R695,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf1 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 256 d C → 0≤T0 256 z d+C*z.mix):F696 z:=by
 have h:=pay ⟨100000000,72658500,-100000000,-105967,86169519,16967194,-15003073,0,7119007,-605,3561537,5260687,-38727699,0,2241687,1981598,2680559⟩ (0) ⟨by decide,by decide,by decide,uDDc⟩
 dsimp only [F696,holds,coords,R696,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLA (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F697 z:=by
 exact (le_refl (0:ℚ))
theorem uCLB (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F698 z:=by
 exact (le_refl (0:ℚ))
theorem uAxW (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F699 z:=by
 exact (le_refl (0:ℚ))
theorem uAxX (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F700 z:=by
 have h:=pay ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBSk⟩⟩
 dsimp only [F700,holds,coords,R700,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLC (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F701 z:=by
 exact (le_refl (0:ℚ))
theorem uCLD (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F702 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uAxY (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F703 z:=by
 have h:=pay ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd1⟩⟩
 dsimp only [F703,holds,coords,R703,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxZ (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F704 z:=by
 exact (le_refl (0:ℚ))
theorem uAxa (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F705 z:=by
 exact (le_refl (0:ℚ))
theorem uAxb (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤T0 2048 z d+C*z.mix):F706 z:=by
 exact (le_refl (0:ℚ))
theorem uAxc (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F707 z:=by
 have h:=pay ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,uDNm⟩
 dsimp only [F707,holds,coords,R707,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAxd (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤T0 2048 z d+C*z.mix):F708 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,-5929603,100000000,-93767334,-6081134,0,2823281,-100000000,4626890,100000000,-52757801,100000000,5273260,0,1019040⟩ (3856345) ⟨by decide,by decide,by decide,uDEz⟩
 dsimp only [F708,holds,coords,R708,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxe (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F709 z:=by
 exact (le_refl (0:ℚ))
theorem uCLE (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F710 z:=by
 exact (le_refl (0:ℚ))
theorem uAf2 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F711 z:=by
 have h:=pay ⟨100000000,86836316,-100000000,16607649,80931932,-97431989,11686810,0,30071599,99892408,4129480,5947348,-72388342,16387484,5109530,2249392,649691⟩ (2677451) ⟨by decide,by decide,by decide,uDCw⟩
 dsimp only [F711,holds,coords,R711,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLF (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F712 z:=by
 have h:=pay ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnr⟩⟩
 dsimp only [F712,holds,coords,R712,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLG (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F713 z:=by
 have h:=pay ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCnq⟩⟩
 dsimp only [F713,holds,coords,R713,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxf (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤T0 64 z d):F714 z:=by
 have h:=pay ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,uDNj⟩
 dsimp only [F714,holds,coords,R714,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uATr (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F715 z:=by
 have h:=pay ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩ ⟨by decide,by decide,by decide,uChc⟩
 dsimp only [F715,holds,coords,R715,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uATs (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F716 z:=by
 have h:=pay ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩ ⟨by decide,by decide,by decide,uChb⟩
 dsimp only [F716,holds,coords,R716,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCLH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F717 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,54526217,60662106,75423342,-45079465,30878332,11084606,-63602769,0,-58148711,-21588657,369673,1842031,0,1961585⟩ (0) ⟨by decide,by decide,by decide,uDDa⟩
 dsimp only [F717,holds,coords,R717,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxg (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F718 z:=by
 have h:=pay ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩ ⟨by decide,by decide,by decide,uDd4⟩
 dsimp only [F718,holds,coords,R718,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLI (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F719 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCLJ (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F720 z:=by
 exact (le_refl (0:ℚ))
theorem uCLK (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F721 z:=by
 have h:=pay ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDd0⟩⟩
 dsimp only [F721,holds,coords,R721,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCLL (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F722 z:=by
 exact (le_refl (0:ℚ))
theorem uCLM (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F723 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,17200736,100000000,-57834558,2077604,0,20919644,100000000,4564158,-52363171,-75543325,15132688,8923922,2962280,784503⟩ (1571394) (0) ⟨by decide,by decide,by decide,uDCd⟩
 dsimp only [F723,holds,coords,R723,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxh (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F724 z:=by
 have h:=pay ⟨310092736,310092736,-1042110480,260527620,260527620,-521055240,-49565116,0,161061150,307358576,0,105481252,-247642728,77309352,13592337,0,12884892⟩ ⟨by decide,by decide,by decide,uBQm⟩
 dsimp only [F724,holds,coords,R724,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uCLN (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F725 z:=by change (0:ℚ)≤0;exact le_rfl
theorem uCLO (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F726 z:=by
 exact (le_refl (0:ℚ))
theorem uAf3 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F727 z:=by
 have h:=pay ⟨100000000,113446,-100000000,75149413,63038728,15470677,-24737141,0,22480372,-58671245,0,100000000,-52220003,12809969,4318379,0,702771⟩ (2021549) ⟨by decide,by decide,by decide,uDEF⟩
 dsimp only [F727,holds,coords,R727,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uwx (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤T0 64 z d):F728 z:=by
 have h:=pay ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩ ⟨by decide,by decide,by decide,uBSe⟩
 dsimp only [F728,holds,coords,R728,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uCLP (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F729 z:=by
 exact (le_refl (0:ℚ))
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj313k2:MixRules62 .aux 32 ⟨20707640,14649461,-19130832,4942318,10514764,-15456942,-2383341,0,1052272,26030202,395858,3128617,-7140478,637363,650033,122534,286606⟩ 106226:=by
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
  rcases cost with ⟨F,G,n,m⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩
  ·rcases uqn (mix) F (by decide) with ⟨YB,S,g,s⟩|⟨YB,S,g,s,YD⟩
   ·rcases h.cash67 with f|⟨f,YI⟩
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[f,P]
     ·rcases h.neg hz with O|⟨O,YA⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YH|YH
       ·rcases step53 i (0) with YG|YG
        ·linarith only[B,A,h.b0,K,YE,Q,N,un,j,x,R,F,G,n,m,s]
        ·rcases step53 k (-1) with YC|YC
         ·linarith only[B,A,I,YE,Q,N,YF,uk,o,G,n,m,YB,s,YG,YC]
         ·linarith only[B,J,K,Q,N,j,o,F,G,n,m,s,f,O,YG,YC]
       ·rcases step53 i (0) with YG|YG
        ·rcases step53 e (0) with YC|YC
         ·linarith only[B,h.b0,K,YE,Q,N,M,j,ya,F,G,n,m,s,f,O,YH,YC]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YK|YK
          ·linarith only[B,h.b0,K,Q,N,re,j,o,R,F,G,n,m,s,f,YC]
          ·linarith only[B,A,h.b0,K,Q,N,M,j,ya,o,R,F,G,n,m,s,f,YK]
        ·rcases step53 k (-1) with YC|YC
         ·linarith only[B,A,I,YE,Q,N,YF,uk,o,G,n,m,YB,s,YG,YC]
         ·linarith only[B,J,K,Q,N,j,o,F,G,n,m,s,f,O,YG,YC]
      ·linarith only[B,d,A,K,Q,N,un,j,x,YJ,F,G,n,m,s,O]
     ·linarith only[B,l,d,K,Q,N,j,o,R,F,G,n,m,s,f,U,W]
     ·linarith only[B,l,d,K,Q,N,j,o,R,F,G,n,m,s,f,U,W]
     ·linarith only[B,l,d,K,Q,N,j,o,R,F,G,n,m,s,f,U,W]
     ·linarith only[B,A,K,Q,N,j,o,R,F,G,n,m,s,f,U,W,V]
     ·linarith only[B,A,K,YE,Q,j,o,R,F,G,n,m,s,f,U,W,V]
    ·linarith only[B,d,K,YE,Q,N,un,ue,x,R,F,G,n,m,s,f]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[B,C,d,K,N,un,ue,x,R,F,G,n,m,s,YD,P]
     ·rcases step53 i (0) with O|O
      ·linarith only[B,A,h.q.hK,h.b0,K,N,un,j,x,R,F,G,n,m,s,YD]
      ·rcases step53 k (-1) with YH|YH
       ·linarith only[B,A,I,YE,N,YF,uk,o,G,n,m,YB,s,YD,O,YH]
       ·linarith only[B,J,I,K,N,j,o,F,G,n,m,s,YD,P,O,YH]
     ·linarith only[B,l,d,K,N,j,o,R,F,G,n,m,s,YD,P,U,W]
     ·linarith only[B,l,d,K,N,j,o,R,F,G,n,m,s,YD,P,U,W]
     ·linarith only[B,l,d,K,N,j,o,R,F,G,n,m,s,YD,P,U,W]
     ·linarith only[B,A,K,N,j,o,R,F,G,n,m,s,YD,P,U,W,V]
     ·linarith only[B,A,K,YE,j,o,R,F,G,n,m,s,YD,P,U,W,V]
    ·linarith only[B,l,d,K,N,M,j,ya,o,x,R,F,G,n,m,s,YD,f]
  ·rcases uhz (mix) F (by decide) with ⟨YB,S⟩|⟨YB,S,g⟩
   ·rcases h.noGPay with f|⟨f,YI⟩|f
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[B,D,E,C,A,I,K,Q,N,av,o,x,R,F,G,S,U]
     ·linarith only[B,D,E,A,J,YE,Q,N,M,j,o,F,G,S,f,P,U]
     ·rcases h.ucM with O|O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,A,I,K,Q,j,o,R,F,G,S,P,W,V,O]
      ·linarith only[B,D,E,C,A,I,K,Q,M,j,o,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,W,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
     ·linarith only[B,D,E,K,Q,M,re,un,j,o,x,R,F,G,S,f,V]
     ·linarith only[B,D,E,C,A,I,K,Q,j,o,R,F,G,S,P,W,V]
     ·rcases h.zero67 with O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
     ·rcases h.zero67 with O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,C,A,I,K,Q,M,j,o,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
    ·linarith only[B,D,E,C,A,I,K,Q,N,av,o,x,R,F,G,S,YI]
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[B,D,E,C,A,K,Q,av,o,x,R,az,F,G,S,f,U]
     ·linarith only[B,D,E,C,I,K,Q,M,un,j,o,x,F,G,S,f,U]
     ·rcases h.ucM with O|O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,A,I,K,Q,j,o,R,F,G,S,P,W,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,W,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
     ·rcases h.ucM with O|O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,I,K,Q,re,un,j,ue,x,R,F,G,S,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,I,K,Q,M,j,o,R,F,G,S,P,O,YA]
      ·linarith only[B,D,E,C,A,I,K,Q,j,o,R,F,G,S,P,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
     ·linarith only[B,D,E,C,A,I,K,Q,j,o,R,F,G,S,P,W,V]
     ·rcases h.zero67 with O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,I,K,Q,M,j,o,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
     ·rcases h.zero67 with O|O|O|⟨O,YA⟩|O|O|O
      ·linarith only[P,O]
      ·linarith only[U,O]
      ·linarith only[B,D,E,C,A,I,K,Q,M,j,o,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,I,K,Q,M,j,o,R,F,G,S,P,YA]
      ·linarith only[B,D,E,C,A,J,I,K,Q,j,R,F,G,S,P,V,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
      ·linarith only[B,D,E,C,A,J,I,K,Q,M,j,R,F,G,S,P,O]
   ·rcases h.noGPay with f|⟨f,YI⟩|f
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[B,D,E,C,A,I,K,N,av,o,x,R,F,G,S,g,U]
     ·linarith only[B,D,E,A,J,YE,N,M,j,o,F,G,S,g,f,P,U]
     ·linarith only[B,D,E,C,A,I,K,M,j,o,R,F,G,S,g,P,V]
     ·linarith only[B,D,E,K,M,re,un,j,o,x,R,F,G,S,g,f,V]
     ·linarith only[B,D,E,C,A,I,K,j,o,R,F,G,S,g,P,W,V]
     ·linarith only[B,D,E,A,J,I,K,M,j,o,F,G,S,g,f,P,V]
     ·linarith only[B,D,E,J,K,M,un,j,o,x,R,F,G,S,g,f,V]
    ·linarith only[B,D,E,C,A,I,K,N,av,o,x,R,F,G,S,g,YI]
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩|⟨P,U,W,V⟩
     ·linarith only[B,D,E,C,A,K,av,o,x,R,az,F,G,S,g,f,U]
     ·linarith only[B,D,E,C,I,K,M,un,j,o,x,F,G,S,g,f,U]
     ·linarith only[B,D,E,C,A,I,K,M,j,o,R,F,G,S,g,P,V]
     ·linarith only[B,D,E,K,M,re,un,j,ue,o,x,R,F,G,S,g,V]
     ·linarith only[B,D,E,C,A,I,K,j,o,R,F,G,S,g,P,W,V]
     ·linarith only[B,D,E,K,M,re,un,j,o,x,R,F,G,S,g,f,V]
     ·linarith only[B,D,E,K,M,re,un,j,o,x,R,F,G,S,g,f,V]
  ·obtain ⟨YB,S⟩:=ugc (mix) F (by decide)
   rcases h.noGPay with f|⟨f,YI⟩|f
   ·linarith only[B,D,E,C,A,J,K,Q,N,um,j,R,az,F,G,S,f]
   ·linarith only[B,D,E,C,A,J,I,K,Q,h.pay.floor,av,x,R,F,G,S,YI]
   ·linarith only[B,D,E,C,A,J,I,K,Q,YF,j,av,R,F,G,S,f]
  ·obtain ⟨YB,S⟩:=ugT (mix) F (by decide)
   linarith only[B,D,E,C,A,J,K,Q,h.pay.floor,um,rb,x,R,az,F,G,S]
  ·rcases uqo (mix) F (by decide) with ⟨YB,S,g⟩|⟨YB,S,g⟩|⟨YB,S⟩
   ·rcases ubS h.q.hp (by decide) (3) with f|f
    ·linarith only[A,o,YJ,F,f]
    ·linarith only[B,D,d,K,Q,N,j,uv,uk,o,kz,G,YB,S,g,f]
   ·linarith only[B,D,E,l,d,K,YE,N,j,uk,o,YJ,F,G,S,g]
   ·linarith only[B,D,E,l,d,K,YE,Q,N,j,uk,o,YJ,G,YB,S]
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
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,U⟩|⟨B,F,U⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨S,N⟩|⟨S,N,O⟩
   ·rcases hf with J|J
    ·rcases h.cash67 with Q|⟨Q,YA⟩
     ·rcases ubV hb0 (by decide) (-11) with n|n
      ·linarith only[C,I,h.q.he.2,h.q.hK,M,K,h.pay.floor,l,V,g,f,W,m,o,F,N,J,n]
      ·linarith only[C,I,h.q.he.2,h.q.hK,M,K,A,h.pay.floor,l,V,g,f,W,m,o,F,N,J]
     ·linarith only[C,I,D,M,P,K,A,l,f,uk,W,m,o,F,N,J,Q,YA]
    ·linarith only[C,I,E,D,M,P,K,A,l,V,f,x,d,W,m,B,F,N,J]
   ·rcases hf with J|J
    ·linarith only[C,I,E,D,M,P,K,A,V,g,W,m,o,F,S,O,J]
    ·linarith only[C,I,E,D,M,P,K,A,l,V,f,x,d,W,m,B,F,O,J]
  ·obtain ⟨S,N,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with J|J
   ·linarith only[C,I,E,D,M,P,K,A,V,g,W,m,o,B,F,O,J]
   ·rcases h.far1 m more B with Q|Q
    ·rcases ubS h.q.hp (by decide) (17) with n|n
     ·linarith only[C,h.q.he.2,h.q.hv.1,h.b0,P,K,A,R,f,x,d,W,m,B,F,O,J,Q,n]
     ·rcases h.bucket m with j|⟨j,s⟩|⟨j,s⟩|⟨j,s⟩
      ·linarith only[h.q.hc,C,E,D,M,P,K,A,V,f,o,B,F,O,J,Q,n,j]
      ·linarith only[C,E,D,M,P,K,A,R,V,f,x,d,B,F,O,J,Q,j,s]
      ·linarith only[C,E,D,M,P,K,A,R,V,f,x,d,W,B,F,O,J,Q,j]
      ·linarith only[C,E,D,M,P,K,A,V,f,x,d,o,B,F,O,J,Q,j,s]
    ·linarith only[C,I,E,D,M,P,K,A,V,f,x,d,W,o,B,F,O,J,Q]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨S,N,O⟩|⟨S,N⟩
   ·rcases hf with J|J
    ·linarith only[I,E,D,M,P,K,A,V,g,W,m,o,B,U,N,O,J]
    ·linarith only[I,E,D,M,P,K,A,l,V,f,x,d,W,m,U,S,N,O,J]
   ·linarith only[C,I,D,M,K,R,h.pay.floor,l,g,f,W,o,hw,gr,her,U,S,N]
  ·obtain ⟨S,N⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[C,I,D,h.q.hv.2,M,K,h.pay.floor,V,g,f,W,o,hw,gr,her,B,U,N]
  ·obtain ⟨S,N⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[C,I,D,h.q.hv.2,M,K,h.pay.floor,V,g,f,W,o,hw,gr,her,B,F,N]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (16) with N|N
     ·linarith only[D,h.q.he.2,d,F,I,A,Q,W,m,f,S,hk,hs,hL,hX,wx0,wx1,wx3,E,N]
     ·linarith only[D,B,C,K,F,I,A,Q,W,P,hk,hL,hX,J,wx0,wx1,wx3,E,N]
    ·linarith only[D,B,C,K,F,I,A,Q,s,S,P,hk,hL,hX,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[D,B,C,K,F,I,A,o,Q,W,m,f,S,hk,wx0,wx1,wx2,wx3,wx7,E]
    ·linarith only[D,B,C,K,F,I,A,Q,s,S,P,hk,wx0,wx1,wx2,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[D,B,C,K,F,I,A,Q,W,m,f,S,P,hk,wx0,wx1,wx2,wx3,wx7,E]
    ·rcases h.cash67 with N|⟨N,YB⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with U|U
      ·rcases step53 k (4) with j|j
       ·linarith only[D,h.q.he.2,d,F,I,A,Q,S,P,hk,wx0,wx1,wx2,wx3,wx7,E,N,j]
       ·linarith only[D,B,C,K,F,I,A,Q,S,P,hk,wx0,wx1,wx2,wx3,wx7,E,N]
      ·linarith only[D,B,C,K,F,I,A,Q,S,P,hk,wx0,wx1,wx2,wx3,wx7,E,N]
     ·linarith only[D,B,C,K,F,I,A,g,S,P,hk,wx0,wx1,wx2,wx3,wx7,E,N]
   ·rcases nu with E|E
    ·linarith only[D,B,C,K,F,I,A,O,o,W,n,hk,rv,lmu,xmu,J,wx2,wx5,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·rcases uca nuq with U|⟨U,YA⟩
      ·linarith only[D,B,C,K,F,I,A,Q,W,ay,P,hk,J,wx0,wx1,wx2,wx5,E,N,U]
      ·linarith only[D,B,C,K,F,I,A,O,o,n,P,hk,J,wx0,wx1,wx2,wx5]
     ·linarith only[D,C,K,F,I,A,h.limit,Q,l,n,f,P,hk,J,wx0,wx1,wx2,wx5,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with V|V
   ·linarith only[B,C,d,K,F,I,A,O,W,m,f,x,hs,hL,hX,lmu,J,y71,w71,V]
   ·rcases uca nuq with E|⟨E,YC⟩
    ·linarith only[B,C,K,F,I,A,Q,s,x,P,hk,lmu,xmu,J,y71,w71,V,E]
    ·linarith only[B,C,K,F,I,A,O,o,n,x,P,hk,xmu,J,y71,w71,V,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨C,N,R,YK⟩|⟨C,N,R⟩|⟨C,N,R⟩|⟨C,N⟩|⟨C,N,R,YK⟩|⟨C,N,R⟩|⟨C,N,R,_⟩|⟨C,N⟩
   ·obtain ⟨YG,x,j,YO⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[B,n,YI,YA,V,hg,hw,A,C]
   ·obtain ⟨YG,x,j⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[B,n,YI,YA,V,hg,hw,A,C]
   ·obtain ⟨YG,x,j⟩:=uqj (extra) C (by decide)
    linarith only[F,K,B,YA,V,O,D,J,av,yn,ya,hg,g,hw,A,C,N,R,j]
   ·obtain ⟨YG,x⟩:=uqk (extra) C (by decide)
    rcases h.cash67 with S|⟨S,s⟩
    ·rcases ubS h.q.hp (by decide) (13) with U|U
     ·linarith only[f,B,n,YI,YA,V,hg,A,C,U]
     ·rcases ubS h.q.hp (by decide) (14) with W|W
      ·linarith only[F,M,K,B,YA,V,O,D,un,ut,av,hg,A,la,C,N,x,W]
      ·linarith only[F,M,K,E,P,Q,V,O,D,ut,g,I,C,N,x,S,W]
    ·linarith only[F,M,K,E,P,B,Q,V,O,D,av,yn,ya,hg,A,C,N,x,S]
   ·obtain ⟨YG,x,j,YO⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (12) with S|S
    ·linarith only[F,f,B,YA,V,O,D,J,av,yn,ya,hg,A,C,N,R,YK,YO,S]
    ·linarith only[F,E,P,Q,V,O,D,ut,av,g,A,I,C,N,R,YK,YO,S]
   ·obtain ⟨YG,x,j⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (11) with S|S
    ·rcases ubS h.q.hp (by decide) (10) with U|U
     ·linarith only[f,B,n,YI,YA,V,hg,A,C,U]
     ·rcases h.cash67 with W|⟨W,YC⟩
      ·rcases step53 i (0) with o|o
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with l|l
        ·rcases step53 e (0) with YM|YM
         ·linarith only[B,YI,YA,hg,A,la,C,S,o,YM]
         ·rcases h.vCases with YQ|⟨YQ,YV,Ys,YU,Yo,Yn⟩
          ·linarith only[F,M,YA,Q,O,D,ut,ay,A,I,C,N,R,j,U,W,l,YM,YQ]
          ·linarith only[f,hg,A,C,S,YV,YU]
        ·linarith only[f,B,YA,V,ya,hg,A,C,S,o,l]
       ·rcases h.ueM high with ⟨l,YN⟩|l|⟨l,YN,YR,YW⟩|⟨l,YN,YR,YW⟩
        ·linarith only[W,l]
        ·linarith only[F,M,B,Q,O,D,ut,g,A,I,C,N,R,j,U,W,o,l]
        ·linarith only[F,M,B,V,O,D,ut,hg,g,A,C,N,R,j,S,W,o,YN]
        ·linarith only[f,B,YA,V,hg,A,C,S,YR]
      ·rcases h.uCases with o|⟨o,Yg,Yf,Yd,Yx⟩
       ·rcases ubS h.modT (by decide) (0) with l|l
        ·linarith only[W,o,l]
        ·linarith only[F,M,B,YA,V,O,D,yn,ya,hg,A,la,C,N,R,j,S,o,l]
       ·linarith only[f,B,n,YA,V,hg,A,C,S,Yf]
    ·rcases h.cash67 with U|⟨U,YF⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
      ·linarith only[F,M,E,P,Q,O,D,ut,ay,g,A,I,C,N,R,j,S,U,W]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
       ·linarith only[F,M,E,P,Q,V,O,D,ut,g,I,C,N,R,j,S,U]
       ·linarith only[F,M,E,P,Q,V,O,D,ut,ya,hg,g,A,C,N,R,j,U,o]
     ·rcases h.uCases with W|⟨W,YC,YJ,YE,YS⟩
      ·linarith only[F,M,E,P,Q,V,O,D,g,I,C,N,R,j,S,U,W]
      ·linarith only[F,M,E,P,B,Q,V,O,D,uv,hg,A,C,N,R,j,U,YJ]
   ·obtain ⟨YG,x,j,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨S,s⟩|⟨S,s,YH,YD⟩|⟨S,s,YH,YD⟩|⟨S,s,YH,YD,Yj⟩|⟨S,s,YH,YD,Yj⟩
    ·linarith only[F,K,E,B,Q,O,h.pay.floor,av,g,A,m,lm,I,C,N,R,j,s]
    ·rcases h.ueM high with ⟨U,YF⟩|U|⟨U,YF,YT,YL⟩|⟨U,YF,YT,YL⟩
     ·linarith only[S,U]
     ·rcases step53 p (53) with W|W
      ·rcases ubS h.q.hp (by decide) (10) with o|o
       ·linarith only[f,B,n,A,I,C,s,YD,W,o]
       ·linarith only[B,n,g,A,I,C,YD,U,W,o]
      ·rcases ubS h.q.hp (by decide) (10) with o|o
       ·linarith only[F,K,f,B,YI,Q,O,ut,hg,m,lm,C,N,R,j,S,W,o]
       ·linarith only[F,K,P,Q,O,ut,g,A,I,C,N,R,j,S,s,YD,U,o]
     ·linarith only[F,K,P,Q,O,ut,g,A,I,C,N,R,j,S,s,YH,YF,YL]
     ·linarith only[F,K,P,Q,O,ut,g,A,I,C,N,R,j,S,s,YH,YF,YL]
    ·rcases h.vCases with U|⟨U,YF,YT,YL,Yq,Yl⟩
     ·linarith only[F,K,f,Q,O,ut,yn,ya,A,lm,I,C,N,R,j,S,s,YD,U]
     ·linarith only[f,P,m,YH,U,YF]
    ·linarith only[F,K,E,B,Q,O,ut,g,A,lm,I,C,N,R,j,S,s,YD]
    ·linarith only[F,K,E,B,Q,O,ut,g,A,lm,I,C,N,R,j,S,s,YD]
   ·obtain ⟨YG,x⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨S,s⟩|S
    ·simp only at s
     rcases step53 p (365) with U|U
     ·rcases h.ubv high with ⟨W,YC⟩|⟨W,YC,YJ,YE⟩|⟨W,YC,YJ,YE⟩|⟨W,YC,YJ,YE,YS⟩|⟨W,YC,YJ,YE,YS⟩
      ·linarith only[F,M,K,E,Q,O,h.pay.floor,av,yn,ya,g,A,m,lm,I,C,x,s,YC]
      ·linarith only[F,M,K,E,B,Q,O,ut,g,A,m,I,C,x,s,W,YC,YE]
      ·linarith only[F,M,K,P,Q,O,ut,g,m,high.w5,lm,I,C,x,s,W,YC,YE]
      ·linarith only[B,n,g,A,high.w5,lm,I,C,U,YE]
      ·linarith only[B,n,g,A,high.w5,lm,I,C,U,YE]
     ·linarith only[F,M,K,P,Q,O,J,un,av,g,A,m,lm,I,C,x,s,U]
    ·linarith only[F,M,K,E,Q,O,J,h.pay.floor,av,yn,ya,g,A,m,lm,I,N,x,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb2 I with d|⟨d,YP⟩|d
   ·linarith only[M,K,E,P,B,Q,V,O,D,J,av,yn,ya,A,I,YB,y,y2,d]
   ·linarith only[K,E,P,B,Q,V,O,D,J,av,yn,ya,A,I,YB,y,y2,d,YP]
   ·linarith only[M,K,E,P,Q,O,D,J,av,g,A,m,lm,I,YB,y,y2,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb3 I with d|⟨d,YP,Ym⟩|d
   ·linarith only[M,K,E,P,B,Q,V,O,D,J,av,yn,ya,cm,A,I,y,y2,d]
   ·linarith only[E,P,Q,V,O,D,J,av,yn,ya,cm,g,lm,I,y,y2,d,YP,Ym]
   ·linarith only[M,K,E,Q,O,J,h.pay.floor,av,yn,ya,cm,g,A,m,lm,I,y,y2,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases ubV hb0 (by decide) (1744) with d|d
   ·linarith only[M,K,E,P,Q,V,O,D,J,av,yn,ya,cm,A,m,lm,YB,y,y2]
   ·linarith only[M,K,E,P,Q,V,O,D,J,av,yn,ya,cm,g,A,lm,y,y2,d]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5008 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F5008 z:=by
 have h:=pay ⟨20707640,14649461,-19130832,4942318,10514764,-15456942,-2383341,0,1052272,26030202,395858,3128617,-7140478,637363,650033,122534,286606⟩ (106226) ⟨by decide,by decide,by decide,cast75xj313k2⟩
 dsimp only [F5008,holds,coords,R5008,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75e296k146:JRulesB72 .e .psi 256 ⟨2205553556,2205553556,-2292907242,463169412,1275536269,-1738705541,-328571808,0,4000000010,4000000010,31612829,473482199,-705392538,4000000002,66214330,0,35870966⟩ 5245448 21555985:=by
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
  rcases cost with ⟨D,G,YN,j⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩
  ·have U:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YD,N,YH,s⟩|⟨YD,N,YH,s,YM⟩
   ·rcases ubS h.q.hp (by decide) (10) with P|P
    ·rcases h.neg hz with O|⟨O,f⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·rcases h.ucJ with ⟨m,YA⟩|⟨m,YA⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩|⟨m,YA,YG,YI⟩
       ·linarith only[A,B,C,E,h.q.hs,I,Q,re,V,R,D,G,j,s,U,m]
       ·linarith only[A,B,C,E,YF,YE,I,Q,x,n,V,R,D,G,j,s,U]
       ·linarith only[A,B,C,I,Q,n,ay,ez,R,D,G,j,s,U,M,m,YA,YG]
       ·linarith only[A,B,C,I,Q,n,ay,ez,R,D,G,j,s,U,M,m,YA,YG]
       ·linarith only[A,B,C,I,Q,n,ay,ez,R,D,G,j,s,U,M,m,YA,YG]
       ·linarith only[A,B,C,I,n,ay,ez,R,D,G,j,s,U,M,m,YA,YG,YI]
       ·linarith only[A,B,C,I,n,ay,ez,R,D,G,j,s,U,M,m,YA,YG,YI]
      ·linarith only[A,B,C,E,I,Q,S,K,x,ya,V,R,D,G,j,s,U,M]
     ·linarith only[A,B,C,I,Q,S,x,ue,V,YL,D,G,j,s,U,O]
    ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩
     ·linarith only[A,B,l,E,YF,YE,I,Q,um,ez,az,D,G,j,s,U,P,f]
     ·linarith only[A,B,C,YF,YE,I,h.pay.floor,x,n,uv,ez,D,G,j,s,U,P,f]
     ·linarith only[A,B,C,YF,YE,I,h.pay.floor,x,n,uv,ez,az,D,G,j,s,U,P]
     ·linarith only[A,B,C,YF,YE,I,x,n,uv,ez,D,G,j,s,U,P,f,o]
     ·linarith only[A,B,C,YF,YE,I,h.pay.floor,x,n,uv,ez,az,D,G,j,s,U,P]
     ·linarith only[A,B,C,YF,YE,I,h.pay.floor,x,n,uv,ez,D,G,j,s,U,P,o]
     ·linarith only[A,B,C,YF,YE,I,h.pay.floor,x,n,uv,ez,D,G,j,s,U,P,o]
   ·linarith only[A,B,C,E,Q,S,x,uk,V,R,D,G,j,s,YM,U]
  ·have U:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YD,N⟩|⟨YD,N,YH⟩
   ·rcases h.ucJ with ⟨P,d⟩|⟨P,d⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩|⟨P,d,YK,g⟩
    ·linarith only[A,B,F,E,YC,I,h.pay.floor,re,V,R,az,hz.hw,D,G,N,U,d]
    ·linarith only[A,B,F,C,I,K,x,n,uv,rb,ez,V,D,G,N,U,d]
    ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,g]
    ·rcases h.zero67 with O|O|O|⟨O,f⟩|O|O|O
     ·linarith only[A,P,O]
     ·linarith only[A,d,O]
     ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,O]
     ·linarith only[A,B,F,J,C,E,I,K,x,n,V,R,D,G,N,U,f]
     ·linarith only[A,B,F,J,C,E,I,x,n,V,R,D,G,N,U,g,O]
     ·linarith only[A,B,F,J,C,E,I,K,x,n,V,R,D,G,N,U,O]
     ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,O]
    ·linarith only[A,B,F,E,I,re,x,n,ue,yn,ya,R,D,G,N,U,YK,g]
    ·rcases h.vCases with O|⟨O,f,YB,o,YP,YO⟩
     ·rcases h.zero67 with M|M|M|⟨M,YJ⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,d,M]
      ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,M]
      ·linarith only[A,B,F,C,W,I,K,re,n,R,D,G,N,U,P,O,YJ]
      ·linarith only[A,B,F,J,C,E,W,I,n,R,D,G,N,U,P,g,M]
      ·linarith only[A,B,F,C,W,I,K,re,n,R,D,G,N,U,P,O,M]
      ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,M]
     ·rcases h.noGPay with M|⟨M,YJ⟩|M
      ·linarith only[A,J,YC,D,YK,O,f,YB,M]
      ·linarith only[A,P,M]
      ·rcases h.zero67 with m|m|m|⟨m,YA⟩|m|m|m
       ·linarith only[A,P,m]
       ·linarith only[A,d,m]
       ·linarith only[A,B,F,J,C,I,S,x,V,D,G,N,U,g,O,f,m]
       ·linarith only[A,B,F,J,C,I,S,x,V,D,G,N,U,g,O,f,YA]
       ·linarith only[A,B,F,J,C,I,S,x,V,D,G,N,U,g,O,f,m]
       ·linarith only[A,B,F,J,C,I,S,x,V,D,G,N,U,g,O,f,m]
       ·linarith only[A,B,F,J,C,I,S,x,V,D,G,N,U,g,O,f,m]
    ·rcases h.neg hz with O|⟨O,f⟩
     ·rcases h.zero67 with M|M|M|⟨M,YJ⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,d,M]
      ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,M]
      ·linarith only[A,B,F,J,C,E,I,K,x,n,V,R,D,G,N,U,YJ]
      ·linarith only[A,B,F,J,C,E,I,x,n,V,R,D,G,N,U,g,M]
      ·linarith only[A,B,F,J,C,E,I,K,x,n,V,R,D,G,N,U,M]
      ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,P,M]
     ·rcases h.zero67 with M|M|M|⟨M,YJ⟩|M|M|M
      ·linarith only[A,P,M]
      ·linarith only[A,d,M]
      ·linarith only[A,B,F,J,C,W,I,K,x,n,V,D,G,N,U,O,M]
      ·linarith only[A,B,F,C,E,W,I,K,x,n,V,D,G,N,U,O,YJ]
      ·linarith only[A,B,F,J,C,W,I,x,n,yn,ya,V,D,G,N,U,O,M]
      ·linarith only[A,B,F,C,E,W,I,K,x,n,V,D,G,N,U,O,M]
      ·linarith only[A,B,F,C,W,I,K,x,n,ue,V,D,G,N,U,O,M]
   ·linarith only[A,B,F,E,YC,um,n,rb,V,R,hz.hw,D,G,N,YH,U]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,N⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with P|⟨P,d⟩|P
   ·linarith only[A,J,E,YC,YF,YE,az,hz.hw,D,P]
   ·linarith only[A,B,F,E,YC,I,h.pay.floor,re,V,R,az,hz.hw,D,G,N,U,d]
   ·rcases h.ucJ with ⟨O,f⟩|⟨O,f⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩|⟨O,f,YB,o⟩
    ·linarith only[A,B,F,E,YC,I,re,V,R,az,hz.hw,D,G,N,U,P,f]
    ·linarith only[A,B,F,l,C,I,K,x,n,ez,V,D,G,N,U,P,f]
    ·linarith only[A,B,F,J,C,E,W,I,K,n,R,D,G,N,U,O,o]
    ·linarith only[A,B,F,l,C,E,I,K,x,n,V,R,D,G,N,U,o]
    ·linarith only[A,B,F,C,E,I,re,n,R,hz.hw,D,G,N,U,O,YB,o]
    ·linarith only[A,B,F,l,C,I,K,x,n,ez,V,D,G,N,U,P,o]
    ·linarith only[A,B,F,l,C,I,K,x,n,ez,V,R,D,G,N,U,o]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YD,N⟩:=ugT (mix) D (by decide)
   linarith only[A,B,F,E,I,um,n,rb,ez,V,R,hz.hw,D,G,N,U]
  ·have U:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YD,N,YH⟩|⟨YD,N,YH⟩|⟨YD,N⟩
   ·rcases ubS h.q.hp (by decide) (31) with P|P
    ·linarith only[A,E,ez,YL,D,P]
    ·linarith only[A,B,F,C,YF,YE,I,Q,n,uk,ez,kz,G,YD,YH,U,P]
   ·linarith only[A,B,F,l,C,YF,YE,Q,n,uk,ez,YL,D,G,N,YH,U]
   ·linarith only[A,B,F,l,C,YF,YE,I,Q,n,uk,ez,YL,G,YD,N,U]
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
  have U:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,S⟩|⟨C,F,S⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,M⟩|⟨P,M,O⟩
   ·rcases hf with K|K
    ·linarith only[A,I,E,J,h.q.hK,N,D,B,h.pay.floor,f,uk,V,R,W,F,M,U,K]
    ·linarith only[A,I,E,J,Q,m,s,N,D,B,f,d,g,V,R,C,F,M,U,K]
   ·rcases hf with K|K
    ·linarith only[A,I,E,J,m,s,N,D,l,n,V,R,W,F,P,O,U,K]
    ·linarith only[A,I,E,J,Q,m,s,N,D,B,f,d,g,V,R,C,F,O,U,K]
  ·obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,E,J,m,s,N,D,l,n,V,R,W,C,F,O,U,K]
   ·rcases h.far1 R more C with x|x
    ·rcases ubS h.q.hp (by decide) (140) with j|j
     ·linarith only[A,I,Q,m,s,N,D,B,f,d,g,V,R,W,C,F,O,U,K,j]
     ·rcases step53 k (115) with o|o
      ·linarith only[A,I,Q,m,s,N,D,n,f,V,R,W,C,F,O,U,K,j,o]
      ·linarith only[A,I,E,J,N,D,B,f,V,R,W,C,F,O,U,K,j,o]
    ·linarith only[A,I,E,J,Q,m,s,N,D,B,f,d,g,V,C,F,O,U,K,x]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,M,O⟩|⟨P,M⟩
   ·linarith only[A,E,J,m,N,D,l,n,V,R,W,ef,gr,C,S,M,O,U]
   ·linarith only[A,I,E,J,N,B,h.pay.floor,n,f,V,R,W,hw,gr,S,P,M,U]
  ·obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,E,J,N,B,h.pay.floor,n,f,V,R,W,hw,gr,C,S,M,U]
  ·obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,E,J,N,B,h.pay.floor,n,f,V,R,W,hw,gr,C,F,M,U]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,g,Q,P,N,B,E,n,j,W,U,hs,hL,wx0,wx1,wx3,O,I]
    ·linarith only[A,K,C,F,Q,P,N,B,o,f,U,S,hs,hL,wx0,wx1,wx3,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,g,Q,P,N,B,E,n,j,W,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,K,C,F,Q,P,N,B,o,f,U,S,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,g,Q,P,N,B,E,n,j,W,U,hs,wx0,wx1,wx3,wx7,O,I]
    ·linarith only[A,K,C,F,Q,P,N,B,o,f,U,S,hs,wx0,wx1,wx3,wx7,O,I]
   ·rcases nu with I|I
    ·linarith only[A,K,C,F,Q,P,N,B,E,l,s,j,W,S,hs,lmu,J,wx2,wx5,O,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
     ·linarith only[A,K,C,F,h.q.hr,h.q.hs,N,B,E,s,S,hs,J,wx0,wx2,wx5,O]
     ·linarith only[A,K,C,F,Q,P,N,B,h.limit,f,x,W,S,hs,J,wx0,wx2,wx5,O,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with V|V
   ·linarith only[A,C,F,Q,P,N,B,f,n,j,W,d,S,hs,hL,lmu,J,y71,w71,O,V]
   ·linarith only[A,C,F,Q,P,N,B,E,f,x,d,hs,rv,lmu,J,y71,w71,O,V]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,YG⟩|⟨M,YG⟩|⟨M,YG⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,P,R,YB⟩|⟨C,P,R⟩|⟨C,P,R⟩|⟨C,P⟩|⟨C,P,R,YB⟩|⟨C,P,R⟩|⟨C,P,R,_⟩|⟨C,P⟩
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m,YI⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,K,h.q.hv.2,YK,o,d,hg,hw,B,C]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,K,h.q.hv.2,YK,o,d,hg,hw,B,C]
   ·have f:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m⟩:=uqj (extra) C (by decide)
    linarith only[A,D,K,o,d,N,J,j,av,yn,ya,hg,l,hw,B,C,P,R,m,f]
   ·have f:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (115) with S|S
    ·rcases step53 i (0) with F|F
     ·rcases step53 e (0) with U|U
      ·linarith only[A,K,YK,o,d,hg,B,C,S,F,U]
      ·linarith only[A,D,O,o,h.bi,N,J,j,g,av,hg,B,la,C,P,n,f,S,U]
     ·linarith only[A,D,O,K,o,d,N,J,g,av,yn,ya,hg,l,B,C,P,n,f,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[A,D,O,E,I,N,J,g,av,ay,l,B,M,C,P,n,f,S,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with U|U
      ·rcases step53 k (141) with x|x
       ·linarith only[A,K,o,d,ay,l,B,M,C,S,U,x]
       ·linarith only[A,D,O,I,N,J,g,av,ya,hg,l,B,C,P,n,f,S,F,x]
      ·rcases h.vCases with x|⟨x,YH,YM,YJ,YR,YQ⟩
       ·linarith only[A,D,O,E,I,o,d,N,J,um,g,ya,hg,B,C,P,n,f,U,x]
       ·linarith only[A,ya,U,YH]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m,YI⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (102) with S|S
    ·rcases step53 i (0) with F|F
     ·linarith only[A,D,K,o,N,J,j,un,av,hg,B,la,C,P,YB,YI,f,S,F]
     ·linarith only[A,D,K,o,d,N,J,g,av,yn,ya,hg,l,B,C,P,YB,YI,f,F]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·linarith only[A,D,E,I,N,J,g,av,ay,l,B,M,C,P,YB,YI,f,S,F]
     ·linarith only[A,D,E,I,o,d,N,J,g,av,ya,hg,l,B,C,P,YB,YI,f,F]
   ·have f:0≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (89) with S|S
    ·rcases step53 i (0) with F|F
     ·linarith only[A,YF,K,YK,o,hg,B,la,C,S,F]
     ·rcases ubS h.q.hp (by decide) (88) with U|U
      ·linarith only[A,YF,K,h.q.hv.2,YK,o,d,hg,B,C,U]
      ·linarith only[A,D,O,K,o,d,N,J,g,av,l,B,M,C,R,m,f,F,U]
    ·rcases h.ueM high with ⟨F,Q⟩|F|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩
     ·linarith only[A,D,O,E,I,o,d,N,J,av,l,B,M,C,R,m,f,S,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[A,D,O,E,I,N,J,g,av,l,B,M,C,R,m,f,S,F]
      ·linarith only[A,ya,F,U]
     ·rcases ubS h.q.hp (by decide) (90) with U|U
      ·linarith only[A,D,O,K,o,d,N,J,g,hg,l,B,C,R,m,f,F,Q,U]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with x|x
       ·linarith only[A,D,O,E,I,N,J,g,ay,l,B,M,C,R,m,f,F,U,x]
       ·linarith only[A,D,O,E,I,o,d,N,J,g,l,M,C,R,m,f,F,U]
     ·linarith only[A,D,O,YF,I,K,o,d,N,h.pay.floor,g,hg,B,C,R,m,f,F,s]
   ·have f:-512≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n,m,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with S|⟨S,YA,Yf,YW,YP,YO⟩
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩
     ·linarith only[A,D,E,N,h.pay.floor,av,l,B,V,lm,M,C,P,R,m,f,S,Q]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·rcases step53 i (0) with x|x
       ·linarith only[A,D,K,N,g,yn,ya,hg,B,C,P,R,m,f,F,s,W,U,x]
       ·linarith only[A,D,K,N,g,l,B,V,M,C,P,R,m,f,F,Q,W,x]
      ·rcases h.ueM high with ⟨x,YH⟩|x|⟨x,YH,YM,YJ⟩|⟨x,YH,YM,YJ⟩
       ·linarith only[A,F,x]
       ·rcases step53 p (839) with YC|YC
        ·linarith only[A,D,K,N,g,l,B,M,C,P,R,m,f,F,W,U,x,YC]
        ·linarith only[A,D,E,I,N,g,B,M,C,P,R,m,f,S,F,U,x,YC]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
        ·linarith only[A,ay,YH,YC]
        ·rcases step53 p (829) with YL|YL
         ·linarith only[A,D,N,g,l,B,M,C,P,R,m,f,S,F,Q,U,YJ,YL]
         ·linarith only[A,D,E,I,N,g,ya,B,M,C,P,R,m,f,S,F,Q,YC,YL]
       ·linarith only[A,D,I,N,g,B,M,C,P,R,m,f,S,F,Q,U,YM,YJ]
     ·linarith only[A,D,I,N,g,yn,ya,B,lm,M,C,P,R,m,f,S,F,Q,W]
     ·linarith only[A,D,E,N,g,l,B,lm,M,C,P,R,m,f,S,F,Q,W]
     ·linarith only[A,D,E,N,g,l,B,lm,M,C,P,R,m,f,S,F,Q,W]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩
     ·linarith only[A,YP,F]
     ·linarith only[A,D,I,N,j,l,B,V,M,C,P,R,m,f,S,YA,YO,W]
     ·linarith only[A,YF,I,V,S,YA,s]
     ·linarith only[A,l,V,S,YA,Q]
     ·linarith only[A,l,V,S,YA,Q]
   ·have f:-1024≤yJ:=by clear * - jm C;omega
    obtain ⟨YE,n⟩:=ued (extra) C (by decide)
    rcases se M C with ⟨S,YA⟩|S
    ·simp only at YA
     rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩
     ·linarith only[A,D,O,E,I,N,h.pay.floor,av,l,B,V,lm,M,C,n,YA,f,Q]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·linarith only[A,D,O,K,N,g,yn,ya,l,B,V,M,C,n,YA,f,F,W,U]
      ·linarith only[A,D,O,E,I,N,g,l,B,M,C,n,YA,f,F,Q,W,U]
     ·rcases h.vCases with U|⟨U,YN,YV,YU,YT,YS⟩
      ·linarith only[A,D,O,I,N,g,yn,ya,B,lm,M,C,n,YA,f,F,Q,W,U]
      ·linarith only[A,YF,I,V,s,U,YN]
     ·linarith only[A,D,O,E,I,N,g,l,B,lm,M,C,n,YA,f,F,Q,W]
     ·linarith only[A,D,O,E,I,N,g,l,B,lm,M,C,n,YA,f,F,Q,W]
    ·rcases h.ubv high with ⟨F,Q⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W⟩|⟨F,Q,s,W,YD⟩|⟨F,Q,s,W,YD⟩
     ·linarith only[A,D,O,E,I,N,h.pay.floor,av,l,B,V,lm,M,P,n,S,f,Q]
     ·linarith only[A,D,O,E,I,K,N,g,B,V,M,P,n,S,f,F,Q,W]
     ·linarith only[A,D,O,I,N,g,l,V,high.w5,lm,M,P,n,S,f,F,Q,W]
     ·linarith only[A,D,O,E,I,N,g,l,B,lm,M,P,n,S,f,F,Q,W]
     ·linarith only[A,D,O,E,I,N,g,l,B,lm,M,P,n,S,f,F,Q,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,E,I,K,o,d,N,J,j,av,yn,ya,B,V,M,YG,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,E,I,K,o,d,N,J,j,av,yn,ya,cm,B,V,M,y,y2,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,E,I,K,o,d,N,J,j,av,yn,ya,B,V,M,YG,y,y2,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5195j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5195 z:=by
 have h:=pay ⟨2205553556,2205553556,-2292907242,463169412,1275536269,-1738705541,-328571808,0,4000000010,4000000010,31612829,473482199,-705392538,4000000002,66214330,0,35870966⟩ (5245448) (21555985) ⟨by decide,by decide,by decide,jet75e296k146⟩
 dsimp only [F5195,holds,coords,R5195,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (86223940:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh287k0:MixRules62 .aux 256 ⟨31849779,26426918,-32445239,7316285,18961386,-26277532,1177681,0,12614462,26486553,640403,4172759,-17106478,4606872,1066927,66544,184975⟩ 731631:=by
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
  rcases cost with ⟨B,C,m,j⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨d,P,l,x⟩|⟨d,P,l,x,YF⟩
   ·rcases h.cash67 with W|⟨W,YE⟩
    ·rcases h.ucJ with ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩
     ·linarith only[W,Q]
     ·rcases step53 k (-1) with K|K
      ·linarith only[A,D,O,h.so,J,M,s,g,kz,B,C,m,j,x,W,K]
      ·rcases step53 i (0) with YD|YD
       ·linarith only[A,D,h.b0,I,J,M,un,s,V,R,B,C,m,j,x,K]
       ·linarith only[A,G,O,I,J,M,s,g,B,C,m,j,x,W,K,YD]
     ·linarith only[A,n,I,J,M,s,g,V,R,B,C,m,j,x,W,S,o]
     ·linarith only[A,n,I,J,M,s,g,V,R,B,C,m,j,x,W,S,o]
     ·linarith only[A,n,I,J,M,s,g,V,R,B,C,m,j,x,W,S,o]
     ·rcases ubS h.q.hp (by decide) (0) with K|K
      ·linarith only[YA,B,S,o,K]
      ·linarith only[A,N,n,I,J,s,uv,R,B,C,m,j,x,W,S,f,K]
     ·linarith only[A,YA,D,I,J,s,g,R,B,C,m,j,x,W,S,o,f]
    ·linarith only[A,n,I,h.so,J,M,un,ue,V,R,B,C,m,j,x,W]
   ·linarith only[A,n,I,h.so,M,h.pay.pole.1,un,ue,V,R,B,C,m,j,x,YF]
  ·rcases uhz (mix) B (by decide) with ⟨d,P⟩|⟨d,P,l⟩
   ·rcases h.noGPay with W|⟨W,YE⟩|W
    ·linarith only[N,D,G,h.b0,h.so,az,hz.hw,B,W]
    ·linarith only[A,E,F,O,I,J,h.pay.floor,re,g,V,R,az,hz.hw,B,C,P,YE]
    ·rcases h.ucJ with ⟨Q,S⟩|⟨Q,S⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩|⟨Q,S,o,f⟩
     ·linarith only[A,E,F,O,I,J,re,g,V,R,az,hz.hw,B,C,P,W,S]
     ·linarith only[A,E,F,YA,D,I,J,U,un,s,g,V,B,C,P,W,S]
     ·linarith only[A,E,F,N,D,G,O,I,J,U,s,R,B,C,P,Q,f]
     ·linarith only[A,E,F,YA,n,D,I,J,U,un,s,V,B,C,P,W,f]
     ·linarith only[A,E,F,D,O,I,J,re,s,g,R,B,C,P,Q,o,f]
     ·rcases h.zero67 with K|K|K|⟨K,YC⟩|K|K|K
      ·linarith only[Q,K]
      ·linarith only[S,K]
      ·linarith only[A,E,F,N,D,G,O,I,J,U,s,R,B,C,P,Q,K]
      ·linarith only[A,E,F,D,G,O,I,J,U,s,V,R,B,C,P,Q,YC]
      ·linarith only[A,E,F,N,G,O,I,J,s,V,R,B,C,P,Q,f,K]
      ·linarith only[A,E,F,D,G,O,I,J,U,s,V,R,B,C,P,Q,K]
      ·linarith only[A,E,F,N,O,I,J,U,s,g,V,R,B,C,P,Q,K]
     ·rcases h.zero67 with K|K|K|⟨K,YC⟩|K|K|K
      ·linarith only[Q,K]
      ·linarith only[S,K]
      ·linarith only[A,E,F,N,D,G,O,I,J,U,s,R,B,C,P,Q,K]
      ·linarith only[A,E,F,N,O,I,J,U,s,g,V,R,B,C,P,Q,YC]
      ·linarith only[A,E,F,N,D,G,O,I,J,s,R,B,C,P,Q,f,K]
      ·linarith only[A,E,F,D,G,O,I,J,U,s,V,R,B,C,P,Q,K]
      ·linarith only[A,E,F,D,G,O,I,J,U,s,V,R,B,C,P,Q,K]
   ·linarith only[A,E,F,N,D,G,I,h.pay.floor,um,rb,V,R,az,B,C,P,l]
  ·obtain ⟨d,P⟩:=ugc (mix) B (by decide)
   linarith only[A,E,F,N,D,G,I,J,h.pay.floor,um,rb,V,R,az,B,C,P]
  ·obtain ⟨d,P⟩:=ugT (mix) B (by decide)
   linarith only[A,E,F,N,D,G,I,J,h.pay.floor,um,rb,V,R,az,B,C,P]
  ·rcases uqo (mix) B (by decide) with ⟨d,P,l⟩|⟨d,P,l⟩|⟨d,P⟩
   ·linarith only[A,E,n,I,J,M,s,uv,uk,g,kz,YB,B,C,P,l]
   ·linarith only[A,E,F,n,I,M,s,uv,uk,g,kz,YB,B,C,P,l]
   ·linarith only[A,E,F,n,I,J,M,s,uv,uk,g,kz,YB,C,d,P]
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
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨M,J⟩|⟨M,J,N⟩
   ·rcases hf with K|K
    ·linarith only[F,D,C,S,f,O,h.pay.floor,j,U,W,g,Q,R,V,lf,B,J,K]
    ·linarith only[F,D,d,C,x,h.b0,o,O,I,E,W,m,n,Q,R,A,B,J,K]
   ·rcases hf with K|K
    ·linarith only[F,D,C,f,o,O,I,E,s,U,Q,R,V,B,M,N,K]
    ·linarith only[F,D,d,C,x,h.b0,o,O,I,E,W,m,n,Q,R,A,B,N,K]
  ·obtain ⟨M,J,N⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with K|K
   ·linarith only[F,D,C,f,o,O,I,E,s,U,Q,R,V,A,B,N,K]
   ·linarith only[F,D,d,C,x,h.b0,o,O,I,E,W,m,n,Q,R,A,B,N,K]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨M,J,N⟩|⟨M,J⟩
   ·linarith only[D,C,f,o,O,I,j,U,Q,R,V,gr,her,A,P,J,N]
   ·linarith only[F,D,C,S,f,O,h.pay.floor,j,U,W,Q,V,hw,gr,her,P,M,J]
  ·obtain ⟨M,J⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[F,D,C,S,f,O,h.pay.floor,j,U,W,Q,V,hw,gr,her,A,P,J]
  ·obtain ⟨M,J⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[F,D,C,S,f,O,h.pay.floor,j,U,W,Q,V,hw,gr,her,A,B,J]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[I,D,E,d,K,Q,J,A,B,j,S,U,O,hs,hL,hX,wx0,wx1,wx3,C]
    ·linarith only[I,E,K,Q,J,A,B,n,V,O,f,hk,hL,hX,wx0,wx1,wx3,C]
   ·rcases nu with C|C
    ·linarith only[I,D,E,d,K,Q,J,A,B,j,S,U,O,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·linarith only[I,E,K,Q,J,A,B,n,V,O,f,hk,wx0,wx1,wx2,wx3,wx7,C]
   ·rcases nu with C|C
    ·linarith only[I,D,E,d,K,Q,J,A,B,j,S,U,O,hs,wx0,wx1,wx2,wx3,wx7,C]
    ·rcases ubS h.q.hp (by decide) (63) with P|P
     ·linarith only[I,h.q.he.2,K,Q,J,A,W,V,O,f,hk,wx0,wx1,wx2,wx3,wx7,C,P]
     ·linarith only[I,D,E,K,J,A,W,V,f,hk,hs,F,wx1,wx2,wx3,wx7,P]
   ·rcases nu with C|C
    ·linarith only[I,D,E,K,J,A,B,j,x,m,S,U,hs,rv,lmu,xmu,F,wx2,wx5,C]
    ·linarith only[I,D,E,K,J,A,B,W,x,m,hk,rv,F,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with N|N
   ·linarith only[D,E,h.b0,Q,J,A,B,n,j,m,S,U,o,hk,lmu,xmu,F,y71,w71,N]
   ·rcases uca nuq with C|⟨C,s⟩
    ·linarith only[h.q.hv.2,K,J,A,n,W,V,o,f,hk,hs,lmu,xmu,F,y71,w71,N,C]
    ·linarith only[D,E,K,J,A,W,m,o,hk,hs,rv,xmu,F,y71,w71,N,C,s]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YG⟩|⟨I,YG⟩|⟨I,YG⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨D,O,R,YF⟩|⟨D,O,R⟩|⟨D,O,R⟩|⟨D,O⟩|⟨D,O,R,YF⟩|⟨D,O,R⟩|⟨D,O,R,_⟩|⟨D,O⟩
   ·obtain ⟨g,m,W,YA⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[B,N,h.q.ha,YD,l,hg,hw,A,D]
   ·obtain ⟨g,m,W⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[B,N,h.q.ha,YD,l,hg,hw,A,D]
   ·obtain ⟨g,m,W⟩:=uqj (extra) D (by decide)
    linarith only[C,E,B,YD,l,M,F,n,av,yn,ya,hg,ie,hw,A,D,O,R,W]
   ·obtain ⟨g,m⟩:=uqk (extra) D (by decide)
    linarith only[C,J,E,P,U,B,YD,l,M,F,n,av,yn,ya,hg,A,D,O,m]
   ·obtain ⟨g,m,W,YA⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with V|V
    ·rcases step53 i (0) with K|K
     ·linarith only[C,B,YD,M,F,n,av,yn,ya,hg,A,la,D,O,R,YF,YA,V,K]
     ·linarith only[C,B,YD,M,F,ut,av,yn,ya,hg,ie,A,la,D,O,R,YF,YA,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[C,P,U,Q,M,F,ut,av,ay,ie,A,I,D,O,R,YF,YA,V,K]
     ·linarith only[C,U,Q,l,M,F,ut,av,ya,ie,A,I,D,O,R,YF,YA,V,K]
   ·obtain ⟨g,m,W⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with V|V
    ·rcases step53 i (0) with K|K
     ·linarith only[f,B,h.q.ha,YD,hg,A,la,D,V,K]
     ·rcases ubS h.q.hp (by decide) (88) with o|o
      ·linarith only[f,B,N,h.q.ha,YD,l,hg,A,D,o]
      ·rcases h.cash67 with YC|⟨YC,YK⟩
       ·linarith only[C,J,N,l,M,F,ut,ie,A,la,I,D,O,R,W,K,o,YC]
       ·linarith only[C,J,B,l,M,F,av,ie,A,la,I,D,O,R,W,K,o,YC]
    ·rcases h.ueM high with ⟨K,j⟩|K|⟨K,j,d,s⟩|⟨K,j,d,s⟩
     ·rcases h.uCases with o|⟨o,YS,YL,YR,YQ⟩
      ·linarith only[C,J,U,Q,l,M,F,ie,A,I,D,O,R,W,V,K,j,o]
      ·rcases ubS h.q.hp (by decide) (90) with YC|YC
       ·linarith only[C,J,U,B,YD,l,M,F,uv,hg,A,D,O,R,W,K,YL,YC]
       ·linarith only[C,J,P,U,Q,l,M,F,uv,I,D,O,R,W,K,o,YC]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·rcases h.cash67 with YC|⟨YC,YK⟩
       ·linarith only[C,J,P,U,Q,M,F,ut,ie,A,I,D,O,R,W,V,K,YC]
       ·linarith only[C,J,P,U,Q,M,F,av,ie,A,I,D,O,R,W,V,K,YC]
      ·linarith only[ya,K,o]
     ·linarith only[C,J,U,YD,l,M,F,ut,uv,hg,ie,A,D,O,R,W,K,j]
     ·linarith only[C,J,f,B,N,YD,l,M,h.pay.floor,ut,hg,A,D,O,R,W,K,d]
   ·obtain ⟨g,m,W,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨V,x⟩|⟨V,x,YH,YE⟩|⟨V,x,YH,YE⟩|⟨V,x,YH,YE,YM⟩|⟨V,x,YH,YE,YM⟩
    ·rcases h.cash67 with K|⟨K,j⟩
     ·linarith only[V,K]
     ·linarith only[C,E,P,U,Q,M,av,ie,A,S,lm,I,D,O,R,W,x,j]
    ·rcases ubS h.q.hp (by decide) (85) with K|K
     ·rcases step53 i (0) with o|o
      ·linarith only[C,E,B,Q,M,ut,yn,ya,hg,A,D,O,R,W,V,YH,YE,K,o]
      ·linarith only[C,E,f,B,N,Q,M,ut,A,S,I,D,O,R,W,V,x,YE]
     ·linarith only[C,E,U,Q,M,ut,ie,A,I,D,O,R,W,V,x,YH,YE,K]
    ·rcases h.ueM high with ⟨K,j⟩|K|⟨K,j,d,s⟩|⟨K,j,d,s⟩
     ·linarith only[V,K]
     ·linarith only[C,E,f,Q,M,ut,A,S,lm,I,D,O,R,W,V,x,YE,K]
     ·rcases ubS h.q.hp (by decide) (85) with o|o
      ·linarith only[f,hg,A,x,j,d,o]
      ·linarith only[C,E,U,Q,M,ut,ie,A,I,D,O,R,W,V,x,d,s,o]
     ·rcases ubS h.q.hp (by decide) (85) with o|o
      ·linarith only[f,N,hg,lm,x,j,o]
      ·linarith only[C,E,f,N,Q,M,ut,A,S,YJ,I,D,O,R,W,V,s,o]
    ·linarith only[C,E,P,B,Q,M,ut,ie,A,lm,I,D,O,R,W,V,x,YE]
    ·rcases ubS h.q.hp (by decide) (85) with K|K
     ·linarith only[B,N,hg,ie,A,lm,x,K]
     ·linarith only[C,E,P,U,Q,M,ut,ie,A,lm,I,D,O,R,W,V,YE,K]
   ·obtain ⟨g,m⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨V,x⟩|V
    ·simp only at x
     rcases h.ubv high with ⟨K,j⟩|⟨K,j,d,s⟩|⟨K,j,d,s⟩|⟨K,j,d,s,YI⟩|⟨K,j,d,s,YI⟩
     ·linarith only[C,J,E,B,N,Q,M,h.pay.floor,av,ie,A,S,lm,I,D,m,x,j]
     ·linarith only[C,J,E,B,N,Q,M,ut,ie,A,S,I,D,m,x,K,d,s]
     ·linarith only[C,J,E,f,N,Q,M,ut,A,S,YJ,lm,I,D,m,x,K,s]
     ·linarith only[C,J,E,P,B,Q,M,ut,ie,A,lm,I,D,m,x,K,j,s]
     ·linarith only[C,J,E,P,B,Q,M,ut,ie,A,lm,I,D,m,x,K,j,s]
    ·rcases h.ubv high with ⟨K,j⟩|⟨K,j,d,s⟩|⟨K,j,d,s⟩|⟨K,j,d,s,YI⟩|⟨K,j,d,s,YI⟩
     ·linarith only[C,J,E,B,N,Q,M,h.pay.floor,av,ie,A,S,lm,I,O,m,V,j]
     ·linarith only[C,J,E,B,N,Q,M,ut,ie,A,S,I,O,m,V,K,d,s]
     ·linarith only[C,J,E,f,N,Q,M,ut,A,S,YJ,lm,I,O,m,V,K,s]
     ·linarith only[C,J,E,P,B,Q,M,ut,ie,A,lm,I,O,m,V,K,j,s]
     ·linarith only[C,J,E,P,B,Q,M,ut,ie,A,lm,I,O,m,V,K,j,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,E,P,U,B,Q,l,M,F,n,av,yn,ya,A,S,I,YG,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb3 I with YB|⟨YB,YP,YO⟩|YB
   ·linarith only[J,E,P,U,B,YD,l,M,F,n,av,yn,ya,cm,A,I,y,y2,YB]
   ·linarith only[P,U,Q,M,F,n,un,av,cm,A,S,lm,I,y,y2,YB,YP,YO]
   ·rcases h.ubv high with ⟨g,m⟩|⟨g,m,W,YA⟩|⟨g,m,W,YA⟩|⟨g,m,W,YA,YN⟩|⟨g,m,W,YA,YN⟩
    ·linarith only[J,E,B,N,Q,M,h.pay.floor,av,cm,ie,A,S,lm,I,y,y2,YB,m]
    ·linarith only[J,E,B,N,Q,M,ut,cm,ie,A,S,I,y,y2,YB,g,W,YA]
    ·linarith only[J,E,f,N,Q,M,ut,cm,A,S,YJ,lm,I,y,y2,YB,g,YA]
    ·linarith only[J,E,P,B,Q,M,ut,cm,ie,A,lm,I,y,y2,YB,g,m,YA]
    ·linarith only[J,E,P,B,Q,M,ut,cm,ie,A,lm,I,y,y2,YB,g,m,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases ubV hb0 (by decide) (26) with YB|YB
   ·linarith only[J,E,P,U,B,Q,l,M,F,n,av,yn,ya,A,S,I,YG,y,y2]
   ·linarith only[J,E,B,N,Q,M,F,h.pay.floor,ut,av,cm,ie,A,S,lm,y,y2,YB]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5192 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F5192 z:=by
 have h:=pay ⟨31849779,26426918,-32445239,7316285,18961386,-26277532,1177681,0,12614462,26486553,640403,4172759,-17106478,4606872,1066927,66544,184975⟩ (731631) ⟨by decide,by decide,by decide,cast75xh287k0⟩
 dsimp only [F5192,holds,coords,R5192,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xi8k4:Rules53 .a 128 ⟨20219315,20219315,-16333687,3035510,14791089,-17826459,3035463,0,12961189,16333717,634509,5347948,-14070834,4320395,817494,0,720064⟩:=by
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
  rcases cost with ⟨B,D,f,m⟩|⟨B,D,f,m,YD⟩|⟨B,D⟩|⟨B,D,f⟩|⟨B,D⟩|⟨B,D,f⟩|⟨B,D,f⟩|⟨B,D⟩
  ·rcases h.vCases with U|⟨U,YA,YN,YM,YG,YL⟩
   ·rcases h.ucJ with ⟨I,S⟩|⟨I,S⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩
    ·linarith only[A,K,E,G,J,re,uk,j,g,B,D,m,I]
    ·linarith only[A,K,h.q.hs,G,J,un,o,ue,g,B,D,m,U]
    ·linarith only[A,x,K,G,J,o,V,B,D,m,U,I,S,n]
    ·linarith only[A,x,K,G,J,o,V,B,D,m,U,I,S,n]
    ·linarith only[A,x,K,G,J,o,V,B,D,m,U,I,S,n]
    ·linarith only[A,K,E,G,o,d,V,B,D,m,I,S,n,W]
    ·linarith only[A,K,E,G,o,d,V,B,D,m,I,S,n,W]
   ·rcases h.noGPay with I|⟨I,S⟩|I
    ·linarith only[A,F,K,G,J,M,un,j,kz,B,D,m,U]
    ·linarith only[YG,I]
    ·linarith only[A,F,K,G,J,M,un,j,kz,B,D,m,U]
  ·linarith only[A,K,h.b0,h.so,J,M,un,ue,j,g,B,D,m,YD]
  ·rcases h.noGPay with U|⟨U,YA⟩|U
   ·linarith only[F,E,P,h.b0,h.so,az,hz.hw,B,U]
   ·rcases h.cash67 with I|⟨I,S⟩
    ·linarith only[U,I]
    ·linarith only[A,C,F,E,O,G,av,ur,yn,ya,V,B,D,YA,S]
   ·rcases h.ucJ with ⟨I,S⟩|⟨I,S⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩|⟨I,S,n,W⟩
    ·linarith only[A,C,F,E,P,O,G,av,j,V,B,D,U,S]
    ·linarith only[A,C,E,P,G,R,un,o,d,j,B,D,U,S]
    ·linarith only[A,C,F,E,P,O,G,R,o,V,B,D,I,W]
    ·rcases h.zero67 with N|N|N|⟨N,s⟩|N|N|N
     ·linarith only[I,N]
     ·linarith only[S,N]
     ·linarith only[A,C,F,E,O,G,R,o,d,V,B,D,I,N]
     ·linarith only[A,C,E,O,G,R,un,o,j,hz.hw,B,D,W,s]
     ·linarith only[A,C,O,G,re,o,yn,ya,j,V,B,D,I,W,N]
     ·linarith only[A,C,E,P,O,G,R,un,o,j,hz.hw,B,D,N]
     ·linarith only[A,C,F,E,O,G,R,o,d,V,B,D,I,N]
    ·linarith only[A,C,E,O,G,re,o,d,V,B,D,I,n,W]
    ·rcases h.vCases with N|⟨N,s,YK,YJ,YI,YH⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,l⟩|Q|Q|Q
      ·linarith only[I,Q]
      ·linarith only[S,Q]
      ·linarith only[A,C,F,E,P,O,G,R,o,V,B,D,I,Q]
      ·linarith only[A,C,O,G,R,o,d,V,hz.hw,B,D,I,N,l]
      ·linarith only[A,C,O,G,o,d,V,hz.hw,B,D,I,W,N,Q]
      ·linarith only[A,C,O,G,R,o,d,V,hz.hw,B,D,I,N,Q]
      ·linarith only[A,C,O,G,R,o,d,V,hz.hw,B,D,I,N,Q]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,l⟩|Q|Q|Q
      ·linarith only[I,Q]
      ·linarith only[S,Q]
      ·linarith only[A,C,F,K,G,M,un,j,B,D,W,N,s,Q]
      ·linarith only[A,C,F,K,G,M,un,j,B,D,W,N,s,l]
      ·linarith only[A,C,F,K,G,M,un,j,B,D,W,N,s,Q]
      ·linarith only[A,C,F,K,G,M,un,j,B,D,W,N,s,Q]
      ·linarith only[A,C,F,K,G,M,un,j,B,D,W,N,s,Q]
    ·rcases h.zero67 with N|N|N|⟨N,s⟩|N|N|N
     ·linarith only[I,N]
     ·linarith only[S,N]
     ·linarith only[A,C,F,E,P,O,G,R,o,V,B,D,I,N]
     ·linarith only[A,C,F,O,G,R,o,d,j,V,B,D,I,s]
     ·linarith only[A,C,F,P,O,G,o,V,hz.hw,B,D,I,W,N]
     ·linarith only[A,C,E,P,O,G,R,o,j,V,B,D,I,N]
     ·linarith only[A,C,F,E,P,O,G,R,o,V,B,D,I,N]
  ·rcases h.noGPay with U|⟨U,YA⟩|U
   ·linarith only[F,E,P,h.b0,h.so,az,hz.hw,B,U]
   ·linarith only[A,C,F,E,P,O,h.pay.floor,av,j,V,B,D,f,YA]
   ·linarith only[A,C,F,E,P,O,M,av,j,V,B,D,f,U]
  ·linarith only[A,C,F,E,P,G,um,o,rb,j,V,B,D]
  ·rcases ubS h.q.hp (by decide) (15) with U|U
   ·linarith only[E,d,g,B,U]
   ·rcases h.neg hz with I|⟨I,S⟩
    ·rcases h.cash67 with N|⟨N,s⟩
     ·rcases h.vCases with Q|⟨Q,l,YC,YF,YE,YB⟩
      ·linarith only[A,C,K,h.b0,h.so,G,J,o,B,f,U,I,N,Q]
      ·linarith only[A,C,K,G,J,M,d,kz,B,f,I,Q,YB]
     ·rcases h.fix with Q|⟨Q,l,YC⟩
      ·linarith only[N,Q]
      ·linarith only[A,C,x,K,G,J,av,uk,B,f,U,N,l,YC]
    ·rcases h.cash67 with N|⟨N,s⟩
     ·rcases h.vCases with Q|⟨Q,l,YC,YF,YE,YB⟩
      ·linarith only[A,C,K,G,J,o,g,B,f,U,I,N,Q]
      ·linarith only[A,C,K,G,J,M,d,B,f,I,S,Q,YB]
     ·linarith only[A,C,K,E,G,um,av,B,f,U,I,S,N,s]
  ·linarith only[A,C,x,K,J,o,uv,uk,d,g,B,D,f]
  ·linarith only[A,C,x,K,G,J,o,uv,uk,d,g,B,D]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[K,F,V,h.q.hv.2,Q,h.pay.floor,W,M,O,f,N,I,lf,A,C]
   ·linarith only[K,F,J,V,h.b0,h.so,Q,E,M,O,R,S,N,I,B,A,C]
  ·rcases hf with C|C
   ·linarith only[K,F,J,h.q.hv.2,h.b0,h.so,Q,E,M,P,N,I,B,D,C]
   ·linarith only[K,F,J,V,h.b0,h.so,Q,E,M,O,R,S,N,I,A,D,C]
  ·linarith only[J,h.b0,Q,E,M,P,N,I,U,ef,gr,her,B,A,D]
  ·linarith only[K,J,Q,h.pay.floor,M,P,O,N,I,U,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=d;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,N⟩|⟨E,N,Q,P⟩|⟨E,N,Q,P⟩|⟨E,N,Q⟩
   ·rcases nu with D|D
    ·linarith only[I,C,B,g,h.b0,h.so,J,A,R,f,m,n,U,hs,hL,E,N,D]
    ·linarith only[I,C,B,J,A,S,R,W,U,hk,hs,hL,E,N,D]
   ·rcases nu with D|D
    ·linarith only[I,C,B,g,h.b0,h.so,J,A,R,f,m,n,U,hs,E,N,P,D]
    ·linarith only[I,C,B,J,A,S,R,W,U,hk,hs,E,N,P,D]
   ·rcases nu with D|D
    ·linarith only[I,C,B,g,h.b0,h.so,J,A,R,f,m,n,U,hs,E,N,P,D]
    ·linarith only[I,C,B,J,A,S,R,W,U,hk,hs,E,N,P,D]
   ·rcases nu with D|D
    ·linarith only[I,B,d,h.b0,h.so,J,A,K,f,o,s,hk,rv,lmu,F,Q,D]
    ·rcases uca nuq with O|⟨O,YF⟩
     ·linarith only[I,C,B,J,A,S,R,W,hk,hs,F,E,Q,D,O]
     ·linarith only[I,B,J,A,K,S,o,s,hk,hs,rv,F,E,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[B,d,h.q.hs,h.b0,h.so,J,A,K,S,f,s,j,hs,lmu,F,y,E]
   ·rcases uca nuq with D|⟨D,x⟩
    ·linarith only[C,B,J,A,S,R,W,j,hk,hs,lmu,F,y,E,D]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·rcases h.vCases with V|⟨V,YE,YD,YC,YB,YA⟩
      ·linarith only[B,d,h.q.hK,J,A,K,re,o,j,hk,F,y,E,D,V]
      ·linarith only[C,rv,O,V]
     ·linarith only[h.q.he.1,B,J,A,R,W,l,j,ie,hk,F,y,D,x,O]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,P,YE⟩|⟨C,I,P⟩|⟨C,I,P⟩|⟨C,I⟩|⟨C,I,P,YE⟩|⟨C,I,P⟩|⟨C,I,P,_⟩|⟨C,I⟩
   ·linarith only[B,f,h.q.ha,o,YC,hg,hw,A,C]
   ·linarith only[B,f,h.q.ha,o,YC,hg,hw,A,C]
   ·linarith only[D,B,o,YC,K,J,E,av,hg,l,hw,A,la,C,I,P]
   ·linarith only[D,M,U,B,o,YC,K,J,E,av,yn,ya,hg,A,la,C,I]
   ·rcases ubS h.q.hp (by decide) (51) with W|W
    ·rcases step53 e (0) with O|O
     ·linarith only[B,h.q.ha,o,YC,hg,l,A,C,W,O]
     ·linarith only[D,U,B,o,K,J,E,av,yn,ya,hg,A,la,C,I,YE,O]
    ·linarith only[D,S,U,o,YC,K,J,g,av,l,A,F,C,I,YE,W]
   ·rcases ubS h.q.hp (by decide) (44) with W|W
    ·linarith only[D,M,N,B,o,K,J,E,av,yn,ya,hg,A,la,C,P,W]
    ·rcases h.vCases with O|⟨O,V,s,n,YD,YF⟩
     ·rcases h.cash67 with Q|⟨Q,m⟩
      ·rcases step53 k (83) with j|j
       ·linarith only[D,M,B,o,YC,K,J,g,l,F,C,P,W,Q,j]
       ·linarith only[D,M,U,K,J,g,yn,ya,hg,A,C,P,W,O,Q,j]
      ·rcases h.uCases with j|⟨j,YN,YH,YM,YL⟩
       ·linarith only[D,M,S,U,o,YC,K,J,F,C,P,W,O,Q,j]
       ·linarith only[D,M,N,U,o,YC,K,J,um,hg,A,C,P,O,Q,YH]
     ·linarith only[D,M,U,K,J,E,l,A,F,C,P,W,O,V,YF]
   ·rcases h.vCases with W|⟨W,YB,YP,YO,YK,YJ⟩
    ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,s,n⟩|⟨O,V,s,n⟩|⟨O,V,s,n,YD⟩|⟨O,V,s,n,YD⟩
     ·rcases h.cash67 with Q|⟨Q,m⟩
      ·linarith only[O,Q]
      ·linarith only[D,S,U,B,K,av,A,R,lm,F,C,I,P,O,m]
     ·rcases ubS h.q.hp (by decide) (42) with Q|Q
      ·rcases step53 p (373) with j|j
       ·linarith only[N,B,f,A,F,C,V,n,Q,j]
       ·linarith only[D,B,K,g,yn,ya,hg,A,R,C,I,P,O,s,Q,j]
      ·rcases step53 p (399) with j|j
       ·linarith only[D,K,g,l,A,F,C,I,P,W,O,V,n,Q,j]
       ·linarith only[D,S,U,K,g,A,F,C,I,P,W,O,V,Q,j]
     ·rcases h.ueM high with ⟨Q,m⟩|Q|⟨Q,m,YA,x⟩|⟨Q,m,YA,x⟩
      ·linarith only[O,Q]
      ·rcases ubS h.q.hp (by decide) (42) with j|j
       ·linarith only[N,h.q.ha,hg,lm,W,V,j]
       ·linarith only[U,A,F,W,V,s,Q,j]
      ·linarith only[D,N,K,g,A,F,C,I,P,W,O,V,m,YA,x]
      ·rcases ubS h.q.hp (by decide) (42) with j|j
       ·linarith only[N,f,hg,lm,V,m,j]
       ·linarith only[D,N,K,g,high.w5,lm,F,C,I,P,W,O,V,x,j]
     ·linarith only[D,S,B,K,g,l,A,lm,F,C,I,P,O,V,n]
     ·linarith only[D,S,B,K,g,l,A,lm,F,C,I,P,O,V,n]
    ·rcases h.ubv high with ⟨O,V⟩|⟨O,V,s,n⟩|⟨O,V,s,n⟩|⟨O,V,s,n,YD⟩|⟨O,V,s,n,YD⟩
     ·linarith only[YK,O]
     ·linarith only[D,N,f,K,E,A,R,F,C,I,P,W,YB,YJ,n]
     ·linarith only[N,U,R,W,YB,s]
     ·linarith only[l,R,W,YB,V]
     ·linarith only[l,R,W,YB,V]
   ·rcases se F C with ⟨W,YB⟩|W
    ·simp only at YB
     rcases h.vCases with O|⟨O,V,s,n,YD,YF⟩
     ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YA,x⟩|⟨Q,m,YA,x⟩|⟨Q,m,YA,x,YI⟩|⟨Q,m,YA,x,YI⟩
      ·linarith only[D,M,B,f,K,h.pay.floor,av,l,A,R,lm,F,C,I,m]
      ·linarith only[D,M,N,B,f,K,g,yn,ya,A,R,F,C,I,Q,x]
      ·linarith only[D,M,N,K,g,yn,ya,A,lm,F,C,I,O,Q,m,x]
      ·linarith only[D,M,S,B,K,g,l,A,lm,F,C,I,Q,m,x]
      ·linarith only[D,M,S,B,K,g,l,A,lm,F,C,I,Q,m,x]
     ·linarith only[D,M,N,f,K,E,h.pay.floor,A,R,F,C,I,O,V,YF]
    ·linarith only[D,M,B,f,K,E,h.pay.floor,av,yn,ya,l,A,lm,F,I,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,S,U,B,o,K,J,E,av,yn,ya,A,R,la,F,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,S,U,B,o,K,J,E,av,yn,ya,cm,A,R,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YG|YG
   ·linarith only[M,S,U,B,o,K,J,E,av,yn,ya,A,R,la,F,d,y]
   ·linarith only[M,N,B,f,K,E,h.pay.floor,g,av,cm,A,R,d,y,YG]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5249 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F5249 z:=by
 have h:=pay ⟨20219315,20219315,-16333687,3035510,14791089,-17826459,3035463,0,12961189,16333717,634509,5347948,-14070834,4320395,817494,0,720064⟩ ⟨by decide,by decide,by decide,cast75xi8k4⟩
 dsimp only [F5249,holds,coords,R5249,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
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
theorem LF5132 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F5132 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75zk394k0:JRulesB72 .z .skip 64 ⟨24550880,24550880,-30674540,7108822,17711658,-24820340,1631836,22152,11779851,44141650,610243,9616340,-17093258,0,2443403,373818,145723⟩ 0 0:=by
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
  rcases cost with ⟨D,C,U,S⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩|⟨D,C⟩
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
   ·rcases h.ucJ with ⟨M,G⟩|⟨M,G⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩
    ·linarith only[A,B,I,E,m,d,n,N,O,x,D,C,U,S,M]
    ·linarith only[A,B,I,F,E,m,f,n,N,O,x,D,C,U,S]
    ·linarith only[A,B,I,E,m,f,n,j,N,O,D,C,U,S,G,Q]
    ·linarith only[A,B,I,E,m,f,n,j,N,O,D,C,U,S,G,Q]
    ·linarith only[A,B,I,E,m,f,n,j,N,O,D,C,U,S,G,Q]
    ·linarith only[A,B,I,f,o,j,O,D,C,U,S,R,M,G,Q,P]
    ·linarith only[A,B,I,f,o,j,O,D,C,U,S,R,M,G,Q,P]
   ·rcases h.cash67 with M|⟨M,G⟩
    ·linarith only[A,B,I,F,E,V,m,f,l,N,O,D,C,U,S,R]
    ·linarith only[A,B,I,E,V,m,d,l,N,O,D,C,U,S,R,M]
  ·rcases h.noGPay with R|⟨R,g⟩|R
   ·linarith only[A,B,K,J,W,F,E,um,f,o,j,O,az,D,C,R]
   ·linarith only[A,B,K,J,W,F,s,h.q.ha,h.pay.floor,n,j,N,O,D,C,g]
   ·rcases h.ucJ with ⟨M,G⟩|⟨M,G⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩|⟨M,G,Q,P⟩
    ·linarith only[A,B,K,J,W,F,s,h.q.ha,n,j,N,O,D,C,R,G]
    ·linarith only[A,B,K,J,h.q.he.2,F,V,m,f,o,j,N,D,C,R,G]
    ·linarith only[A,B,K,J,W,F,h.q.hv.2,s,V,f,o,O,D,C,M,P]
    ·linarith only[A,B,K,J,h.q.he.2,V,m,f,d,o,j,N,D,C,R,P]
    ·linarith only[A,B,K,J,F,s,m,f,n,j,N,O,D,C,Q,P]
    ·linarith only[A,B,K,J,I,V,m,f,d,o,j,N,D,C,R,P]
    ·linarith only[A,B,K,J,I,V,m,f,d,o,j,N,D,C,R,P]
  ·linarith only[A,B,K,J,W,F,h.q.hv.2,h.pay.pole.1,f,n,rb,N,O,D,C]
  ·linarith only[A,B,K,J,W,F,s,f,n,rb,j,N,O,D,C]
  ·linarith only[A,B,K,J,h.q.he.2,I,E,f,uk,n,j,kz,x,D,C]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,J⟩|⟨B,C,J⟩|⟨B,C⟩
  ·rcases hf with I|I
   ·linarith only[A,F,E,D,h.q.hv.2,h.q.hK,h.pay.floor,N,P,f,Q,M,K,O,lf,C,I]
   ·linarith only[A,F,E,h.q.he.1,D,h.q.ha,h.b0,h.so,U,h.pay.pole.1,N,P,Q,M,K,B,C,I]
  ·linarith only[A,F,E,D,h.b0,h.so,U,R,N,P,S,M,K,O,gr,her,B,C]
  ·linarith only[A,F,E,D,h.b0,U,R,N,P,S,M,K,O,ef,gr,her,B,J]
  ·linarith only[A,F,E,D,h.pay.pole.1,h.pay.floor,N,P,Q,M,K,O,hw,gr,her,B,J]
  ·rcases h.cash67 with I|⟨I,V⟩
   ·linarith only[A,F,E,D,h.q.ha,h.pay.floor,N,Q,M,K,O,hw,gr,her,B,C,I]
   ·linarith only[A,F,E,D,R,W,P,S,M,O,hw,gr,her,B,C,I,V]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,N,O⟩|⟨E,J,N,O⟩|⟨E,J,N⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with D|D
    ·linarith only[A,K,I,C,n,B,Q,V,P,U,S,hk,hs,hX,E,J,lh,D]
    ·linarith only[A,K,s,C,B,Q,W,P,U,S,hk,hs,hX,E,J,lh,D]
   ·rcases nu with D|D
    ·linarith only[A,K,I,C,n,B,Q,V,P,U,S,hk,hs,E,J,N,O,D]
    ·linarith only[A,K,s,C,B,Q,W,P,U,S,hk,hs,E,J,N,O,D]
   ·rcases nu with D|D
    ·linarith only[A,K,I,C,n,B,Q,V,P,U,S,hk,hs,E,J,N,O,D]
    ·linarith only[A,K,s,C,B,Q,W,P,U,S,hk,hs,E,J,N,O,D]
   ·have lz:=(logs rfl F).2 E
    linarith only[A,K,I,C,B,R,Q,o,P,hk,hs,rv,F,J,N,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·rcases h.vCases with D|⟨D,m,g,d,x,j⟩
    ·linarith only[A,I,C,n,h.b0,h.so,B,Q,V,P,f,hk,hX,lmu,xmu,F,y,E,D]
    ·linarith only[A,C,h.b0,h.so,B,R,P,f,S,hk,hX,lmu,xmu,F,y,E,D,m,j]
   ·linarith only[A,I,C,B,R,Q,o,P,f,hk,hs,rv,lmu,xmu,F,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,U⟩|⟨D,U⟩|⟨D,U⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,K,P,d⟩|⟨E,K,P⟩|⟨E,K,P⟩|⟨E,K⟩|⟨E,K,P,d⟩|⟨E,K,P⟩|⟨E,K,P,_⟩|⟨E,K⟩
   ·have lz:=(logs rfl D).1 K
    linarith only[A,F,h.q.hv.2,O,Q,s,hg,hw,C,E]
   ·linarith only[A,F,h.q.hv.2,O,Q,s,hg,hw,C,E]
   ·have lz:=(logs rfl D).1 K
    linarith only[A,N,M,F,O,Q,B,f,m,j,hg,V,hw,C,la,E,P,lz]
   ·rcases ubS h.q.hp (by decide) (28) with R|R
    ·linarith only[A,N,J,M,F,O,Q,B,f,m,j,hg,V,C,la,E,K,R]
    ·linarith only[A,N,J,M,I,S,Q,s,B,f,m,j,V,C,D,E,K,R]
   ·have lz:=(logs rfl D).1 K
    rcases ubS h.q.hp (by decide) (25) with R|R
    ·linarith only[A,N,F,O,Q,B,f,m,j,hg,V,C,la,E,P,d,lz,R]
    ·linarith only[A,N,I,S,Q,s,B,f,m,ay,V,C,D,E,P,d,lz,R]
   ·rcases ubS h.q.hp (by decide) (22) with R|R
    ·rcases step53 i (0) with o|o
     ·linarith only[A,N,J,F,Q,B,h.pay.pole.1,un,m,j,hg,C,la,E,K,P,R,o]
     ·linarith only[A,N,J,F,O,Q,s,B,f,m,j,hg,V,C,E,K,P,o]
    ·linarith only[A,N,J,I,S,Q,s,B,f,m,ay,V,C,D,E,K,P,R]
   ·have lz:=(logs rfl D).1 K
    linarith only[A,N,M,I,F,O,h.pay.floor,f,m,j,V,x,g,D,E,P,lz]
   ·rcases se D E with ⟨R,YA⟩|R
    ·simp only at YA
     rcases h.vCases with o|⟨o,YD,YH,YG,YF,YC⟩
     ·linarith only[A,N,J,M,I,F,O,h.pay.floor,f,m,j,V,x,g,D,E,YA]
     ·linarith only[A,N,J,M,S,h.pay.pole.1,h.pay.floor,j,V,C,x,D,E,YA,o,YD,YC]
    ·linarith only[A,N,J,M,I,F,O,h.pay.floor,f,m,j,V,x,g,D,K,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨W,n⟩|⟨W,n,l,YB⟩|⟨W,n,l,YB⟩|⟨W,n,l,YB,YE⟩|⟨W,n,l,YB,YE⟩
   ·linarith only[A,J,M,I,S,Q,B,un,m,j,V,C,g,la,D,U,y,W]
   ·linarith only[A,J,M,I,S,O,Q,s,B,f,j,V,C,g,D,U,y,W]
   ·linarith only[A,J,M,S,Q,B,un,f,m,j,C,x,la,D,U,y,n,l]
   ·linarith only[A,J,M,I,F,Q,s,B,f,ay,V,C,g,D,U,y,W,n]
   ·linarith only[A,J,M,I,F,Q,s,B,f,ay,V,C,g,D,U,y,W,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,J,M,I,S,O,Q,B,f,m,j,cm,V,C,g,la,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,J,M,I,S,O,Q,B,f,m,j,V,C,g,la,D,U,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5129j (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5129 z:=by
 have h:=pay ⟨24550880,24550880,-30674540,7108822,17711658,-24820340,1631836,22152,11779851,44141650,610243,9616340,-17093258,0,2443403,373818,145723⟩ (0) (0) ⟨by decide,by decide,by decide,jet75zk394k0⟩
 dsimp only [F5129,holds,coords,R5129,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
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
theorem LF5053 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F5053 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj620k0:EvenRules53 256 ⟨140180745,73185740,-113233344,32780178,23836619,-56616657,-32420185,13473442,8223695,74979938,0,-17765254,120,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases h.vCases with J|⟨J,g,d,x,s,f⟩
   ·rcases h.ucJ with ⟨D,E⟩|⟨D,E⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩|⟨D,E,I,M⟩
    ·linarith only[B,C,G,m,Q,P,R,L,U,K,J,D]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·rcases step53 i (0) with S|S
      ·linarith only[B,h.q.hv.1,h.q.hr,h.b0,G,O,Q,L,K,D,F]
      ·linarith only[B,h.q.hv.1,h.q.hr,G,j,N,Q,V,R,K,S]
     ·linarith only[B,A,C,G,j,O,P,K,J,D,E,F]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,K,E,I,F]
     ·linarith only[B,A,C,G,j,O,P,U,K,J,D,F]
    ·linarith only[B,A,C,G,O,P,L,K,J,D,E,I]
    ·linarith only[B,A,C,G,O,P,L,K,J,D,E,I]
    ·linarith only[B,A,C,G,O,P,L,K,J,D,E,I]
    ·rcases ubS h.q.hp (by decide) (0) with F|F
     ·linarith only[A,K,E,I,F]
     ·linarith only[B,A,C,G,j,O,P,U,K,J,D,F]
   ·linarith only[B,C,G,j,N,Q,V,o,K,J,f]
  ·linarith only[B,h.q.he.1,C,G,O,n,Q,P,L,U,hz.hw,K]
  ·linarith only[B,A,C,G,j,N,m,Q,V,W,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 C D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,O,P,I,M,W,J,N,Q,B,L,V,U,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with F|⟨F,m,K,j,f,E⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,I,J,B,C,hw,F]
  ·rcases ubV hb0 (by decide) (0) with A|A
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,B,C,D,K,E,A]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,B,C,D,hw,E,A]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with O|O
  ·rcases ubS h.q.hp (by decide) (102) with D|D
   ·linarith only[C,M,h.b0,J,P,W,U,x,s,A,la,O,D]
   ·rcases h.bucket s with F|⟨F,R⟩|⟨F,R⟩|⟨F,R⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·rcases ubV hb0 (by decide) (1) with K|K
      ·linarith only[E,M,j,J,l,W,U,s,Q,hw,A,la,K]
      ·linarith only[E,B,C,L,P,W,m,Q,A,D,F,I,K]
     ·linarith only[E,B,C,L,j,P,W,s,Q,A,O,D,I]
    ·linarith only[M,j,J,l,W,U,Q,hw,A,la,O,F,R]
    ·linarith only[M,h.q.hv.2,h.q.ha,h.b0,j,hw,A,O,F]
    ·linarith only[M,h.q.hv.2,h.q.ha,h.b0,j,hw,A,O,F]
  ·rcases h.bucket s with D|⟨D,f⟩|⟨D,f⟩|⟨D,f⟩
   ·rcases h.vCases with F|⟨F,R,YC,YB,YA,g⟩
    ·rcases h.ubv high.toHigh53 with ⟨I,N⟩|⟨I,N,o,n⟩|⟨I,N,o,n⟩|⟨I,N,o,n,d⟩|⟨I,N,o,n,d⟩
     ·linarith only[E,B,C,L,W,U,m,A,V,O,D,F,I]
     ·rcases ubS h.q.hp (by decide) (85) with K|K
      ·linarith only[E,h.q.ha,L,P,U,A,S,V,O,D,F,I,K]
      ·linarith only[E,B,C,L,P,m,A,O,D,F,I,N,K]
     ·linarith only[E,C,L,P,U,m,A,V,O,D,F,I,N]
     ·rcases high.step66 (0) C B J with K|K|K
      ·linarith only[E,L,P,m,Q,A,V,O,D,F,I,N,K]
      ·linarith only[M,Q,A,V,N,K]
      ·linarith only[E,B,C,L,P,m,high.w5,V,O,D,F,I,K]
     ·linarith only[E,B,L,P,m,Q,A,V,O,D,F,I,N]
    ·linarith only[E,C,L,J,U,Q,A,S,O,D,F,R,g]
   ·linarith only[B,C,L,j,P,W,U,Q,A,S,V,D,f]
   ·linarith only[B,C,L,j,P,W,U,x,Q,A,S,V,D]
   ·linarith only[C,L,j,P,W,U,ya,x,Q,A,S,V,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5046 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F5046 z:=by
 have h:=pay ⟨140180745,73185740,-113233344,32780178,23836619,-56616657,-32420185,13473442,8223695,74979938,0,-17765254,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xj620k0⟩⟩
 dsimp only [F5046,holds,coords,R5046,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj38k2:EvenRules53 1024 ⟨6637718,6637718,3988455,1178241,5756617,-5605238,-4427069,-332368,11609091,756801529,327317,2875942,445,0,0,0,0⟩:=by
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
  rcases cost with B|B|B
  ·rcases h.cash67 with G|⟨G,U⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with E|E
    ·linarith only[C,A,h.q.hr,h.q.hs,K,M,J,P,D,B,E]
    ·linarith only[C,h.q.hi,A,h.b0,h.so,K,F,M,J,I,D,B,E]
   ·linarith only[C,h.q.hi,A,h.q.hs,K,F,Q,O,I,D,B,G]
  ·linarith only[C,A,h.q.hv.2,h.pay.pole.1,h.pay.floor,F,J,I,R,N,hz.hw,B]
  ·linarith only[C,A,h.q.hv.2,h.q.hK,h.pay.pole.1,h.pay.floor,F,J,I,N,L,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 B I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,L,M,D,K,S,N,E,O,J,A,R,Q,F⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with C|C
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,h.limit,E,A,B,hw]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pole.1,h.pay.floor,h.limit,D,A,F,B,I,hw,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with M|M
  ·rcases ubV hb0 (by decide) (1) with E|E
   ·linarith only[B,h.q.ha,h.b0,h.so,I,h.pay.pole.1,V,J,L,P,K,hw,A,E]
   ·linarith only[F,B,h.q.ha,h.b0,h.so,I,h.pay.pole.1,V,J,L,P,K,A,M]
  ·rcases h.ubv high.toHigh53 with ⟨E,D⟩|⟨E,D,N,C⟩|⟨E,D,N,C⟩|⟨E,D,N,C,U⟩|⟨E,D,N,C,U⟩
   ·linarith only[F,B,h.pay.floor,O,J,L,P,K,A,Q,S,M,D]
   ·linarith only[F,B,O,R,J,L,P,K,A,high.w2,M,D,C]
   ·linarith only[h.q.hi,h.pay.floor,O,R,J,L,P,K,A,Q,M,D,C]
   ·linarith only[F,B,I,O,R,J,L,K,A,Q,S,M,C]
   ·linarith only[F,B,I,O,R,J,L,K,A,Q,S,M,C]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5263 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F5263 z:=by
 have h:=pay ⟨6637718,6637718,3988455,1178241,5756617,-5605238,-4427069,-332368,11609091,756801529,327317,2875942,445,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xj38k2⟩⟩
 dsimp only [F5263,holds,coords,R5263,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z976k0:JRulesB72 .z .skip 16 ⟨4000000500,2000000500,-1065658988,651670238,920941727,-1273851245,-147574065,0,535767451,-2690708,0,386683800,-778240114,0,113726195,0,12297838⟩ 0 0:=by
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
  rcases cost with ⟨C,B,x,F⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
   ·rcases h.ucJ with ⟨G,I⟩|⟨G,I⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩|⟨G,I,N,S⟩
    ·linarith only[A,E,D,K,V,n,o,Q,s,C,B,F,G]
    ·linarith only[A,E,D,P,K,V,U,o,Q,s,C,B,F]
    ·linarith only[A,E,J,D,K,U,f,W,C,B,F,O,G,I,N]
    ·linarith only[A,E,J,D,K,U,f,W,C,B,F,O,G,I,N]
    ·linarith only[A,E,J,D,K,U,f,W,C,B,F,O,G,I,N]
    ·linarith only[A,E,J,D,K,U,f,W,C,B,F,O,G,I,N]
    ·linarith only[A,E,J,D,K,U,f,W,C,B,F,O,G,I,N]
   ·linarith only[A,E,D,P,K,M,h.limit,V,d,R,Q,C,B,F,O]
  ·linarith only[A,E,m,D,P,K,M,V,R,Q,hz.hw,C,B]
  ·linarith only[A,E,m,D,P,K,M,V,R,Q,hz.hw,C,B]
  ·linarith only[A,E,m,D,P,K,M,V,R,Q,hz.hw,C,B]
  ·linarith only[A,E,m,J,D,K,h.so,U,n,j,C,B]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩
  ·rcases hf with J|J
   ·linarith only[A,F,D,E,h.q.hK,P,h.so,N,M,K,O,V,C,J]
   ·linarith only[A,F,D,E,h.q.hv.1,P,h.so,N,W,R,S,K,O,B,C,J]
  ·linarith only[A,F,D,E,h.q.hv.1,P,h.so,U,N,K,gr,her,B,C]
  ·linarith only[A,F,D,E,P,h.so,N,M,K,ef,gr,her,B,I]
  ·linarith only[A,F,D,E,P,h.pay.pole.1,Q,M,K,hw,gr,her,B,I]
  ·linarith only[A,F,D,E,P,h.pay.pole.1,Q,M,K,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,K⟩|⟨E,K,S,Q⟩|⟨E,K,S,Q⟩|⟨E,K,S⟩
   ·have lh:=(logs rfl J).1 hL
    rcases nu with I|I
    ·linarith only[A,N,C,F,B,P,O,D,f,V,W,R,hk,E,K,lh,I]
    ·linarith only[A,N,C,F,B,P,O,j,U,R,hk,E,K,lh,I]
   ·rcases nu with I|I
    ·linarith only[A,N,C,F,B,P,O,D,f,V,W,R,hk,E,K,Q,I]
    ·linarith only[A,N,C,F,B,P,O,j,U,R,hk,E,K,Q,I]
   ·rcases nu with I|I
    ·linarith only[A,N,C,F,B,P,O,D,f,V,W,R,hk,E,K,Q,I]
    ·linarith only[A,N,C,F,B,P,O,j,U,R,hk,E,K,Q,I]
   ·have lz:=(logs rfl J).2 E
    linarith only[A,N,C,F,B,P,O,o,U,m,hk,J,S,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[A,C,F,B,P,O,D,f,m,V,W,n,hk,lmu,J,y,E]
   ·linarith only[A,C,F,B,P,O,D,U,m,n,hk,lmu,J,y,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with F|⟨F,W⟩|⟨F,W⟩|⟨F,W⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,N,O,s⟩|⟨E,N,O⟩|⟨E,N,O⟩|⟨E,N⟩|⟨E,N,O,s⟩|⟨E,N,O⟩|⟨E,N,O,_⟩|⟨E,N⟩
   ·have lz:=(logs rfl F).1 N
    linarith only[A,J,h.q.hv.2,h.q.ha,h.b0,h.so,x,hw,B,E]
   ·linarith only[A,J,h.q.hv.2,h.q.ha,h.b0,h.so,x,hw,B,E]
   ·have lz:=(logs rfl F).1 N
    linarith only[A,M,C,J,h.q.hv.2,h.so,f,V,x,hw,B,la,E,O,lz]
   ·linarith only[A,M,K,C,I,J,P,D,f,V,x,B,la,E,N]
   ·have lz:=(logs rfl F).1 N
    linarith only[A,M,C,I,J,P,D,f,V,x,B,la,E,s,lz]
   ·rcases ubS h.q.hp (by decide) (5) with S|S
    ·linarith only[A,M,K,C,J,h.b0,D,V,yn,ya,x,B,la,E,O,S]
    ·rcases h.ueM high with ⟨Q,R⟩|Q|⟨Q,R,U,n⟩|⟨Q,R,U,n⟩
     ·linarith only[A,M,K,C,I,J,P,h.so,um,V,B,F,O,S,Q]
     ·linarith only[A,M,K,h.q.he.1,I,P,f,V,l,B,F,E,O,S,Q]
     ·linarith only[A,M,K,C,I,J,P,h.so,f,F,E,O,S,Q]
     ·linarith only[A,M,K,C,I,J,P,h.so,f,F,E,O,S,Q]
   ·have lz:=(logs rfl F).1 N
    linarith only[A,M,C,I,P,D,d,V,B,o,m,F,E,O,lz]
   ·rcases se F E with ⟨S,j⟩|S
    ·simp only at j
     rcases h.ubv high with ⟨Q,R⟩|⟨Q,R,U,n⟩|⟨Q,R,U,n⟩|⟨Q,R,U,n,YA⟩|⟨Q,R,U,n,YA⟩
     ·linarith only[A,M,K,C,I,P,d,V,B,o,m,F,E,j,Q]
     ·linarith only[A,M,K,I,P,d,f,V,yn,ya,B,m,F,E,j,U]
     ·linarith only[A,M,K,C,I,P,d,f,V,B,o,m,F,E,j]
     ·linarith only[A,M,K,I,P,f,l,B,m,F,E,j,Q,R,U]
     ·linarith only[A,M,K,I,P,f,l,B,m,F,E,j,Q,R,U]
    ·linarith only[A,M,K,C,I,P,D,d,V,B,o,m,F,N,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,C,I,J,P,D,f,V,B,m,la,F,W,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,C,I,J,P,D,f,V,cm,B,m,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with g|g
   ·linarith only[A,K,C,I,J,P,D,f,V,B,m,la,F,W,y]
   ·linarith only[A,K,C,I,P,D,d,V,cm,B,o,m,la,y,g]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6013 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 16 d C E → 0≤d.total 16 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6013 z:=by
 have h:=pay ⟨4000000500,2000000500,-1065658988,651670238,920941727,-1273851245,-147574065,0,535767451,-2690708,0,386683800,-778240114,0,113726195,0,12297838⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z976k0⟩
 dsimp only [F6013,holds,coords,R6013,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1209k0:MixRules62 .aux 64 ⟨34301449,6250500,-99999980,25185549,24814566,-49999975,-9115447,0,11282403,93750010,0,9350319,-19682842,4456151,1317589,0,435705⟩ 699416:=by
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
  rcases cost with ⟨C,D,YH,K⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨f,O,o,S⟩|⟨f,O,o,S,YB⟩
   ·rcases h.vCases with P|⟨P,l,YG,YF,YE,YD⟩
    ·rcases h.ucJ with ⟨N,R⟩|⟨N,R⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩
     ·linarith only[A,G,E,g,F,m,W,U,Q,C,D,K,S,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
      ·rcases step53 i (0) with x|x
       ·linarith only[A,h.q.hK,E,F,re,m,j,Q,C,D,K,S,P,x]
       ·rcases step53 k (-1) with s|s
        ·linarith only[A,G,J,M,g,F,B,uk,W,D,K,f,S,s]
        ·linarith only[A,J,M,E,F,m,j,W,C,D,K,S,x,s]
      ·rcases step53 i (0) with x|x
       ·linarith only[A,E,F,h.limit,re,m,j,ya,Q,C,D,K,S,P,YC,x]
       ·rcases step53 k (-1) with s|s
        ·linarith only[A,G,J,M,g,F,B,uk,W,D,K,f,S,s]
        ·linarith only[A,J,M,E,F,m,j,W,C,D,K,S,x,s]
     ·linarith only[A,E,g,F,m,j,W,Q,C,D,K,S,P,R,V]
     ·linarith only[A,E,g,F,m,j,W,Q,C,D,K,S,P,R,V]
     ·linarith only[A,E,g,F,m,j,W,Q,C,D,K,S,P,R,V]
     ·linarith only[A,E,g,F,m,j,W,Q,C,D,K,S,P,R,V]
     ·linarith only[A,E,g,F,m,j,W,Q,C,D,K,S,P,R,V]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[A,h.q.hi,E,F,B,m,W,U,kz,C,D,K,S,P]
     ·linarith only[ya,l,N]
   ·rcases h.vCases with P|⟨P,l,YG,YF,YE,YD⟩
    ·rcases step53 i (0) with N|N
     ·linarith only[A,h.q.hK,E,B,m,U,Q,C,D,K,S,YB,P,N]
     ·linarith only[A,G,E,g,B,m,W,U,C,D,K,S,YB,N]
    ·linarith only[A,h.q.hi,E,B,m,W,U,kz,C,D,K,S,YB,P]
  ·rcases uhz (mix) C (by decide) with ⟨f,O⟩|⟨f,O,o⟩
   ·rcases h.noGPay with P|⟨P,l⟩|P
    ·linarith only[A,I,d,G,E,F,B,j,W,Q,az,C,D,O,P]
    ·linarith only[A,I,G,J,M,E,F,W,U,Q,C,D,O,P]
    ·rcases h.ucJ with ⟨N,R⟩|⟨N,R⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩|⟨N,R,V,n⟩
     ·linarith only[A,I,G,J,M,E,F,W,U,Q,C,D,O,N]
     ·linarith only[A,I,h.q.hi,E,F,h.limit,m,j,uv,W,U,C,D,O,R]
     ·linarith only[A,I,G,J,M,E,F,m,j,U,Q,C,D,O]
     ·linarith only[A,I,G,J,M,E,F,m,j,U,Q,C,D,O]
     ·linarith only[A,I,G,J,M,E,F,m,j,U,Q,C,D,O]
     ·linarith only[A,I,G,J,M,E,F,m,j,U,Q,C,D,O]
     ·linarith only[A,I,d,G,J,E,F,m,j,U,Q,C,D,O]
   ·linarith only[A,I,d,M,E,B,W,U,Q,hz.hw,C,D,O,o]
  ·obtain ⟨f,O⟩:=ugc (mix) C (by decide)
   linarith only[A,I,d,M,E,F,B,W,U,Q,hz.hw,C,D,O]
  ·obtain ⟨f,O⟩:=ugT (mix) C (by decide)
   linarith only[A,I,d,M,E,F,B,W,U,Q,hz.hw,C,D,O]
  ·rcases uqo (mix) C (by decide) with ⟨f,O,o⟩|⟨f,O,o⟩|⟨f,O⟩
   ·rcases h.neg hz with P|⟨P,l⟩
    ·linarith only[A,I,h.q.he.2,E,F,B,j,uk,W,kz,YA,C,D,o]
    ·linarith only[A,I,h.q.hi,E,F,B,j,W,YA,C,D,o,P,l]
   ·linarith only[A,I,h.q.he.2,E,B,j,uk,W,kz,YA,C,D,O,o]
   ·linarith only[A,I,h.q.he.2,E,F,B,j,uk,W,kz,YA,D,f,O]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,O⟩|⟨B,C,O⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨J,E⟩|⟨J,E,K⟩
   ·rcases hf with F|F
    ·linarith only[D,I,h.q.hv.2,N,S,M,A,n,o,Q,R,P,C,E,F]
    ·linarith only[D,h.q.he.1,m,N,S,M,A,j,V,W,Q,R,P,B,C,E,F]
   ·rcases hf with F|F
    ·linarith only[D,I,N,S,M,A,f,U,Q,R,P,C,J,K,F]
    ·linarith only[D,I,m,N,S,M,A,j,V,W,Q,R,P,B,C,K,F]
  ·obtain ⟨J,E,K⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with F|F
   ·linarith only[D,I,N,S,M,A,f,U,Q,R,P,B,C,K,F]
   ·linarith only[D,h.q.he.1,m,N,S,M,A,j,V,W,Q,R,P,B,C,K,F]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨J,E,K⟩|⟨J,E⟩
   ·linarith only[I,N,S,M,A,f,Q,R,P,gr,her,B,O,E,K]
   ·linarith only[D,I,h.q.hv.2,N,M,A,U,Q,P,hw,gr,her,O,J,E]
  ·obtain ⟨J,E⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[D,h.q.he.2,I,N,M,A,U,Q,P,hw,gr,her,B,O,E]
  ·obtain ⟨J,E⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[D,h.q.he.2,I,N,M,A,U,Q,P,hw,gr,her,B,C,E]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by decide) (33) with I|I
     ·linarith only[B,S,J,E,F,A,n,W,f,U,O,hk,hL,wx0,wx1,wx3,D,I]
     ·linarith only[B,N,K,J,E,F,A,Q,O,hk,hL,C,wx1,wx3,I]
    ·linarith only[B,K,J,E,F,A,Q,o,U,O,hk,hL,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[B,N,S,J,E,F,A,n,W,f,U,O,hk,wx0,wx1,wx3,wx7,D]
    ·linarith only[B,K,J,E,F,A,Q,o,U,O,hk,wx0,wx1,wx3,wx7,D]
   ·rcases nu with D|D
    ·linarith only[B,N,S,J,E,F,A,n,W,f,U,O,hk,wx0,wx1,wx3,wx7,D]
    ·rcases ubS h.q.hp (by decide) (15) with I|I
     ·linarith only[B,h.q.hv.2,J,E,F,A,Q,U,O,hk,wx0,wx1,wx3,wx7,D,I]
     ·rcases step53 k (10) with V|V
      ·linarith only[B,S,h.b0,E,F,s,Q,O,hk,C,wx1,wx3,wx7,I,V]
      ·linarith only[B,K,J,E,F,A,Q,O,hs,C,wx1,wx3,wx7,I,V]
   ·rcases nu with D|D
    ·linarith only[B,K,J,E,F,A,s,j,W,f,O,hk,rv,lmu,C,wx2,wx5,D]
    ·rcases uca nuq with I|⟨I,d⟩
     ·linarith only[B,K,J,E,F,A,Q,o,O,hk,C,wx0,wx2,wx5,D,I]
     ·linarith only[B,K,h.q.hr,J,E,F,A,j,x,O,hk,C,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-192+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[N,K,J,E,F,A,n,j,W,f,m,O,hk,lmu,C,y71,w71,P]
   ·rcases uca nuq with D|⟨D,g⟩
    ·rcases ubS h.q.hp (by decide) (15) with I|I
     ·linarith only[h.q.hv.2,J,E,F,A,Q,m,O,hk,lmu,C,y71,w71,P,D,I]
     ·linarith only[N,K,J,E,F,A,Q,m,O,hk,lmu,C,y71,w71,P,I]
    ·linarith only[N,h.q.hr,J,E,F,A,j,m,O,hk,rv,C,y71,w71,P,D]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨C,F,K,YA⟩|⟨C,F,K⟩|⟨C,F,K⟩|⟨C,F⟩|⟨C,F,K,YA⟩|⟨C,F,K⟩|⟨C,F,K,_⟩|⟨C,F⟩
   ·obtain ⟨g,m,R,YC⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[J,f,h.q.ha,h.b0,V,hg,hw,A,C]
   ·obtain ⟨g,m,R⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[J,f,h.q.ha,h.b0,V,hg,hw,A,C]
   ·obtain ⟨g,m,R⟩:=uqj (extra) C (by decide)
    linarith only[D,J,V,M,B,av,yn,ya,hg,j,hw,A,la,C,F,K,R]
   ·obtain ⟨g,m⟩:=uqk (extra) C (by decide)
    linarith only[D,U,E,J,Q,V,M,B,av,yn,ya,hg,j,A,C,F,m]
   ·obtain ⟨g,m,R,YC⟩:=uql (extra) C (by decide)
    rcases h.vCases with O|⟨O,s,YL,YK,YH,YG⟩
    ·rcases ubS h.q.hp (by decide) (25) with N|N
     ·linarith only[D,J,V,M,B,l,yn,ya,hg,j,A,la,C,F,YA,YC,N]
     ·linarith only[D,E,Q,V,M,B,l,j,I,C,F,YA,YC,O,N]
    ·linarith only[D,P,Q,V,M,B,hg,j,A,C,F,YA,YC,O,s,YG]
   ·obtain ⟨g,m,R⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (22) with O|O
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·rcases h.vCases with n|⟨n,YJ,YO,YI,YN,YM⟩
      ·rcases step53 i (0) with x|x
       ·linarith only[D,U,J,h.q.ha,h.b0,M,B,l,hg,A,la,C,K,R,O,x]
       ·rcases ubS h.q.hp (by decide) (21) with YE|YE
        ·linarith only[YD,J,f,h.q.ha,h.b0,V,hg,A,C,YE]
        ·linarith only[D,U,J,Q,M,un,l,ay,j,A,I,C,K,R,N,x,YE]
      ·linarith only[YD,hg,A,C,O,YJ,YI]
     ·linarith only[YD,J,f,h.b0,V,ya,hg,A,C,O,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[D,U,E,P,Q,M,B,l,ay,j,A,I,C,K,R,O,N]
     ·linarith only[D,U,E,P,Q,V,M,B,l,ya,hg,j,A,C,K,R,N]
   ·obtain ⟨g,m,R,_⟩:=uiO (extra) C (by decide)
    rcases h.vCases with O|⟨O,s,YL,YK,YH,YG⟩
    ·rcases h.ubv high with ⟨N,S⟩|⟨N,S,o,d⟩|⟨N,S,o,d⟩|⟨N,S,o,d,YF⟩|⟨N,S,o,d,YF⟩
     ·linarith only[D,E,Q,M,av,j,A,W,lm,I,C,F,K,R,O,N]
     ·rcases ubS h.q.hp (by decide) (21) with n|n
      ·rcases step53 i (0) with x|x
       ·linarith only[D,J,Q,M,un,l,yn,ya,hg,A,C,F,K,R,o,n,x]
       ·linarith only[D,f,Q,M,un,l,yn,ya,j,A,I,C,F,K,R,S,x]
      ·linarith only[D,E,P,Q,M,un,l,A,I,C,F,K,R,O,S,n]
     ·linarith only[D,P,Q,M,un,l,yn,ya,A,lm,I,C,F,K,R,O,S]
     ·rcases ubS h.q.hp (by decide) (21) with n|n
      ·linarith only[J,f,hg,j,A,lm,S,n]
      ·linarith only[D,E,Q,M,un,l,j,A,lm,I,C,F,K,R,O,n]
     ·linarith only[D,E,Q,M,un,l,j,A,lm,I,C,F,K,R,O,S]
    ·rcases h.ubv high with ⟨N,S⟩|⟨N,S,o,d⟩|⟨N,S,o,d⟩|⟨N,S,o,d,YF⟩|⟨N,S,o,d,YF⟩
     ·linarith only[YH,N]
     ·linarith only[D,P,Q,M,B,j,A,W,I,C,F,K,R,O,s,YG]
     ·linarith only[YD,P,W,O,s,o]
     ·linarith only[j,W,O,s,S]
     ·linarith only[j,W,O,s,S]
   ·obtain ⟨g,m⟩:=ued (extra) C (by decide)
    rcases se I C with ⟨O,s⟩|O
    ·simp only at s
     linarith only[D,U,E,P,Q,M,B,l,j,A,W,lm,I,C,m,s]
    ·linarith only[D,U,E,P,Q,M,B,l,j,A,W,lm,I,F,m,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,E,P,Q,V,M,B,un,av,j,A,lm,I,YB,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,E,P,Q,V,M,B,un,av,cm,j,A,lm,I,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[U,E,P,Q,V,M,B,av,yn,ya,j,A,lm,I,YB,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6018 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F6018 z:=by
 have h:=pay ⟨34301449,6250500,-99999980,25185549,24814566,-49999975,-9115447,0,11282403,93750010,0,9350319,-19682842,4456151,1317589,0,435705⟩ (699416) ⟨by decide,by decide,by decide,cast76xa1209k0⟩
 dsimp only [F6018,holds,coords,R6018,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76d213k0:JRulesB72 .d .psi 128 ⟨1402091,808453,-4058196,838920,1630662,-2469442,-512432,0,71850,4888659,37783,273812,-944775,2124,87570,1918,29540⟩ 53832 0:=by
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
  rcases cost with ⟨F,I,m,j⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩|⟨F,I⟩
  ·rcases uqn (mix) F (by decide) with ⟨YA,R,g,d⟩|⟨YA,R,g,d,YM⟩
   ·rcases h.ucJ with ⟨P,V⟩|⟨P,V⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩
    ·linarith only[A,B,K,YK,O,Q,re,un,n,W,U,F,I,m,j,d,P]
    ·rcases ubS h.q.hp (by decide) (0) with N|N
     ·rcases h.neg hz with l|⟨l,YE⟩
      ·rcases step53 i (0) with YG|YG
       ·linarith only[A,B,J,K,O,Q,re,un,f,W,U,F,I,m,j,d,YG]
       ·rcases step53 k (-1) with YJ|YJ
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YN|YN
         ·linarith only[A,B,C,J,YK,O,Q,YC,uk,n,I,m,j,YA,d,YG,YJ]
         ·linarith only[A,B,C,J,YK,O,Q,YC,uk,n,I,m,j,YA,d,YG,YJ]
        ·linarith only[A,B,D,J,K,O,Q,YC,n,W,F,I,m,j,d,YG,YJ]
      ·linarith only[A,B,YB,J,K,O,Q,re,un,f,W,F,I,m,j,d,l]
     ·linarith only[A,B,YB,K,O,Q,f,n,W,U,kz,I,m,j,d,P,N]
    ·linarith only[A,B,YB,K,O,Q,f,n,W,U,F,I,m,j,d,P,V,x]
    ·linarith only[A,B,YB,K,O,Q,f,n,W,U,F,I,m,j,d,P,V,x]
    ·linarith only[A,B,YB,K,O,Q,f,av,n,U,F,I,m,j,d,P,V,x]
    ·linarith only[A,B,K,YK,O,Q,f,n,U,F,I,m,j,d,P,V,x,s]
    ·linarith only[A,B,C,K,YK,O,f,n,U,F,I,m,j,d,P,V,x,s]
   ·rcases step53 k (-1) with P|P
    ·linarith only[A,B,C,J,YK,Q,un,f,uk,n,F,I,m,j,d,YM,P]
    ·linarith only[A,B,C,K,Q,YC,un,n,W,U,F,I,m,j,d,YM,P]
  ·rcases uhz (mix) F (by decide) with ⟨YA,R⟩|⟨YA,R,g⟩
   ·rcases h.ucJ with ⟨P,V⟩|⟨P,V⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩|⟨P,V,x,s⟩
    ·linarith only[A,B,E,G,C,D,J,K,O,h.pay.floor,W,U,az,hz.hw,F,I,R,V]
    ·linarith only[A,B,E,G,S,K,O,M,f,uv,rb,n,W,F,I,R,P,V]
    ·rcases h.ucM with N|N|N|N|⟨N,o⟩|N|N|N
     ·linarith only[A,P,N]
     ·linarith only[A,V,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,f,U,F,I,R,P,s,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,re,f,U,F,I,R,P,o]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,f,U,F,I,R,P,x,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,re,f,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
    ·linarith only[A,B,E,G,C,D,K,O,M,un,f,n,W,U,F,I,R,s]
    ·linarith only[A,B,E,G,C,D,J,K,O,f,n,U,F,I,R,P,x,s]
    ·rcases h.zero67 with N|N|N|⟨N,o⟩|N|N|N
     ·linarith only[A,P,N]
     ·linarith only[A,V,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,f,n,U,F,I,R,P,o]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,f,U,F,I,R,P,s,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,f,n,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
    ·rcases h.zero67 with N|N|N|⟨N,o⟩|N|N|N
     ·linarith only[A,P,N]
     ·linarith only[A,V,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,f,n,U,F,I,R,P,o]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,f,U,F,I,R,P,s,N]
     ·linarith only[A,B,E,G,C,D,J,K,O,M,f,n,U,F,I,R,P,N]
     ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,P,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (63) with P|P
    ·rcases h.noGPay with N|⟨N,o⟩|N
     ·linarith only[A,S,C,D,ay,az,hz.hw,F,P,N]
     ·linarith only[A,B,E,G,C,D,J,K,h.pay.floor,W,U,az,hz.hw,F,I,R,g,o]
     ·rcases h.ucJ with ⟨l,YE⟩|⟨l,YE⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩|⟨l,YE,YH,YD⟩
      ·linarith only[A,B,E,G,C,D,J,K,W,U,az,hz.hw,F,I,R,g,N,YE]
      ·linarith only[A,B,E,G,D,K,M,un,f,uv,n,W,F,I,R,g,N,YE]
      ·linarith only[A,B,E,G,S,C,D,J,K,M,f,U,F,I,R,g,l,YD]
      ·linarith only[A,B,E,G,C,D,K,M,un,f,n,W,U,F,I,R,g,YD]
      ·linarith only[A,B,E,G,C,D,J,K,f,n,U,F,I,R,g,l,YH,YD]
      ·linarith only[A,B,E,G,D,K,M,un,f,uv,n,W,U,F,I,R,g,YD]
      ·linarith only[A,B,E,G,C,D,K,M,un,f,n,W,U,F,I,R,g,YD]
    ·linarith only[A,B,E,G,C,K,YK,h.pay.floor,M,um,f,ya,n,U,hz.hw,I,R,g,P]
  ·obtain ⟨YA,R⟩:=ugc (mix) F (by decide)
   rcases h.noGPay with P|⟨P,V⟩|P
   ·linarith only[A,S,C,D,h.b0,YK,az,hz.hw,F,P]
   ·linarith only[A,B,E,G,C,D,J,K,O,h.pay.floor,W,U,az,hz.hw,F,I,R,V]
   ·rcases h.ucJ with ⟨N,o⟩|⟨N,o⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩|⟨N,o,YI,YF⟩
    ·linarith only[A,B,E,G,S,J,K,O,n,W,U,az,hz.hw,F,I,R,P,o]
    ·linarith only[A,B,E,G,S,K,O,M,un,f,uv,n,W,F,I,R,P,o]
    ·linarith only[A,B,E,G,S,C,D,J,K,O,M,f,U,F,I,R,N,YF]
    ·linarith only[A,B,E,G,C,D,K,O,M,un,f,n,W,U,F,I,R,YF]
    ·linarith only[A,B,E,G,C,D,J,K,O,f,n,U,F,I,R,N,YI,YF]
    ·linarith only[A,B,E,G,D,K,O,M,un,f,uv,n,W,U,F,I,R,YF]
    ·linarith only[A,B,E,G,C,D,K,O,M,un,f,n,W,U,F,I,R,YF]
  ·obtain ⟨YA,R⟩:=ugT (mix) F (by decide)
   linarith only[A,B,E,G,D,K,O,h.pay.floor,um,rb,n,W,U,az,hz.hw,F,I,R]
  ·rcases uqo (mix) F (by decide) with ⟨YA,R,g⟩|⟨YA,R,g⟩|⟨YA,R⟩
   ·linarith only[A,B,E,YB,K,O,Q,f,uv,uk,n,kz,YL,F,I,R,g]
   ·linarith only[A,B,E,G,YB,K,Q,f,uv,uk,n,kz,YL,F,I,R,g]
   ·linarith only[A,B,E,G,YB,K,O,Q,f,uv,uk,n,kz,YL,I,YA,R]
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
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,M⟩|⟨P,M,O⟩
   ·rcases hf with J|J
    ·linarith only[A,K,F,Q,m,s,N,D,B,h.pay.floor,l,f,uk,V,W,U,E,M,J]
    ·linarith only[A,K,F,I,S,h.b0,j,N,D,B,f,x,d,V,W,U,C,E,M,J]
   ·rcases hf with J|J
    ·linarith only[A,K,F,I,Q,s,j,N,D,g,o,V,W,U,E,P,O,J]
    ·linarith only[A,K,F,I,S,h.b0,j,N,D,B,f,x,d,V,W,U,C,E,O,J]
  ·obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,K,F,I,Q,s,j,N,D,g,o,V,W,U,C,E,O,J]
   ·rcases h.far1 W more C with n|n
    ·linarith only[A,K,I,S,h.b0,j,N,D,B,f,x,d,V,W,U,C,E,O,J,n]
    ·linarith only[A,K,F,I,S,h.b0,j,N,D,B,f,x,d,V,U,C,E,O,J,n]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,M,O⟩|⟨P,M⟩
   ·rcases hf with J|J
    ·linarith only[A,F,I,Q,s,j,N,D,g,o,V,W,U,C,R,M,O,J]
    ·linarith only[A,F,I,S,h.b0,j,N,D,B,f,x,d,V,W,U,R,P,M,O,J]
   ·linarith only[A,K,F,Q,m,s,N,B,h.pay.floor,o,f,V,U,hw,gr,her,R,P,M]
  ·obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,K,F,Q,m,s,N,B,h.pay.floor,o,f,V,U,hw,gr,her,C,R,M]
  ·obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,K,F,Q,m,s,N,B,h.pay.floor,o,f,V,U,hw,gr,her,C,E,M]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[A,I,D,Q,N,J,K,B,C,f,j,m,S,O,hs,hL,hX,wx0,wx1,wx3,E]
    ·linarith only[A,I,D,U,N,J,K,B,n,W,S,O,hs,hL,hX,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[A,I,D,Q,N,J,K,B,C,f,j,m,S,O,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·linarith only[A,I,D,U,N,J,K,B,n,W,S,O,hs,wx0,wx1,wx2,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[A,I,D,Q,N,J,K,B,C,f,j,m,S,O,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·rcases ubS h.q.hp (by decide) (31) with V|V
     ·linarith only[A,I,h.q.he.2,N,J,K,B,n,W,S,O,hk,wx0,wx1,wx2,wx3,wx7,E,V]
     ·linarith only[A,I,D,U,N,J,K,B,W,s,O,hs,F,wx1,wx2,wx3,wx7,V]
   ·rcases nu with E|E
    ·linarith only[A,I,D,h.q.hr,N,J,K,B,C,f,x,O,hs,rv,lmu,xmu,F,wx2,wx5,E]
    ·linarith only[A,I,D,U,N,J,K,B,C,d,x,O,hs,F,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[A,D,Q,N,J,K,B,C,f,j,m,o,O,hs,hL,hX,lmu,F,y71,w71,P]
   ·rcases uca nuq with E|⟨E,YA⟩
    ·linarith only[A,D,N,J,K,B,n,W,s,o,O,hs,lmu,xmu,F,y71,w71,P,E]
    ·linarith only[A,U,N,J,K,B,C,d,g,l,o,O,hs,xmu,F,y71,w71,P,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,P,S,YH⟩|⟨D,P,S⟩|⟨D,P,S⟩|⟨D,P⟩|⟨D,P,S,YH⟩|⟨D,P,S⟩|⟨D,P,S,_⟩|⟨D,P⟩
   ·obtain ⟨o,f,W,YA⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YC,x,hg,hw,B,D]
   ·obtain ⟨o,f,W⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,h.q.ha,YC,x,hg,hw,B,D]
   ·obtain ⟨o,f,W⟩:=uqj (extra) D (by decide)
    linarith only[A,J,E,F,YC,x,O,N,M,av,yn,ya,hg,n,hw,B,D,P,S,W]
   ·have ineq:=ex rfl rfl I D
    obtain ⟨o,f⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (57) with V|V
    ·rcases step53 i (0) with Q|Q
     ·linarith only[A,YG,F,h.q.ha,YC,hg,B,la,D,V,Q]
     ·linarith only[A,J,K,E,F,YC,x,O,N,ut,av,yn,ya,hg,n,B,D,P,ineq,Q]
    ·rcases h.cash67 with Q|⟨Q,YF⟩
     ·linarith only[A,J,K,E,C,j,R,x,O,N,ut,n,I,D,P,ineq,V,Q]
     ·linarith only[A,J,K,E,C,j,R,x,O,N,av,n,B,I,D,P,ineq,V,Q]
   ·obtain ⟨o,f,W,YA⟩:=uql (extra) D (by decide)
    linarith only[A,J,C,F,YC,x,O,N,M,av,yn,ya,hg,n,B,D,P,S,YH,YA]
   ·obtain ⟨o,f,W⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (44) with V|V
    ·linarith only[A,J,K,F,YC,x,O,N,M,un,av,hg,n,B,D,P,S,W,V]
    ·rcases step53 k (83) with Q|Q
     ·linarith only[A,J,K,F,YC,x,O,N,ut,av,n,B,I,D,P,S,W,V,Q]
     ·rcases h.cash67 with g|⟨g,l⟩
      ·rcases h.vCases with YI|⟨YI,YM,YT,YS,YR,YL⟩
       ·linarith only[A,J,K,C,j,R,O,N,ut,yn,ya,hg,B,D,P,S,W,Q,g,YI]
       ·linarith only[A,J,K,j,R,O,N,M,n,B,I,D,P,S,W,V,YI,YM,YL]
      ·linarith only[A,J,K,j,R,x,O,av,n,B,I,D,P,S,W,V,Q,g,l]
   ·obtain ⟨o,f,W,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨V,m⟩|⟨V,m,YE,YB⟩|⟨V,m,YE,YB⟩|⟨V,m,YE,YB,YO⟩|⟨V,m,YE,YB,YO⟩
    ·linarith only[A,J,E,C,R,O,h.pay.floor,av,yn,ya,n,B,U,lm,I,D,P,S,W,m]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[A,J,E,YG,F,R,O,ut,yn,ya,n,U,I,D,P,S,W,V,YB,Q]
     ·rcases step53 p (399) with g|g
      ·linarith only[A,J,E,j,R,O,ut,n,B,I,D,P,S,W,V,m,YE,YB,Q]
      ·linarith only[A,J,E,j,R,O,ut,n,B,I,D,P,S,W,V,m,YE,Q,g]
    ·rcases h.vCases with Q|⟨Q,YF,Yf,YW,YV,YU⟩
     ·linarith only[A,J,E,YG,R,O,ut,yn,ya,B,lm,I,D,P,S,W,V,m,YB,Q]
     ·linarith only[A,YG,j,U,YE,Q,YF]
    ·linarith only[A,J,E,C,F,R,O,ut,n,B,lm,I,D,P,S,W,V,m,YB]
    ·rcases ubS h.q.hp (by decide) (43) with Q|Q
     ·linarith only[A,J,E,F,R,O,ut,n,B,lm,I,D,P,S,W,V,m,YB,Q]
     ·linarith only[A,J,E,C,j,R,O,ut,n,B,high.w5,I,D,P,S,W,V,YB,Q]
   ·obtain ⟨o,f⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨V,m⟩|V
    ·simp only at m
     rcases h.cash67 with Q|⟨Q,YF⟩
     ·rcases h.ubv high with ⟨g,l⟩|⟨g,l,YJ,YD⟩|⟨g,l,YJ,YD⟩|⟨g,l,YJ,YD,YN⟩|⟨g,l,YJ,YD,YN⟩
      ·linarith only[A,Q,g]
      ·linarith only[A,J,K,E,C,F,R,O,ut,n,B,U,I,D,f,m,Q,l,YD]
      ·linarith only[A,J,K,E,j,R,O,ut,n,U,high.w5,lm,I,D,f,m,Q,l,YD]
      ·linarith only[A,J,K,E,C,F,R,O,ut,n,B,lm,I,D,f,m,Q,l,YD]
      ·linarith only[A,J,K,E,C,F,R,O,ut,n,B,lm,I,D,f,m,Q,l,YD]
     ·linarith only[A,J,K,E,C,j,R,O,av,n,B,U,lm,I,D,f,m,Q,YF]
    ·linarith only[A,J,K,E,C,R,O,M,h.pay.floor,av,yn,ya,n,B,U,lm,I,P,f,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 I with d|⟨d,YK⟩|d
   ·linarith only[A,K,E,C,F,YC,x,O,N,M,av,yn,ya,n,B,I,s,y,y2,d]
   ·linarith only[A,E,C,F,YC,x,O,N,M,av,yn,ya,n,B,I,s,y,y2,d,YK]
   ·rcases h.ubv high with ⟨o,f⟩|⟨o,f,W,YA⟩|⟨o,f,W,YA⟩|⟨o,f,W,YA,YP⟩|⟨o,f,W,YA,YP⟩
    ·linarith only[A,K,E,C,R,O,h.pay.floor,un,av,n,B,U,lm,I,s,y,y2,d,f]
    ·linarith only[A,K,E,C,F,R,O,ut,n,B,U,I,s,y,y2,d,o,f,YA]
    ·linarith only[A,K,E,j,R,O,ut,n,U,high.w5,lm,I,s,y,y2,d,o,f,YA]
    ·linarith only[A,K,E,C,F,R,O,ut,n,B,lm,I,s,y,y2,d,o,f,YA]
    ·linarith only[A,K,E,C,F,R,O,ut,n,B,lm,I,s,y,y2,d,o,f,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 I with d|⟨d,YK,YQ⟩|d
   ·linarith only[A,K,E,C,F,YC,x,O,N,M,av,yn,ya,cm,n,B,I,y,y2,d]
   ·linarith only[A,C,R,x,O,N,M,un,av,cm,n,B,U,lm,I,y,y2,YK,YQ]
   ·linarith only[A,K,E,C,R,O,M,h.pay.floor,av,yn,ya,cm,n,B,U,lm,I,y,y2,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,K,E,C,j,R,x,O,N,M,un,av,n,B,lm,I,s,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6038i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6038 z:=by
 have h:=pay ⟨1402091,808453,-4058196,838920,1630662,-2469442,-512432,0,71850,4888659,37783,273812,-944775,2124,87570,1918,29540⟩ (53832) (0) ⟨by decide,by decide,by decide,jet76d213k0⟩
 dsimp only [F6038,holds,coords,R6038,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1166k7:MixRules62 .psi 512 ⟨175518765,155528756,-245700226,54123016,68727222,-122850098,-33259943,0,4722173,280310723,0,17733608,-36739465,4000000002,3627068,34637,2458600⟩ 0:=by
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
  rcases cost with ⟨C,D,R,Q⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases uqn (mix) C (by decide) with ⟨n,f,YA,YD⟩|⟨n,f,YA,YD,YL⟩
   ·rcases h.vCases with M|⟨M,g,YK,YJ,YI,YH⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩|⟨N,V,j,x⟩
      ·linarith only[B,A,h.q.hs,G,K,m,ue,U,C,D,R,Q,M,N]
      ·linarith only[B,A,h.q.hs,G,K,m,o,ue,U,C,D,R,Q,M]
      ·linarith only[B,O,A,G,K,o,ay,C,D,R,Q,M,P,N,V,j]
      ·linarith only[B,O,A,G,K,o,ay,C,D,R,Q,M,P,N,V,j]
      ·linarith only[B,O,A,G,K,o,ay,C,D,R,Q,M,P,N,V,j]
      ·linarith only[B,O,A,G,K,o,ay,C,D,R,Q,M,P,N,V,j]
      ·linarith only[B,O,A,G,K,o,ay,C,D,R,Q,M,P,N,V,j]
     ·linarith only[B,A,G,K,F,h.limit,o,ue,ya,U,C,D,R,Q,M,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[B,A,G,K,F,m,ez,W,kz,C,D,R,Q,M]
     ·linarith only[ya,g,P]
   ·linarith only[B,A,G,h.so,F,m,W,U,YB,C,D,R,Q,YD]
  ·rcases uhz (mix) C (by decide) with ⟨n,f⟩|⟨n,f,YA⟩
   ·rcases h.noGPay with M|⟨M,g⟩|M
    ·linarith only[I,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,M]
    ·linarith only[B,E,J,I,A,S,G,K,m,W,U,C,D,M]
    ·rcases h.ucJ with ⟨P,s⟩|⟨P,s⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩|⟨P,s,d,l⟩
     ·linarith only[B,E,J,I,A,S,G,K,m,W,U,C,D,P]
     ·linarith only[B,E,J,A,G,K,h.limit,m,o,uv,ez,W,C,D,s]
     ·linarith only[B,E,J,I,A,S,G,K,m,o,W,U,C,D]
     ·linarith only[B,E,J,I,A,S,G,K,m,o,W,U,C,D]
     ·rcases h.vCases with N|⟨N,V,j,x,YF,YE⟩
      ·rcases h.neg hz with YC|⟨YC,YG⟩
       ·linarith only[B,E,J,A,G,K,m,o,ue,U,hz.hw,C,D,N]
       ·linarith only[B,E,J,A,S,G,K,m,o,ue,C,D,N,YC]
      ·linarith only[B,E,J,I,A,G,K,F,m,W,C,D,d,N,V]
     ·rcases h.vCases with N|⟨N,V,j,x,YF,YE⟩
      ·linarith only[B,E,J,A,S,G,K,m,o,ue,U,C,D,N]
      ·linarith only[B,E,J,I,A,G,K,F,m,W,C,D,d,N,V]
     ·linarith only[B,E,J,I,A,G,K,m,o,ue,W,U,C,D]
   ·linarith only[B,E,J,I,A,S,G,F,m,W,U,C,D,f]
  ·obtain ⟨n,f⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with M|⟨M,g⟩|M
   ·linarith only[I,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,C,M]
   ·linarith only[B,E,J,I,A,S,G,K,m,W,U,C,D,M]
   ·linarith only[B,E,J,I,A,S,G,K,F,m,W,U,C,D]
  ·obtain ⟨n,f⟩:=ugT (mix) C (by decide)
   linarith only[B,E,J,I,A,S,G,K,F,m,W,U,C,D]
  ·rcases uqo (mix) C (by decide) with ⟨n,f,YA⟩|⟨n,f,YA⟩|⟨n,f⟩
   ·rcases h.neg hz with M|⟨M,g⟩
    ·linarith only[B,E,O,A,G,K,F,o,uk,kz,C,D,f,M]
    ·linarith only[B,E,O,A,G,K,o,uv,ez,C,D,f,M,g]
   ·linarith only[B,E,J,O,A,G,o,uk,ez,kz,YB,C,D,f]
   ·linarith only[B,E,J,O,A,G,K,o,uk,ez,kz,YB,D,n]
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
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,O⟩|⟨A,B,O⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨K,M⟩|⟨K,M,f⟩
   ·rcases hf with F|F
    ·linarith only[E,C,I,h.q.hv.2,h.bi,S,N,D,j,o,Q,R,P,B,F]
    ·linarith only[E,C,J,I,U,S,N,D,j,m,Q,R,P,A,B,F]
   ·rcases hf with F|F
    ·linarith only[E,C,J,I,U,S,N,W,V,Q,R,P,B,K,F]
    ·linarith only[E,C,J,I,U,S,N,D,j,m,Q,R,P,A,B,F]
  ·obtain ⟨K,M,f⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with F|F
   ·linarith only[E,C,J,I,U,S,N,n,W,Q,R,P,A,B,F]
   ·linarith only[E,C,J,I,U,S,N,D,j,m,Q,R,P,A,B,F]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨K,M,f⟩|⟨K,M⟩
   ·linarith only[C,J,U,h.bi,S,N,W,V,Q,R,P,gr,A,O,M]
   ·linarith only[E,C,h.q.hv.2,U,h.bi,N,D,V,Q,P,hw,gr,her,O,K]
  ·obtain ⟨K,M⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[E,C,h.q.he.2,I,h.bi,N,W,V,Q,P,hw,gr,her,A,O]
  ·obtain ⟨K,M⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[E,C,h.q.he.2,I,h.bi,N,W,V,Q,P,hw,gr,her,A,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by decide) (268) with N|N
     ·linarith only[C,h.q.hv.1,J,K,I,A,W,f,U,P,O,hs,hL,hX,wx0,wx1,D,N]
     ·rcases step53 k (179) with Q|Q
      ·linarith only[C,h.q.hv.1,J,K,I,V,W,O,hk,hL,hX,E,wx0,wx1,D,N,Q]
      ·linarith only[C,J,h.bi,I,V,W,O,hk,hs,hL,hX,E,wx0,wx1,D,N,Q]
    ·linarith only[C,B,F,J,K,I,m,V,P,O,hs,hL,hX,wx0,wx1,D]
   ·rcases nu with D|D
    ·linarith only[C,B,F,J,K,I,A,W,f,U,P,O,hs,wx0,wx1,wx2,wx3,D]
    ·linarith only[C,B,F,J,K,I,m,V,P,O,hs,wx0,wx1,wx2,wx3,D]
   ·rcases nu with D|D
    ·linarith only[C,B,F,J,K,I,A,W,f,U,P,O,hs,wx0,wx1,wx2,wx3,D]
    ·linarith only[C,B,F,J,K,I,m,V,P,O,hs,wx0,wx1,wx2,wx3,D]
   ·rcases nu with D|D
    ·linarith only[C,B,F,J,K,I,A,o,j,f,U,O,hs,lmu,xmu,E,wx2,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[C,B,F,h.q.hr,J,K,I,A,j,O,hs,E,wx0,wx1,wx2]
     ·linarith only[C,B,F,J,K,I,h.limit,V,s,U,O,hs,E,wx0,wx1,wx2,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[B,F,J,K,I,A,W,f,U,n,O,hk,hL,hX,lmu,E,y71,S]
   ·linarith only[B,F,J,K,I,A,j,n,O,hs,rv,lmu,xmu,E,y71,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,l⟩|⟨E,l⟩|⟨E,l⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,D,I,YC⟩|⟨B,D,I⟩|⟨B,D,I⟩|⟨B,D⟩|⟨B,D,I,YC⟩|⟨B,D,I⟩|⟨B,D,I,_⟩|⟨B,D⟩
   ·obtain ⟨g,d,YB,YI⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[P,h.q.hv.2,h.q.ha,j,f,hg,hw,A,B]
   ·obtain ⟨g,d,YB⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[P,h.q.hv.2,h.q.ha,j,f,hg,hw,A,B]
   ·obtain ⟨g,d,YB⟩:=uqj (extra) B (by decide)
    linarith only[C,J,P,j,f,M,Q,un,s,hg,m,hw,A,B,D,I]
   ·obtain ⟨g,d⟩:=uqk (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (230) with K|K
    ·linarith only[C,O,J,P,j,f,M,Q,un,s,hg,m,A,B,D,K]
    ·linarith only[C,O,J,N,F,j,f,M,o,s,m,A,E,B,D,K]
   ·obtain ⟨g,d,YB,YI⟩:=uql (extra) B (by decide)
    linarith only[C,N,F,j,f,M,Q,un,s,hg,m,A,B,D,I,YC]
   ·obtain ⟨g,d,YB⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (179) with K|K
    ·rcases step53 e (0) with R|R
     ·linarith only[P,h.q.ha,j,f,hg,m,A,B,K,R]
     ·rcases h.vCases with V|⟨V,YG,YP,YF,YO,YN⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
       ·rcases ubS h.q.hp (by decide) (178) with YA|YA
        ·linarith only[h.q.he.2,P,h.q.hv.2,h.q.ha,j,f,hg,A,B,YA]
        ·linarith only[C,O,F,S,M,o,s,ay,A,E,B,D,I,R,V,n,YA]
       ·linarith only[C,O,j,f,M,o,s,ya,hg,A,B,D,I,K,R,V,n]
      ·linarith only[h.q.he.2,hg,A,B,K,YG,YF]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·rcases step53 k (335) with V|V
      ·linarith only[C,O,N,F,S,M,o,s,ay,m,A,E,B,D,I,K,R]
      ·linarith only[C,O,F,S,M,o,s,ay,m,A,E,B,D,I,K,R,V]
     ·rcases step53 k (333) with V|V
      ·linarith only[C,O,P,j,f,M,o,uv,m,E,B,D,I,K,V]
      ·rcases ubS h.q.hp (by decide) (180) with n|n
       ·rcases h.vCases with YA|⟨YA,YE,YM,YL,YK,YJ⟩
        ·linarith only[C,O,N,F,S,M,o,s,A,E,B,D,I,K,V,YA]
        ·linarith only[ya,R,YE]
       ·linarith only[C,O,F,S,f,M,o,uv,m,E,B,D,I,V,n]
   ·obtain ⟨g,d,YB,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨K,W⟩|⟨K,W,x,YD⟩|⟨K,W,x,YD⟩|⟨K,W,x,YD,YH⟩|⟨K,W,x,YD,YH⟩
    ·linarith only[C,J,N,F,S,M,s,m,A,U,lm,E,B,D,I,K]
    ·rcases ubS h.q.hp (by decide) (170) with R|R
     ·linarith only[C,J,P,S,M,o,yn,ya,hg,A,U,B,D,I,K,x,R]
     ·rcases step53 p (1694) with V|V
      ·linarith only[C,J,F,S,M,o,m,A,E,B,D,I,K,W,x,R]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with n|n
       ·linarith only[C,J,F,S,M,o,ay,m,A,E,B,D,I,K,W,R,n]
       ·linarith only[C,J,F,S,M,o,ya,m,A,E,B,D,I,K,W,x,n]
    ·linarith only[C,J,F,S,M,o,m,U,high.w5,E,B,D,I,K,W]
    ·linarith only[C,J,N,F,S,M,o,m,A,lm,E,B,D,I,K,W]
    ·rcases ubS h.q.hp (by decide) (171) with R|R
     ·linarith only[C,J,P,S,M,o,hg,m,A,lm,B,D,I,K,W,R]
     ·linarith only[C,J,F,S,M,o,m,high.w5,E,B,D,I,K,x,R]
   ·obtain ⟨g,d⟩:=ued (extra) B (by decide)
    rcases se E B with ⟨K,W⟩|K
    ·simp only at W
     linarith only[C,O,J,N,F,S,M,o,s,m,A,U,lm,E,B,W]
    ·linarith only[C,O,J,N,F,S,M,o,s,m,A,U,lm,E,D,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[O,J,N,F,j,f,M,Q,un,s,m,A,U,E,l,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[O,J,N,F,j,f,M,Q,un,s,cm,m,A,U,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[O,J,N,F,j,f,M,Q,un,s,m,A,U,E,l,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6051 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤T0 512 z d+C*z.mix):F6051 z:=by
 have h:=pay ⟨175518765,155528756,-245700226,54123016,68727222,-122850098,-33259943,0,4722173,280310723,0,17733608,-36739465,4000000002,3627068,34637,2458600⟩ (0) ⟨by decide,by decide,by decide,cast76xt1166k7⟩
 dsimp only [F6051,holds,coords,R6051,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb2k4:Rules53 .a 1024 ⟨99875345,97895237,-95070155,25178775,52014323,-77192957,3297622,0,46236624,10,1403510,12942513,-49196010,15586602,2668340,0,2571279⟩:=by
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
  rcases cost with ⟨B,D,o,O⟩|⟨B,D,o,O,n⟩|⟨B,D⟩|⟨B,D,o⟩|⟨B,D⟩|⟨B,D,o⟩|⟨B,D,o⟩|⟨B,D⟩
  ·rcases ubS h.q.hp (by decide) (6) with Q|Q
   ·rcases ubS h.q.hp (by decide) (0) with R|R
    ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩
     ·linarith only[A,C,F,h.q.hs,G,K,E,re,U,P,B,D,O,N]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YE|YE
      ·linarith only[A,C,h.q.hs,G,K,E,re,g,V,U,P,B,D,O]
      ·rcases step53 e (0) with YD|YD
       ·linarith only[A,h.so,K,E,g,V,ya,U,ar,hz.hw,B,D,O,R,YE,YD]
       ·linarith only[A,C,G,K,E,re,V,l,P,B,D,O,N,YD]
     ·linarith only[I,B,R,S,W]
     ·linarith only[I,B,R,S,W]
     ·linarith only[I,B,R,S,W]
     ·linarith only[I,B,R,S,W]
     ·linarith only[I,B,R,S,W]
    ·rcases h.ucJ with ⟨N,S⟩|⟨N,S⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩|⟨N,S,W,m⟩
     ·linarith only[A,C,G,K,E,um,uk,U,P,B,D,O,R,N]
     ·linarith only[A,C,G,K,E,g,V,U,P,kz,B,D,O,R]
     ·linarith only[A,C,h.so,K,E,g,V,l,U,P,B,D,O,R]
     ·linarith only[A,C,G,K,E,g,V,uv,P,kz,B,D,O,R]
     ·linarith only[A,C,G,h.so,K,E,g,V,uv,P,B,D,O,R]
     ·linarith only[A,C,G,h.so,K,V,uv,P,B,D,O,R,N,S,m]
     ·linarith only[A,M,C,G,K,V,av,P,B,D,O,R,N,S,m]
   ·linarith only[A,M,C,h.b0,h.so,K,E,V,uv,l,B,D,O,Q]
  ·rcases h.ucJ with ⟨Q,j⟩|⟨Q,j⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩|⟨Q,j,d,YA⟩
   ·linarith only[A,C,G,E,g,ue,U,P,kz,B,D,O,n,Q]
   ·linarith only[A,C,F,h.q.hK,G,E,g,V,U,P,B,D,O,n]
   ·linarith only[A,I,C,G,E,V,l,P,B,D,O,n,Q,j,d]
   ·linarith only[A,I,C,G,E,V,l,P,B,D,O,n,Q,j,d]
   ·linarith only[A,I,C,G,E,V,l,P,B,D,O,n,Q,j,d]
   ·linarith only[A,I,C,G,V,l,P,B,D,O,n,Q,j,d,YA]
   ·linarith only[A,I,C,G,V,l,P,B,D,O,n,Q,j,d,YA]
  ·rcases h.noGPay with Q|⟨Q,j⟩|Q
   ·linarith only[M,F,h.q.hv.2,h.b0,h.so,az,hz.hw,B,Q]
   ·linarith only[A,J,M,F,h.q.hr,G,K,h.pay.floor,av,ur,U,P,B,D,j]
   ·rcases h.ucJ with ⟨R,x⟩|⟨R,x⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩|⟨R,x,YB,s⟩
    ·linarith only[A,J,M,F,h.q.hr,G,K,yn,ya,l,U,P,B,D,Q,x]
    ·linarith only[A,J,I,C,G,K,f,g,V,l,U,B,D,Q,x]
    ·linarith only[A,J,C,F,h.q.hr,G,K,f,re,V,P,B,D,R,s]
    ·linarith only[A,J,I,C,F,G,K,f,g,V,U,P,B,D,s]
    ·linarith only[A,J,G,K,re,g,V,ue,yn,ya,U,P,B,D,YB,s]
    ·rcases h.zero67 with N|N|N|⟨N,S⟩|N|N|N
     ·linarith only[R,N]
     ·linarith only[x,N]
     ·linarith only[A,J,M,C,F,h.q.hr,G,K,f,V,P,B,D,R,N]
     ·linarith only[A,J,M,C,F,G,K,f,g,V,U,P,B,D,S]
     ·linarith only[A,J,M,C,F,G,K,g,V,U,P,B,D,s,N]
     ·linarith only[A,J,M,C,F,G,K,f,g,V,U,P,B,D,N]
     ·linarith only[A,J,M,C,F,G,K,f,g,V,U,P,B,D,N]
    ·linarith only[A,J,I,C,G,K,f,g,V,l,U,B,D,Q,s]
  ·linarith only[A,J,M,F,h.q.hv.2,G,um,V,rb,U,P,B,D,o]
  ·linarith only[A,J,M,F,h.q.hv.2,G,K,um,V,rb,U,P,B,D]
  ·rcases ubS h.q.hp (by decide) (127) with Q|Q
   ·linarith only[F,l,YC,B,Q]
   ·linarith only[A,J,C,G,K,E,V,uv,uk,l,kz,B,o,Q]
  ·linarith only[A,J,C,G,E,V,uv,uk,l,kz,YC,B,D,o]
  ·linarith only[A,J,C,G,K,E,V,uv,uk,l,kz,YC,B,D]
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
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[K,C,I,h.bi,S,D,J,h.pay.floor,O,Q,W,M,N,P,A,E]
   ·linarith only[K,C,I,h.q.hv.1,h.b0,h.so,S,D,J,Q,U,V,M,N,B,A,E]
  ·rcases hf with E|E
   ·linarith only[K,C,I,h.b0,h.so,S,D,O,R,M,N,P,B,F,E]
   ·linarith only[K,C,I,h.q.hv.1,h.b0,h.so,S,D,J,Q,U,V,M,N,A,F,E]
  ·linarith only[C,I,h.b0,h.so,S,D,O,R,M,P,gr,her,B,A,F]
  ·linarith only[K,C,I,h.bi,S,h.pay.floor,O,R,Q,M,P,hw,gr,her,B,A]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,P⟩|⟨F,P,R,Q⟩|⟨F,P,R,Q⟩|⟨F,P,R⟩
   ·rcases nu with E|E
    ·linarith only[I,C,D,d,O,K,N,B,A,W,j,m,U,hk,hL,F,P,E]
    ·linarith only[I,C,D,O,K,N,B,A,S,V,U,hk,hL,F,P,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,d,O,K,N,B,A,W,j,m,U,hk,F,P,Q,E]
    ·linarith only[I,C,D,O,K,N,B,A,S,V,U,hk,F,P,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,d,O,K,N,B,A,W,j,m,U,hk,F,P,Q,E]
    ·linarith only[I,C,D,O,K,N,B,A,S,V,U,hk,F,P,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,C,D,O,K,N,B,A,S,W,n,hk,rv,lmu,J,R,E]
    ·rcases uca nuq with f|⟨f,g⟩
     ·linarith only[I,C,D,O,K,N,B,A,S,V,hk,J,F,R,E,f]
     ·linarith only[I,C,D,O,K,N,B,A,o,n,hk,rv,J,F,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,O,K,N,B,S,o,W,n,j,m,s,hk,lmu,J,y,F]
   ·rcases uca nuq with E|⟨E,x⟩
    ·linarith only[C,D,h.q.hv.2,O,K,N,B,A,V,s,hk,lmu,J,y,F,E]
    ·linarith only[C,D,O,K,N,B,S,o,n,s,hk,rv,J,y,E,x]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨o,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,I,N,YE⟩|⟨D,I,N⟩|⟨D,I,N⟩|⟨D,I⟩|⟨D,I,N,YE⟩|⟨D,I,N⟩|⟨D,I,N,_⟩|⟨D,I⟩
   ·linarith only[K,J,YA,U,YB,g,hw,B,D]
   ·linarith only[K,J,YA,U,YB,g,hw,B,D]
   ·linarith only[F,A,K,U,M,C,P,m,x,g,hw,B,la,D,I,N]
   ·linarith only[F,R,A,Q,K,U,M,C,P,m,x,g,B,la,D,I]
   ·rcases ubS h.q.hp (by decide) (409) with S|S
    ·rcases step53 i (0) with V|V
     ·linarith only[A,K,YA,U,g,B,la,D,S,V]
     ·linarith only[F,A,J,U,M,C,m,x,yn,ya,g,B,la,D,I,YE,V]
    ·linarith only[F,A,Q,U,YB,M,C,m,uv,ie,E,D,I,YE,S]
   ·rcases ubS h.q.hp (by decide) (357) with S|S
    ·linarith only[A,K,J,YA,U,YB,g,B,D,S]
    ·rcases ubS h.q.hp (by decide) (358) with V|V
     ·linarith only[F,R,A,Q,U,M,C,P,m,x,g,B,la,D,N,S]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with W|W
      ·linarith only[F,R,A,Q,J,U,YB,M,C,m,uv,E,D,N,V]
      ·linarith only[F,R,A,Q,U,YB,M,C,um,m,uv,ya,g,B,D,N,W]
   ·rcases h.ubv high with ⟨S,j⟩|⟨S,j,YC,n⟩|⟨S,j,YC,n⟩|⟨S,j,YC,n,YJ⟩|⟨S,j,YC,n,YJ⟩
    ·linarith only[F,A,J,d,M,h.pay.floor,uv,x,B,O,o,E,D,I,N,j]
    ·rcases step53 p (3394) with V|V
     ·rcases ubS h.q.hp (by decide) (340) with W|W
      ·linarith only[A,K,J,YA,g,o,W]
      ·linarith only[F,A,d,M,un,m,x,B,O,E,D,I,N,YC,n,W]
     ·linarith only[F,A,d,M,un,m,x,B,O,E,D,I,N,YC,n,V]
    ·rcases h.ueM high with ⟨V,YF⟩|V|⟨V,YF,YI,YG⟩|⟨V,YF,YI,YG⟩
     ·linarith only[S,V]
     ·rcases ubS h.q.hp (by decide) (340) with W|W
      ·linarith only[A,J,YA,g,o,j,W]
      ·linarith only[F,A,Q,d,M,m,B,O,o,E,D,I,N,S,n,V]
     ·linarith only[F,J,d,M,un,m,uv,ie,B,E,D,I,N,YF,YI,YG]
     ·rcases ubS h.q.hp (by decide) (341) with W|W
      ·linarith only[A,J,g,o,j,YF,W]
      ·linarith only[F,A,Q,d,M,m,B,O,high.w5,E,D,I,N,S,YG,W]
    ·linarith only[F,K,J,d,M,m,ie,B,o,E,D,I,N,S,j,n]
    ·linarith only[F,K,J,d,M,m,ie,B,o,E,D,I,N,S,j,n]
   ·rcases se E D with ⟨S,j⟩|S
    ·simp only at j
     linarith only[F,R,A,Q,d,M,P,h.pay.floor,m,x,B,O,o,E,D,I]
    ·linarith only[F,R,A,Q,d,M,P,h.pay.floor,m,x,B,O,o,E,I,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,A,Q,U,M,C,P,m,x,B,O,o,la,E,f,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,A,Q,U,M,C,P,m,x,cm,B,O,o,la,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨s,l⟩|⟨s,l,YD,YH⟩|⟨s,l,YD,YH⟩|⟨s,l,YD,YH,YK⟩|⟨s,l,YD,YH,YK⟩
   ·linarith only[R,A,Q,U,YB,M,C,x,B,O,o,la,E,f,y,s]
   ·linarith only[R,A,Q,U,M,C,un,m,x,B,O,la,E,f,y,YD]
   ·linarith only[R,A,Q,U,M,C,un,m,x,B,O,o,la,E,f,y]
   ·linarith only[R,K,U,YB,M,C,m,ie,B,o,E,f,y,s,l,YD]
   ·linarith only[R,A,K,U,YB,M,C,m,ie,B,o,E,f,y,s,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6063 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F6063 z:=by
 have h:=pay ⟨99875345,97895237,-95070155,25178775,52014323,-77192957,3297622,0,46236624,10,1403510,12942513,-49196010,15586602,2668340,0,2571279⟩ ⟨by decide,by decide,by decide,cast76xb2k4⟩
 dsimp only [F6063,holds,coords,R6063,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1048k0:MixRules62 .psi 256 ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,4000000002,4432790,0,0⟩ 0:=by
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
  rcases cost with ⟨C,N,YD,YC⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩|⟨C,N⟩
  ·rcases uqn (mix) C (by decide) with ⟨W,R,s,YA⟩|⟨W,R,s,YA,YK⟩
   ·rcases h.vCases with J|⟨J,M,Q,m,YJ,YI⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[D,A,E,h.q.hr,h.q.hs,O,K,B,ur,V,N,J,P]
     ·rcases ubS h.q.hp (by decide) (0) with d|d
      ·linarith only[D,O,j,K,B,G,S,U,V,C,N,J,P,d]
      ·linarith only[D,A,E,g,j,K,B,G,n,S,C,N,J,d]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[D,A,E,O,K,B,f,U,l,C,N,J,P]
     ·linarith only[S,M,P]
   ·linarith only[D,A,E,I,O,j,B,G,f,S,U,V,N,YA]
  ·rcases uhz (mix) C (by decide) with ⟨W,R⟩|⟨W,R,s⟩
   ·rcases h.noGPay with J|⟨J,M⟩|J
    ·linarith only[A,h.q.hv.1,I,g,j,az,hz.hw,C,J]
    ·linarith only[D,F,A,E,I,O,K,G,f,S,U,V,C,J]
    ·rcases h.vCases with P|⟨P,YB,YH,YG,YF,YE⟩
     ·linarith only[D,F,A,h.q.hr,O,K,B,G,ur,S,U,V,C,P]
     ·linarith only[D,F,A,E,O,K,B,f,S,U,V,C,P,YB]
   ·linarith only[D,F,A,E,I,O,B,G,f,S,U,V,C,R]
  ·obtain ⟨W,R⟩:=ugc (mix) C (by decide)
   linarith only[D,F,A,E,I,O,K,B,G,f,S,U,V,C]
  ·obtain ⟨W,R⟩:=ugT (mix) C (by decide)
   linarith only[D,F,A,E,I,O,K,B,G,f,S,U,V,C]
  ·rcases uqo (mix) C (by decide) with ⟨W,R,s⟩|⟨W,R,s⟩|⟨W,R⟩
   ·rcases h.ucJ with ⟨J,M⟩|⟨J,M⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩|⟨J,M,Q,m⟩
    ·linarith only[D,F,A,E,I,O,K,G,x,S,l,o,C,J]
    ·linarith only[D,F,A,I,O,K,G,f,n,x,S,l,o,C]
    ·linarith only[D,F,A,E,g,j,K,f,n,x,S,C,M,Q]
    ·linarith only[D,F,A,E,g,j,K,f,n,x,S,C,M,Q]
    ·linarith only[D,F,A,E,g,j,K,f,n,x,S,C,M,Q]
    ·linarith only[D,F,A,E,g,j,K,f,n,x,S,C,M,Q]
    ·linarith only[D,F,A,E,g,j,K,f,n,x,S,C,M,Q]
   ·linarith only[D,F,A,E,I,O,B,G,n,S,l,o,C,R]
   ·linarith only[D,F,A,E,I,O,K,B,G,n,S,l,o,W]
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
  rcases cost with ⟨B,K⟩|⟨B,K⟩|⟨B,K,V⟩|⟨B,K,V⟩|⟨B,K⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨E,I⟩|⟨E,I,U⟩
   ·rcases hf with S|S
    ·linarith only[F,J,D,h.b0,h.so,Q,A,C,R,N,P,M,O,B,S]
    ·linarith only[F,J,D,h.b0,h.so,Q,A,f,j,N,P,M,O,B,S]
   ·linarith only[F,J,D,h.b0,h.so,Q,A,C,R,N,P,M,O,gr,B]
  ·obtain ⟨E,I,U⟩:=uet (ucN mix hp) B (by decide)
   linarith only[F,J,D,h.b0,h.so,Q,A,C,R,N,P,M,O,gr,B]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨E,I,U⟩|⟨E,I⟩
   ·linarith only[J,D,h.b0,h.so,Q,A,C,R,N,P,M,O,gr,E,I]
   ·linarith only[F,D,W,h.bi,Q,A,C,R,N,P,M,O,hw,her,E]
  ·obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[F,D,W,h.bi,Q,A,C,R,N,P,M,O,hw,her,B]
  ·obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[F,D,W,h.bi,Q,A,C,R,N,P,M,O,hw,her,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.ha,N,J,K,A,V,O,Q,P,hs,hL,wx0,D]
    ·linarith only[F,B,C,N,J,K,A,I,U,O,Q,P,hs,hL,wx0,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.ha,N,J,K,A,V,O,Q,P,hs,wx0,wx1,D]
    ·linarith only[F,B,C,N,J,K,A,I,U,O,Q,P,hs,wx0,wx1,D]
   ·rcases nu with D|D
    ·linarith only[F,B,C,h.q.ha,N,J,K,A,V,O,Q,P,hs,wx0,wx1,D]
    ·linarith only[F,B,C,N,J,K,A,I,U,O,Q,P,hs,wx0,wx1,D]
   ·linarith only[F,B,C,N,J,K,A,I,j,m,O,P,hs,E,wx0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[B,C,N,J,K,A,I,W,O,f,P,hs,rv,lmu,E,S]
   ·linarith only[B,C,N,J,K,A,I,W,O,f,P,hs,rv,lmu,E,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,I,f,YG⟩|⟨B,I,f⟩|⟨B,I,f⟩|⟨B,I⟩|⟨B,I,f,YG⟩|⟨B,I,f⟩|⟨B,I,f,_⟩|⟨B,I⟩
   ·obtain ⟨m,j,g,YJ⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[S,h.q.hv.2,h.q.ha,o,Q,x,hw,C,B]
   ·obtain ⟨m,j,g⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[S,h.q.hv.2,h.q.ha,o,Q,x,hw,C,B]
   ·obtain ⟨m,j,g⟩:=uqj (extra) B (by decide)
    linarith only[E,S,o,Q,K,A,l,av,U,x,V,hw,C,B,I]
   ·obtain ⟨m,j⟩:=uqk (extra) B (by decide)
    linarith only[E,M,D,F,o,Q,K,A,l,av,U,x,V,C,B]
   ·obtain ⟨m,j,g,YJ⟩:=uql (extra) B (by decide)
    rcases h.vCases with N|⟨N,P,YB,YA,YF,YI⟩
    ·linarith only[E,D,o,Q,K,A,n,U,x,V,C,la,B,I,N]
    ·linarith only[E,F,o,Q,K,A,U,x,V,C,B,I,N,P,YI]
   ·obtain ⟨m,j,g⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (89) with N|N
    ·linarith only[E,M,S,o,Q,K,A,l,av,U,x,V,C,B,N]
    ·rcases h.ueM high with ⟨W,d⟩|W|⟨W,d,YD,YE⟩|⟨W,d,YD,YE⟩
     ·linarith only[E,M,D,F,o,Q,K,av,U,x,V,C,B,N,W]
     ·linarith only[E,M,D,F,R,K,A,n,U,V,C,J,B,N,W]
     ·linarith only[E,M,D,F,o,Q,K,l,n,U,x,V,C,B,d]
     ·linarith only[E,M,h.q.he.2,F,S,o,Q,K,l,n,U,x,C,B,YD]
   ·obtain ⟨m,j,g,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨N,P⟩|⟨N,P,YB,YA⟩|⟨N,P,YB,YA⟩|⟨N,P,YB,YA,YF⟩|⟨N,P,YB,YA,YF⟩
    ·linarith only[E,D,F,R,K,av,U,V,C,O,lm,J,B,I,N]
    ·rcases h.vCases with W|⟨W,d,YD,YE,YK,YH⟩
     ·rcases ubS h.q.hp (by decide) (85) with YC|YC
      ·linarith only[E,S,h.q.ha,R,K,l,n,U,x,V,O,lm,B,I,YC]
      ·linarith only[E,D,F,R,K,l,n,U,C,J,B,I,P,W,YC]
     ·linarith only[E,F,R,K,A,U,V,C,O,J,B,I,W,d,YH]
    ·linarith only[E,F,R,K,l,n,U,V,O,high.w5,lm,J,B,I,P]
    ·linarith only[E,D,F,R,K,l,n,U,V,C,lm,J,B,I,P]
    ·linarith only[E,D,F,R,K,l,n,U,V,C,lm,J,B,I,P]
   ·obtain ⟨m,j⟩:=ued (extra) B (by decide)
    rcases se J B with ⟨N,P⟩|N
    ·simp only at P
     linarith only[E,M,D,F,R,K,A,n,U,V,C,O,lm,J,B]
    ·linarith only[E,M,D,F,R,K,A,n,U,V,C,O,lm,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[M,D,F,R,Q,K,A,n,U,V,C,O,lm,J,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[M,D,F,R,Q,K,A,n,U,cm,V,C,O,lm,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[M,D,F,R,Q,K,A,n,U,cm,V,C,O,lm,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6077 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F6077 z:=by
 have h:=pay ⟨162385687,131426781,-260280258,18274235,152705127,29955528,-74602530,-34754233,17595406,186976491,0,98177833,-17595276,4000000002,4432790,0,0⟩ (0) ⟨by decide,by decide,by decide,cast76xt1048k0⟩
 dsimp only [F6077,holds,coords,R6077,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa866k0:MixRules62 .aux 128 ⟨29112449,3077024,-93096959,22263522,24285083,-46548464,-6848475,8165723,17637758,93096989,0,552552,-19746221,6081042,1194213,0,110243⟩ 931819:=by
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
  rcases cost with ⟨B,C,YG,O⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨m,M,s,V⟩|⟨m,M,s,V,YF⟩
   ·rcases h.vCases with R|⟨R,YD,YK,YJ,YI,YH⟩
    ·rcases h.ucJ with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩
     ·linarith only[A,G,D,YA,E,l,n,j,S,P,B,C,O,V,J]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
      ·rcases step53 i (0) with x|x
       ·linarith only[A,h.q.hK,D,E,re,W,n,P,B,C,O,V,R,J,x]
       ·rcases step53 k (-1) with YB|YB
        ·linarith only[A,G,I,K,YA,E,N,uk,n,j,C,O,m,V,YB]
        ·linarith only[A,I,K,D,E,W,n,j,B,C,O,V,J,x,YB]
      ·rcases step53 i (0) with x|x
       ·linarith only[A,D,E,h.limit,re,W,ya,P,B,C,O,V,R,J,YC,x]
       ·linarith only[A,I,K,D,YA,E,W,j,B,C,O,V,J,YC,x]
     ·linarith only[A,g,D,E,W,ay,j,P,B,C,O,V,R,J,Q,U]
     ·linarith only[A,g,D,E,W,ay,j,P,B,C,O,V,R,J,Q,U]
     ·linarith only[A,d,D,E,W,ay,j,P,B,C,O,V,R,J,Q,U]
     ·linarith only[A,d,D,E,W,ay,j,P,B,C,O,V,R,J,Q,U]
     ·linarith only[A,d,D,E,W,ay,j,P,B,C,O,V,R,J,Q,U]
    ·linarith only[A,g,D,E,N,l,n,j,S,kz,B,C,O,V,R]
   ·linarith only[A,D,YA,N,re,l,n,j,S,P,B,C,O,V,YF]
  ·rcases uhz (mix) B (by decide) with ⟨m,M⟩|⟨m,M,s⟩
   ·rcases h.noGPay with R|⟨R,YD⟩|R
    ·linarith only[f,G,I,h.b0,YA,az,hz.hw,B,R]
    ·linarith only[A,F,f,G,K,D,E,n,j,S,P,B,C,M,R]
    ·rcases h.ucJ with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩|⟨J,Q,U,o⟩
     ·linarith only[A,F,G,I,K,D,E,n,j,S,P,B,C,M,J]
     ·linarith only[A,F,f,D,E,h.limit,l,W,uv,ay,j,S,B,C,M,Q]
     ·linarith only[A,F,G,I,K,D,E,l,W,n,S,P,B,C,M]
     ·linarith only[A,F,G,I,K,D,E,l,W,n,S,P,B,C,M]
     ·linarith only[A,F,G,I,K,D,E,l,W,n,S,P,B,C,M]
     ·linarith only[A,F,G,I,K,D,E,l,W,n,S,P,B,C,M]
     ·linarith only[A,F,G,I,K,D,E,l,W,n,S,P,B,C,M]
   ·linarith only[A,F,f,K,D,N,W,n,j,S,P,B,C,M,s]
  ·obtain ⟨m,M⟩:=ugc (mix) B (by decide)
   linarith only[A,F,f,K,D,E,N,W,n,j,S,P,B,C,M]
  ·obtain ⟨m,M⟩:=ugT (mix) B (by decide)
   linarith only[A,F,f,K,D,E,N,W,n,j,S,P,B,C,M]
  ·rcases uqo (mix) B (by decide) with ⟨m,M,s⟩|⟨m,M,s⟩|⟨m,M⟩
   ·rcases h.neg hz with R|⟨R,YD⟩
    ·linarith only[A,F,d,G,D,YA,E,W,uk,n,j,B,C,s,R]
    ·linarith only[A,F,d,g,D,E,W,av,n,ay,j,B,C,s,R,YD]
   ·linarith only[A,F,g,D,YA,W,uk,n,j,kz,YE,B,C,M,s]
   ·linarith only[A,F,g,D,YA,E,W,uk,n,j,kz,YE,C,m,M]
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
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨F,D⟩|⟨F,D,K⟩
   ·rcases hf with I|I
    ·linarith only[E,C,S,h.q.hK,N,j,M,h.pay.pole.1,O,V,W,Q,U,P,B,D,I]
    ·linarith only[E,h.q.he.1,C,h.q.ha,N,j,M,O,V,R,Q,U,P,A,B,D,I]
   ·rcases hf with I|I
    ·linarith only[E,C,N,j,M,h.pay.pole.1,O,V,R,W,Q,U,P,B,F,K,I]
    ·linarith only[E,h.q.he.1,C,h.q.ha,N,j,M,O,V,R,Q,U,P,A,B,K,I]
  ·obtain ⟨F,D,K⟩:=uet (ucN mix hp) A (by decide)
   linarith only[E,C,N,j,M,O,V,R,W,Q,U,P,gr,her,A,B,K]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨F,D,K⟩|⟨F,D⟩
   ·linarith only[C,N,j,M,O,V,R,W,Q,U,P,gr,her,A,J,D,K]
   ·linarith only[E,C,S,N,M,O,f,R,Q,P,hw,gr,her,J,F,D]
  ·obtain ⟨F,D⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[E,C,S,N,M,O,f,R,Q,P,hw,gr,her,A,J,D]
  ·obtain ⟨F,D⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[E,C,S,N,M,O,f,R,Q,P,hw,gr,her,A,B,D]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 C
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·rcases h.vCases with K|⟨K,o,YG,YF,YE,n⟩
     ·rcases ubS h.q.hp (by decide) (67) with O|O
      ·linarith only[B,h.q.hv.1,s,I,E,F,S,V,P,U,Q,hk,hL,wx0,wx1,wx3,D,O]
      ·linarith only[B,J,I,E,F,S,V,P,j,Q,hk,hL,C,wx1,wx3,K,O]
     ·linarith only[B,N,I,E,F,A,P,U,Q,hk,hL,wx0,wx1,wx3,D,K,o,n]
    ·linarith only[B,N,g,I,E,F,S,x,P,U,Q,hk,hL,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[B,J,s,I,E,F,A,S,V,P,U,Q,hk,wx0,wx1,wx3,wx7,D]
    ·linarith only[B,N,g,I,E,F,S,x,P,U,Q,hk,wx0,wx1,wx3,wx7,D]
   ·rcases nu with D|D
    ·linarith only[B,J,s,I,E,F,A,S,V,P,U,Q,hk,wx0,wx1,wx3,wx7,D]
    ·rcases ubS h.q.hp (by decide) (31) with K|K
     ·linarith only[B,g,I,E,F,S,V,P,j,U,Q,hk,wx0,wx1,wx3,wx7,D,K]
     ·rcases h.vCases with O|⟨O,YD,YC,YB,YA,m⟩
      ·linarith only[B,J,I,E,F,S,V,P,j,Q,hk,C,wx1,wx3,wx7,K,O]
      ·linarith only[B,N,I,E,F,A,P,Q,hk,C,wx1,wx3,wx7,K,O,m]
   ·rcases nu with D|D
    ·linarith only[B,J,N,h.q.hr,I,E,F,A,V,f,P,Q,hk,lmu,C,wx2,wx5,D]
    ·linarith only[B,N,h.q.hr,I,E,F,A,f,l,P,Q,hk,C,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with W|W
   ·linarith only[J,h.q.hv.1,s,I,E,F,A,V,f,P,d,Q,hk,lmu,C,y71,w71,W]
   ·linarith only[N,I,E,F,A,S,f,P,d,Q,hk,rv,lmu,C,y71,w71,W]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,E,I,g⟩|⟨B,E,I⟩|⟨B,E,I⟩|⟨B,E⟩|⟨B,E,I,g⟩|⟨B,E,I⟩|⟨B,E,I,_⟩|⟨B,E⟩
   ·obtain ⟨s,W,O,YD⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[K,h.q.hv.2,Q,h.b0,m,hg,hw,A,B]
   ·obtain ⟨s,W,O⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[K,h.q.hv.2,Q,h.b0,m,hg,hw,A,B]
   ·obtain ⟨s,W,O⟩:=uqj (extra) B (by decide)
    linarith only[C,K,Q,m,J,j,d,o,hg,f,hw,A,la,B,E,I,O]
   ·obtain ⟨s,W⟩:=uqk (extra) B (by decide)
    linarith only[C,S,F,Q,P,m,J,M,j,d,o,hg,f,A,B,E,W]
   ·obtain ⟨s,W,O,YD⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (51) with N|N
    ·linarith only[C,K,Q,m,J,j,d,o,hg,f,A,la,B,E,g,YD,N]
    ·linarith only[C,F,V,P,m,J,j,d,ay,f,A,D,B,E,g,YD,N]
   ·obtain ⟨s,W,O⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (44) with N|N
    ·linarith only[C,S,K,Q,m,J,j,d,o,hg,f,A,la,B,I,O,N]
    ·rcases step53 k (83) with R|R
     ·linarith only[C,S,K,h.b0,m,J,j,d,ay,f,A,D,B,I,O,N,R]
     ·rcases h.vCases with U|⟨U,YG,YL,YK,YJ,YF⟩
      ·linarith only[C,S,F,V,Q,P,J,j,d,o,A,D,B,I,O,R,U]
      ·linarith only[C,S,V,P,J,M,o,f,A,D,B,I,O,N,U,YG,YF]
   ·obtain ⟨s,W,O,_⟩:=uiO (extra) B (by decide)
    rcases h.vCases with N|⟨N,YA,YO,YN,YM,YI⟩
    ·rcases h.ubv high with ⟨R,n⟩|⟨R,n,YC,YB⟩|⟨R,n,YC,YB⟩|⟨R,n,YC,YB,YH⟩|⟨R,n,YC,YB,YH⟩
     ·linarith only[C,F,P,J,d,o,ay,f,A,l,D,B,E,I,O,N,R]
     ·rcases ubS h.q.hp (by decide) (42) with U|U
      ·linarith only[C,K,Q,P,J,j,o,f,YE,l,D,B,E,I,O,R,U]
      ·linarith only[C,F,V,P,J,j,o,A,D,B,E,I,O,N,R,n,U]
     ·linarith only[C,V,Q,P,J,j,o,A,l,D,B,E,I,O,N,R,n]
     ·rcases ubS h.q.hp (by decide) (43) with U|U
      ·linarith only[C,K,P,J,j,ay,f,A,l,D,B,E,I,O,R,n,U]
      ·linarith only[C,F,P,J,j,ay,f,A,high.w5,D,B,E,I,O,N,R,U]
     ·rcases ubS h.q.hp (by decide) (43) with U|U
      ·linarith only[C,K,P,J,j,ay,f,A,l,D,B,E,I,O,R,n,U]
      ·linarith only[C,F,P,J,j,ay,f,A,high.w5,D,B,E,I,O,N,R,U]
    ·linarith only[C,V,P,J,M,o,f,A,YE,D,B,E,I,O,N,YA,YI]
   ·obtain ⟨s,W⟩:=ued (extra) B (by decide)
    rcases se D B with ⟨N,YA⟩|N
    ·simp only at YA
     linarith only[C,S,F,P,J,M,j,d,o,f,A,YE,l,D,B,W,YA]
    ·linarith only[C,S,F,P,J,M,j,d,o,f,A,YE,l,D,E,W,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[S,F,V,Q,P,m,J,j,d,o,f,A,l,D,x,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[S,F,V,Q,P,m,J,j,d,o,cm,f,A,l,D,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[S,F,V,P,m,J,M,un,d,o,f,A,l,D,x,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6086 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F6086 z:=by
 have h:=pay ⟨29112449,3077024,-93096959,22263522,24285083,-46548464,-6848475,8165723,17637758,93096989,0,552552,-19746221,6081042,1194213,0,110243⟩ (931819) ⟨by decide,by decide,by decide,cast76xa866k0⟩
 dsimp only [F6086,holds,coords,R6086,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z297k12:JRulesB72 .z .psi 256 ⟨30409480,26907273,-32899672,8182003,18469618,-26651481,1716665,0,12156142,10,647202,2924940,-17877597,0,2530319,460039,153925⟩ 0 0:=by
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
  rcases cost with ⟨B,D,N,M⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩|⟨B,D⟩
  ·rcases uqn (mix) B (by decide) with ⟨W,V,g,YA⟩|⟨W,V,g,YA,YG⟩
   ·rcases h.vCases with J|⟨J,d,YF,YE,YD,YC⟩
    ·rcases h.ucJ with ⟨O,R⟩|⟨O,R⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩|⟨O,R,U,j⟩
     ·rcases h.cash67 with s|⟨s,YB⟩
      ·linarith only[A,O,s]
      ·linarith only[A,C,F,h.q.hs,I,E,ue,Q,x,B,D,N,M,J,O]
     ·rcases ubS h.q.hp (by decide) (0) with s|s
      ·linarith only[A,C,F,h.q.hs,I,E,re,m,Q,B,D,N,M,J,O]
      ·linarith only[A,C,K,F,I,h.so,E,m,B,D,N,M,J,O,s]
     ·linarith only[A,C,K,F,I,E,m,Q,B,D,N,M,J,O,R,U]
     ·linarith only[A,C,K,F,I,E,m,Q,B,D,N,M,J,O,R,U]
     ·linarith only[A,C,K,F,I,E,m,Q,B,D,N,M,J,O,R,U]
     ·linarith only[A,C,K,F,I,m,Q,B,D,N,M,J,O,R,U,j]
     ·linarith only[A,C,F,G,I,m,o,Q,B,D,N,M,O,R,U,j]
    ·linarith only[A,C,F,I,E,h.pay.pole.1,un,o,f,kz,B,D,N,M,J]
   ·linarith only[A,C,F,I,h.so,E,h.pay.pole.1,un,ue,f,Q,B,D,N,M]
  ·rcases uhz (mix) B (by decide) with ⟨W,V⟩|⟨W,V,g⟩
   ·rcases h.noGPay with J|⟨J,d⟩|J
    ·linarith only[A,l,G,h.q.hv.2,h.b0,h.so,az,hz.hw,B,J]
    ·linarith only[A,C,P,S,G,n,I,h.pay.floor,av,o,f,Q,hz.hw,B,D,d]
    ·linarith only[A,C,P,S,G,n,I,m,av,o,f,Q,hz.hw,B,D,J]
   ·rcases h.noGPay with J|⟨J,d⟩|J
    ·linarith only[A,l,G,h.q.hv.2,h.b0,h.so,az,hz.hw,B,J]
    ·linarith only[A,C,P,S,G,n,I,h.pay.floor,av,o,f,Q,hz.hw,B,D,d]
    ·linarith only[A,C,P,S,G,n,I,m,av,o,f,Q,hz.hw,B,D,J]
  ·obtain ⟨W,V⟩:=ugc (mix) B (by decide)
   linarith only[A,C,P,S,l,G,n,I,h.pay.floor,av,rb,o,f,hz.hw,B,D]
  ·obtain ⟨W,V⟩:=ugT (mix) B (by decide)
   linarith only[A,C,P,S,l,G,n,I,h.pay.floor,av,rb,o,f,hz.hw,B,D]
  ·rcases uqo (mix) B (by decide) with ⟨W,V,g⟩|⟨W,V,g⟩|⟨W,V⟩
   ·linarith only[A,C,P,K,F,I,E,m,uv,uk,o,x,B,D,V]
   ·linarith only[A,C,P,S,K,F,I,E,m,uv,uk,o,x,B,D]
   ·linarith only[A,C,P,S,K,F,I,E,m,uv,uk,o,x,D,W]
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
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,Q⟩|⟨C,E,Q⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨M,P⟩|⟨M,P,f⟩
   ·rcases hf with O|O
    ·linarith only[A,I,F,D,J,V,h.pay.floor,s,n,S,U,x,R,W,lf,E,O]
    ·linarith only[A,I,F,D,N,h.q.hv.1,h.b0,h.so,K,B,U,j,m,R,W,C,E,O]
   ·rcases hf with O|O
    ·linarith only[A,I,F,D,N,J,V,h.so,K,B,S,R,W,E,M,O]
    ·linarith only[A,I,F,D,N,h.q.hv.1,h.b0,h.so,K,B,U,j,m,R,W,C,E,O]
  ·obtain ⟨M,P,f⟩:=uet (ucN mix hp) C (by decide)
   linarith only[A,I,F,D,N,J,V,h.so,K,B,S,R,gr,her,C,E]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨M,P,f⟩|⟨M,P⟩
   ·linarith only[A,F,D,N,V,h.so,K,B,o,S,R,gr,her,C,Q,P]
   ·linarith only[A,I,F,D,J,h.b0,V,B,h.pay.floor,S,U,R,hw,gr,her,Q,M]
  ·obtain ⟨M,P⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,F,D,N,J,V,B,h.pay.floor,S,U,R,hw,gr,her,C,Q]
  ·obtain ⟨M,P⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,F,D,N,J,V,B,h.pay.floor,S,U,R,hw,gr,her,C,E]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with I|I
    ·linarith only[A,J,D,E,N,h.b0,K,C,B,V,S,U,O,hk,hX,wx0,wx1,lh,I]
    ·linarith only[A,J,D,E,h.bi,K,C,B,W,Q,O,hk,hX,wx0,wx1,lh,I]
   ·rcases nu with I|I
    ·linarith only[A,J,D,E,N,h.b0,K,C,B,V,S,U,O,hk,wx0,wx1,wx2,wx3,I]
    ·linarith only[A,J,D,E,h.bi,K,C,B,W,Q,O,hk,wx0,wx1,wx2,wx3,I]
   ·rcases nu with I|I
    ·linarith only[A,J,D,E,N,h.b0,K,C,B,V,S,U,O,hk,wx0,wx1,wx2,wx3,I]
    ·linarith only[A,J,D,E,h.bi,K,C,B,W,Q,O,hk,wx0,wx1,wx2,wx3,I]
   ·have lz:=(logs rfl F).2 wx0
    linarith only[A,J,D,E,h.bi,K,C,f,Q,j,hk,rv,F,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with P|P
   ·linarith only[A,D,E,N,h.b0,K,C,B,V,S,U,m,hs,hX,lmu,xmu,F,y71,P]
   ·linarith only[A,D,E,h.bi,C,f,Q,j,m,hk,hs,rv,lmu,xmu,F,y71,P]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,O,P,d⟩|⟨D,O,P⟩|⟨D,O,P⟩|⟨D,O⟩|⟨D,O,P,d⟩|⟨D,O,P⟩|⟨D,O,P,_⟩|⟨D,O⟩
   ·have lz:=(logs rfl F).1 O
    obtain ⟨x,s,YB,YL⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,J,I,h.q.ha,YA,h.so,hg,hw,B,D]
   ·obtain ⟨x,s,YB⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,J,I,h.q.ha,YA,h.so,hg,hw,B,D]
   ·have lz:=(logs rfl F).1 O
    obtain ⟨x,s,YB⟩:=uqj (extra) D (by decide)
    linarith only[A,K,M,C,J,YA,N,E,ut,av,hg,hw,B,la,D,P,lz]
   ·obtain ⟨x,s⟩:=uqk (extra) D (by decide)
    linarith only[A,K,Q,M,C,V,J,YA,N,E,av,yn,ya,hg,B,la,D,O]
   ·have lz:=(logs rfl F).1 O
    obtain ⟨x,s,YB,YL⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with R|R
    ·linarith only[A,K,C,V,J,YA,N,E,av,yn,ya,hg,B,la,D,P,d,lz]
    ·rcases h.vCases with W|⟨W,YF,YJ,YI,YH,YE⟩
     ·linarith only[A,K,C,V,U,h.so,N,um,ut,F,D,P,d,lz,R,W]
     ·linarith only[A,K,V,I,U,N,E,ie,B,F,D,P,d,lz,R,YF,YE]
   ·obtain ⟨x,s,YB⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (90) with R|R
    ·rcases ubS h.q.hp (by decide) (89) with W|W
     ·linarith only[A,K,Q,C,J,YA,N,E,av,yn,ya,hg,B,la,D,O,P,W]
     ·linarith only[A,K,Q,C,V,I,U,h.so,N,ut,uv,F,D,O,P,W]
    ·linarith only[A,K,Q,C,V,I,U,h.so,N,E,uv,F,D,O,P,R]
   ·have lz:=(logs rfl F).1 O
    obtain ⟨x,s,YB,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨R,f⟩|⟨R,f,YC,o⟩|⟨R,f,YC,o⟩|⟨R,f,YC,o,YK⟩|⟨R,f,YC,o,YK⟩
    ·linarith only[A,K,M,C,J,I,U,h.pay.floor,av,B,S,l,F,D,P,lz,f]
    ·linarith only[A,K,M,C,J,I,U,ut,B,S,F,D,P,lz,R,YC,o]
    ·linarith only[A,K,M,C,I,U,ut,B,S,high.w5,l,F,D,P,lz,R,o]
    ·linarith only[A,K,M,C,J,U,ut,ie,B,l,F,D,P,lz,R,f,o]
    ·linarith only[A,K,M,J,I,U,ut,ie,B,l,F,D,P,lz,R,f,o]
   ·obtain ⟨x,s⟩:=ued (extra) D (by decide)
    rcases se F D with ⟨R,f⟩|R
    ·simp only at f
     linarith only[A,K,Q,M,C,J,I,U,E,h.pay.floor,av,B,S,l,F,D,f]
    ·rcases h.vCases with W|⟨W,YF,YJ,YI,YH,YE⟩
     ·rcases h.ubv high with ⟨m,j⟩|⟨m,j,YD,n⟩|⟨m,j,YD,n⟩|⟨m,j,YD,n,YG⟩|⟨m,j,YD,n,YG⟩
      ·linarith only[A,K,Q,M,C,J,I,U,h.pay.floor,av,B,S,l,F,O,R,j]
      ·linarith only[A,K,Q,M,C,J,I,U,ut,B,S,F,O,R,m,j,n]
      ·linarith only[A,K,Q,M,C,U,ut,yn,ya,B,l,F,O,R,W,m,j,n]
      ·linarith only[A,K,Q,M,J,I,U,ut,ie,B,l,F,O,R,m,j,n]
      ·linarith only[A,K,Q,M,J,I,U,ut,ie,B,l,F,O,R,m,j,n]
     ·linarith only[A,K,Q,M,C,I,U,E,h.pay.floor,B,S,F,O,R,W,YF,YE]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,M,C,V,YA,N,E,un,av,B,S,l,la,F,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,M,C,V,YA,N,E,un,av,cm,B,S,l,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,Q,M,C,YA,U,N,E,un,av,B,S,l,la,F,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6097 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6097 z:=by
 have h:=pay ⟨30409480,26907273,-32899672,8182003,18469618,-26651481,1716665,0,12156142,10,647202,2924940,-17877597,0,2530319,460039,153925⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z297k12⟩
 dsimp only [F6097,holds,coords,R6097,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z906k0:JRulesB72 .z .skip 128 ⟨752551461,752551461,-837010705,271642304,404699505,-609589581,-40185355,-16688020,261748656,1030830192,0,198945066,-356318951,4000000002,54385073,0,3348778⟩ 0 0:=by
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
  rcases cost with ⟨B,C,l,U⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases h.vCases with Q|⟨Q,n,YD,YC,YB,YA⟩
   ·rcases ubS h.q.hp (by decide) (0) with P|P
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
     ·linarith only[A,F,E,h.q.hs,J,G,d,K,O,B,C,U,Q,m]
     ·linarith only[A,F,E,M,J,G,D,d,S,K,O,B,C,U,m]
    ·linarith only[A,F,h.q.he.2,E,h.b0,h.so,J,D,j,S,K,B,C,U,Q,P]
   ·linarith only[A,F,E,J,G,V,S,s,K,g,B,C,U,Q,n]
  ·rcases h.noGPay with Q|⟨Q,n⟩|Q
   ·linarith only[A,h.q.he.1,M,h.q.hv.2,h.b0,h.so,az,hz.hw,B,Q]
   ·linarith only[A,F,I,E,N,J,D,V,o,S,K,O,B,C,Q]
   ·rcases h.ucJ with ⟨P,R⟩|⟨P,R⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩|⟨P,R,f,W⟩
    ·linarith only[A,F,I,E,N,J,D,V,o,S,K,O,B,C,P]
    ·linarith only[A,F,I,h.q.he.2,E,J,D,V,j,S,s,K,B,C,R]
    ·linarith only[A,F,I,E,M,N,J,D,V,j,S,K,O,B,C]
    ·linarith only[A,F,I,E,M,N,J,D,V,j,S,K,O,B,C]
    ·linarith only[A,F,I,E,M,N,J,D,V,j,S,K,O,B,C]
    ·linarith only[A,F,I,E,M,N,J,D,V,j,S,K,O,B,C]
    ·linarith only[A,F,I,E,M,N,J,D,V,j,S,K,O,B,C]
  ·linarith only[A,F,I,E,N,J,G,D,V,o,S,K,O,B,C]
  ·linarith only[A,F,I,E,N,J,G,D,V,o,S,K,O,B,C]
  ·linarith only[A,F,I,E,J,G,D,j,uk,S,s,g,x,B,C]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩
  ·rcases hf with J|J
   ·linarith only[A,E,D,h.b0,h.so,R,h.pay.pole.1,F,U,Q,V,K,N,P,M,C,J]
   ·linarith only[A,E,h.q.he.1,D,h.q.ha,h.b0,h.so,R,O,W,K,N,P,M,B,C,J]
  ·linarith only[A,E,h.q.he.1,D,h.b0,h.so,R,F,S,O,K,N,P,M,gr,B,C]
  ·linarith only[A,E,D,h.b0,R,F,S,O,K,N,P,M,ef,gr,her,B,I]
  ·linarith only[A,E,h.q.he.2,D,R,F,O,Q,K,N,M,hw,gr,her,B,I]
  ·linarith only[A,E,h.q.he.2,D,R,F,O,Q,K,N,M,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,W,P⟩|⟨C,I,W,P⟩|⟨C,I,W⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with E|E
    ·linarith only[A,J,B,D,o,O,K,N,f,j,R,V,U,hk,C,I,lh,E]
    ·linarith only[A,J,B,D,O,K,N,Q,f,m,R,V,U,hk,C,I,lh,E]
   ·rcases nu with E|E
    ·linarith only[A,J,B,D,o,O,K,N,f,j,R,V,U,hk,C,I,P,E]
    ·linarith only[A,J,B,D,O,K,N,Q,f,m,R,V,U,hk,C,I,P,E]
   ·rcases nu with E|E
    ·linarith only[A,J,B,D,o,O,K,N,f,j,R,V,U,hk,C,I,P,E]
    ·linarith only[A,J,B,D,O,K,N,Q,f,m,R,V,U,hk,C,I,P,E]
   ·have lz:=(logs rfl F).2 C
    linarith only[A,J,B,D,h.q.hs,O,K,N,S,Q,n,R,hk,rv,F,W,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,B,D,o,O,K,N,S,j,x,n,R,s,hs,lmu,F,y,C]
   ·linarith only[A,D,h.q.hs,O,K,N,S,Q,n,R,s,U,hk,rv,lmu,F,y,C]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,P,I,s⟩|⟨C,P,I⟩|⟨C,P,I⟩|⟨C,P⟩|⟨C,P,I,s⟩|⟨C,P,I⟩|⟨C,P,I,_⟩|⟨C,P⟩
   ·have lz:=(logs rfl D).1 P
    linarith only[A,J,h.q.hv.2,O,j,f,d,hw,B,C]
   ·linarith only[A,J,h.q.hv.2,O,j,f,d,hw,B,C]
   ·have lz:=(logs rfl D).1 P
    linarith only[A,E,J,O,j,f,N,W,m,V,d,o,hw,B,C,I,lz]
   ·linarith only[A,E,R,F,M,O,j,f,N,W,m,V,d,o,B,C,P]
   ·have lz:=(logs rfl D).1 P
    rcases ubS h.q.hp (by decide) (51) with K|K
    ·linarith only[A,E,J,O,j,f,N,W,m,V,d,o,B,C,s,lz,K]
    ·linarith only[A,E,F,M,j,f,N,W,m,V,o,B,D,C,s,lz,K]
   ·rcases ubS h.q.hp (by decide) (44) with K|K
    ·linarith only[A,E,R,J,O,j,f,N,h.pay.pole.1,m,V,d,o,B,C,I,K]
    ·rcases step53 k (83) with S|S
     ·linarith only[A,E,R,J,j,f,N,W,m,V,o,B,D,C,I,K,S]
     ·rcases h.vCases with l|⟨l,YC,YH,YG,YF,YB⟩
      ·linarith only[A,E,R,F,M,N,W,m,V,B,D,C,I,K,S,l]
      ·linarith only[A,E,R,M,N,h.pay.pole.1,V,o,B,D,C,I,K,l,YC,YB]
   ·have lz:=(logs rfl D).1 P
    rcases h.ubv high with ⟨K,U⟩|⟨K,U,g,YA⟩|⟨K,U,g,YA⟩|⟨K,U,g,YA,YE⟩|⟨K,U,g,YA,YE⟩
    ·linarith only[A,E,F,M,N,m,V,o,B,Q,x,D,C,I,lz,K]
    ·rcases ubS h.q.hp (by decide) (42) with S|S
     ·linarith only[A,E,h.q.he.2,J,O,N,W,V,d,Q,x,C,I,lz,K,S]
     ·linarith only[A,E,M,N,W,V,o,B,D,C,I,lz,K,U,g,S]
    ·linarith only[A,E,M,N,un,W,m,V,B,Q,x,D,C,I,lz,U]
    ·rcases h.vCases with S|⟨S,YD,YL,YK,YJ,YI⟩
     ·linarith only[A,E,F,N,W,V,o,B,x,D,C,I,lz,K,U,S]
     ·linarith only[A,o,Q,U,S,YD]
    ·rcases ubS h.q.hp (by decide) (43) with S|S
     ·linarith only[A,E,J,N,W,V,d,o,B,x,C,I,lz,K,U,S]
     ·linarith only[A,E,F,M,N,W,V,o,B,high.w5,D,C,I,lz,K,S]
   ·rcases se D C with ⟨K,U⟩|K
    ·simp only at U
     linarith only[A,E,R,F,M,J,O,N,W,m,V,Q,x,D,C,U]
    ·linarith only[A,E,R,F,M,J,O,N,W,m,V,Q,x,D,P,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,R,F,M,O,j,f,N,W,m,V,B,Q,x,D,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,R,F,M,O,j,f,N,W,m,V,cm,B,Q,x,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,R,F,M,O,j,f,N,W,m,V,B,Q,x,D,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6105 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6105 z:=by
 have h:=pay ⟨752551461,752551461,-837010705,271642304,404699505,-609589581,-40185355,-16688020,261748656,1030830192,0,198945066,-356318951,4000000002,54385073,0,3348778⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z906k0⟩
 dsimp only [F6105,holds,coords,R6105,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1167k0:JRulesB72 .z .psi 512 ⟨161848465,159375500,-249999980,54554393,70445722,-124999975,-5380437,0,49879341,295086967,0,32532612,-67817815,317703,10225544,809784,448369⟩ 0 0:=by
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
  rcases cost with ⟨B,E,V,U⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩
  ·rcases uqn (mix) B (by decide) with ⟨m,f,d,YB⟩|⟨m,f,d,YB,YG⟩
   ·rcases h.vCases with P|⟨P,YA,YF,YE,YD,YC⟩
    ·rcases h.ucJ with ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩
     ·linarith only[A,D,C,I,K,re,uk,Q,N,B,E,V,U,P,M]
     ·linarith only[A,D,C,h.q.hs,I,K,re,n,N,B,E,V,U,P,M]
     ·linarith only[A,D,s,C,I,K,n,N,B,E,V,U,P,M,O,S]
     ·linarith only[A,D,s,C,I,K,n,N,B,E,V,U,P,M,O,S]
     ·linarith only[A,D,s,C,I,K,n,N,B,E,V,U,P,M,O,S]
     ·linarith only[A,D,s,C,I,K,n,N,B,E,V,U,P,M,O,S]
     ·linarith only[A,D,s,C,I,K,n,N,B,E,V,U,P,M,O,S]
    ·linarith only[A,D,C,I,K,R,x,ez,Q,l,B,E,V,U,P]
   ·linarith only[A,D,C,I,R,x,ue,Q,N,l,B,E,V,U,YB]
  ·rcases uhz (mix) B (by decide) with ⟨m,f⟩|⟨m,f,d⟩
   ·rcases h.noGPay with P|⟨P,YA⟩|P
    ·linarith only[A,F,h.q.hv.1,o,h.b0,h.so,az,hz.hw,B,P]
    ·linarith only[A,D,G,J,F,C,W,I,K,x,Q,N,B,E,P]
    ·linarith only[A,D,G,J,F,C,W,I,K,R,x,Q,N,B,E]
   ·linarith only[A,D,G,J,F,C,W,I,R,x,Q,N,B,E,f]
  ·obtain ⟨m,f⟩:=ugc (mix) B (by decide)
   rcases h.noGPay with P|⟨P,YA⟩|P
   ·linarith only[A,F,h.q.hv.1,o,h.b0,h.so,az,hz.hw,B,P]
   ·linarith only[A,D,G,J,F,C,W,I,K,x,Q,N,B,E,P]
   ·rcases h.ucJ with ⟨M,O⟩|⟨M,O⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩|⟨M,O,S,j⟩
    ·linarith only[A,D,G,J,F,C,W,I,K,x,Q,N,B,E,M]
    ·linarith only[A,D,G,J,C,I,K,h.limit,x,n,uv,ez,Q,B,E,O]
    ·linarith only[A,D,G,J,F,C,W,I,K,x,n,Q,N,B,E]
    ·linarith only[A,D,G,J,F,C,W,I,K,x,n,Q,N,B,E]
    ·linarith only[A,D,G,J,F,C,W,I,K,x,n,Q,N,B,E]
    ·linarith only[A,D,G,J,F,C,I,K,x,n,ue,Q,N,B,E]
    ·linarith only[A,D,G,J,F,C,I,K,x,n,ue,Q,N,B,E]
  ·obtain ⟨m,f⟩:=ugT (mix) B (by decide)
   linarith only[A,D,G,J,F,C,W,I,K,R,x,Q,N,B,E]
  ·rcases uqo (mix) B (by decide) with ⟨m,f,d⟩|⟨m,f,d⟩|⟨m,f⟩
   ·linarith only[A,D,G,C,o,I,K,n,uv,ez,l,g,B,E,f]
   ·linarith only[A,D,G,J,C,o,I,n,uv,ez,l,g,B,E,f]
   ·linarith only[A,D,G,J,C,o,I,K,n,uv,ez,l,g,E,m]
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
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,K⟩|⟨B,C,K⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨F,J⟩|⟨F,J,U⟩
   ·rcases hf with Q|Q
    ·linarith only[A,I,E,h.q.he.2,D,h.q.hK,h.bi,h.so,O,P,S,N,R,M,C,Q]
    ·linarith only[A,I,E,W,D,h.b0,h.so,O,h.pay.pole.1,f,j,N,R,M,B,C,Q]
   ·linarith only[A,I,E,W,D,h.b0,h.so,O,P,S,N,R,M,gr,C,F]
  ·obtain ⟨F,J,U⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,I,E,W,D,h.b0,h.so,O,V,P,N,R,M,gr,B,C]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨F,J,U⟩|⟨F,J⟩
   ·linarith only[A,E,D,h.b0,O,V,P,N,R,M,ef,gr,her,B,K,J]
   ·linarith only[A,I,E,D,h.bi,O,h.pay.pole.1,P,S,N,M,hw,gr,her,K,F]
  ·obtain ⟨F,J⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,I,E,D,h.q.hv.2,h.bi,O,P,S,N,M,hw,gr,her,B,K]
  ·obtain ⟨F,J⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,I,E,D,h.q.hv.2,h.bi,O,P,S,N,M,hw,gr,her,B,C]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with F|F
    ·linarith only[A,I,B,D,O,N,J,C,S,U,P,K,hs,hX,wx0,wx1,lh,F]
    ·linarith only[A,I,B,D,O,N,J,W,V,P,K,hk,hX,wx0,wx1,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,I,B,D,O,N,J,C,S,U,P,K,hs,wx0,wx1,wx2,wx3,F]
    ·linarith only[A,I,B,D,O,N,J,W,V,P,K,hk,wx0,wx1,wx2,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,I,B,D,O,N,J,C,S,U,P,K,hs,wx0,wx1,wx2,wx3,F]
    ·linarith only[A,I,B,D,O,N,J,W,V,P,K,hk,wx0,wx1,wx2,wx3,F]
   ·have lz:=(logs rfl E).2 wx0
    linarith only[A,I,B,D,O,N,J,C,f,K,hk,rv,E,wx1,wx2,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[A,B,D,h.bi,J,C,S,U,j,K,hk,hs,rv,lmu,xmu,E,y71,Q]
   ·linarith only[A,B,D,O,N,J,C,f,j,K,hk,rv,lmu,xmu,E,y71,Q]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,x⟩|⟨D,x⟩|⟨D,x⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,K,P,s⟩|⟨C,K,P⟩|⟨C,K,P⟩|⟨C,K⟩|⟨C,K,P,s⟩|⟨C,K,P⟩|⟨C,K,P,_⟩|⟨C,K⟩
   ·have lz:=(logs rfl D).1 K
    obtain ⟨n,m,g,YE⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,V,h.q.hv.2,h.q.ha,U,YA,hg,hw,B,C]
   ·obtain ⟨n,m,g⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,V,h.q.hv.2,h.q.ha,U,YA,hg,hw,B,C]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨n,m,g⟩:=uqj (extra) C (by decide)
    linarith only[A,I,N,V,U,YA,Q,f,o,hg,W,hw,B,la,C,P,lz]
   ·obtain ⟨n,m⟩:=uqk (extra) C (by decide)
    linarith only[A,I,M,N,E,J,U,Q,F,f,o,hg,W,B,la,C,K]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨n,m,g,YE⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (204) with S|S
    ·linarith only[A,I,V,U,Q,F,un,o,hg,W,B,la,C,P,s,lz,S]
    ·rcases step53 k (307) with O|O
     ·linarith only[A,I,V,U,YA,Q,f,o,W,B,D,C,P,s,lz,S,O]
     ·linarith only[A,I,J,U,YA,Q,f,o,W,B,D,C,P,s,lz,S,O]
   ·obtain ⟨n,m,g⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with O|O
     ·linarith only[A,V,h.q.ha,U,YA,hg,W,B,C,S,O]
     ·linarith only[A,I,M,U,YA,Q,F,un,o,hg,B,la,C,K,P,S,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,I,M,E,J,YB,Q,f,o,ay,W,B,D,C,K,P,S,O]
     ·linarith only[A,I,M,E,J,U,YA,Q,f,o,W,B,D,C,K,P,S]
   ·have lz:=(logs rfl D).1 K
    obtain ⟨n,m,g,_⟩:=uiO (extra) C (by decide)
    linarith only[A,I,N,E,J,YB,Q,F,f,o,W,B,R,D,C,P,lz]
   ·obtain ⟨n,m⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨S,d⟩|S
    ·simp only at d
     rcases h.ubv high with ⟨O,j⟩|⟨O,j,l,YC⟩|⟨O,j,l,YC⟩|⟨O,j,l,YC,YD⟩|⟨O,j,l,YC,YD⟩
     ·linarith only[A,I,M,N,E,J,YB,Q,o,W,B,R,lm,D,C,d,O]
     ·linarith only[A,I,M,N,E,J,YB,Q,f,yn,ya,W,B,R,D,C,d,O]
     ·linarith only[A,I,M,N,J,YB,Q,f,W,B,R,D,C,d,O,j,l]
     ·linarith only[A,I,M,N,E,J,YB,Q,f,W,B,lm,D,C,d,O,j]
     ·linarith only[A,I,M,N,E,J,YB,Q,f,W,B,lm,D,C,d,O,j]
    ·linarith only[A,I,M,N,E,J,YB,Q,F,f,o,W,B,R,D,K,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,N,E,J,U,Q,F,f,o,W,B,R,la,D,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,N,E,J,U,Q,F,f,o,cm,W,B,R,la,D,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,N,E,J,U,Q,F,f,o,W,B,R,la,D,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6115 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6115 z:=by
 have h:=pay ⟨161848465,159375500,-249999980,54554393,70445722,-124999975,-5380437,0,49879341,295086967,0,32532612,-67817815,317703,10225544,809784,448369⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1167k0⟩
 dsimp only [F6115,holds,coords,R6115,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76t363k0:uAos .skip 512 ⟨25977126,25881213,-32565626,8274195,17578653,-25852708,-6764305,0,4000000010,76499571,632679,954799,-9016594,2655813,1258251,0,0⟩ 0 1327904:=by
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
  rcases cost with ⟨A,F,x,s⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩|⟨A,F⟩
  ·have O:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.ucJ with ⟨D,J⟩|⟨D,J⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩|⟨D,J,N,P⟩
   ·linarith only[C,M,K,E,B,l,ue,R,I,f,A,F,O,D]
   ·rcases ubS h.q.hp (by decide) (0) with W|W
    ·linarith only[C,M,h.q.hs,K,E,B,re,S,R,I,A,F,O,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
     ·linarith only[C,M,K,E,B,S,Q,I,f,A,F,O,D,W]
     ·linarith only[C,M,K,E,B,S,Q,I,f,A,F,O,D,W]
   ·linarith only[C,d,M,K,E,B,S,Q,I,A,F,O,D,J,N]
   ·linarith only[C,d,M,K,E,B,S,Q,I,A,F,O,D,J,N]
   ·linarith only[C,d,M,K,E,B,S,Q,I,A,F,O,D,J,N]
   ·linarith only[C,G,K,E,B,S,Q,I,A,F,O,D,J,N,P]
   ·linarith only[C,G,h.so,E,B,S,Q,I,A,F,O,D,J,N,P]
  ·have O:-1024≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.cash67 with D|⟨D,J⟩
   ·linarith only[C,V,U,G,K,E,h.pay.floor,S,j,Q,I,az,A,O,D]
   ·linarith only[C,V,U,G,h.q.hv.2,h.q.hr,K,E,h.pay.floor,m,R,I,A,O,J]
  ·have O:-1024≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,V,U,G,h.q.hr,K,E,h.pay.floor,m,j,Q,R,I,A,O]
  ·have O:-1024≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[C,V,U,G,h.q.hr,K,E,h.pay.floor,m,j,Q,R,I,A,O]
  ·have O:-1024≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (63) with D|D
   ·linarith only[G,Q,n,A,D]
   ·linarith only[C,V,M,K,E,B,S,g,uk,Q,f,A,O,D]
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
  have I:-1024≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,N⟩|⟨A,C,N⟩|⟨A,C⟩
  ·linarith only[E,B,D,h.b0,h.so,h.cz,P,J,O,M,F,K,gr,A,I]
  ·linarith only[E,B,D,h.b0,h.so,h.cz,P,J,O,M,F,K,gr,A,I]
  ·linarith only[E,B,D,h.bi,h.cz,P,J,O,M,F,K,hw,gr,A,I]
  ·linarith only[E,B,D,h.bi,h.cz,h.pay.floor,J,O,Q,M,F,K,hw,gr,A,I]
  ·linarith only[E,B,D,h.bi,h.cz,h.pay.floor,R,J,Q,M,F,K,hw,gr,A,I]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step R with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 I
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨E,K⟩,N⟩|⟨⟨E,K,U,n⟩,N⟩|⟨⟨E,K,U,n⟩,N⟩|⟨⟨E,K,U⟩,N⟩
   ·rcases nu with F|F
    ·linarith only[J,B,O,x,Q,P,A,C,V,W,R,hk,hs,hL,E,N,F]
    ·linarith only[J,B,Q,P,A,m,j,f,R,S,hk,hs,hL,E,N,F]
   ·rcases nu with F|F
    ·linarith only[J,B,O,x,Q,P,A,C,V,W,R,hk,hs,E,K,N,F]
    ·linarith only[J,B,Q,P,A,m,j,f,R,S,hk,hs,E,K,N,F]
   ·rcases nu with F|F
    ·linarith only[J,B,O,x,Q,P,A,C,V,W,R,hk,hs,E,K,N,F]
    ·linarith only[J,B,Q,P,A,m,j,f,R,S,hk,hs,E,K,N,F]
   ·linarith only[J,B,O,h.q.hs,Q,P,A,C,o,S,hs,rv,I,E,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=rest3 (by omega)
   norm_num[urn,urj] at N
   rcases nu with E|E
   ·linarith only[B,O,h.q.hs,Q,P,A,C,V,W,s,hk,hs,rv,lmu,I,N,E]
   ·linarith only[B,O,Q,P,A,C,d,o,s,S,hs,rv,lmu,I,N,E]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm F
   simp only[Main,urn,urj] at jm
   rcases one with ⟨C,R,o,YD⟩|⟨C,R,o⟩|⟨C,R,o⟩|⟨C,R⟩|⟨C,R,o,YD⟩|⟨C,R,o⟩|⟨C,R,o,_⟩|⟨C,R⟩
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    linarith only[E,h.q.hv.2,h.q.ha,m,n,hg,hw,B,C]
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    linarith only[E,h.q.hv.2,h.q.ha,m,n,hg,hw,B,C]
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    linarith only[D,E,m,n,M,J,O,d,yn,ya,hg,j,hw,B,C,R,V]
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    linarith only[D,I,A,N,E,m,n,M,J,O,d,yn,ya,hg,B,C,V]
   ·have V:-512≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (204) with U|U
    ·linarith only[D,E,m,n,M,J,O,d,yn,ya,hg,j,B,C,R,V,U]
    ·linarith only[D,A,N,m,n,M,J,s,d,j,B,F,C,R,V,U]
   ·have V:512≤yJ:=by clear * - jm C;omega
    rcases ubS h.q.hp (by decide) (179) with U|U
    ·rcases step53 i (0) with K|K
     ·linarith only[D,I,E,m,M,J,O,un,d,hg,B,la,C,V,U,K]
     ·linarith only[D,I,E,m,n,M,J,O,d,yn,ya,hg,j,B,C,V,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[D,I,A,N,W,M,J,s,d,ay,j,B,F,C,V,U,K]
     ·rcases step53 k (333) with YB|YB
      ·linarith only[D,I,E,m,n,M,J,um,s,j,F,C,V,U,YB]
      ·linarith only[D,I,A,N,W,M,J,s,d,ya,hg,j,B,C,V,K,YB]
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    rcases h.cash67 with U|⟨U,YA⟩
    ·rcases h.ubv high with ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩
     ·linarith only[U,K]
     ·linarith only[D,A,N,E,W,M,s,B,Q,F,C,R,V,U,P,S]
     ·linarith only[D,N,W,M,s,j,Q,YC,x,F,C,R,V,U,P,S]
     ·linarith only[D,A,E,W,M,s,j,B,x,F,C,R,V,U,P,S]
     ·linarith only[D,A,E,W,M,s,j,B,x,F,C,R,V,U,P,S]
    ·rcases ubS h.q.hp (by decide) (171) with K|K
     ·linarith only[D,A,N,W,M,h.pay.floor,d,j,B,Q,x,F,C,R,V,YA]
     ·linarith only[D,A,N,W,M,h.pay.floor,uv,j,B,YC,F,C,R,V,YA,K]
   ·have V:-1024≤yJ:=by clear * - jm C;omega
    rcases se F C with ⟨U,YA⟩|U
    ·simp only at YA
     rcases h.ubv high with ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩
     ·linarith only[D,I,A,N,W,M,h.pay.floor,d,j,B,Q,x,F,C,V,P]
     ·linarith only[D,I,A,N,E,W,M,s,B,Q,F,C,V,K,P,S]
     ·linarith only[D,I,N,W,M,s,j,Q,YC,x,F,C,V,K,P,S]
     ·linarith only[D,I,A,E,W,M,s,j,B,x,F,C,V,K,P,S]
     ·linarith only[D,I,A,E,W,M,s,j,B,x,F,C,V,K,P,S]
    ·rcases h.ubv high with ⟨K,P⟩|⟨K,P,f,S⟩|⟨K,P,f,S⟩|⟨K,P,f,S,l⟩|⟨K,P,f,S,l⟩
     ·linarith only[D,I,A,N,W,M,h.pay.floor,d,j,B,Q,x,F,U,V,P]
     ·linarith only[D,I,A,N,W,M,s,yn,ya,B,Q,F,U,V,K,P,S]
     ·linarith only[D,I,N,W,M,s,j,Q,YC,x,F,U,V,K,P,S]
     ·linarith only[D,I,A,E,W,M,s,j,B,x,F,U,V,K,P,S]
     ·linarith only[D,I,A,E,W,M,s,j,B,x,F,U,V,K,P,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   linarith only[I,A,N,m,n,M,J,O,un,d,yn,ya,Q,x,F,g,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   linarith only[I,A,N,m,n,M,J,O,un,d,yn,ya,cm,Q,x,F,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have V:=jr (by omega)
   norm_num[urn,urj] at V
   linarith only[I,A,N,E,m,n,M,J,O,un,d,cm,Q,x,g,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6122 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 512 d C E → 0≤T0 512 z d+C*z.mix+E*J):F6122 z:=by
 have h:=pay ⟨25977126,25881213,-32565626,8274195,17578653,-25852708,-6764305,0,4000000010,76499571,632679,954799,-9016594,2655813,1258251,0,0⟩ (0) (1327904) ⟨by decide,by decide,by decide,jet76t363k0⟩
 dsimp only [F6122,holds,coords,R6122,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1327904:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem variation76x639k2:EvenRules53 512 ⟨5882098,5882098,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,O,J,N,M,j,E,I,P,K,L,f,V,R⟩:=h.basics
  have F:=h.q.hv.1
  have G:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,C,D,S,B,W,m⟩:=h.noG hz
  rcases cost with A|A|A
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
  have hw:r+1≤w:=high.hw
  obtain ⟨C,la,lb⟩:=h.peak high.toHigh53
  linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,F,A,B,E,D,high.eq,C]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6134 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6134 z:=by
 have h:=pay ⟨5882098,5882098,20,45,70,25,-2,0,10,10,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,variation76x639k2⟩⟩
 dsimp only [F6134,holds,coords,R6134,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1029k0:MixRules62 .aux 256 ⟨213094242,141389797,-238109886,24425162,199760872,29189594,-97833106,-45417759,14709665,134541392,0,121246449,-23127202,849101,5826185,0,0⟩ 0:=by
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
  rcases cost with ⟨F,M,YB,YA⟩|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·rcases uqn (mix) F (by decide) with ⟨S,R,s,g⟩|⟨S,R,s,g,YD⟩
   ·rcases ubS h.q.hp (by decide) (0) with Q|Q
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[E,h.q.hi,I,J,j,K,C,m,f,O,M,Q,N]
     ·rcases step53 k (-1) with d|d
      ·linarith only[E,P,B,I,j,K,D,m,W,U,O,M,Q,d]
      ·linarith only[E,J,K,C,D,m,U,f,O,F,M,Q,N,d]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with N|N
     ·linarith only[E,A,h.q.hi,J,j,K,C,W,O,l,M,Q,N]
     ·linarith only[E,A,h.q.hi,B,J,j,K,C,D,uv,U,F,M,N]
   ·linarith only[E,A,h.q.hi,I,J,j,C,D,m,U,f,F,M,g]
  ·rcases uhz (mix) F (by decide) with ⟨S,R⟩|⟨S,R,s⟩
   ·rcases h.noGPay with Q|⟨Q,YC⟩|Q
    ·linarith only[A,P,B,h.b0,j,az,hz.hw,F,Q]
    ·linarith only[E,G,A,B,I,J,K,D,U,f,O,hz.hw,F,Q]
    ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩
     ·linarith only[E,G,A,B,I,J,K,D,U,f,O,hz.hw,F,N]
     ·linarith only[E,G,A,B,J,K,D,m,W,uv,U,f,F,V]
     ·linarith only[E,G,A,P,B,I,J,K,D,m,W,U,O,F]
     ·linarith only[E,G,A,P,B,I,J,K,D,m,W,U,O,F]
     ·linarith only[E,G,A,P,B,I,J,K,D,m,W,U,O,F]
     ·linarith only[E,G,A,P,B,I,J,K,D,m,W,U,O,F]
     ·linarith only[E,G,A,P,B,I,J,K,D,m,W,U,O,F]
   ·linarith only[E,G,A,B,I,J,C,D,W,U,O,hz.hw,F,R]
  ·obtain ⟨S,R⟩:=ugc (mix) F (by decide)
   linarith only[E,G,A,B,I,J,K,C,D,W,U,O,hz.hw,F]
  ·obtain ⟨S,R⟩:=ugT (mix) F (by decide)
   linarith only[E,G,A,B,I,J,K,C,D,W,U,O,hz.hw,F]
  ·rcases uqo (mix) F (by decide) with ⟨S,R,s⟩|⟨S,R,s⟩|⟨S,R⟩
   ·linarith only[E,G,A,B,J,j,K,C,D,W,U,l,x,F]
   ·linarith only[E,G,A,B,J,j,C,D,W,U,l,x,F,R]
   ·linarith only[E,G,A,B,J,j,K,C,D,W,U,l,x,S]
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
  rcases cost with ⟨B,K⟩|⟨B,K⟩|⟨B,K,W⟩|⟨B,K,W⟩|⟨B,K⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨D,I⟩|⟨D,I,V⟩
   ·rcases hf with S|S
    ·linarith only[F,J,h.b0,P,h.so,O,A,C,Q,M,N,U,R,B,S]
    ·linarith only[F,J,E,h.q.hv.1,h.q.ha,P,h.so,O,A,j,M,N,U,B,S]
   ·linarith only[F,J,E,P,h.so,O,A,C,Q,M,N,U,R,gr,B]
  ·obtain ⟨D,I,V⟩:=uet (ucN mix hp) B (by decide)
   linarith only[F,J,E,P,h.so,O,A,C,Q,M,N,U,R,gr,B]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨D,I,V⟩|⟨D,I⟩
   ·linarith only[J,E,P,O,A,C,Q,M,N,U,R,ef,gr,D,I]
   ·linarith only[F,f,E,P,O,A,C,Q,M,N,R,hw,gr,her,D]
  ·obtain ⟨D,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[F,f,E,P,O,A,C,Q,M,N,R,hw,gr,her,B]
  ·obtain ⟨D,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[F,f,E,P,O,A,C,Q,M,N,R,hw,gr,her,B]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=j;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·rcases ubS h.q.hp (by decide) (134) with Q|Q
     ·linarith only[D,n,h.q.ha,U,J,A,f,N,P,O,hk,hs,hL,wx0,C,Q]
     ·linarith only[D,B,F,K,U,J,A,V,N,P,O,hs,hL,wx0,C,Q]
    ·linarith only[D,B,F,K,U,J,A,I,V,N,P,O,hs,hL,wx0,C]
   ·rcases nu with C|C
    ·linarith only[D,B,n,h.q.ha,K,U,J,A,f,N,P,O,hs,wx0,wx1,C]
    ·linarith only[D,B,F,K,U,J,A,I,V,N,P,O,hs,wx0,wx1,C]
   ·rcases nu with C|C
    ·linarith only[D,B,n,h.q.ha,K,U,J,A,f,N,P,O,hs,wx0,wx1,C]
    ·linarith only[D,B,F,K,U,J,A,I,V,N,P,O,hs,wx0,wx1,C]
   ·linarith only[D,B,F,j,h.q.hs,K,J,A,I,W,N,O,hs,E,wx0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[B,F,j,h.q.hs,K,J,A,I,W,N,m,O,hs,lmu,E,S]
   ·linarith only[B,F,j,h.q.hs,K,J,A,I,W,N,m,O,hs,lmu,E,S]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,F,m,YG⟩|⟨B,F,m⟩|⟨B,F,m⟩|⟨B,F⟩|⟨B,F,m,YG⟩|⟨B,F,m⟩|⟨B,F,m,_⟩|⟨B,F⟩
   ·obtain ⟨o,n,d,YJ⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[K,h.q.hv.2,YB,f,W,x,hw,A,B]
   ·obtain ⟨o,n,d⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[K,h.q.hv.2,YB,f,W,x,hw,A,B]
   ·obtain ⟨o,n,d⟩:=uqj (extra) B (by decide)
    linarith only[E,K,f,W,J,C,j,S,x,U,hw,A,la,B,F]
   ·obtain ⟨o,n⟩:=uqk (extra) B (by decide)
    linarith only[E,M,D,K,f,W,J,C,j,S,x,U,A,la,B]
   ·obtain ⟨o,n,d,YJ⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (102) with O|O
    ·linarith only[E,K,YB,f,J,C,j,S,x,U,A,la,B,F,O]
    ·linarith only[E,D,f,P,W,J,C,j,S,x,U,A,B,F,O]
   ·obtain ⟨o,n,d⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (89) with O|O
    ·linarith only[E,M,K,YB,f,J,C,j,S,x,U,A,la,B,O]
    ·rcases h.ueM high with ⟨Q,YD⟩|Q|⟨Q,YD,YF,YH⟩|⟨Q,YD,YF,YH⟩
     ·linarith only[E,M,D,f,P,W,J,av,S,x,U,A,B,O,Q]
     ·linarith only[E,M,D,f,P,J,C,j,S,U,A,I,B,O,Q]
     ·rcases ubS h.q.hp (by decide) (90) with YC|YC
      ·linarith only[E,M,K,f,W,J,l,j,S,x,U,A,B,YD,YC]
      ·linarith only[E,M,D,f,P,W,J,l,j,S,x,U,A,B,YC]
     ·linarith only[E,M,h.q.he.2,K,f,P,W,J,l,j,S,x,A,B,YF]
   ·obtain ⟨o,n,d,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨O,V⟩|⟨O,V,YA,YE⟩|⟨O,V,YA,YE⟩|⟨O,V,YA,YE,YI⟩|⟨O,V,YA,YE,YI⟩
    ·linarith only[E,D,N,P,J,av,S,U,A,R,g,I,B,F,O]
    ·rcases ubS h.q.hp (by decide) (85) with Q|Q
     ·linarith only[E,K,YB,P,J,l,j,S,x,U,R,g,B,F,Q]
     ·linarith only[E,N,P,J,l,j,S,U,A,I,B,F,V,YA,Q]
    ·linarith only[E,N,P,J,l,j,S,U,R,high.w5,g,I,B,F,V]
    ·rcases ubS h.q.hp (by decide) (86) with Q|Q
     ·linarith only[E,D,N,P,J,l,j,S,U,A,g,I,B,F,V]
     ·linarith only[E,D,N,P,J,l,j,S,U,A,high.w5,I,B,F,Q]
    ·linarith only[E,D,N,P,J,l,j,S,U,A,g,I,B,F,V]
   ·obtain ⟨o,n⟩:=ued (extra) B (by decide)
    rcases se I B with ⟨O,V⟩|O
    ·simp only at V
     linarith only[E,M,D,N,P,J,C,j,S,U,A,R,g,I,B]
    ·linarith only[E,M,D,N,P,J,C,j,S,U,A,R,g,I,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[M,D,N,P,W,J,C,j,S,U,A,R,g,I,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[M,D,N,P,W,J,C,j,S,cm,U,A,R,g,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[M,D,N,P,W,J,C,av,S,cm,U,A,g,la,s]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6137 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F6137 z:=by
 have h:=pay ⟨213094242,141389797,-238109886,24425162,199760872,29189594,-97833106,-45417759,14709665,134541392,0,121246449,-23127202,849101,5826185,0,0⟩ (0) ⟨by decide,by decide,by decide,cast76xa1029k0⟩
 dsimp only [F6137,holds,coords,R6137,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb63k3:EvenRules53 512 ⟨73987,73987,-2362986,-865039,2046657,-1181478,-938573,0,4202012,186164770,182962,276311,7301,0,0,0,0⟩:=by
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
  rcases cost with E|E|E
  ·rcases h.vCases with C|⟨C,x,s,o,n,m⟩
   ·rcases ubS h.q.hp (by decide) (1) with K|K
    ·rcases h.neg hz with J|⟨J,j⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
      ·linarith only[B,h.q.hs,A,F,Q,P,D,G,E,C]
      ·linarith only[B,h.q.he.2,A,h.limit,L,R,M,D,G,E,C,I]
     ·linarith only[B,h.q.hr,A,F,Q,P,D,E,C,J]
    ·linarith only[B,h.q.he.2,h.q.hi,h.b0,h.so,A,O,L,E,C,K]
   ·linarith only[B,h.q.hi,h.b0,h.so,A,F,U,M,D,E,C]
  ·linarith only[B,h.q.he.1,h.q.hv.1,h.q.hv.2,h.pay.floor,O,V,D,G,f,E]
  ·linarith only[B,h.q.hi,h.q.hv.2,A,L,S,M,W,N,E]
 ·intro k r e w a H G c b v i p T u h lev hb0 B A hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,P,Q,D,O,I,R,E,S,M,N,W,V,F⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with C|⟨C,L,K,j,f,J⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.pay.pos,h.pay.floor,D,I,E,F,B,A,hw]
  ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.pay.floor,B,A,hw,C,L,K,J]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨V,la,lb⟩:=h.peak high.toHigh53
  rcases h.cash67 with O|⟨O,m⟩
  ·rcases h.vCases with I|⟨I,U,g,d,x,S⟩
   ·rcases ubV hb0 (by decide) (2) with B|B
    ·rcases ubS h.q.hp (by decide) (204) with F|F
     ·linarith only[E,h.b0,h.so,D,R,n,o,L,N,M,A,O,B,F]
     ·linarith only[C,P,h.b0,h.so,D,R,L,N,O,I,B,F]
    ·rcases h.ubv high.toHigh53 with ⟨F,J⟩|⟨F,J,Q,K⟩|⟨F,J,Q,K⟩|⟨F,J,Q,K,f⟩|⟨F,J,Q,K,f⟩
     ·linarith only[O,F]
     ·linarith only[C,E,R,L,N,M,A,high.w2,O,B,J,K]
     ·linarith only[P,h.pay.floor,R,L,N,A,high.w5,O,I,B,J,K]
     ·linarith only[C,E,D,R,L,M,A,V,O,B,J,K]
     ·linarith only[C,E,D,R,L,M,A,V,O,B,J,K]
   ·rcases ubV hb0 (by decide) (2) with B|B
    ·linarith only[P,h.b0,h.so,D,h.pay.pole.1,L,N,M,A,I,U,S,B]
    ·linarith only[P,h.pay.pole.1,h.pay.floor,L,N,M,A,high.w2,I,U,S,B]
  ·rcases ubV hb0 (by decide) (2) with I|I
   ·linarith only[C,P,h.b0,h.so,D,s,W,L,N,M,A,O,I]
   ·rcases ubV hb0 (by decide) (3) with B|B
    ·linarith only[C,E,h.pay.floor,j,W,L,N,M,A,V,m,I]
    ·linarith only[C,E,h.pay.floor,j,W,L,N,M,A,V,m,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6163 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6163 z:=by
 have h:=pay ⟨73987,73987,-2362986,-865039,2046657,-1181478,-938573,0,4202012,186164770,182962,276311,7301,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb63k3⟩⟩
 dsimp only [F6163,holds,coords,R6163,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt254k2:Rules53 .g 16 ⟨27524514,18651860,-18618860,5140651,10250590,-15391101,-3732050,37799,904246,12130902,272682,1554525,-5591493,0,732133,0,295898⟩:=by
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
  rcases cost with ⟨F,E,YD,m⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩|⟨F,E⟩
  ·rcases h.ucJ with ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩
   ·linarith only[B,Q,I,R,d,ue,V,f,N,YC,F,E,m,K]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
    ·rcases step53 i (0) with M|M
     ·rcases h.vCases with P|⟨P,YA,YH,YG,YF,YE⟩
      ·linarith only[B,h.q.hK,h.b0,I,R,re,S,V,N,F,E,m,K,P]
      ·linarith only[B,C,h.b0,I,R,h.pay.pole.1,d,V,f,F,E,m,U,P,YA]
     ·linarith only[B,A,J,I,h.so,R,S,V,l,F,E,m,K,M]
    ·rcases h.vCases with M|⟨M,x,YL,YK,YJ,YI⟩
     ·linarith only[B,Q,I,R,G,d,S,ue,ya,N,F,E,m,O,M]
     ·linarith only[ya,O,x]
   ·rcases h.neg hz with O|⟨O,o⟩
    ·linarith only[B,s,Q,I,R,S,W,l,N,F,E,m,K,U,n]
    ·linarith only[B,Q,h.q.ha,I,d,S,av,V,l,F,E,m,U,j,O]
   ·linarith only[B,s,Q,I,R,S,W,l,N,F,E,m,K,U,n]
   ·linarith only[B,s,Q,I,R,S,W,l,N,F,E,m,K,U,n]
   ·linarith only[B,s,Q,A,I,S,W,N,F,E,m,K,U,n,j]
   ·linarith only[B,s,Q,A,I,S,W,N,F,E,m,K,U,n,j]
  ·rcases h.ucJ with ⟨K,U⟩|⟨K,U⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩|⟨K,U,n,j⟩
   ·linarith only[B,D,C,A,I,R,d,ue,V,f,N,az,F,E,U]
   ·linarith only[B,D,Q,I,h.pay.floor,G,d,S,W,rb,l,f,F,E,U]
   ·rcases h.ucM with O|O|O|O|⟨O,o⟩|O|O|O
    ·linarith only[K,O]
    ·linarith only[U,O]
    ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,j,O]
    ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,O]
    ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,o]
    ·linarith only[B,D,C,A,h.q.hv.2,J,I,S,V,N,F,E,K,n,O]
    ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,O]
    ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,O]
   ·rcases h.noGPay with O|⟨O,o⟩|O
    ·rcases h.zero67 with M|M|M|⟨M,x⟩|M|M|M
     ·linarith only[K,M]
     ·linarith only[U,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,x]
     ·linarith only[B,D,Q,A,J,h.q.ha,I,S,V,N,F,E,K,j,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
    ·linarith only[K,O]
    ·rcases h.zero67 with M|M|M|⟨M,x⟩|M|M|M
     ·linarith only[K,M]
     ·linarith only[U,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,x]
     ·linarith only[B,D,Q,A,J,h.q.ha,I,S,V,N,F,E,K,j,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
   ·linarith only[B,D,A,J,I,re,S,V,l,N,F,E,K,n,j]
   ·rcases h.noGPay with O|⟨O,o⟩|O
    ·rcases h.zero67 with M|M|M|⟨M,x⟩|M|M|M
     ·linarith only[K,M]
     ·linarith only[U,M]
     ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
      ·linarith only[K,P]
      ·linarith only[U,P]
      ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,M,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,YA]
      ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,j,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
     ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
      ·linarith only[K,P]
      ·linarith only[U,P]
      ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,x,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,YA]
      ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,j,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
     ·linarith only[B,D,Q,A,I,d,S,V,f,N,hz.hw,F,E,j,M]
     ·linarith only[B,D,A,I,G,d,S,V,W,f,N,hz.hw,F,E,M]
     ·linarith only[B,D,A,I,G,d,S,V,W,f,N,hz.hw,F,E,M]
    ·linarith only[K,O]
    ·rcases h.zero67 with M|M|M|⟨M,x⟩|M|M|M
     ·linarith only[K,M]
     ·linarith only[U,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·rcases h.ucM with P|P|P|P|⟨P,YA⟩|P|P|P
      ·linarith only[K,P]
      ·linarith only[U,P]
      ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,x,P]
      ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,P]
      ·linarith only[B,D,C,A,I,G,d,S,V,W,f,N,F,E,YA]
      ·linarith only[B,D,C,Q,A,I,d,S,V,f,N,F,E,j,P]
      ·linarith only[B,D,C,A,I,G,d,S,V,W,f,N,F,E,P]
      ·linarith only[B,D,C,A,I,G,d,S,V,W,f,N,F,E,P]
     ·linarith only[B,D,C,Q,A,I,d,S,V,f,N,F,E,j,M]
     ·linarith only[B,D,C,A,I,G,d,S,V,W,f,N,F,E,M]
     ·linarith only[B,D,C,A,I,G,d,S,V,W,f,N,F,E,M]
   ·rcases h.zero67 with O|O|O|⟨O,o⟩|O|O|O
    ·linarith only[K,O]
    ·linarith only[U,O]
    ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,O]
    ·rcases h.ucM with M|M|M|M|⟨M,x⟩|M|M|M
     ·linarith only[K,M]
     ·linarith only[U,M]
     ·linarith only[B,D,C,Q,A,J,I,S,V,N,F,E,K,o,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,x]
     ·linarith only[B,D,C,A,J,I,S,V,W,N,F,E,K,j,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
     ·linarith only[B,D,C,A,J,I,G,S,V,W,N,F,E,K,M]
    ·linarith only[B,D,A,I,d,S,V,W,f,N,hz.hw,F,E,j,O]
    ·linarith only[B,D,A,I,G,d,S,V,W,f,N,hz.hw,F,E,O]
    ·linarith only[B,D,A,I,G,d,S,V,W,f,N,hz.hw,F,E,O]
  ·rcases h.noGPay with K|⟨K,U⟩|K
   ·rcases h.ucJ with ⟨O,o⟩|⟨O,o⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩|⟨O,o,YB,g⟩
    ·linarith only[B,D,C,A,J,I,R,av,V,f,N,F,E,K,o]
    ·linarith only[B,D,C,A,h.so,R,G,S,W,l,F,E,K,O,o]
    ·linarith only[B,D,C,A,J,I,G,S,W,N,F,E,K,O,g]
    ·linarith only[B,D,I,G,re,S,W,l,f,N,F,E,K,O,g]
    ·linarith only[B,D,A,J,I,re,S,V,l,N,F,E,O,YB,g]
    ·linarith only[B,D,A,I,G,d,S,W,l,f,N,F,E,K,g]
    ·linarith only[B,D,A,I,G,d,S,W,l,f,N,F,E,K,g]
   ·linarith only[B,D,C,A,J,h.q.ha,I,R,h.pay.floor,V,f,N,F,E,U]
   ·linarith only[B,D,C,A,h.q.hv.2,I,h.pay.pole.1,d,V,f,N,az,F,E,K]
  ·linarith only[B,D,C,A,I,h.pay.floor,S,V,rb,l,f,N,az,F,E]
  ·rcases ubS h.modT (by decide) (232) with K|K
   ·rcases ubS h.q.hp (by decide) (1) with O|O
    ·linarith only[A,l,YC,F,O]
    ·linarith only[B,D,s,Q,I,h.so,R,S,uk,V,l,kz,E,O]
   ·linarith only[B,D,s,Q,I,R,uk,V,l,kz,YC,F,E,K]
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
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,K⟩|⟨C,E,K⟩|⟨C,E⟩
  ·rcases hf with I|I
   ·rcases ubV hb0 (by decide) (-49) with N|N
    ·linarith only[F,B,Q,M,A,h.pay.floor,W,S,U,n,O,P,lf,E,I,N]
    ·linarith only[F,B,J,M,V,D,A,W,S,n,O,P,R,E,I]
   ·linarith only[F,B,J,h.q.hv.1,h.q.ha,M,V,D,A,U,O,P,R,C,E,I]
  ·rcases hf with I|I
   ·linarith only[F,B,J,M,V,D,A,W,S,O,P,R,C,E,I]
   ·linarith only[F,B,J,h.q.hv.1,h.q.ha,M,V,D,A,U,O,P,R,C,E,I]
  ·rcases hf with I|I
   ·linarith only[F,B,J,M,V,D,A,W,S,O,P,R,C,K,I]
   ·rcases h.vCases with N|⟨N,m,x,s,o,j⟩
    ·linarith only[F,h.q.he.1,J,M,V,D,f,U,O,P,gr,her,C,K,I,N]
    ·linarith only[F,B,J,Q,M,V,D,A,O,P,R,ef,K,I,m,j]
  ·linarith only[F,B,J,Q,M,h.pay.floor,f,S,U,O,P,hw,gr,her,C,K]
  ·linarith only[F,B,J,Q,M,h.pay.floor,f,S,U,O,P,hw,gr,her,C,E]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,P⟩|⟨E,P,R,Q⟩|⟨E,P,R,Q⟩|⟨E,P,R⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by decide) (8) with O|O
     ·linarith only[F,I,C,f,j,N,K,A,B,U,S,W,hs,hL,E,P,D]
     ·linarith only[F,h.q.he.1,C,N,K,A,V,U,s,d,hs,hL,J,E,P,D,O]
    ·linarith only[F,I,C,N,K,A,B,l,m,S,W,hs,hL,E,P,D]
   ·rcases nu with D|D
    ·linarith only[F,I,C,f,j,N,K,A,B,U,S,W,hs,E,P,Q,D]
    ·linarith only[F,I,C,N,K,A,B,l,m,S,W,hs,E,P,Q,D]
   ·rcases nu with D|D
    ·linarith only[F,I,C,f,j,N,K,A,V,U,S,W,hs,E,P,Q,D]
    ·rcases ubS h.q.hp (by decide) (3) with O|O
     ·linarith only[F,I,h.q.hv.2,N,K,A,V,m,U,s,W,hk,E,P,Q,D,O]
     ·linarith only[F,C,N,K,A,um,V,m,U,s,d,hs,J,P,Q,O]
   ·rcases nu with D|D
    ·linarith only[F,C,j,N,K,A,B,U,x,n,S,W,hs,rv,lmu,R,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[F,h.q.he.1,C,N,K,A,B,V,n,S,hs,rv,J,E,R]
     ·linarith only[F,C,N,K,A,h.limit,V,x,n,ya,hs,rv,J,E,R,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[I,C,f,j,N,K,A,B,U,S,o,hk,hL,lmu,J,y,E]
   ·rcases uca nuq with D|⟨D,g⟩
    ·rcases ubS h.q.hp (by decide) (3) with O|O
     ·linarith only[I,h.q.hv.2,N,K,A,V,m,U,s,o,hk,lmu,J,y,E,D,O]
     ·linarith only[C,h.q.hv.2,N,K,A,V,m,S,o,d,hs,lmu,J,y,E,O]
    ·linarith only[C,N,K,A,B,x,n,S,o,hs,rv,J,y,E,D,g]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,Q,U,YM⟩|⟨E,Q,U⟩|⟨E,Q,U⟩|⟨E,Q⟩|⟨E,Q,U,YM⟩|⟨E,Q,U⟩|⟨E,Q,U,_⟩|⟨E,Q⟩
   ·linarith only[C,x,m,YF,n,hg,hw,A,E]
   ·linarith only[C,x,m,YF,n,hg,hw,A,E]
   ·linarith only[D,C,m,YF,n,B,O,av,yn,hg,hw,A,la,E,Q,U]
   ·rcases ubS h.q.hp (by decide) (7) with S|S
    ·rcases h.cash67 with M|⟨M,j⟩
     ·rcases step53 e (0) with P|P
      ·linarith only[C,m,YF,n,hg,ie,A,E,S,P]
      ·rcases h.vCases with W|⟨W,l,YH,YG,YO,YK⟩
       ·rcases ubS h.q.hp (by decide) (6) with o|o
        ·linarith only[K,C,x,m,YF,n,hg,A,E,o]
        ·linarith only[D,J,F,YF,B,g,yn,hg,A,la,E,Q,M,P,W,o]
       ·linarith only[K,hg,A,E,S,l,YG]
     ·linarith only[D,J,F,C,N,n,B,av,yn,hg,A,la,E,Q,S,M]
    ·linarith only[D,J,V,F,N,n,B,g,av,ay,ie,A,I,E,Q,S]
   ·linarith only[D,F,C,m,N,n,B,O,av,yn,hg,A,la,E,Q,YM]
   ·rcases ubS h.q.hp (by decide) (5) with S|S
    ·rcases step53 i (0) with M|M
     ·linarith only[K,C,m,YF,hg,A,la,E,S,M]
     ·rcases h.cash67 with P|⟨P,f⟩
      ·rcases ubS h.q.hp (by decide) (4) with W|W
       ·linarith only[K,C,x,m,hg,lm,W]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
        ·linarith only[D,J,C,n,B,g,yn,hg,ie,A,la,E,U,M,P,W]
        ·linarith only[K,C,x,YF,n,ya,hg,A,E,S,o]
      ·linarith only[D,J,K,C,n,B,av,yn,hg,A,la,E,U,S,M,P]
    ·rcases h.cash67 with M|⟨M,j⟩
     ·rcases h.ueM high with ⟨P,f⟩|P|⟨P,f,d,s⟩|⟨P,f,d,s⟩
      ·linarith only[M,P]
      ·rcases h.vCases with W|⟨W,l,YH,YG,YO,YK⟩
       ·linarith only[D,J,V,F,N,B,g,yn,A,I,E,U,S,M,P,W]
       ·linarith only[D,J,F,N,B,O,yn,ie,A,I,E,U,S,P,W,YK]
      ·rcases h.vCases with W|⟨W,l,YH,YG,YO,YK⟩
       ·rcases ubS h.q.hp (by decide) (6) with o|o
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YJ|YJ
         ·linarith only[ay,f,YJ]
         ·rcases step53 e (0) with YI|YI
          ·linarith only[C,YF,n,hg,ie,A,E,f,o,YI]
          ·linarith only[D,J,F,N,B,g,ay,A,I,E,U,S,M,d,W,YI]
        ·linarith only[D,J,V,F,N,n,B,g,ay,A,I,E,U,M,W,o]
       ·linarith only[f,l]
      ·linarith only[D,J,K,F,N,n,B,g,ay,hg,A,E,U,S,M,d]
     ·rcases h.uCases with P|⟨P,f,d,s,YL⟩
      ·rcases h.fix with W|⟨W,l,YH⟩
       ·linarith only[M,W]
       ·rcases ubS h.modT (by decide) (0) with o|o
        ·linarith only[M,P,o]
        ·linarith only[D,J,V,F,N,n,B,ay,A,I,E,U,S,P,l,o]
      ·linarith only[D,J,K,F,C,N,n,B,uv,ay,hg,A,E,U,M,d]
   ·rcases h.vCases with S|⟨S,YB,YU,YT,YS,YQ⟩
    ·rcases h.ubv high with ⟨M,j⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA,YP⟩|⟨M,j,YE,YA,YP⟩
     ·rcases h.cash67 with P|⟨P,f⟩
      ·linarith only[M,P]
      ·linarith only[D,V,F,N,av,yn,A,R,lm,I,E,Q,U,S,M,f]
     ·rcases ubS h.q.hp (by decide) (4) with P|P
      ·linarith only[K,C,x,m,hg,lm,P]
      ·rcases step53 i (0) with W|W
       ·rcases ubS h.q.hp (by decide) (5) with o|o
        ·linarith only[D,C,m,N,g,yn,hg,A,E,Q,U,M,YE,YA,W,o]
        ·linarith only[D,V,YF,N,g,ay,A,I,E,Q,U,S,M,j,YA,o]
       ·linarith only[D,x,N,B,g,yn,ie,A,I,E,Q,U,M,j,P,W]
     ·rcases ubS h.q.hp (by decide) (4) with P|P
      ·linarith only[K,x,m,hg,lm,j,P]
      ·rcases h.ueM high with ⟨W,l⟩|W|⟨W,l,YH,YG⟩|⟨W,l,YH,YG⟩
       ·linarith only[M,W]
       ·rcases step53 i (0) with o|o
        ·rcases ubS h.q.hp (by decide) (5) with YJ|YJ
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YI|YI
          ·rcases step53 k (13) with YN|YN
           ·linarith only[A,R,lm,I,E,j,o,YJ,YN]
           ·linarith only[D,K,YF,N,g,yn,A,I,E,Q,U,S,M,YA,P,YN]
          ·linarith only[ya,W,YI]
         ·linarith only[F,A,I,S,j,YE,W,YJ]
        ·linarith only[K,S,j,o]
       ·linarith only[D,F,N,g,ay,A,I,E,Q,U,S,M,j,l,YH,YG]
       ·linarith only[D,K,N,B,g,ay,A,lm,I,E,Q,U,S,M,l,YG]
     ·linarith only[D,V,C,N,g,ay,ie,A,lm,I,E,Q,U,M,j,YA]
     ·linarith only[D,V,C,N,g,ay,ie,A,lm,I,E,Q,U,M,j,YA]
    ·rcases h.ubv high with ⟨M,j⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA⟩|⟨M,j,YE,YA,YP⟩|⟨M,j,YE,YA,YP⟩
     ·linarith only[YS,M]
     ·linarith only[D,K,F,N,O,yn,A,R,I,E,Q,U,S,YB,YQ,YA]
     ·linarith only[K,F,R,S,YB,YE]
     ·linarith only[ie,R,S,YB,j]
     ·linarith only[ie,R,S,YB,j]
   ·rcases se I E with ⟨S,YB⟩|S
    ·simp only at YB
     rcases h.cash67 with M|⟨M,j⟩
     ·rcases h.ubv high with ⟨P,f⟩|⟨P,f,d,s⟩|⟨P,f,d,s⟩|⟨P,f,d,s,YL⟩|⟨P,f,d,s,YL⟩
      ·linarith only[M,P]
      ·linarith only[D,J,F,N,g,yn,A,R,lm,I,E,YB,M,f,d,s]
      ·rcases h.vCases with W|⟨W,l,YH,YG,YO,YK⟩
       ·linarith only[D,J,K,m,N,g,yn,A,lm,I,E,YB,M,f,s,W]
       ·linarith only[K,F,R,d,W,l]
      ·linarith only[D,J,V,C,N,g,ay,ie,A,lm,I,E,YB,M,f,s]
      ·linarith only[D,J,V,C,N,g,ay,ie,A,lm,I,E,YB,M,f,s]
     ·linarith only[D,J,F,N,uv,av,ay,ie,A,R,lm,I,E,YB,M,j]
    ·rcases h.cash67 with M|⟨M,j⟩
     ·rcases h.ubv high with ⟨P,f⟩|⟨P,f,d,s⟩|⟨P,f,d,s⟩|⟨P,f,d,s,YL⟩|⟨P,f,d,s,YL⟩
      ·linarith only[M,P]
      ·linarith only[D,J,F,N,g,yn,A,R,lm,I,Q,S,M,f,d,s]
      ·linarith only[D,J,K,F,N,un,g,uv,ay,A,R,high.w5,I,Q,S,s]
      ·linarith only[D,J,V,C,N,g,ay,ie,A,lm,I,Q,S,M,f,s]
      ·linarith only[D,J,V,C,N,g,ay,ie,A,lm,I,Q,S,M,f,s]
     ·linarith only[D,J,F,N,uv,av,ay,ie,A,R,lm,I,Q,S,M,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with YC|⟨YC,YR⟩|YC
   ·linarith only[J,F,C,m,N,n,B,O,av,yn,A,la,I,YD,y,YC]
   ·linarith only[V,F,C,N,n,B,O,av,yn,A,la,I,YD,y,YC,YR]
   ·rcases h.vCases with S|⟨S,YB,YU,YT,YS,YQ⟩
    ·linarith only[J,F,m,N,B,g,av,yn,A,R,lm,I,YD,y,YC,S]
    ·linarith only[J,K,F,N,B,O,yn,A,R,I,YD,y,YC,S,YB,YQ]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YC|⟨YC,YR,YV⟩|YC
   ·linarith only[J,F,C,N,n,B,O,un,av,yn,cm,A,la,I,y,YC]
   ·linarith only[F,N,n,B,O,g,av,yn,cm,A,R,lm,la,I,y,YR]
   ·linarith only[J,K,N,B,h.pay.floor,g,uv,av,ay,cm,A,R,lm,I,y,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,F,N,n,B,O,g,av,yn,cm,A,R,lm,la,YD,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6166 (z:Site74) (pay:∀ (d:Line53),ub6 .g 16 d → 0≤T0 16 z d):F6166 z:=by
 have h:=pay ⟨27524514,18651860,-18618860,5140651,10250590,-15391101,-3732050,37799,904246,12130902,272682,1554525,-5591493,0,732133,0,295898⟩ ⟨by decide,by decide,by decide,cast76xt254k2⟩
 dsimp only [F6166,holds,coords,R6166,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db324k11:JRulesB72 .d .psi 32 ⟨25384434,22969155,-27861933,7202040,15383064,-22584964,-4517753,0,1462122,45169989,544827,1015504,-9450299,0,1108650,0,29001⟩ 792465 0:=by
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
  rcases cost with ⟨I,G,YU,YA⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩|⟨I,G⟩
  ·rcases uqn (mix) I (by decide) with ⟨l,N,YK,YE⟩|⟨l,N,YK,YE,YP⟩
   ·rcases h.cash67 with f|⟨f,YO⟩
    ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩
     ·linarith only[A,f,O]
     ·rcases step53 i (0) with P|P
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
       ·linarith only[A,B,C,YF,M,Q,un,U,n,R,kz,I,G,YA,YE]
       ·rcases step53 e (0) with g|g
        ·linarith only[A,B,YF,M,YC,Q,K,un,U,ya,n,I,G,YA,YE,F,g]
        ·linarith only[A,B,YF,M,Q,re,U,j,R,I,G,YA,YE,f,g]
      ·rcases step53 k (-1) with F|F
       ·linarith only[A,B,C,J,YF,YC,Q,YB,uk,j,G,YA,YE,P,F]
       ·linarith only[A,B,S,J,M,Q,U,j,I,G,YA,YE,f,P,F]
     ·linarith only[A,B,x,m,M,Q,U,j,R,I,G,YA,YE,f,W,d]
     ·linarith only[A,B,x,m,M,Q,U,j,R,I,G,YA,YE,f,W,d]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
      ·linarith only[A,B,x,m,M,Q,U,j,R,I,G,YA,YE,f,W,d]
      ·linarith only[A,B,x,m,YF,YC,Q,U,ya,j,I,G,YA,YE,f,W,P]
     ·linarith only[A,B,C,M,Q,U,j,R,I,G,YA,YE,f,W,d,V]
     ·linarith only[A,B,C,M,YC,U,j,R,I,G,YA,YE,f,W,d,V]
    ·linarith only[A,B,E,m,M,Q,un,ue,n,R,I,G,YA,YE,f]
   ·rcases step53 i (0) with f|f
    ·linarith only[A,B,C,YF,M,YC,Q,YB,un,n,R,I,G,YA,YP]
    ·linarith only[A,B,C,h.q.hK,YC,Q,YB,un,j,n,I,G,YA,YP,f]
  ·rcases uhz (mix) I (by decide) with ⟨l,N⟩|⟨l,N,YK⟩
   ·rcases h.noGPay with f|⟨f,YO⟩|f
    ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩
     ·rcases h.cash67 with P|⟨P,s⟩
      ·linarith only[A,O,P]
      ·linarith only[A,B,D,E,C,J,M,Q,av,n,R,I,G,N,f,s]
     ·linarith only[A,B,D,C,S,YC,Q,K,U,j,I,G,N,f,O,W]
     ·rcases h.ucM with P|P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·linarith only[A,B,D,E,C,J,M,U,R,I,G,N,O,d,V,P]
      ·linarith only[A,B,D,E,C,M,Q,K,U,j,R,I,G,N,O,P]
      ·linarith only[A,B,D,E,C,S,M,K,un,U,n,R,I,G,N,P]
      ·linarith only[A,B,D,E,C,S,J,M,U,R,I,G,N,O,d,P]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
     ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,V,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,F]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,o]
       ·linarith only[A,B,D,E,C,M,un,U,j,n,R,I,G,N,V,F]
       ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,M,un,U,j,n,R,I,G,N,V,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,V,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,o]
       ·linarith only[A,B,D,E,C,M,un,U,j,n,R,I,G,N,V,F]
       ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,P]
     ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,d,V]
     ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,I,G,N,f,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,M,K,un,U,j,n,R,hz.hw,I,G,N,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,I,G,N,f,V,P,F]
       ·linarith only[A,B,D,E,M,K,U,j,R,hz.hw,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,I,G,N,f,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,F]
       ·linarith only[A,B,D,C,S,J,M,K,U,R,hz.hw,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
     ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,V,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,M,K,un,U,j,n,R,hz.hw,I,G,N,F]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,V,F]
       ·linarith only[A,B,D,E,M,K,U,j,R,hz.hw,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,un,U,n,R,I,G,N,f,V,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,F]
       ·linarith only[A,B,D,C,S,J,M,K,U,R,hz.hw,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
    ·rcases h.cash67 with O|⟨O,W⟩
     ·linarith only[A,f,O]
     ·linarith only[A,B,D,E,C,J,M,Q,h.pay.floor,av,n,R,I,G,N,W]
    ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩|⟨O,W,d,V⟩
     ·rcases h.cash67 with P|⟨P,s⟩
      ·linarith only[A,O,P]
      ·linarith only[A,B,D,E,C,M,av,j,n,R,az,I,G,N,f,s]
     ·linarith only[A,B,D,m,M,K,un,U,uv,j,n,I,G,N,f,W]
     ·rcases h.ucM with P|P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·linarith only[A,B,D,E,C,J,M,U,R,I,G,N,O,d,V,P]
      ·linarith only[A,B,D,E,C,S,M,Q,K,U,R,I,G,N,O,P]
      ·linarith only[A,B,D,E,C,S,M,K,un,U,n,R,I,G,N,P]
      ·linarith only[A,B,D,E,C,S,J,M,U,R,I,G,N,O,d,P]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
     ·rcases h.ucM with P|P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.zero67 with F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,E,C,J,M,U,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,C,J,M,un,U,n,R,I,G,N,V,P,o]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,V,P,F]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
       ·linarith only[A,B,D,E,C,J,M,U,ay,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,P]
      ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,s]
      ·linarith only[A,B,D,E,C,M,un,U,j,n,R,I,G,N,V,P]
      ·linarith only[A,B,D,E,C,M,K,un,U,j,n,R,I,G,N,P]
      ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,P]
     ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,d,V]
     ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,E,C,J,M,U,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,E,C,S,M,K,U,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,M,K,un,U,j,n,R,hz.hw,I,G,N,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,P,s,F]
       ·linarith only[A,B,D,E,M,K,U,j,R,hz.hw,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,F]
       ·linarith only[A,B,D,C,S,J,M,K,U,R,hz.hw,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
     ·rcases h.zero67 with P|P|P|⟨P,s⟩|P|P|P
      ·linarith only[A,O,P]
      ·linarith only[A,W,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,E,C,J,M,U,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,M,K,un,U,j,n,R,hz.hw,I,G,N,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,C,J,M,un,U,n,R,I,G,N,V,s,F]
       ·linarith only[A,B,D,E,M,K,U,j,R,hz.hw,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,E,C,J,M,U,j,R,I,G,N,O,V,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,J,M,K,U,j,R,I,G,N,O,F]
      ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,P]
      ·rcases h.ucM with F|F|F|F|⟨F,o⟩|F|F|F
       ·linarith only[A,O,F]
       ·linarith only[A,W,F]
       ·linarith only[A,B,D,J,M,re,U,n,R,I,G,N,O,V,P,F]
       ·linarith only[A,B,D,E,C,M,K,U,j,R,I,G,N,O,P,F]
       ·linarith only[A,B,D,E,J,M,K,U,j,R,I,G,N,O,F,o]
       ·linarith only[A,B,D,C,S,J,M,U,R,hz.hw,I,G,N,O,V,F]
       ·linarith only[A,B,D,C,S,J,M,K,U,R,hz.hw,I,G,N,O,F]
       ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,F]
      ·linarith only[A,B,D,E,C,S,J,M,K,U,R,I,G,N,O,P]
   ·linarith only[A,B,D,C,J,M,Q,YB,h.pay.floor,un,yn,ya,n,R,I,G,YK]
  ·obtain ⟨l,N⟩:=ugc (mix) I (by decide)
   rcases h.noGPay with f|⟨f,YO⟩|f
   ·linarith only[A,B,D,E,C,M,Q,um,U,j,az,hz.hw,I,G,N,f]
   ·rcases h.cash67 with O|⟨O,W⟩
    ·linarith only[A,f,O]
    ·linarith only[A,B,D,C,J,M,h.pay.floor,j,n,R,az,hz.hw,I,G,N,W]
   ·linarith only[A,B,D,E,C,M,YB,U,j,n,R,az,I,G,N,f]
  ·obtain ⟨l,N⟩:=ugT (mix) I (by decide)
   linarith only[A,B,D,C,J,M,h.pay.floor,rb,j,n,R,az,hz.hw,I,G,N]
  ·rcases uqo (mix) I (by decide) with ⟨l,N,YK⟩|⟨l,N,YK⟩|⟨l,N⟩
   ·rcases ubS h.q.hp (by decide) (3) with f|f
    ·linarith only[A,C,j,YL,I,f]
    ·linarith only[A,B,D,m,YF,YC,Q,U,uv,uk,j,I,G,YK,f]
   ·linarith only[A,B,D,m,M,YC,Q,U,uk,j,kz,YL,I,G,YK]
   ·rcases ubS h.q.hp (by decide) (7) with f|f
    ·linarith only[A,C,j,YL,l,f]
    ·rcases ubV hb0 (by decide) (-3) with O|O
     ·linarith only[A,B,D,m,M,YC,Q,U,uk,j,kz,YL,G,N,O]
     ·rcases h.ucJ with ⟨P,s⟩|⟨P,s⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩|⟨P,s,YH,YJ⟩
      ·rcases h.uCases with F|⟨F,o,YT,Ym,Yj⟩
       ·rcases ubS h.modT (by decide) (0) with g|g
        ·linarith only[A,P,F,g]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YD|YD
         ·rcases h.fix with YG|⟨YG,YM,YR⟩
          ·linarith only[A,P,YG]
          ·rcases step53 e (0) with YI|YI
           ·linarith only[A,B,D,m,h.q.hK,M,Q,G,l,N,f,F,g,YM,YI]
           ·linarith only[A,B,D,m,M,Q,ay,j,az,G,N,f,O,F,g,YD,YI]
         ·rcases step53 k (0) with YG|YG
          ·linarith only[A,B,D,C,YF,YC,Q,j,G,N,f,O,F,g,YG]
          ·rcases h.neg hz with YI|⟨YI,YQ⟩
           ·linarith only[A,B,D,m,M,Q,j,kz,G,l,N,F,g,YG,YI]
           ·linarith only[A,B,D,m,M,Q,ya,j,G,l,N,f,s,F,YD,YI,YQ]
       ·rcases h.cash67 with g|⟨g,YS⟩
        ·linarith only[A,o,g]
        ·linarith only[A,B,D,x,m,M,Q,uv,uk,G,l,N,f,F,YT,YS]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
       ·rcases step53 e (0) with g|g
        ·rcases h.neg hz with YD|⟨YD,YN⟩
         ·linarith only[A,B,D,m,M,Q,U,kz,G,l,N,f,P,g,YD]
         ·linarith only[A,B,D,m,M,Q,U,uv,G,l,N,P,g,YD,YN]
        ·linarith only[A,B,D,m,M,Q,U,ay,j,G,N,f,O,P,s,F,g]
       ·rcases step53 k (0) with g|g
        ·rcases step53 i (0) with YD|YD
         ·linarith only[A,B,D,C,YF,YC,Q,YB,uk,G,N,f,O,g,YD]
         ·linarith only[A,B,D,S,h.q.hK,YC,Q,U,j,G,N,f,O,P,YD]
        ·rcases h.neg hz with YD|⟨YD,YN⟩
         ·rcases h.vCases with YG|⟨YG,YM,YR,Yf,YW,YV⟩
          ·linarith only[A,B,D,x,m,M,Q,U,G,l,N,P,g,YD,YG]
          ·linarith only[A,ya,F,YM]
         ·linarith only[A,B,D,m,M,Q,U,j,G,l,N,f,P,YD,YN]
      ·linarith only[A,B,D,x,m,YF,YC,Q,U,j,G,l,N,P,s,YH]
      ·linarith only[A,B,D,x,m,YF,YC,U,j,G,l,N,P,s,YH,YJ]
      ·linarith only[A,B,D,x,m,YF,YC,Q,U,j,G,l,N,P,s,YH]
      ·linarith only[A,B,D,x,m,YF,YC,U,j,G,l,N,P,s,YH,YJ]
      ·linarith only[A,B,D,x,C,YF,YC,U,j,G,l,N,P,s,YH,YJ]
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
  rcases cost with ⟨B,E⟩|⟨B,E⟩|⟨B,E,P⟩|⟨B,E,P⟩|⟨B,E⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨N,J⟩|⟨N,J,O⟩
   ·rcases hf with F|F
    ·linarith only[A,K,h.q.he.2,D,h.bi,S,C,U,m,d,R,Q,V,E,J,F]
    ·linarith only[A,K,I,D,s,j,S,C,M,W,n,o,R,Q,B,E,J,F]
   ·rcases hf with F|F
    ·linarith only[A,K,I,D,j,S,C,f,U,R,Q,V,B,E,O,F]
    ·linarith only[A,K,I,D,s,j,S,C,M,W,n,o,R,Q,B,E,O,F]
  ·obtain ⟨N,J,O⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with F|F
   ·linarith only[A,K,I,D,j,S,C,f,U,R,Q,V,B,E,O,F]
   ·linarith only[A,K,I,D,s,j,S,C,M,W,n,o,R,Q,B,E,O,F]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨N,J,O⟩|⟨N,J⟩
   ·rcases hf with F|F
    ·linarith only[A,I,D,j,S,C,f,U,R,Q,V,P,N,J,O,F]
    ·linarith only[A,I,D,j,S,C,M,x,W,R,Q,gr,P,N,J,O,F]
   ·linarith only[A,K,D,h.bi,h.pay.floor,f,U,m,W,R,Q,V,hw,gr,P,N,J]
  ·obtain ⟨N,J⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,K,D,h.bi,h.pay.floor,f,U,m,W,R,Q,V,hw,gr,B,P,J]
  ·obtain ⟨N,J⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,K,D,h.bi,h.pay.floor,f,U,m,W,R,Q,V,hw,gr,B,E,J]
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
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step P with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,Q,N,K,B,D,f,V,W,P,hs,hL,wx0,wx1,wx3,F]
    ·linarith only[A,I,C,E,N,K,B,m,j,P,S,hs,hL,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,Q,N,K,B,D,f,V,W,P,hs,wx0,wx1,wx3,wx7,F]
    ·linarith only[A,I,C,E,N,K,B,m,j,P,S,hs,wx0,wx1,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,Q,N,K,B,D,f,V,W,P,hs,wx0,wx1,wx3,wx7,F]
    ·rcases h.cash67 with U|⟨U,x⟩
     ·linarith only[A,I,C,E,N,K,B,j,P,S,hs,wx0,wx1,wx3,wx7,F,U]
     ·linarith only[A,I,C,E,N,K,B,m,P,S,hs,wx0,wx1,wx3,wx7,F,U]
   ·rcases nu with F|F
    ·linarith only[A,I,C,E,N,K,B,D,f,n,V,W,hs,rv,lmu,J,wx2,wx5,F]
    ·linarith only[A,I,C,E,N,K,B,D,s,n,S,hs,J,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with O|O
   ·linarith only[A,C,E,Q,N,K,B,D,f,V,W,o,hs,hL,lmu,J,y71,w71,O]
   ·rcases uca nuq with F|⟨F,d⟩
    ·linarith only[A,C,E,N,K,B,m,j,o,S,hk,lmu,J,y71,w71,O,F]
    ·linarith only[A,C,E,N,K,B,D,s,n,o,S,hs,J,y71,w71,O,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨D,S,O,YQ⟩|⟨D,S,O⟩|⟨D,S,O⟩|⟨D,S⟩|⟨D,S,O,YQ⟩|⟨D,S,O⟩|⟨D,S,O,_⟩|⟨D,S⟩
   ·obtain ⟨d,f,V,YH⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,C,YL,YR,j,n,hg,hw,B,D]
   ·obtain ⟨d,f,V⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,C,YL,YR,j,n,hg,hw,B,D]
   ·obtain ⟨d,f,V⟩:=uqj (extra) D (by decide)
    linarith only[A,E,C,j,n,I,R,av,yn,ya,hg,x,hw,B,D,S,O,V]
   ·have ineq:=ex rfl rfl J D
    obtain ⟨d,f⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (14) with U|U
    ·linarith only[A,E,K,C,j,n,I,R,av,yn,ya,hg,x,B,D,S,ineq,U]
    ·linarith only[A,E,K,F,M,j,n,I,ut,av,x,B,J,D,S,ineq,U]
   ·obtain ⟨d,f,V,YH⟩:=uql (extra) D (by decide)
    linarith only[A,E,F,M,C,j,n,I,R,av,yn,ya,hg,B,D,S,YQ,YH]
   ·obtain ⟨d,f,V⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (11) with U|U
    ·rcases h.cash67 with P|⟨P,YD⟩
     ·rcases ubS h.q.hp (by decide) (10) with N|N
      ·linarith only[A,YA,C,YL,YR,j,n,hg,B,D,N]
      ·rcases step53 e (0) with m|m
       ·linarith only[A,C,YR,j,n,hg,x,B,D,U,m]
       ·rcases h.vCases with o|⟨o,YV,YU,YT,Yf,Yo⟩
        ·linarith only[A,E,K,M,j,I,ut,hg,B,la,D,O,V,P,N,m,o]
        ·linarith only[A,YA,hg,B,D,U,YV,YT]
     ·rcases h.uCases with N|⟨N,YB,YN,YM,Yj⟩
      ·rcases ubS h.modT (by decide) (0) with m|m
       ·linarith only[A,P,N,m]
       ·rcases step53 i (0) with o|o
        ·rcases step53 e (0) with YF|YF
         ·linarith only[A,C,YR,j,n,hg,B,D,U,o,YF]
         ·linarith only[A,E,K,j,I,av,yn,ya,hg,B,la,D,O,V,N,m,o,YF]
        ·linarith only[A,E,K,C,j,I,yn,ya,hg,x,B,la,D,O,V,N,m,o]
      ·linarith only[A,YA,C,YL,j,n,hg,B,D,U,YN]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,E,K,F,M,Q,I,ut,av,ay,x,B,J,D,O,V,U,N]
      ·rcases h.cash67 with m|⟨m,YI⟩
       ·rcases step53 k (21) with o|o
        ·linarith only[A,C,j,n,ay,x,B,J,D,U,P,o]
        ·linarith only[A,E,K,F,M,Q,I,ut,x,J,D,O,V,U,m,o]
       ·rcases h.uCases with o|⟨o,YV,YU,YT,Yf⟩
        ·rcases ubS h.modT (by decide) (0) with YF|YF
         ·linarith only[A,m,o,YF]
         ·rcases step53 k (21) with YJ|YJ
          ·linarith only[A,C,j,n,ay,x,B,J,D,U,P,YJ]
          ·linarith only[A,E,K,F,M,Q,I,ya,x,J,D,O,V,U,N,YI,o,YJ]
        ·rcases ubS h.q.hp (by decide) (12) with YF|YF
         ·rcases step53 i (0) with YJ|YJ
          ·rcases step53 e (0) with YO|YO
           ·linarith only[A,C,j,n,hg,B,D,YU,YF,YJ,YO]
           ·linarith only[A,E,K,j,Q,I,uv,ay,B,J,O,d,V,U,P,YI,o,YO]
          ·linarith only[A,E,K,C,Q,I,um,ay,x,B,J,O,d,V,U,P,YI,YJ]
         ·linarith only[A,E,K,F,M,Q,h.pay.floor,uv,ay,B,J,D,O,V,P,YI,o,YF]
     ·rcases ubS h.q.hp (by decide) (12) with N|N
      ·linarith only[A,E,K,C,j,n,I,um,ut,ya,hg,x,B,D,O,V,P,N]
      ·linarith only[A,E,K,F,M,j,n,I,um,ut,x,J,D,O,V,N]
   ·obtain ⟨d,f,V,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨U,s⟩|⟨U,s,YK,YG⟩|⟨U,s,YK,YG⟩|⟨U,s,YK,YG,Ym⟩|⟨U,s,YK,YG,Ym⟩
    ·rcases ubS h.q.hp (by decide) (10) with P|P
     ·rcases h.cash67 with N|⟨N,YB⟩
      ·linarith only[A,U,N]
      ·linarith only[A,E,YA,C,Q,I,av,yn,ya,hg,B,W,D,S,O,V,P,YB]
     ·rcases h.uCases with N|⟨N,YB,YN,YM,Yj⟩
      ·rcases h.cash67 with m|⟨m,YI⟩
       ·linarith only[A,U,m]
       ·linarith only[A,E,F,M,Q,h.pay.floor,x,B,lm,J,D,S,O,V,P,N,YI]
      ·rcases h.cash67 with m|⟨m,YI⟩
       ·linarith only[A,YB,m]
       ·rcases ubS h.q.hp (by decide) (11) with o|o
        ·linarith only[A,E,Q,I,uv,x,B,lm,J,D,S,O,V,N,YN,YI,o]
        ·linarith only[A,E,F,Q,h.pay.floor,uv,x,B,YE,J,D,S,O,V,N,YI,o]
    ·rcases ubS h.q.hp (by decide) (10) with P|P
     ·rcases step53 p (53) with N|N
      ·linarith only[A,YA,C,YL,B,J,D,s,YG,P,N]
      ·linarith only[A,E,C,Q,ut,yn,ya,hg,B,W,D,S,O,V,U,YK,P,N]
     ·rcases h.ueM high with ⟨N,YB⟩|N|⟨N,YB,YN,YM⟩|⟨N,YB,YN,YM⟩
      ·linarith only[A,U,N]
      ·rcases step53 p (79) with m|m
       ·linarith only[A,E,C,Q,ut,x,B,J,D,S,O,V,U,YG,P,N,m]
       ·linarith only[A,E,F,M,Q,ut,x,B,J,D,S,O,V,U,s,P,m]
      ·linarith only[A,E,M,Q,ut,x,B,J,D,S,O,V,U,s,YK,YB,YM]
      ·linarith only[A,E,M,Q,ut,x,B,J,D,S,O,V,U,s,YK,YB,YM]
    ·rcases h.vCases with P|⟨P,YD,YP,YC,YW,Ys⟩
     ·linarith only[A,E,M,Q,ut,B,YE,lm,J,D,S,O,V,U,s,YG,P]
     ·linarith only[A,YA,M,W,YK,P,YD]
    ·rcases ubS h.q.hp (by decide) (11) with P|P
     ·linarith only[A,E,C,Q,ut,x,B,lm,J,D,S,O,V,U,s,YG,P]
     ·linarith only[A,E,F,C,Q,ut,x,B,YE,J,D,S,O,V,U,YG,P]
    ·rcases ubS h.q.hp (by decide) (11) with P|P
     ·linarith only[A,E,C,Q,ut,x,B,lm,J,D,S,O,V,U,s,YG,P]
     ·linarith only[A,E,F,C,Q,ut,x,B,YE,J,D,S,O,V,U,YG,P]
   ·obtain ⟨d,f⟩:=ued (extra) D (by decide)
    rcases se J D with ⟨U,s⟩|U
    ·simp only at s
     rcases h.ubv high with ⟨P,YD⟩|⟨P,YD,YP,YC⟩|⟨P,YD,YP,YC⟩|⟨P,YD,YP,YC,YW⟩|⟨P,YD,YP,YC,YW⟩
     ·rcases h.cash67 with N|⟨N,YB⟩
      ·linarith only[A,P,N]
      ·linarith only[A,E,K,F,M,Q,h.pay.floor,av,x,B,W,lm,J,D,f,s,YB]
     ·rcases ubS h.q.hp (by decide) (10) with N|N
      ·linarith only[A,E,K,YA,C,Q,ut,x,B,W,J,D,f,s,P,YC,N]
      ·linarith only[A,E,K,F,M,Q,ut,x,B,J,D,f,s,P,YD,YC,N]
     ·linarith only[A,E,K,M,Q,ut,x,W,YE,lm,J,D,f,s,P,YD,YC]
     ·rcases ubS h.q.hp (by decide) (11) with N|N
      ·linarith only[A,E,K,C,Q,ut,x,B,lm,J,D,f,s,P,YD,YC,N]
      ·linarith only[A,E,K,F,C,Q,ut,x,B,YE,J,D,f,s,P,YC,N]
     ·rcases ubS h.q.hp (by decide) (11) with N|N
      ·linarith only[A,E,K,C,Q,ut,x,B,lm,J,D,f,s,P,YD,YC,N]
      ·linarith only[A,E,K,F,C,Q,ut,x,B,YE,J,D,f,s,P,YC,N]
    ·linarith only[A,E,K,F,C,Q,R,h.pay.floor,av,x,B,W,lm,J,S,f,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 J with l|⟨l,YS⟩|l
   ·linarith only[A,K,F,M,C,j,n,I,R,av,yn,ya,B,J,g,y,y2,l]
   ·linarith only[A,F,M,C,j,n,I,R,av,yn,ya,B,J,g,y,y2,l,YS]
   ·rcases h.ubv high with ⟨d,f⟩|⟨d,f,V,YH⟩|⟨d,f,V,YH⟩|⟨d,f,V,YH,Yn⟩|⟨d,f,V,YH,Yn⟩
    ·linarith only[A,K,F,M,Q,I,av,x,B,W,lm,J,g,y,y2,l,f]
    ·linarith only[A,K,F,M,C,Q,ut,B,W,J,g,y,y2,l,d,f,YH]
    ·linarith only[A,K,M,Q,I,ut,B,W,lm,J,g,y,y2,l,d,f,YH]
    ·linarith only[A,K,F,C,Q,ut,x,B,lm,J,g,y,y2,l,d,f,YH]
    ·linarith only[A,K,F,C,Q,ut,x,B,lm,J,g,y,y2,l,d,f,YH]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 J with l|⟨l,YS,Yx⟩|l
   ·linarith only[A,K,F,M,C,j,n,I,R,av,yn,ya,cm,B,J,y,y2,l]
   ·linarith only[A,F,M,C,n,I,R,un,av,cm,W,lm,J,y,y2,l,YS]
   ·linarith only[A,K,F,Q,R,h.pay.floor,un,av,cm,x,B,W,lm,J,y,y2,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,K,F,M,C,j,n,I,R,av,yn,ya,cm,B,W,g,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6194i (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F6194 z:=by
 have h:=pay ⟨25384434,22969155,-27861933,7202040,15383064,-22584964,-4517753,0,1462122,45169989,544827,1015504,-9450299,0,1108650,0,29001⟩ (792465) (0) ⟨by decide,by decide,by decide,jet76db324k11⟩
 dsimp only [F6194,holds,coords,R6194,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb65k0:EvenRules53 64 ⟨9285157,6842259,1366864,3260805,2357204,-5617869,-3243387,3176815,868885,7698095,0,-6291238,120,0,0,0,0⟩:=by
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
  rcases cost with K|K|K
  ·rcases h.cash67 with I|⟨I,g⟩
   ·rcases h.ucJ with ⟨G,F⟩|⟨G,F⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩|⟨G,F,L,R⟩
    ·linarith only[I,G]
    ·rcases step53 i (0) with O|O
     ·rcases ubS h.q.hp (by decide) (0) with E|E
      ·linarith only[B,A,h.q.hr,h.b0,D,Q,S,M,K,I,E]
      ·linarith only[B,h.q.he.1,A,h.b0,D,V,Q,N,K,I,F,E]
     ·rcases step53 k (-1) with E|E
      ·linarith only[B,A,h.q.hr,V,h.pay.pole.1,m,N,f,K,F,O,E]
      ·linarith only[B,A,D,Q,S,N,f,K,I,F,O,E]
    ·linarith only[B,C,J,A,D,Q,N,M,K,I,F,L]
    ·linarith only[B,C,J,A,D,Q,N,M,K,I,F,L]
    ·linarith only[B,C,J,A,D,Q,N,M,K,I,F,L]
    ·linarith only[B,C,J,A,D,Q,N,M,K,I,F,L]
    ·linarith only[B,C,J,A,D,Q,N,M,K,I,F,L]
   ·rcases ubS h.modT (by decide) (0) with G|G
    ·linarith only[B,C,J,A,D,V,N,P,W,K,I,G]
    ·rcases step53 i (0) with O|O
     ·rcases h.uCases with E|⟨E,d,x,s,j⟩
      ·rcases ubS h.q.hp (by decide) (0) with U|U
       ·linarith only[B,A,h.q.hr,h.b0,D,S,M,K,G,E,U]
       ·linarith only[B,C,A,h.b0,D,V,N,W,K,G,E,U]
      ·linarith only[B,C,A,h.b0,D,N,P,W,K,G,E,j]
     ·rcases ubS h.modT (by decide) (2) with E|E
      ·linarith only[B,A,D,V,n,S,N,f,P,K,G,O]
      ·linarith only[B,A,D,V,n,S,N,f,P,K,O,E]
  ·linarith only[B,J,A,D,Q,S,N,P,M,W,hz.hw,K]
  ·linarith only[B,C,J,A,D,V,Q,m,S,N,W,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 I d hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,m,n,O,R,Q,P,j,o,L,f,M,g,x⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with F|F
  ·rcases ubS h.modT (by decide) (1) with K|K
   ·rcases h.cash67 with C|⟨C,W⟩
    ·linarith only[E,B,D,A,h.q.hr,h.q.hs,h.bi,O,L,I,F,C]
    ·rcases h.uCases with J|⟨J,V,N,U,S⟩
     ·linarith only[E,B,D,A,h.q.hr,h.q.hs,h.bi,L,I,F,C,J]
     ·linarith only[E,B,D,A,h.bi,h.so,R,P,M,I,F,C,N]
   ·linarith only[E,B,D,A,h.bi,h.so,Q,P,L,M,I,F,K]
  ·linarith only[E,B,D,A,h.bi,h.so,O,Q,L,M,I,hw,F]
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
  have hw:r+1≤w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak W
  rcases ubV hb0 (by decide) (2) with U|U
  ·rcases ubS h.q.hp (by decide) (25) with I|I
   ·rcases step53 b (0) with D|D
    ·rcases h.cash67 with K|⟨K,YF⟩
     ·rcases step53 i (0) with L|L
      ·linarith only[R,A,s,o,n,B,la,U,I,L]
      ·linarith only[A,o,M,m,x,cm,n,ie,B,la,U,K,L]
     ·rcases h.uCases with L|⟨L,d,S,YA,YC⟩
      ·linarith only[A,o,M,x,ya,cm,n,B,la,U,I,K,L]
      ·linarith only[R,A,O,o,M,n,B,U,I,S]
    ·linarith only[R,A,O,h.pay.pole.1,av,x,cm,n,B,la,U,I,D]
   ·rcases h.bucket n with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
    ·rcases h.cash67 with K|⟨K,YF⟩
     ·rcases h.ueM W with ⟨L,d⟩|L|⟨L,d,S,YA⟩|⟨L,d,S,YA⟩
      ·linarith only[K,L]
      ·rcases ubV hb0 (by decide) (1) with P|P
       ·linarith only[F,A,s,o,M,m,x,n,ie,hw,B,K,P]
       ·linarith only[F,C,E,A,J,m,x,B,I,D,K,L,P]
      ·linarith only[F,C,E,A,J,M,m,j,n,B,U,K,d]
      ·linarith only[F,R,E,A,o,M,m,j,n,B,U,K,S]
     ·rcases h.uCases with L|⟨L,d,S,YA,YC⟩
      ·rcases ubS h.modT (by decide) (0) with P|P
       ·linarith only[K,L,P]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
        ·rcases ubV hb0 (by decide) (1) with Q|Q
         ·linarith only[F,A,s,o,M,x,n,ie,hw,B,L,P,Q]
         ·linarith only[F,C,E,A,J,j,B,I,D,L,P,V,Q]
        ·linarith only[F,C,E,A,J,M,ya,n,B,U,L,P,V]
      ·linarith only[F,C,E,A,J,M,uv,j,n,B,U,K,S]
    ·linarith only[A,O,o,M,m,av,x,ie,hw,B,U,D,N]
    ·linarith only[A,O,s,o,M,hw,B,U,D]
    ·linarith only[A,O,s,o,M,hw,B,U,D]
  ·rcases h.bucket n with I|⟨I,YB⟩|⟨I,YB⟩|⟨I,YB⟩
   ·rcases h.ubv W with ⟨D,N⟩|⟨D,N,l,g⟩|⟨D,N,l,g⟩|⟨D,N,l,g,YD⟩|⟨D,N,l,g,YD⟩
    ·rcases h.cash67 with K|⟨K,YF⟩
     ·linarith only[D,K]
     ·rcases h.uCases with L|⟨L,d,S,YA,YC⟩
      ·rcases ubS h.q.hp (by decide) (20) with P|P
       ·linarith only[R,A,O,s,n,f,P]
       ·rcases ubS h.q.hp (by decide) (21) with V|V
        ·rcases ubS h.modT (by decide) (0) with Q|Q
         ·linarith only[D,L,Q]
         ·linarith only[F,A,J,x,ya,B,YE,f,U,I,L,V,Q]
        ·linarith only[F,C,E,A,J,j,B,f,U,I,D,L,V]
      ·rcases ubS h.q.hp (by decide) (22) with P|P
       ·rcases step53 i (0) with V|V
        ·rcases step53 e (0) with Q|Q
         ·linarith only[n,f,S,P,V,Q]
         ·linarith only[F,A,o,J,uv,j,B,high.w5,U,I,D,S,Q]
        ·rcases ubS h.q.hp (by decide) (21) with Q|Q
         ·linarith only[R,A,O,n,f,S,Q]
         ·linarith only[F,A,J,um,j,ie,B,high.w5,U,I,D,V,Q]
       ·linarith only[F,C,E,A,J,uv,j,B,high.w5,U,I,D,P]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·linarith only[F,A,J,m,x,ya,B,YE,f,U,I,D,K]
     ·linarith only[F,C,E,A,J,m,j,B,U,I,D,N,K]
    ·linarith only[F,E,J,m,x,j,B,YE,f,U,I,D,N]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·linarith only[A,O,n,ie,B,f,N,K]
     ·linarith only[F,C,E,A,J,m,j,B,f,U,I,D,K]
    ·linarith only[F,C,A,J,m,j,ie,B,f,U,I,D,N]
   ·linarith only[C,E,A,J,M,m,av,x,j,B,f,I,YB]
   ·rcases h.ubv W with ⟨D,N⟩|⟨D,N,l,g⟩|⟨D,N,l,g⟩|⟨D,N,l,g,YD⟩|⟨D,N,l,g,YD⟩
    ·rcases ubV hb0 (by decide) (8) with K|K
     ·rcases h.uCases with L|⟨L,d,S,YA,YC⟩
      ·rcases ubS h.q.hp (by decide) (63) with P|P
       ·linarith only[R,A,O,s,f,I,P]
       ·linarith only[C,E,A,J,M,x,ya,cm,B,f,I,D,L]
      ·linarith only[C,E,A,J,M,uv,j,cm,B,I,D,K,S]
     ·linarith only[C,E,A,J,av,x,j,cm,B,f,I,D,K]
    ·linarith only[C,E,A,J,M,m,x,cm,B,YE,I,D,N]
    ·linarith only[E,A,J,M,m,x,cm,B,f,la,I,D,N]
    ·linarith only[C,A,J,M,m,j,cm,ie,B,f,I,D,N]
    ·linarith only[C,A,J,M,m,j,cm,ie,B,f,I,D,N]
   ·linarith only[C,E,A,J,M,m,av,x,j,cm,B,f,YB]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6258 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F6258 z:=by
 have h:=pay ⟨9285157,6842259,1366864,3260805,2357204,-5617869,-3243387,3176815,868885,7698095,0,-6291238,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb65k0⟩⟩
 dsimp only [F6258,holds,coords,R6258,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
