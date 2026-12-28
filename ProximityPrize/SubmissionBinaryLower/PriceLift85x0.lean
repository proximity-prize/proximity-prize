import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85BonusArithmeticI61
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHb68
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85Join70F32
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row15_75231
import ProximityPrize.SubmissionBinaryLower.Rates85PEMoveD48
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreBands69
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
import ProximityPrize.SubmissionBinaryLower.Rates85StableP3263
import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem give0 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 16 d E → 0≤T0 16 z d+E*z.x23):F276 z:=by
 exact (le_refl (0:ℚ))
theorem give1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤T0 16 z d):F277 z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,uDCu⟩
 dsimp only [F277,holds,coords,R277,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give2 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 16 d E → 0≤T0 16 z d+E*z.x23):F278 z:=by
 exact (le_refl (0:ℚ))
theorem give3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F352 z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,uBSa⟩
 dsimp only [F352,holds,coords,R352,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F353 z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩
 dsimp only [F353,holds,coords,R353,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F354 z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,uB7t⟩
 dsimp only [F354,holds,coords,R354,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give6 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F355 z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,uBQ4⟩
 dsimp only [F355,holds,coords,R355,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F356 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,uBSd⟩
 dsimp only [F356,holds,coords,R356,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F357 z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,uBQj⟩
 dsimp only [F357,holds,coords,R357,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give9 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F358 z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,uBQ6⟩
 dsimp only [F358,holds,coords,R358,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give10 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F359 z:=by
 have h:=pay ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩ ⟨by decide,by decide,by decide,uBSZ⟩
 dsimp only [F359,holds,coords,R359,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give11 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F360 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,uBRn⟩
 dsimp only [F360,holds,coords,R360,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give12 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤T0 128 z d+C*z.mix):F361 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,uBRz⟩
 dsimp only [F361,holds,coords,R361,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give13 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F362 z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,uBRx⟩
 dsimp only [F362,holds,coords,R362,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give14 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F363 z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,uBcA⟩
 dsimp only [F363,holds,coords,R363,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give15 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F364 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,uBb6⟩
 dsimp only [F364,holds,coords,R364,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give16 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F365 z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,uBSY⟩
 dsimp only [F365,holds,coords,R365,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give17 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤T0 16 z d+C*z.mix):F366 z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,uBb9⟩
 dsimp only [F366,holds,coords,R366,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give18 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F367 z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,uBR0⟩
 dsimp only [F367,holds,coords,R367,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give19 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F368 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,uBb7⟩
 dsimp only [F368,holds,coords,R368,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give20 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤T0 16 z d+C*z.mix):F369 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,uBb8⟩
 dsimp only [F369,holds,coords,R369,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give21 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F370 z:=by
 exact (le_refl (0:ℚ))
theorem give22 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F371 z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,uBR1⟩
 dsimp only [F371,holds,coords,R371,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give23 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤T0 128 z d+C*z.mix):F372 z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,uBR2⟩
 dsimp only [F372,holds,coords,R372,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give24 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F373 z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,uBQi⟩
 dsimp only [F373,holds,coords,R373,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give25 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F374 z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,uBR4⟩
 dsimp only [F374,holds,coords,R374,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give26 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F375 z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,uBQ7⟩
 dsimp only [F375,holds,coords,R375,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give27 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F376 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,uBR5⟩
 dsimp only [F376,holds,coords,R376,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give28 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F377 z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,uBQ5⟩
 dsimp only [F377,holds,coords,R377,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give29 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give30 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give31 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give32 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩
 dsimp only [F378,holds,coords,R378,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give33 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤T0 128 z d+C*z.mix):F379 z:=by
 have h:=pay ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ (0) ⟨by decide,by decide,by decide,uCXa⟩
 dsimp only [F379,holds,coords,R379,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give34 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F380 z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,uBWx⟩
 dsimp only [F380,holds,coords,R380,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give35 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F381 z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,uBYf⟩
 dsimp only [F381,holds,coords,R381,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give36 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤T0 32 z d):F382 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,uCrL⟩
 dsimp only [F382,holds,coords,R382,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give37 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F383 z:=by
 have h:=pay ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrR⟩⟩
 dsimp only [F383,holds,coords,R383,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give38 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤T0 64 z d):F384 z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,uBYZ⟩
 dsimp only [F384,holds,coords,R384,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give39 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F385 z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,uC9K⟩
 dsimp only [F385,holds,coords,R385,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give40 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F386 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=128) (by decide))⟩
 dsimp only [F386,holds,coords,R386,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give41 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F387 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=256) (by decide))⟩
 dsimp only [F387,holds,coords,R387,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give42 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F388 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=512) (by decide))⟩
 dsimp only [F388,holds,coords,R388,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give43 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F389 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=1024) (by decide))⟩
 dsimp only [F389,holds,coords,R389,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give44 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F390 z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,uBYe⟩
 dsimp only [F390,holds,coords,R390,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give45 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F391 z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,uC9D⟩
 dsimp only [F391,holds,coords,R391,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give46 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤T0 2048 z d):F392 z:=by
 have h:=pay ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBSi (P:=2048) (by decide))⟩⟩
 dsimp only [F392,holds,coords,R392,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give47 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F393 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩
 dsimp only [F393,holds,coords,R393,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give48 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F394 z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩
 dsimp only [F394,holds,coords,R394,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give49 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F395 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩
 dsimp only [F395,holds,coords,R395,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give50 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤T0 128 z d):F396 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,(uDdu (P:=128) (by decide))⟩
 dsimp only [F396,holds,coords,R396,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give51 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F397 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,uDdv⟩
 dsimp only [F397,holds,coords,R397,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give52 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F398 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=512) (by decide))⟩
 dsimp only [F398,holds,coords,R398,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give53 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F399 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩
 dsimp only [F399,holds,coords,R399,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give54 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤T0 2048 z d):F400 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩
 dsimp only [F400,holds,coords,R400,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh325k6:MixRules62 .psi 32 ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ 483343:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,R,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.1
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hr
  have F:=h.q.hv.2
  have I:=h.limit
  have P:=h.pay.pos
  have W:=h.q.he.2
  have f:=h.q.hi
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨s,m,O,kz,YH,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨G,n,YM,YL⟩|⟨G,n⟩|⟨G,n⟩|⟨G,n⟩|⟨G,n⟩
  ·rcases uqn (mix) G (by decide) with ⟨YA,M,YG,YI⟩|⟨YA,M,YG,YI,YC⟩
   ·rcases h.vCases with S|⟨S,l,YB,YF,YO,YN⟩
    ·rcases ubS h.q.hp (by decide) (0) with J|J
     ·rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩
      ·linarith only[C,f,B,P,re,m,O,YH,G,n,YI,N]
      ·rcases step53 i (0) with K|K
       ·linarith only[C,E,h.b0,h.bi,P,re,R,O,G,n,YI,S,N]
       ·linarith only[C,B,E,P,d,s,m,hz.hw,G,n,YI,K]
      ·linarith only[W,G,J,j,g]
      ·linarith only[W,G,J,j,g]
      ·linarith only[W,G,J,j,g]
      ·linarith only[W,G,J,j,g]
      ·linarith only[W,G,J,j,g]
     ·linarith only[C,W,f,P,um,R,uk,O,n,YI,S,J]
    ·linarith only[C,f,P,d,un,s,m,kz,G,n,YI,S]
   ·rcases h.ucJ with ⟨S,l⟩|⟨S,l⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩
    ·linarith only[C,f,P,un,ue,m,O,YH,G,n,YC,S]
    ·rcases step53 i (0) with J|J
     ·linarith only[C,B,h.b0,h.bi,h.so,P,un,R,m,O,G,n,YC]
     ·linarith only[C,F,E,h.q.hs,P,R,s,G,n,YC,S,J]
    ·linarith only[C,W,f,P,R,s,O,G,n,YC,S,l,YB]
    ·linarith only[C,W,f,P,R,s,O,G,n,YC,S,l,YB]
    ·linarith only[C,W,f,P,R,s,O,G,n,YC,S,l,YB]
    ·linarith only[C,W,B,R,s,O,G,n,YC,S,l,YB,YF]
    ·linarith only[C,B,P,R,s,O,G,n,YC,S,l,YB,YF]
  ·rcases uhz (mix) G (by decide) with ⟨YA,M⟩|⟨YA,M,YG⟩
   ·rcases h.noGPay with S|⟨S,l⟩|S
    ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩
     ·rcases h.cash67 with N|⟨N,j⟩
      ·linarith only[J,N]
      ·linarith only[C,D,A,B,E,P,yn,ya,m,O,G,M,S,j]
     ·linarith only[C,D,A,B,P,I,R,s,G,M,S,J,V]
     ·rcases h.ucM with N|N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·linarith only[C,D,A,B,E,R,O,G,M,J,o,U,N]
      ·rcases ubS h.q.hp (by decide) (2) with K|K
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
       ·linarith only[C,D,A,P,R,O,az,G,M,S,J,N,K]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,j]
      ·linarith only[C,D,A,B,F,E,R,O,G,M,J,o,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
     ·rcases h.vCases with N|⟨N,j,g,YE,YK,YJ⟩
      ·rcases h.zero67 with K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
        ·linarith only[J,Q]
        ·linarith only[V,Q]
        ·linarith only[C,D,E,re,R,O,G,M,S,J,U,N,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,YD]
        ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
       ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
        ·linarith only[J,Q]
        ·linarith only[V,Q]
        ·linarith only[C,D,E,re,R,O,G,M,S,J,N,K,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,YD]
        ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·linarith only[A,F,O,G,S,o,N,j]
     ·linarith only[C,D,A,B,E,R,s,O,G,M,J,o,U]
     ·rcases h.zero67 with N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,E,re,un,R,m,G,M,S,U,N,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,I,un,R,s,m,O,hz.hw,G,M,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,E,re,un,R,m,G,M,S,U,N,K]
       ·linarith only[C,D,A,I,R,s,m,O,hz.hw,G,M,J,K]
       ·linarith only[C,D,A,F,E,I,R,O,G,M,J,K,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,F,E,I,R,O,hz.hw,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,N]
      ·linarith only[C,D,A,F,E,I,R,O,hz.hw,G,M,J,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
     ·rcases h.vCases with N|⟨N,j,g,YE,YK,YJ⟩
      ·rcases h.zero67 with K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
        ·linarith only[J,Q]
        ·linarith only[V,Q]
        ·linarith only[C,D,E,re,R,O,G,M,S,J,U,N,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,YD]
        ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
       ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
        ·linarith only[J,Q]
        ·linarith only[V,Q]
        ·linarith only[C,D,E,re,R,O,G,M,S,J,U,N,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,YD]
        ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
        ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,Q]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·linarith only[A,F,O,G,S,o,N,j]
    ·rcases h.cash67 with J|⟨J,V⟩
     ·linarith only[S,J]
     ·linarith only[C,D,A,B,E,P,h.pay.floor,yn,ya,m,O,G,M,V]
    ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩
     ·rcases h.cash67 with N|⟨N,j⟩
      ·linarith only[J,N]
      ·linarith only[C,D,A,B,av,s,m,O,az,G,M,S,j]
     ·linarith only[C,D,f,I,un,R,ue,s,m,G,M,S,V]
     ·rcases h.ucM with N|N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·linarith only[C,D,A,B,E,R,O,G,M,J,o,U,N]
      ·rcases ubS h.q.hp (by decide) (2) with K|K
       ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,N]
       ·linarith only[C,D,A,P,h.pay.floor,R,O,az,G,M,J,N,K]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,j]
      ·linarith only[C,D,A,B,F,E,R,O,G,M,J,o,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
     ·rcases h.ucM with N|N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·rcases h.zero67 with K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,N,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,N,K,x]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,N,K]
       ·linarith only[C,D,A,E,R,m,O,G,M,J,U,N,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,N,K]
      ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,N]
      ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,j]
      ·linarith only[C,D,A,B,E,R,s,O,G,M,J,U,N]
      ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,N]
      ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,N]
     ·linarith only[C,D,A,B,E,R,s,O,G,M,J,o,U]
     ·rcases h.zero67 with N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,N,K]
       ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,K]
       ·linarith only[C,D,A,I,un,R,s,m,O,hz.hw,G,M,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,N,j,K]
       ·linarith only[C,D,A,I,R,s,m,O,hz.hw,G,M,J,K]
       ·linarith only[C,D,A,E,I,R,s,O,G,M,J,K,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,K]
       ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,K]
      ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,N]
      ·linarith only[C,D,A,F,E,I,R,O,hz.hw,G,M,J,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
     ·rcases h.zero67 with N|N|N|⟨N,j⟩|N|N|N
      ·linarith only[J,N]
      ·linarith only[V,N]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,N,K]
       ·linarith only[C,D,A,B,E,I,R,s,O,G,M,J,K]
       ·linarith only[C,D,A,I,un,R,s,m,O,hz.hw,G,M,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·rcases h.ucM with K|K|K|K|⟨K,x⟩|K|K|K
       ·linarith only[J,K]
       ·linarith only[V,K]
       ·linarith only[C,D,A,B,E,R,O,G,M,J,U,j,K]
       ·linarith only[C,D,A,I,R,s,m,O,hz.hw,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,x]
       ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
       ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,K]
      ·linarith only[C,D,A,B,F,E,R,O,G,M,J,U,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
      ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,N]
   ·linarith only[C,D,B,E,P,d,h.pay.floor,un,yn,ya,m,O,G,YG]
  ·obtain ⟨YA,M⟩:=ugc (mix) G (by decide)
   rcases h.noGPay with S|⟨S,l⟩|S
   ·linarith only[C,D,A,B,P,um,R,s,O,az,G,M,S]
   ·rcases h.cash67 with J|⟨J,V⟩
    ·linarith only[S,J]
    ·linarith only[C,D,A,B,E,h.pay.floor,yn,ya,s,m,O,G,M,V]
   ·rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩
    ·linarith only[C,D,A,B,av,s,m,O,az,G,M,S,V]
    ·linarith only[C,D,W,f,I,un,R,s,m,G,M,S,V]
    ·linarith only[C,D,A,B,F,E,I,R,O,G,M,J,U]
    ·linarith only[C,D,W,f,B,I,un,R,m,O,G,M,U]
    ·linarith only[C,D,B,F,E,R,s,O,G,M,J,o,U]
    ·linarith only[C,D,f,I,un,R,ue,s,m,G,M,S,U]
    ·linarith only[C,D,W,f,I,un,R,s,m,G,M,S,U]
  ·obtain ⟨YA,M⟩:=ugT (mix) G (by decide)
   linarith only[C,D,A,B,E,h.pay.floor,av,rb,s,m,O,G,M]
  ·rcases uqo (mix) G (by decide) with ⟨YA,M,YG⟩|⟨YA,M,YG⟩|⟨YA,M⟩
   ·linarith only[C,D,f,P,R,uv,uk,s,kz,YH,G,YG]
   ·rcases ubS h.q.hp (by decide) (3) with S|S
    ·linarith only[B,s,YH,G,S]
    ·linarith only[C,D,f,P,R,uv,uk,s,kz,G,YG,S]
   ·rcases ubS h.q.hp (by decide) (7) with S|S
    ·linarith only[B,s,YH,YA,S]
    ·rcases h.cash67 with J|⟨J,V⟩
     ·rcases h.vCases with N|⟨N,j,g,YE,YK,YJ⟩
      ·rcases ubV hb0 (by decide) (-3) with K|K
       ·linarith only[C,D,W,f,h.q.hK,P,R,YH,M,J,N,K]
       ·rcases step53 k (0) with Q|Q
        ·linarith only[C,D,f,B,h.b0,h.so,P,R,M,S,J,K,Q]
        ·linarith only[C,D,W,f,P,R,YA,M,S,J,N,Q]
      ·rcases h.neg hz with K|⟨K,x⟩
       ·linarith only[C,D,f,P,d,s,kz,YA,M,N,YJ,K]
       ·linarith only[C,D,f,P,d,s,kz,YA,M,N,YJ,x]
     ·rcases h.fix with N|⟨N,j,g⟩
      ·linarith only[J,N]
      ·linarith only[C,D,W,f,P,av,uk,YA,M,S,V,j,g]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 Q W hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,d,R,P,S,s,x,g,j,m,ay,O,rb⟩:=h.basics
  have B:=h.q.he.2
  have C:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hL
  have J:=h.pay.pole.1
  have U:=h.so
  have V:=h.b0
  have n:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨A,N⟩|⟨A,N⟩|⟨A,N,f⟩|⟨A,N,f⟩|⟨A,N⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨K,F⟩|⟨K,F,M⟩
   ·rcases hf with I|I
    ·linarith only[E,B,D,V,U,C,J,P,s,O,Q,W,F,I]
    ·linarith only[E,B,D,n,V,U,C,J,o,S,O,Q,A,F,I]
   ·rcases hf with I|I
    ·linarith only[E,B,D,h.q.hv.2,V,U,C,R,P,O,Q,A,M,I]
    ·linarith only[E,B,D,n,V,U,C,J,S,j,m,O,Q,A,M,I]
  ·obtain ⟨K,F,M⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with I|I
   ·linarith only[E,B,D,h.q.hv.2,V,U,C,R,P,O,Q,A,M,I]
   ·linarith only[E,B,D,n,V,U,C,J,S,j,m,O,Q,A,M,I]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨K,F,M⟩|⟨K,F⟩
   ·linarith only[B,D,V,U,C,R,P,O,W,gr,her,K,F,M]
   ·linarith only[E,B,D,h.pay.floor,R,P,S,O,W,hw,gr,her,K,F]
  ·obtain ⟨K,F⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[E,B,D,h.pay.floor,R,P,S,O,W,hw,gr,her,A,F]
  ·obtain ⟨K,F⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[E,B,D,h.pay.floor,R,P,S,O,W,hw,gr,her,A,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev j ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,d,g,uk,ur,ue,l,m,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hv.1
  have J:=h.so
  have O:=h.b0
  have S:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step j with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with N|N
    ·linarith only[C,B,E,I,O,J,A,D,g,l,m,j,hs,hL,wx0,wx3,N]
    ·linarith only[C,B,E,O,J,A,D,un,d,j,hs,hL,wx0,wx3,N]
   ·rcases nu with N|N
    ·linarith only[C,B,E,I,O,J,A,D,g,l,m,j,hs,wx0,wx1,wx7,N]
    ·linarith only[C,B,E,O,J,A,D,un,d,j,hs,wx0,wx1,wx7,N]
   ·rcases nu with N|N
    ·linarith only[C,B,E,I,O,J,A,D,g,l,m,j,hs,wx0,wx1,wx7,N]
    ·rcases ubS h.q.hp (by decide) (7) with V|V
     ·rcases h.cash67 with Q|⟨Q,f⟩
      ·linarith only[C,B,S,O,J,A,n,j,hs,wx0,wx1,wx7,N,V,Q]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with U|U
       ·rcases step53 b (0) with K|K
        ·linarith only[C,B,O,J,A,d,j,ie,hs,wx0,wx1,wx7,N,V,Q]
        ·linarith only[C,B,I,h.bi,J,A,um,g,j,hk,wx0,wx1,wx7,N,f,K]
       ·rcases step53 b (0) with K|K
        ·rcases step53 a (6) with P|P
         ·linarith only[C,B,S,O,J,A,d,j,hs,wx0,wx1,wx7,N,V,Q]
         ·linarith only[C,B,I,O,J,A,um,j,hs,wx0,wx1,wx7,N,V,f,P]
        ·linarith only[C,B,I,h.bi,J,A,um,m,j,hk,wx0,wx1,wx7,N,f,U,K]
     ·rcases h.vCases with Q|⟨Q,f,YL,YK,YJ,YE⟩
      ·linarith only[C,B,E,O,J,A,um,n,hs,F,wx1,wx7,V,Q]
      ·linarith only[C,B,E,S,O,J,A,D,hs,F,wx1,wx7,V,YE]
   ·rcases nu with N|N
    ·linarith only[C,B,E,O,J,A,D,un,g,ue,hs,rv,lmu,F,wx5,N]
    ·rcases uca nuq with V|⟨V,YM⟩
     ·linarith only[C,B,E,O,J,A,D,un,d,hs,F,wx0,wx5,N,V]
     ·rcases h.cash67 with Q|⟨Q,f⟩
      ·rcases h.vCases with U|⟨U,s,YD,YC,YI,YB⟩
       ·rcases step53 e (0) with K|K
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
         ·linarith only[C,E,h.q.hr,A,n,uk,ie,hs,F,wx0,wx5,Q,K]
         ·linarith only[C,E,O,J,A,h.limit,n,m,ie,hs,F,wx0,wx5,Q,K,P]
        ·rcases step53 k (0) with P|P
         ·rcases step53 i (0) with W|W
          ·linarith only[I,O,J,re,hk,K,P,W]
          ·rcases step53 k (-1) with o|o
           ·linarith only[I,S,O,J,re,ie,hk,o]
           ·linarith only[C,B,S,A,re,n,hk,F,wx0,wx5,Q,W,o]
         ·linarith only[C,B,E,A,re,n,hk,F,wx0,wx5,Q,U,P]
       ·rcases ubS h.q.hp (by decide) (0) with K|K
        ·linarith only[B,rv,U,K]
        ·rcases step53 k (2) with P|P
         ·linarith only[E,ie,hk,U,YC,K,P]
         ·linarith only[C,B,E,S,A,D,hk,F,wx0,wx5,YB,K,P]
      ·rcases h.fix with U|⟨U,s,YD⟩
       ·linarith only[Q,U]
       ·rcases h.uCases with K|⟨K,YH,YA,YG,YF⟩
        ·rcases ubS h.modT (by decide) (0) with P|P
         ·linarith only[Q,K,P]
         ·rcases step53 k (0) with W|W
          ·linarith only[C,I,O,J,A,re,ue,hk,F,wx0,wx5,K,P,W]
          ·linarith only[C,B,E,A,ue,l,m,hk,F,wx0,wx5,f,s,K,W]
        ·linarith only[C,B,E,A,uk,ur,hk,F,wx0,wx5,f,s,K,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with x|x
   ·linarith only[B,E,I,O,J,A,D,g,l,m,cm,hs,hL,lmu,F,w71,x]
   ·linarith only[B,E,O,J,A,n,d,ue,cm,hs,rv,lmu,F,w71,x]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.2
  have D:=h.q.hv.1
  have I:=h.pay.pos
  have J:=h.q.hL
  have K:=h.q.hc
  have O:=high.w2
  have Q:=h.q.hi
  have R:=h.pay.pole.1
  have S:=h.b0
  have s:=h.so
  have YG:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨F,f,YH,Ym⟩|⟨F,f,YH⟩|⟨F,f,YH⟩|⟨F,f⟩|⟨F,f,YH,Ym⟩|⟨F,f,YH⟩|⟨F,f,YH,_⟩|⟨F,f⟩
   ·obtain ⟨o,U,g,YM⟩:=compatibleMain67x0 (extra) F (by decide)
    linarith only[D,C,YG,S,s,hg,hw,A,F]
   ·obtain ⟨o,U,g⟩:=compatibleMain67x1 (extra) F (by decide)
    linarith only[D,C,YG,S,s,hg,hw,A,F]
   ·obtain ⟨o,U,g⟩:=uqj (extra) F (by decide)
    linarith only[K,B,D,S,s,I,ut,av,hg,hw,A,la,F,f,g]
   ·obtain ⟨o,U⟩:=uqk (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (14) with N|N
    ·rcases h.vCases with M|⟨M,V,YE,YB,YI,YQ⟩
     ·rcases step53 i (0) with P|P
      ·linarith only[K,J,B,D,S,h.bi,I,R,av,hg,A,la,F,U,N]
      ·rcases ubS h.q.hp (by decide) (13) with j|j
       ·linarith only[B,D,C,YG,S,s,hg,A,F,j]
       ·rcases h.cash67 with n|⟨n,Yo⟩
        ·rcases h.ueM high with ⟨YD,YP⟩|YD|⟨YD,YP,YO,YV⟩|⟨YD,YP,YO,YV⟩
         ·linarith only[n,YD]
         ·linarith only[K,J,C,I,ut,ie,A,E,F,U,P,j,n,YD]
         ·linarith only[B,D,C,S,s,hg,A,F,N,YP]
         ·linarith only[B,D,S,s,hg,A,F,N,YO]
        ·rcases h.uCases with YD|⟨YD,YP,YO,YV,Ys⟩
         ·rcases ubS h.modT (by decide) (0) with YS|YS
          ·linarith only[n,YD,YS]
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YN|YN
           ·linarith only[K,J,C,I,ay,ie,A,E,F,U,P,j,YD,YS,YN]
           ·linarith only[B,D,C,S,s,ya,hg,A,F,N,YN]
         ·linarith only[B,D,C,S,s,hg,A,F,N,YO]
     ·linarith only[B,hg,A,F,N,V,YB]
    ·rcases h.vCases with M|⟨M,V,YE,YB,YI,YQ⟩
     ·linarith only[K,J,B,Q,S,s,I,um,ut,E,F,U,N,M]
     ·linarith only[K,J,Q,C,I,R,ie,A,E,F,U,N,V,YQ]
   ·obtain ⟨o,U,g,YM⟩:=uql (extra) F (by decide)
    rcases ubS h.q.hp (by decide) (12) with N|N
    ·linarith only[K,B,D,S,I,R,un,av,hg,A,la,F,f,YM,N]
    ·linarith only[K,B,Q,S,s,I,ut,av,hg,A,la,F,f,YM,N]
   ·obtain ⟨o,U,g⟩:=uqm (extra) F (by decide)
    rcases h.vCases with N|⟨N,W,YF,YC,YK,YT⟩
    ·rcases h.cash67 with M|⟨M,V⟩
     ·rcases ubS h.q.hp (by decide) (11) with P|P
      ·rcases step53 e (0) with j|j
       ·linarith only[D,YG,S,s,hg,ie,A,F,P,j]
       ·rcases ubS h.q.hp (by decide) (10) with n|n
        ·linarith only[B,D,C,YG,S,s,hg,A,F,n]
        ·linarith only[K,J,B,Q,S,s,I,ut,E,F,g,N,M,n]
      ·linarith only[K,J,B,Q,S,s,I,ut,E,F,g,N,M,P]
     ·rcases ubS h.q.hp (by decide) (11) with P|P
      ·rcases ubS h.q.hp (by decide) (10) with j|j
       ·linarith only[B,D,C,YG,S,s,hg,A,F,j]
       ·rcases h.uCases with n|⟨n,Yo,Yn,Yd,Yx⟩
        ·linarith only[K,J,B,Q,S,s,I,E,F,g,N,M,j,n]
        ·linarith only[B,D,C,S,s,hg,A,F,P,Yn]
      ·linarith only[K,J,B,Q,D,S,s,I,um,A,E,F,g,V,P]
    ·rcases ubS h.q.hp (by decide) (11) with M|M
     ·linarith only[B,hg,A,F,W,YC,M]
     ·linarith only[K,J,Q,C,R,h.pay.floor,ie,A,E,F,g,W,YT,M]
   ·obtain ⟨o,U,g,_⟩:=uiO (extra) F (by decide)
    rcases h.vCases with N|⟨N,W,YF,YC,YK,YT⟩
    ·rcases h.cash67 with M|⟨M,V⟩
     ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩
      ·linarith only[M,P]
      ·rcases step53 p (53) with j|j
       ·linarith only[K,D,C,ut,A,E,F,f,g,M,m,YA,d,j]
       ·rcases ubS h.q.hp (by decide) (10) with n|n
        ·linarith only[K,B,ut,yn,ya,hg,A,F,f,g,N,M,YA,j,n]
        ·linarith only[K,Q,ut,A,E,F,f,g,N,M,m,YA,d,n]
      ·linarith only[K,B,ut,yn,ya,A,lm,E,F,f,g,N,M,m,d]
      ·linarith only[K,D,C,ut,ie,A,lm,E,F,f,g,M,m,d]
      ·linarith only[K,D,C,ut,ie,A,lm,E,F,f,g,M,m,d]
     ·linarith only[K,B,I,h.pay.floor,av,yn,ya,A,lm,E,F,f,g,N,V]
    ·rcases h.ubv high with ⟨M,V⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB,YI⟩|⟨M,V,YE,YB,YI⟩
     ·linarith only[YK,M]
     ·linarith only[K,B,C,R,A,O,E,F,f,g,N,W,YT,YB]
     ·linarith only[B,Q,O,N,W,YE]
     ·linarith only[ie,O,N,W,V]
     ·linarith only[ie,O,N,W,V]
   ·obtain ⟨o,U⟩:=ued (extra) F (by decide)
    rcases se E F with ⟨N,W⟩|N
    ·simp only at W
     rcases h.vCases with M|⟨M,V,YE,YB,YI,YQ⟩
     ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩
      ·rcases h.cash67 with j|⟨j,YJ⟩
       ·linarith only[P,j]
       ·linarith only[K,J,B,C,h.pay.floor,av,A,O,lm,E,F,U,M,YJ]
      ·linarith only[K,J,B,D,C,ut,A,O,E,F,U,P,YA,d]
      ·linarith only[K,J,B,ut,yn,ya,A,lm,E,F,U,M,P,m,d]
      ·linarith only[K,J,D,C,ut,ie,A,lm,E,F,U,P,m,d]
      ·linarith only[K,J,D,C,ut,ie,A,lm,E,F,U,P,m,d]
     ·rcases h.ubv high with ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩
      ·linarith only[YI,P]
      ·linarith only[K,J,B,C,R,A,O,E,F,U,M,V,YQ,d]
      ·linarith only[B,Q,O,M,V,YA]
      ·linarith only[ie,O,M,V,m]
      ·linarith only[ie,O,M,V,m]
    ·rcases h.ubv high with ⟨M,V⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB,YI⟩|⟨M,V,YE,YB,YI⟩
     ·linarith only[K,J,B,D,C,h.pay.floor,av,A,O,lm,E,U,N,V]
     ·linarith only[K,J,B,D,C,ut,A,O,E,U,N,M,YE,YB]
     ·linarith only[K,J,B,ut,uv,ie,A,O,high.w5,E,U,N,M,YB]
     ·linarith only[K,J,B,D,ut,ie,A,lm,E,U,N,M,V,YB]
     ·linarith only[K,J,D,C,ut,ie,A,lm,E,U,N,M,V,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 E with l|⟨l,YR⟩|l
   ·linarith only[J,B,Q,D,S,s,I,ut,av,A,la,E,x,y2,l]
   ·linarith only[B,Q,D,S,s,I,ut,av,A,la,E,x,y2,l,YR]
   ·rcases h.vCases with o|⟨o,U,g,YM,Yj,YU⟩
    ·rcases h.ubv high with ⟨N,W⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC,YK⟩|⟨N,W,YF,YC,YK⟩
     ·rcases h.cash67 with M|⟨M,V⟩
      ·linarith only[N,M]
      ·linarith only[J,B,Q,I,av,yn,ya,A,lm,E,x,y2,l,o,V]
     ·rcases ubS h.q.hp (by decide) (20) with M|M
      ·linarith only[B,D,C,YG,lm,E,M]
      ·rcases step53 i (0) with P|P
       ·linarith only[J,ut,yn,ya,A,lm,E,x,y2,l,o,N,YF,YC,P]
       ·linarith only[J,B,C,I,ut,A,E,x,y2,l,N,W,M,P]
     ·rcases ubS h.q.hp (by decide) (20) with M|M
      ·linarith only[B,C,YG,lm,E,W,M]
      ·rcases step53 i (0) with P|P
       ·rcases h.ueM high with ⟨j,YJ⟩|j|⟨j,YJ,Yf,YW⟩|⟨j,YJ,Yf,YW⟩
        ·linarith only[N,j]
        ·rcases ubS h.q.hp (by decide) (21) with n|n
         ·rcases step53 k (45) with YD|YD
          ·linarith only[A,O,lm,E,l,W,P,n,YD]
          ·linarith only[J,B,S,h.bi,ut,A,lm,E,x,y2,o,N,YC,M,YD]
         ·linarith only[Q,A,E,o,W,YF,j,n]
        ·linarith only[J,ut,A,E,x,y2,l,o,N,W,P,YJ,Yf,YW]
        ·rcases ubS h.q.hp (by decide) (21) with n|n
         ·linarith only[B,lm,E,P,YJ,n]
         ·linarith only[J,B,S,h.bi,I,ut,high.w5,E,x,y2,l,o,N,n]
       ·linarith only[B,o,W,P]
     ·linarith only[J,D,C,ut,ie,A,lm,E,x,y2,l,N,W,YC]
     ·linarith only[J,D,C,ut,ie,A,lm,E,x,y2,l,N,W,YC]
    ·rcases h.ubv high with ⟨N,W⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC,YK⟩|⟨N,W,YF,YC,YK⟩
     ·linarith only[Yj,N]
     ·rcases ubS h.q.hp (by decide) (21) with M|M
      ·linarith only[B,C,A,O,E,o,U,M]
      ·linarith only[J,Q,C,R,ie,A,E,x,y2,l,U,YU,YC,M]
     ·linarith only[B,Q,O,o,U,YF]
     ·linarith only[ie,O,o,U,W]
     ·linarith only[ie,O,o,U,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 E with l|⟨l,YR,Yg⟩|l
   ·linarith only[J,B,Q,D,S,s,I,ut,av,cm,A,la,E,y2,l]
   ·rcases h.vCases with o|⟨o,U,g,YM,Yj,YU⟩
    ·linarith only[B,Q,D,S,I,ut,av,cm,A,lm,la,E,y2,l,YR]
    ·linarith only[B,Q,I,R,cm,A,O,E,y2,l,YR,o,U,YU]
   ·linarith only[J,B,C,I,h.pay.floor,ut,av,cm,A,O,lm,E,y2,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[J,B,Q,S,I,R,ut,av,A,O,lm,la,E,x,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5014 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F5014 z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,cast75xh325k6⟩
 dsimp only [F5014,holds,coords,R5014,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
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
theorem LF5194 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤T0 256 z d+C*z.mix):F5194 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp495k1:Rules53 .p 64 ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have G:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.pay.pos
  have O:=h.q.hr
  have P:=h.limit
  have R:=h.q.he.2
  have S:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,s,Q,kz,YB,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,F,V,g⟩|⟨D,F,V,g,x⟩|⟨D,F⟩|⟨D,F,V⟩|⟨D,F⟩|⟨D,F,V⟩|⟨D,F,V⟩|⟨D,F⟩
  ·rcases h.vCases with W|⟨W,n,d,l,YI,YH⟩
   ·rcases ubS h.q.hp (by decide) (0) with m|m
    ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩
     ·linarith only[A,E,B,J,K,re,s,Q,YB,D,F,V,g,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
      ·linarith only[A,E,h.q.hK,J,K,re,o,Q,D,F,V,g,W,M]
      ·linarith only[A,E,J,K,P,re,o,ya,Q,D,F,V,g,W,M,N]
     ·linarith only[R,D,m,U,f]
     ·linarith only[R,D,m,U,f]
     ·linarith only[R,D,m,U,f]
     ·linarith only[R,D,m,U,f]
     ·linarith only[R,D,m,U,f]
    ·linarith only[A,E,J,h.so,K,o,uk,Q,D,F,V,g,W,m]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
    ·linarith only[A,E,J,K,S,un,ez,s,kz,D,F,V,g,W]
    ·linarith only[ya,n,m]
  ·rcases h.ucJ with ⟨W,n⟩|⟨W,n⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩
   ·linarith only[A,E,J,K,un,ue,s,Q,YB,D,F,V,x,W]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
    ·linarith only[A,E,B,J,K,un,o,s,Q,kz,D,F,V,x]
    ·linarith only[A,E,B,J,K,P,un,o,ya,s,Q,D,F,V,x,m]
   ·linarith only[A,R,E,J,K,o,ez,Q,D,F,V,x,W,n,d]
   ·linarith only[A,R,E,J,K,o,ez,Q,D,F,V,x,W,n,d]
   ·linarith only[A,R,E,J,K,o,ez,Q,D,F,V,x,W,n,d]
   ·linarith only[A,R,E,B,J,o,Q,D,F,V,x,W,n,d,l]
   ·linarith only[A,E,B,J,o,ez,Q,D,F,V,x,W,n,d,l]
  ·rcases h.noGPay with W|⟨W,n⟩|W
   ·linarith only[A,G,I,C,B,J,K,um,o,ez,Q,az,D,F,W]
   ·linarith only[A,G,I,C,B,O,J,h.pay.floor,yn,ya,ez,s,Q,D,F,n]
   ·rcases h.vCases with m|⟨m,YA,YG,YF,YD,YE⟩
    ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩
     ·linarith only[A,G,I,C,B,h.q.hv.2,O,J,av,s,Q,D,F,W,U]
     ·linarith only[A,G,I,R,J,P,un,o,ue,ez,D,F,W,m,U]
     ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,j]
     ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[U,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,YC]
      ·linarith only[A,G,I,C,E,B,O,J,o,Q,D,F,M,j,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
     ·linarith only[A,G,I,B,J,re,un,o,ue,yn,ya,Q,D,F,f,j]
     ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[U,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,YC]
      ·linarith only[A,G,I,C,E,B,O,J,o,Q,D,F,M,j,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
     ·rcases h.zero67 with N|N|N|⟨N,YC⟩|N|N|N
      ·linarith only[M,N]
      ·linarith only[U,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,YC]
      ·linarith only[A,G,I,C,E,B,O,J,o,Q,D,F,M,j,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
      ·linarith only[A,G,I,C,E,B,O,J,P,o,Q,D,F,M,N]
    ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩
     ·linarith only[YD,M]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,W,m,YA,U]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,m,YA,f,j]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,m,YA,f,j]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,m,YA,f,j]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,m,YA,f,j]
     ·linarith only[A,G,I,C,E,J,S,un,s,D,F,m,YA,f,j]
  ·linarith only[A,G,I,C,B,J,h.pay.floor,o,rb,ez,s,Q,az,D,V]
  ·rcases h.noGPay with W|⟨W,n⟩|W
   ·linarith only[C,B,h.q.hv.2,h.b0,h.so,az,hz.hw,D,W]
   ·linarith only[A,G,I,C,B,O,J,h.pay.floor,yn,ya,ez,s,Q,D,F,n]
   ·linarith only[A,G,I,C,B,J,S,o,av,ez,s,Q,D,F,W]
  ·linarith only[A,G,R,E,J,K,o,uk,ez,kz,YB,D,F,V]
  ·linarith only[A,G,I,R,E,J,K,o,uk,ez,kz,YB,D,V]
  ·linarith only[A,G,I,R,E,J,K,o,uk,ez,kz,YB,D,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,o,Q,W,R,m,n,s,U,V,g,N,d⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have K:=h.q.hv.2
  have O:=h.q.hL
  have S:=h.b0
  have f:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩
  ·rcases hf with D|D
   ·linarith only[O,I,F,K,S,h.so,C,B,Q,m,N,M,P,A,D]
   ·linarith only[O,I,f,F,h.q.hv.1,S,h.so,C,B,R,U,V,N,M,E,A,D]
  ·rcases hf with D|D
   ·linarith only[O,I,F,K,S,h.so,C,Q,W,N,M,P,A,J,D]
   ·linarith only[O,I,f,F,h.q.hv.1,S,h.so,C,B,R,U,V,N,M,A,J,D]
  ·rcases hf with D|D
   ·linarith only[I,F,K,S,h.so,C,Q,W,N,M,P,E,A,J,D]
   ·linarith only[I,f,F,S,C,B,j,R,N,M,P,ef,E,A,J,D]
  ·linarith only[O,I,F,K,h.bi,B,h.pay.floor,Q,R,N,P,hw,gr,her,E,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S m hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,W,n,f,s,o,ue,V,U,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.he.1
  have I:=h.q.hc
  have O:=h.so
  have P:=h.b0
  have R:=h.q.hv.1
  have d:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,N,Q⟩|⟨D,J,N,Q⟩|⟨D,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,A,B,f,V,U,S,hs,hL,hX,D,J,E]
    ·linarith only[I,C,d,P,O,A,W,n,S,m,hs,hL,hX,D,J,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,A,B,f,V,U,S,hs,D,J,N,Q,E]
    ·linarith only[I,C,d,P,O,A,W,n,S,m,hs,D,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,R,P,O,A,B,f,V,U,S,hs,D,J,N,Q,E]
    ·linarith only[I,C,d,P,O,A,W,n,S,m,hs,D,J,N,Q,E]
   ·rcases nu with E|E
    ·linarith only[I,F,C,h.q.hs,P,O,A,B,f,V,U,hs,rv,lmu,xmu,K,N,E]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
     ·linarith only[I,F,C,h.q.hs,h.bi,A,B,s,o,hs,rv,K,D,J,N]
     ·linarith only[I,C,P,O,A,h.limit,W,o,U,m,hs,rv,K,D,J,N,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[F,C,R,P,O,A,B,f,V,U,x,hs,hL,lmu,xmu,K,y,D]
   ·linarith only[F,C,P,O,A,B,W,s,x,hs,rv,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.pay.pos
  have D:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.hv.1
  have M:=h.pay.pole.1
  have N:=h.q.hi
  have O:=h.q.hL
  have S:=high.w2
  have U:=h.bi
  have f:=h.b0
  have n:=h.so
  have YC:=h.q.he.2
  have YH:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,F,R,d⟩|⟨E,F,R⟩|⟨E,F,R⟩|⟨E,F⟩|⟨E,F,R,d⟩|⟨E,F,R⟩|⟨E,F,R,_⟩|⟨E,F⟩
   ·linarith only[J,YH,h.q.ha,f,n,hg,hw,A,E]
   ·linarith only[J,YH,h.q.ha,f,n,hg,hw,A,E]
   ·linarith only[B,I,J,f,n,C,M,av,yn,ya,hg,ie,hw,A,E,F,R]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
    ·rcases h.vCases with Q|⟨Q,j,YD,l,YG,YF⟩
     ·rcases ubS h.q.hp (by decide) (28) with P|P
      ·linarith only[B,O,I,YC,J,h.q.ha,f,n,C,s,av,hg,A,E,F,P]
      ·linarith only[B,O,I,D,N,f,n,C,s,av,A,K,E,F,Q,P]
     ·linarith only[B,O,I,N,f,n,C,M,hg,ie,A,E,F,Q,j,YF]
    ·linarith only[B,O,I,D,N,J,f,n,C,s,av,ya,hg,A,E,F,W]
   ·rcases ubS h.q.hp (by decide) (25) with W|W
    ·linarith only[B,J,f,n,C,M,av,yn,ya,hg,A,la,E,F,R,d,W]
    ·rcases h.vCases with Q|⟨Q,j,YD,l,YG,YF⟩
     ·rcases h.ueM high with ⟨P,V⟩|P|⟨P,V,x,m⟩|⟨P,V,x,m⟩
      ·linarith only[B,D,N,f,n,C,av,A,K,E,F,R,d,W,Q,P]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
       ·linarith only[B,D,N,U,C,s,av,A,K,E,F,R,d,W,Q,P]
       ·linarith only[ya,P,o]
      ·rcases ubS h.q.hp (by decide) (26) with o|o
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
        ·linarith only[ay,V,g]
        ·linarith only[B,N,J,f,n,C,s,ya,hg,A,E,F,R,d,P,o,g]
       ·linarith only[B,D,N,f,n,C,s,K,E,F,R,d,Q,P,o]
      ·linarith only[B,YC,J,YH,f,n,h.pay.floor,s,hg,A,E,F,R,d,P,x]
     ·linarith only[B,N,U,C,M,ie,A,K,E,F,R,d,W,Q,j,YF]
   ·rcases h.vCases with W|⟨W,YE,YN,YL,YM,YJ⟩
    ·rcases ubS h.q.hp (by decide) (22) with Q|Q
     ·rcases step53 i (0) with P|P
      ·linarith only[B,O,J,f,C,s,av,yn,ya,hg,A,la,E,F,R,Q,P]
      ·linarith only[B,O,J,f,C,s,av,yn,ya,hg,ie,A,la,E,F,R,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
      ·linarith only[B,O,D,N,U,C,s,av,ay,A,K,E,F,R,W,Q,P]
      ·linarith only[B,O,D,N,J,f,n,C,s,av,ya,hg,A,E,F,R,P]
    ·rcases ubS h.q.hp (by decide) (22) with Q|Q
     ·linarith only[YC,hg,A,E,YE,YL,Q]
     ·linarith only[B,O,N,U,C,M,ie,A,K,E,F,R,W,YE,YJ,Q]
   ·rcases h.vCases with W|⟨W,YE,YN,YL,YM,YJ⟩
    ·rcases h.ubv high with ⟨Q,j⟩|⟨Q,j,YD,l⟩|⟨Q,j,YD,l⟩|⟨Q,j,YD,l,YG⟩|⟨Q,j,YD,l,YG⟩
     ·linarith only[B,I,D,U,h.pay.floor,av,ie,A,S,lm,K,E,F,R,W,j]
     ·rcases ubS h.q.hp (by decide) (21) with P|P
      ·linarith only[B,I,J,U,s,yn,ya,A,S,lm,K,E,F,R,Q,l,P]
      ·linarith only[B,I,D,N,U,s,A,K,E,F,R,W,Q,j,l,P]
     ·linarith only[B,I,N,U,s,yn,ya,A,lm,K,E,F,R,W,Q,j,l]
     ·linarith only[B,I,D,U,s,ie,A,lm,K,E,F,R,W,Q,j,l]
     ·linarith only[B,I,D,U,s,ie,A,lm,K,E,F,R,W,Q,j,l]
    ·linarith only[B,I,N,U,M,h.pay.floor,ie,A,S,K,E,F,R,W,YE,YJ]
   ·rcases se K E with ⟨W,YE⟩|W
    ·simp only at YE
     rcases h.vCases with Q|⟨Q,j,YD,l,YG,YF⟩
     ·rcases h.ubv high with ⟨P,V⟩|⟨P,V,x,m⟩|⟨P,V,x,m⟩|⟨P,V,x,m,YI⟩|⟨P,V,x,m,YI⟩
      ·linarith only[B,O,I,D,U,h.pay.floor,av,ie,A,S,lm,K,E,F,Q,V]
      ·rcases ubS h.q.hp (by decide) (21) with o|o
       ·rcases step53 i (0) with g|g
        ·linarith only[B,O,I,J,U,s,yn,ya,hg,A,E,F,P,x,m,o,g]
        ·linarith only[B,O,I,YC,YH,U,s,yn,ya,A,K,E,F,P,V,m,g]
       ·linarith only[B,O,I,D,N,U,s,A,K,E,F,Q,P,V,m,o]
      ·rcases ubS h.q.hp (by decide) (21) with o|o
       ·rcases step53 e (0) with g|g
        ·linarith only[N,hg,S,lm,V,x,o,g]
        ·linarith only[B,O,I,h.q.ha,U,s,A,lm,K,E,F,Q,P,V,m,g]
       ·linarith only[B,O,I,N,U,s,A,high.w5,K,E,F,Q,P,V,m,o]
      ·linarith only[B,O,I,D,U,s,ie,A,lm,K,E,F,Q,P,V,m]
      ·linarith only[B,O,I,D,U,s,ie,A,lm,K,E,F,Q,P,V,m]
     ·rcases h.ubv high with ⟨P,V⟩|⟨P,V,x,m⟩|⟨P,V,x,m⟩|⟨P,V,x,m,YI⟩|⟨P,V,x,m,YI⟩
      ·linarith only[YG,P]
      ·linarith only[B,O,I,N,U,M,ie,A,S,K,E,F,Q,j,YF,m]
      ·linarith only[YC,N,S,Q,j,x]
      ·linarith only[ie,S,Q,j,V]
      ·linarith only[ie,S,Q,j,V]
    ·linarith only[B,O,I,D,J,U,h.pay.floor,s,av,ie,A,S,lm,K,F,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with YA|⟨YA,YK⟩|YA
   ·linarith only[O,I,D,N,J,f,n,C,M,av,yn,ya,A,K,YB,y,YA]
   ·linarith only[I,D,N,J,f,n,C,M,av,yn,ya,A,K,YB,y,YA,YK]
   ·linarith only[O,I,D,J,U,h.pay.floor,s,av,ie,A,S,lm,K,YB,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with YA|⟨YA,YK,YO⟩|YA
   ·linarith only[O,I,D,N,J,f,n,C,M,av,yn,ya,cm,A,K,y,YA]
   ·linarith only[D,N,U,C,M,s,av,cm,A,S,lm,K,y,YA,YK,YO]
   ·linarith only[O,I,D,J,U,h.pay.floor,s,av,cm,ie,A,S,lm,K,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,I,D,N,J,f,n,C,M,av,yn,ya,cm,A,S,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5154 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F5154 z:=by
 have h:=pay ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩ ⟨by decide,by decide,by decide,cast75xp495k1⟩
 dsimp only [F5154,holds,coords,R5154,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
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
theorem LF5143 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F5143 z:=by change (0:ℚ)≤0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75tj394k0:uAos .skip 64 ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ 0 1263574:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.cz
  have E:=h.q.hL
  have F:=h.pay.pos
  have G:=h.q.hv.1
  have I:=h.q.he.2
  have J:=h.q.hi
  have N:=h.bi
  have U:=h.q.hv.2
  have o:=h.so
  have s:=h.limit
  have x:=h.b0
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,j,P,kz,YA,l,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,O,YC,YB⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩
  ·have S:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.ucJ with ⟨D,M⟩|⟨D,M⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩
   ·linarith only[B,d,J,N,C,F,g,ue,j,P,A,O,S,D]
   ·rcases ubS h.q.hp (by decide) (0) with K|K
    ·linarith only[B,J,h.q.hs,N,C,F,re,f,j,P,A,O,S,D]
    ·linarith only[B,d,J,N,C,F,f,uv,P,A,O,S,D,K]
   ·linarith only[B,I,J,N,C,F,f,W,P,A,O,S,D,M,R]
   ·linarith only[B,I,J,N,C,F,f,W,P,A,O,S,D,M,R]
   ·linarith only[B,I,J,N,C,F,f,W,P,A,O,S,D,M,R]
   ·linarith only[B,I,G,N,C,f,W,P,A,O,S,D,M,R,Q]
   ·linarith only[B,G,N,o,C,f,W,P,A,O,S,D,M,R,Q]
  ·have S:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.ucJ with ⟨D,M⟩|⟨D,M⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩
   ·linarith only[B,E,G,h.q.hr,N,C,h.pay.floor,av,W,j,P,hz.hw,A,S,M]
   ·linarith only[B,E,U,N,C,s,f,uv,rb,W,j,A,S,D,M]
   ·linarith only[B,E,d,G,U,h.q.hr,N,C,s,f,P,A,S,D,Q]
   ·linarith only[B,E,I,G,N,C,s,g,f,W,j,P,A,S,Q]
   ·linarith only[B,E,G,U,h.q.hr,N,C,f,W,P,A,S,D,R,Q]
   ·rcases h.noGPay with K|⟨K,V⟩|K
    ·linarith only[B,E,G,U,N,C,F,f,W,hz.hw,A,S,D,Q,K]
    ·linarith only[D,K]
    ·linarith only[B,E,J,N,C,s,g,f,W,j,P,A,S,Q,K]
   ·linarith only[B,E,I,J,N,C,s,g,f,W,j,P,A,S,Q]
  ·have S:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with D|⟨D,M⟩|D
   ·linarith only[d,G,U,x,o,l,hz.hw,A,D]
   ·linarith only[B,E,G,h.q.hr,N,C,h.pay.floor,av,W,j,P,hz.hw,A,S,M]
   ·linarith only[B,E,U,N,C,re,f,W,j,P,l,hz.hw,A,S,D]
  ·have S:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[B,E,U,N,C,h.pay.floor,um,rb,W,j,P,l,hz.hw,A,S]
  ·have S:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (7) with D|D
   ·linarith only[G,W,YA,A,D]
   ·rcases h.ucJ with ⟨K,V⟩|⟨K,V⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩
    ·linarith only[B,E,J,x,o,C,F,av,uk,W,A,S,D,K,V]
    ·linarith only[B,E,x,N,o,C,F,f,W,kz,A,S,D,K]
    ·linarith only[B,E,I,J,x,o,C,F,f,W,A,S,K,V,m]
    ·linarith only[B,E,I,J,x,o,C,f,W,A,S,K,V,m,n]
    ·linarith only[B,E,I,J,x,o,C,F,f,W,A,S,K,V,m]
    ·linarith only[B,E,I,J,x,o,C,f,W,A,S,K,V,m,n]
    ·linarith only[B,E,I,G,x,o,C,f,W,A,S,K,V,m,n]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 F K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,O,J,Q,f,U,j,R,S,o,M,n⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hL
  have P:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  have I:-128≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩
  ·linarith only[E,D,h.b0,h.so,h.cz,P,A,O,J,M,F,K,her,B,I]
  ·linarith only[E,D,h.b0,h.so,h.cz,P,A,O,J,M,F,K,her,B,I]
  ·linarith only[E,D,h.bi,h.so,h.cz,P,A,O,J,M,F,K,ef,her,I]
  ·linarith only[E,D,h.q.hv.2,h.bi,h.cz,A,h.pay.floor,J,Q,M,F,K,hw,her,B,I]
  ·linarith only[E,D,h.q.hv.2,h.bi,h.cz,A,h.pay.floor,J,Q,M,F,K,hw,her,B,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,f,um,s,m,j,uk,g,n,V,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have F:=h.q.hi
  have K:=h.q.hc
  have P:=h.so
  have Q:=h.cz
  have R:=h.b0
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 J
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨E,N⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U⟩,O⟩
   ·rcases nu with I|I
    ·linarith only[K,C,F,d,R,P,Q,B,A,j,V,W,S,hk,hL,E,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,f,m,S,hk,hL,E,O,I]
   ·rcases nu with I|I
    ·linarith only[K,C,F,d,R,P,Q,B,A,j,V,W,S,hk,E,N,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,f,m,S,hk,E,N,O,I]
   ·rcases nu with I|I
    ·linarith only[K,C,F,d,R,P,Q,B,A,j,V,W,S,hk,E,N,O,I]
    ·linarith only[K,C,F,R,P,Q,B,A,f,m,S,hk,E,N,O,I]
   ·linarith only[K,F,R,P,Q,B,l,s,g,n,hk,rv,J,E,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have O:=rest3 (by omega)
   norm_num[urn,urj] at O
   rcases nu with E|E
   ·linarith only[C,F,h.bi,P,Q,B,A,f,j,n,V,W,x,hs,lmu,J,O,E]
   ·linarith only[C,F,R,P,Q,B,A,s,n,x,hk,rv,lmu,J,O,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,f,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have J:=h.q.hc
  have M:=h.q.hv.2
  have N:=h.cz
  have P:=high.w2
  have R:=h.q.hL
  have S:=h.q.hi
  have U:=h.b0
  have s:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with I|⟨I,W⟩|⟨I,W⟩|⟨I,W⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm I
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,K,m,YC⟩|⟨B,K,m⟩|⟨B,K,m⟩|⟨B,K⟩|⟨B,K,m,YC⟩|⟨B,K,m⟩|⟨B,K,m,_⟩|⟨B,K⟩
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    linarith only[F,M,h.q.ha,U,h.so,d,hw,A,B]
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    linarith only[F,M,h.q.ha,U,h.so,d,hw,A,B]
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    linarith only[J,C,F,U,h.so,N,E,f,n,d,hw,A,la,B,K,Q]
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    linarith only[J,R,C,S,F,U,N,E,D,f,n,d,A,la,B,Q]
   ·have Q:-64≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (25) with O|O
    ·linarith only[J,C,F,U,N,E,D,f,n,d,A,la,B,K,Q,O]
    ·linarith only[J,S,M,U,h.so,N,E,f,uv,ie,I,B,K,Q,O]
   ·have Q:64≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (22) with O|O
    ·rcases h.cash67 with o|⟨o,YB⟩
     ·linarith only[J,R,C,S,F,U,N,E,f,yn,ya,d,A,la,B,Q,o]
     ·rcases ubS h.modT (by decide) (0) with YA|YA
      ·linarith only[C,F,M,U,h.so,n,d,A,B,O,o,YA]
      ·linarith only[J,R,C,S,F,U,N,E,n,yn,ya,d,A,la,B,Q,YA]
    ·linarith only[J,R,S,U,h.so,N,E,D,f,uv,ie,I,B,Q,O]
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    rcases h.ubv high with ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YE⟩|⟨O,V,g,j,YE⟩
    ·linarith only[J,M,s,N,h.pay.floor,uv,n,ie,A,P,l,I,B,K,Q,V]
    ·rcases h.vCases with o|⟨o,YB,YI,YH,YG,YD⟩
     ·linarith only[J,C,F,s,N,f,A,P,I,B,K,Q,O,V,g,j]
     ·linarith only[J,C,M,s,N,D,A,P,I,B,K,Q,j,o,YB,YD]
    ·linarith only[J,C,M,s,N,un,f,uv,A,P,high.w5,I,B,K,Q,j]
    ·linarith only[J,F,M,s,N,f,ie,A,l,I,B,K,Q,O,V,j]
    ·linarith only[J,C,F,s,N,f,ie,A,l,I,B,K,Q,O,V,j]
   ·have Q:-128≤yJ:=by clear * - jm B;omega
    rcases se I B with ⟨O,V⟩|O
    ·simp only at V
     linarith only[J,R,C,M,s,N,D,h.pay.floor,f,n,A,P,l,I,B,Q]
    ·linarith only[J,R,C,M,s,N,D,h.pay.floor,f,n,A,P,l,I,O,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   rcases hb2 I with x|⟨x,YF⟩|x
   ·linarith only[R,C,S,F,U,N,E,D,f,n,A,la,I,W,Q,x]
   ·linarith only[C,S,F,U,N,E,D,f,n,A,la,I,W,Q,x,YF]
   ·linarith only[R,C,s,N,E,D,h.pay.floor,f,n,A,P,l,I,W,Q,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[R,C,S,U,N,E,D,f,n,cm,A,P,l,la,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   linarith only[R,C,S,U,N,E,D,f,n,cm,A,P,l,la,W,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5128j (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E → 0≤T0 64 z d+C*z.mix+E*J):F5128 z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,jet75tj394k0⟩
 dsimp only [F5128,holds,coords,R5128,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1263574:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xs778k5:RulesSp73 .f 512 ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ 3798034471:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,P,um,Q,V,av,uk,ur,x,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have G:=h.bi
  have K:=h.q.hL
  have M:=h.q.he.2
  have R:=h.so
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,U,N,f,j,g,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨E,I,o,n⟩|⟨E,I⟩|⟨tn71,I⟩
  ·rcases h.vCases with D|⟨D,m,YC,YB,YA,l⟩
   ·rcases h.ucJ with ⟨J,C⟩|⟨J,C⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩
    ·linarith only[B,A,h.q.hs,G,P,x,N,E,I,D,J]
    ·rcases ubS h.q.hp (by decide) (0) with W|W
     ·linarith only[B,A,h.q.hK,G,d,P,Q,N,E,I,D]
     ·linarith only[B,M,A,G,R,P,Q,E,I,D,W]
    ·linarith only[B,M,A,G,P,Q,N,E,I,D,C,F]
    ·linarith only[B,M,A,G,P,Q,N,E,I,D,C,F]
    ·linarith only[B,M,A,G,P,Q,N,E,I,D,C,F]
    ·linarith only[B,M,A,G,P,Q,N,E,I,D,C,F]
    ·linarith only[B,M,A,G,P,Q,N,E,I,D,C,F]
   ·linarith only[B,A,G,h.pay.pole.1,P,S,U,f,E,I,D]
  ·rcases h.noGPay with D|⟨D,m⟩|D
   ·linarith only[s,h.q.hv.1,h.q.hv.2,h.b0,R,g,hz.hw,E,D]
   ·linarith only[B,K,s,A,h.q.hr,G,P,U,N,E,D]
   ·linarith only[B,K,s,A,h.q.hr,G,h.pay.pole.1,P,U,N,E]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases ubS h.q.hp (by decide) (63) with D|D
   ·linarith only[h.q.hv.1,S,j,tf,D]
   ·rcases h.ucJ with ⟨J,C⟩|⟨J,C⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩
    ·linarith only[B,K,A,G,R,V,S,f,tf,D,J]
    ·linarith only[B,K,A,G,R,P,Q,S,f,tf,D]
    ·linarith only[B,K,A,G,R,P,Q,V,S,tf,C,F]
    ·linarith only[B,K,A,G,R,P,Q,V,S,tf,C,F]
    ·linarith only[B,K,A,G,R,P,Q,V,S,tf,C,F]
    ·linarith only[B,K,A,G,R,P,Q,V,S,tf,C,F]
    ·linarith only[B,K,A,G,R,P,Q,V,S,tf,C,F]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 J D hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,I,O,F,C,V,P,N,Q,K,M,U,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,F,C,E,D,gr,her,A,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,I,C,E,D,hw,ef,gr,her,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev O g hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,R,o,P,U,S,s,n,f,j,m,l,W,d⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have C:=h.q.hv.2
  have F:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step O with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,Q,V⟩|⟨D,K,Q,V⟩|⟨D,K,Q⟩
   ·rcases nu with E|E
    ·linarith only[I,A,F,C,N,B,R,S,O,hk,hs,hL,D,sB,E]
    ·linarith only[I,A,F,C,N,P,U,O,hk,hs,hL,D,sB,E]
   ·rcases nu with E|E
    ·linarith only[I,A,F,C,N,B,R,S,O,hk,hs,D,K,sB,E]
    ·linarith only[I,A,F,C,N,P,U,O,hk,hs,D,K,sB,E]
   ·rcases nu with E|E
    ·linarith only[I,A,F,C,N,B,R,S,O,hk,hs,D,K,sB,E]
    ·linarith only[I,A,F,C,N,P,U,O,hk,hs,D,K,sB,E]
   ·linarith only[I,A,F,h.bi,N,B,P,f,hk,rv,J,D,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[A,F,C,h.bi,N,B,R,S,W,hk,lmu,J,sn,sB,D]
   ·linarith only[A,C,h.b0,h.bi,N,B,P,W,hk,rv,lmu,J,sn,D]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=high.w2
  have N:=h.q.hv.2
  have Q:=h.q.hL
  have R:=h.bi
  have j:=h.so
  have YA:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with K|⟨K,m⟩|⟨K,m⟩|⟨K,m⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,M,W,YC⟩|⟨D,M,W⟩|⟨D,M,W⟩|⟨D,M⟩|⟨D,M,W,YC⟩|⟨D,M,W⟩|⟨D,M,W,_⟩|⟨D,M⟩
   ·linarith only[h.q.hv.1,N,h.q.ha,h.b0,j,x,hw,A,D]
   ·linarith only[h.q.hv.1,N,h.q.ha,h.b0,j,x,hw,A,D]
   ·linarith only[F,C,N,h.b0,j,B,l,x,hw,A,la,D,M,sB]
   ·linarith only[F,Q,C,E,N,h.b0,j,B,l,x,A,la,D,sB]
   ·linarith only[F,C,E,N,h.b0,j,B,l,x,A,la,D,M,sB]
   ·rcases ubS h.q.hp (by decide) (179) with P|P
    ·rcases h.vCases with I|⟨I,O,S,U,f,g⟩
     ·linarith only[F,Q,h.b0,j,s,l,yn,ya,x,A,la,D,sB,P,I]
     ·linarith only[C,x,A,D,P,O,U]
    ·rcases h.vCases with I|⟨I,O,S,U,f,g⟩
     ·linarith only[F,Q,YA,E,h.b0,j,s,l,A,K,D,sB,P,I]
     ·linarith only[F,Q,E,N,R,B,ie,A,K,D,sB,P,O,g]
   ·rcases h.vCases with P|⟨P,o,YH,YG,YF,YE⟩
    ·rcases h.ubv high with ⟨I,O⟩|⟨I,O,S,U⟩|⟨I,O,S,U⟩|⟨I,O,S,U,f⟩|⟨I,O,S,U,f⟩
     ·linarith only[F,C,E,R,l,yn,ya,A,lm,K,D,M,sB,P,I]
     ·rcases ubS h.q.hp (by decide) (170) with V|V
      ·linarith only[F,R,s,yn,ya,x,J,lm,D,M,sB,P,I,S,V]
      ·linarith only[F,YA,E,R,s,A,K,D,M,sB,P,I,O,V]
     ·linarith only[F,C,E,R,s,yn,ya,A,lm,K,D,M,sB,P,I]
     ·linarith only[F,YA,R,s,ie,A,lm,K,D,M,sB,P,I,O]
     ·linarith only[F,YA,R,s,ie,A,lm,K,D,M,sB,P,I,O]
    ·rcases h.ubv high with ⟨I,O⟩|⟨I,O,S,U⟩|⟨I,O,S,U⟩|⟨I,O,S,U,f⟩|⟨I,O,S,U,f⟩
     ·linarith only[YF,I]
     ·linarith only[F,C,E,R,B,A,J,K,D,M,sn,P,o,YE]
     ·linarith only[C,E,J,P,o,S]
     ·linarith only[ie,J,P,o,O]
     ·linarith only[ie,J,P,o,O]
   ·rcases se K D with ⟨P,o⟩|P
    ·simp only at o
     linarith only[F,Q,C,E,N,R,B,s,J,high.w5,K,D,sn]
    ·rcases h.vCases with I|⟨I,O,S,U,f,g⟩
     ·linarith only[F,Q,C,E,R,s,l,yn,ya,A,lm,K,P,sB,I]
     ·rcases h.ubv high with ⟨V,n⟩|⟨V,n,d,YB⟩|⟨V,n,d,YB⟩|⟨V,n,d,YB,YD⟩|⟨V,n,d,YB,YD⟩
      ·linarith only[f,V]
      ·linarith only[F,Q,C,E,R,B,A,J,K,P,sn,I,O,g]
      ·linarith only[C,E,J,I,O,d]
      ·linarith only[ie,J,I,O,n]
      ·linarith only[ie,J,I,O,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,E,N,R,j,B,s,A,J,la,K,m,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,E,N,R,j,B,s,cm,A,J,la,K,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,C,E,N,R,j,B,un,l,cm,A,J,m,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5206 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 512 d E → 0≤T0 512 z d+E*z.x23):F5206 z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) cast75xs778k5
 dsimp only [F5206,holds,coords,R5206,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt1133k0:Rules53 .g 32 ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,S,um,n,f,av,o,ur,ue,yn,R,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have F:=h.limit
  have G:=h.q.hi
  have M:=h.bi
  have P:=h.q.hX
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,J,K,m,j,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,B,O,N⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩
  ·rcases h.vCases with I|⟨I,W,YA,l,g,d⟩
   ·rcases ubS h.q.hp (by decide) (0) with V|V
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[D,G,h.q.hr,M,h.so,A,s,J,K,B,O,N,I,U]
     ·linarith only[D,M,h.so,A,F,R,J,K,C,B,O,N,I,V,U]
    ·linarith only[D,E,G,M,h.so,F,n,o,R,C,B,O,N,I,V]
   ·linarith only[D,E,G,M,A,S,R,J,m,C,B,O,N,I,W]
  ·rcases h.noGPay with I|⟨I,W⟩|I
   ·linarith only[D,Q,P,E,h.q.hr,h.q.ha,M,A,S,R,J,K,C,B,I]
   ·linarith only[D,Q,P,E,G,M,F,S,f,R,J,K,C,B,I]
   ·linarith only[D,Q,P,E,G,h.q.hv.2,M,A,F,S,R,J,K,C,B]
  ·linarith only[D,Q,P,E,G,M,A,F,S,f,R,J,K,C,B]
  ·linarith only[D,Q,P,E,G,h.q.hv.2,M,A,F,S,R,J,K,C,B]
  ·linarith only[D,Q,P,G,M,A,F,S,f,R,x,m,j,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 Q O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,U,V,N,M,o,W,S,f,R,K,n,P,m⟩:=h.basics
  have C:=h.q.hv.2
  have D:=h.limit
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩
  ·linarith only[J,I,F,C,h.q.hK,h.bi,h.so,D,N,M,K,P,O,gr,her,B]
  ·linarith only[J,I,F,C,h.bi,h.so,D,N,M,K,P,O,gr,her,A,B]
  ·linarith only[J,I,F,C,h.bi,h.so,D,N,M,K,P,O,gr,her,A,E]
  ·linarith only[J,I,F,C,h.bi,D,N,M,K,P,O,hw,gr,her,A,E]
  ·linarith only[J,I,F,C,h.bi,D,N,M,K,P,O,hw,gr,her,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U S hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,f,d,n,W,V,s,o,g,x,R,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.1
  have I:=h.q.hc
  have N:=h.so
  have O:=h.bi
  have Q:=h.limit
  have j:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩
   ·rcases nu with D|D
    ·linarith only[I,E,C,j,O,N,A,V,R,U,S,hk,hL,hX,B,F,D]
    ·linarith only[I,C,O,N,A,Q,f,W,R,U,S,hk,hL,hX,B,F,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,j,O,N,A,V,R,U,S,hk,B,F,K,P,D]
    ·linarith only[I,C,O,N,A,Q,f,W,R,U,S,hk,B,F,K,P,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,j,O,N,A,V,R,U,S,hk,B,F,K,P,D]
    ·linarith only[I,C,O,N,A,Q,f,W,R,U,S,hk,B,F,K,P,D]
   ·linarith only[I,E,C,O,N,Q,n,s,R,S,hk,rv,J,B,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[E,C,h.q.hr,j,O,N,A,V,R,m,S,hs,lmu,xmu,J,y,B]
   ·linarith only[E,C,O,N,A,Q,o,R,m,S,hk,rv,lmu,xmu,J,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,j,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.q.hX
  have O:=h.bi
  have Q:=h.q.hL
  have R:=high.w2
  have S:=h.so
  have U:=h.q.hv.1
  have o:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have g:=high.hi
  have W:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket g with I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,M,d⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M,d⟩|⟨C,D,M⟩|⟨C,D,M,_⟩|⟨C,D⟩
   ·linarith only[U,h.q.hv.2,o,h.b0,S,g,hw,A,C]
   ·linarith only[U,h.q.hv.2,o,h.b0,S,g,hw,A,C]
   ·linarith only[F,K,U,o,h.b0,S,n,j,V,g,W,hw,A,C,D,M]
   ·rcases ubS h.q.hp (by decide) (15) with N|N
    ·linarith only[F,Q,K,B,E,O,S,J,un,j,V,g,W,A,C,D]
    ·linarith only[F,Q,K,B,E,O,S,um,n,V,W,A,I,C,D,N]
   ·rcases ubS h.q.hp (by decide) (12) with N|N
    ·linarith only[F,U,h.q.hv.2,S,J,un,j,V,g,A,la,C,D,M,d,N]
    ·linarith only[F,B,E,O,S,n,j,V,W,A,I,C,D,M,d,N]
   ·rcases ubS h.q.hp (by decide) (11) with N|N
    ·rcases step53 e (0) with P|P
     ·linarith only[U,o,h.b0,S,g,W,A,C,N,P]
     ·linarith only[F,Q,E,h.b0,J,un,j,V,g,A,la,C,D,M,N,P]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
     ·linarith only[F,Q,B,E,O,S,n,j,W,A,I,C,D,M,N,P]
     ·linarith only[F,Q,B,E,O,S,n,uv,V,g,W,A,C,D,M,P]
   ·rcases h.vCases with N|⟨N,l,YJ,YI,YH,YE⟩
    ·rcases h.ubv high with ⟨P,f⟩|⟨P,f,YC,YB⟩|⟨P,f,YC,YB⟩|⟨P,f,YC,YB,YD⟩|⟨P,f,YC,YB,YD⟩
     ·linarith only[F,K,B,E,O,j,V,A,R,s,I,C,D,M,N,P]
     ·rcases ubS h.q.hp (by decide) (10) with YA|YA
      ·linarith only[F,K,h.q.he.2,U,o,O,n,V,g,R,s,C,D,M,P,YA]
      ·linarith only[F,K,B,E,O,n,V,A,I,C,D,M,N,P,f,YA]
     ·linarith only[F,K,E,o,O,n,V,A,s,I,C,D,M,N,P,f]
     ·linarith only[F,K,B,O,n,V,W,A,s,I,C,D,M,N,P,f]
     ·linarith only[F,K,B,O,n,V,W,A,s,I,C,D,M,N,P,f]
    ·linarith only[F,K,E,O,J,V,W,A,R,I,C,D,M,N,l,YE]
   ·rcases se I C with ⟨N,l⟩|N
    ·simp only at l
     linarith only[F,Q,K,B,E,O,n,j,V,W,A,R,s,I,C,l]
    ·linarith only[F,Q,K,B,E,O,n,j,V,W,A,R,s,I,D,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,K,B,E,O,S,J,un,j,V,W,R,s,I,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with x|⟨x,YG,YF⟩|x
   ·linarith only[Q,K,B,E,O,S,J,un,j,V,cm,W,A,I,y,x]
   ·linarith only[B,E,O,S,J,un,j,V,cm,W,s,I,y,x,YG,YF]
   ·linarith only[Q,K,B,E,O,n,j,V,cm,W,A,R,s,I,y,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,K,B,E,O,S,J,un,j,V,cm,W,R,s,m,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5060 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤T0 32 z d):F5060 z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,cast75xt1133k0⟩
 dsimp only [F5060,holds,coords,R5060,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp635k0:EvenRules53 512 ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,I,o,m,j,l,Q,n,s,f,M,V,g,x⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.limit
  have J:=h.q.hi
  have L:=h.so
  have P:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨S,W,K,d,O,U,ar⟩:=h.noG hz
  rcases cost with G|G|G
  ·rcases ubS h.q.hp (by decide) (9) with N|N
   ·rcases ubS h.q.hp (by decide) (0) with F|F
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
     ·linarith only[C,J,B,h.q.hK,L,A,R,I,K,hz.hw,D]
     ·linarith only[C,B,h.bi,L,A,E,I,M,K,G,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
     ·linarith only[C,J,B,h.b0,L,A,I,V,U,G,F,D]
     ·linarith only[C,P,J,B,h.b0,L,A,E,I,M,G,F]
   ·linarith only[C,P,J,B,h.b0,L,A,E,I,M,G,N]
  ·linarith only[C,J,B,h.b0,L,A,E,I,M,K,hz.hw,G]
  ·linarith only[C,P,h.b0,L,A,E,I,Q,M,S,O,G]
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,Q,K,C,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with F|F
  ·rcases step53 e (0) with B|B
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.b0,h.so,A,h.limit,D,C,E,I,hw]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,A,h.limit,J,D,C,E,F,B]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,A,h.limit,D,C,E,I,hw,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,J,j,W,V,d,m,f,n,U,I,x,N,s⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have L:=h.q.hi
  have Q:=h.so
  have R:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have P:=high.hi
  have K:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with O|O
  ·rcases ubV hb0 (by decide) (1) with D|D
   ·linarith only[S,R,Q,A,J,I,N,P,K,hw,B,la,D]
   ·rcases ubS h.q.hp (by decide) (206) with E|E
    ·linarith only[C,S,R,Q,A,J,I,N,P,K,B,la,O]
    ·linarith only[C,L,S,R,Q,A,J,I,N,P,B,O,E]
  ·rcases h.bucket P with D|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩
   ·rcases ubS h.q.hp (by decide) (170) with E|E
    ·linarith only[h.q.hc,h.q.ha,h.bi,A,J,I,K,B,high.w2,M,O,D,E]
    ·linarith only[h.q.hc,C,L,h.bi,A,J,I,K,B,high.w5,M,O,D]
   ·linarith only[C,L,R,Q,A,J,I,K,B,M,la,D,F]
   ·linarith only[C,L,R,Q,A,J,I,N,K,B,M,la,D]
   ·linarith only[C,L,R,Q,A,J,I,N,K,B,M,la,F]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5171 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F5171 z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp635k0⟩⟩
 dsimp only [F5171,holds,coords,R5171,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp582k0:EvenRules53 1024 ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,M,n,j,Q,av,o,m,s,W,f,ay,g,d⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.1
  have E:=h.q.hi
  have G:=h.so
  have I:=h.bi
  have N:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨P,S,F,O,R,l,ar⟩:=h.noG hz
  rcases cost with J|J|J
  ·rcases h.vCases with C|⟨C,D,L,K,V,U⟩
   ·linarith only[A,h.q.hs,h.b0,I,G,M,F,J,C]
   ·linarith only[A,E,I,G,M,P,O,J,C]
  ·rcases h.ucJ with ⟨C,D⟩|⟨C,D⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩
   ·linarith only[A,B,E,I,G,M,F,hz.hw,J]
   ·linarith only[A,h.b0,I,G,h.limit,M,Q,P,J,D]
   ·linarith only[A,B,E,N,I,G,M,F,J]
   ·linarith only[A,B,N,h.b0,I,G,M,F,J]
   ·linarith only[A,B,E,N,I,G,M,F,J]
   ·linarith only[A,B,E,I,G,M,F,hz.hw,J]
   ·linarith only[A,B,E,I,G,M,F,hz.hw,J]
  ·linarith only[A,h.q.he.2,E,N,I,G,M,O,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 D C hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨N,A,L,J,I,R,M,K,B,E,F,Q,P,O⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,A,B,D,C,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,B,N,L,K,U,O,M,P,F,I,S,E,R⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with A|A
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,B,F,I,E,D,C,high.eq,A]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,B,E,D,C,high.eq,high.w5,J,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5162 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F5162 z:=by
 have h:=pay ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp582k0⟩⟩
 dsimp only [F5162,holds,coords,R5162,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa163k1:Rules53 .f 64 ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,um,O,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have E:=h.q.hL
  have G:=h.q.he.2
  have J:=h.bi
  have x:=h.so
  have d:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,P,K,kz,g,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨F,D,YA,Q⟩|⟨F,D⟩|⟨tn71,D⟩
  ·rcases h.ucJ with ⟨M,S⟩|⟨M,S⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩
   ·linarith only[B,C,A,h.q.hs,J,f,ue,K,F,D,Q,M]
   ·rcases ubS h.q.hp (by decide) (0) with N|N
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with l|l
      ·linarith only[B,C,A,h.q.hs,J,re,O,K,F,D,Q,M]
      ·linarith only[B,C,A,J,h.limit,re,O,ya,K,F,D,Q,M,l]
     ·linarith only[G,A,h.limit,ya,j,N,I]
    ·linarith only[B,C,A,J,x,O,K,F,D,Q,M,N]
   ·linarith only[B,G,C,A,J,O,K,F,D,Q,M,S,W]
   ·linarith only[B,G,C,A,J,O,K,F,D,Q,M,S,W]
   ·linarith only[B,G,C,A,J,O,K,F,D,Q,M,S,W]
   ·linarith only[B,G,C,A,J,O,K,F,D,Q,M,S,W]
   ·linarith only[B,G,C,A,J,O,K,F,D,Q,M,S,W]
  ·rcases h.noGPay with M|⟨M,S⟩|M
   ·linarith only[B,E,A,h.q.hv.2,J,um,O,K,az,hz.hw,F,D,M]
   ·linarith only[B,E,C,A,J,f,P,K,hz.hw,F,D,M]
   ·rcases h.ucJ with ⟨N,V⟩|⟨N,V⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩
    ·linarith only[B,E,C,A,J,f,P,K,hz.hw,F,D,N]
    ·linarith only[B,E,G,C,J,h.limit,f,O,j,P,F,D,V]
    ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
    ·linarith only[B,E,h.q.he.1,C,A,J,f,O,P,K,F,D]
    ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
    ·rcases h.zero67 with I|I|I|⟨I,R⟩|I|I|I
     ·linarith only[N,I]
     ·linarith only[V,I]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,h.q.hr,J,f,O,ue,K,F,D]
    ·rcases h.zero67 with I|I|I|⟨I,R⟩|I|I|I
     ·linarith only[N,I]
     ·linarith only[V,I]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,J,f,O,P,K,hz.hw,F,D]
     ·linarith only[B,E,C,A,h.q.hr,J,f,O,ue,K,F,D]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases ubS h.q.hp (by decide) (7) with M|M
   ·linarith only[A,j,g,tf,M]
   ·rcases ubV hb0 (by decide) (-2) with N|N
    ·linarith only[B,E,G,C,J,h.pay.pole.1,O,uk,kz,g,D,N]
    ·rcases h.ucJ with ⟨I,R⟩|⟨I,R⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩
     ·linarith only[B,E,C,d,x,uv,uk,j,D,M,N,I]
     ·linarith only[B,E,G,C,d,x,O,j,D,M,N,I]
     ·linarith only[B,E,G,C,d,x,O,j,D,tf,I,R,U]
     ·linarith only[B,E,G,C,d,x,O,j,D,tf,I,R,U]
     ·linarith only[B,E,G,C,d,x,O,j,D,tf,I,R,U]
     ·linarith only[B,E,G,C,d,x,O,j,D,tf,I,R,U]
     ·linarith only[B,E,G,C,d,x,O,j,D,tf,I,R,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,M,K,Q,V,R,W,O,P,m,I,j⟩:=h.basics
  have D:=h.q.hi
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with J|J
   ·rcases more (by omega) with C|C
    ·linarith only[E,h.q.he.1,D,h.q.hv.1,h.b0,h.so,h.pay.pole.1,Q,O,P,I,F,A,J,C]
    ·linarith only[E,D,h.q.hv.2,h.b0,h.so,M,K,I,F,N,B,A,C]
   ·rcases more (by omega) with C|C
    ·linarith only[E,h.q.he.1,D,h.q.hv.1,h.b0,h.so,h.pay.pole.1,Q,O,P,I,F,B,A,C]
    ·linarith only[E,D,h.q.hv.2,h.b0,h.so,M,K,I,F,N,B,A,C]
  ·linarith only[E,D,h.b0,h.so,M,K,I,F,N,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R j hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,d,f,W,S,g,m,l,U,V,ay,n,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.1
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have Q:=h.q.hv.2
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,P,O⟩|⟨D,J,P,O⟩|⟨D,J,P⟩
   ·rcases nu with B|B
    ·linarith only[I,E,C,o,N,K,A,S,U,V,R,hk,hL,D,J,B]
    ·linarith only[I,C,Q,N,K,f,W,R,j,hk,hL,D,J,B]
   ·rcases nu with B|B
    ·linarith only[I,E,C,o,N,K,A,S,U,V,R,hk,D,J,O,B]
    ·linarith only[I,C,Q,N,K,f,W,R,j,hk,D,J,O,B]
   ·rcases nu with B|B
    ·linarith only[I,E,C,o,N,K,A,S,U,V,R,hk,D,J,O,B]
    ·linarith only[I,C,Q,N,K,f,W,R,j,hk,D,J,O,B]
   ·rcases nu with B|B
    ·linarith only[I,E,C,h.q.hs,N,K,A,S,m,hk,rv,lmu,F,P,B]
    ·linarith only[I,E,C,h.q.hr,N,K,A,m,hk,rv,F,D,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[E,C,h.q.hs,N,K,A,S,U,V,n,hs,rv,lmu,F,y,D]
   ·rcases uca nuq with B|⟨B,s⟩
    ·linarith only[C,Q,N,K,f,W,n,j,hk,lmu,F,y,D,B]
    ·linarith only[E,C,h.q.hr,N,K,A,m,n,hk,rv,F,y,D,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have D:=h.q.hc
  have I:=h.q.hi
  have N:=h.q.hv.2
  have O:=h.q.he.1
  have P:=h.q.hL
  have Q:=h.pay.pole.1
  have R:=h.b0
  have U:=high.w2
  have V:=h.so
  have W:=h.bi
  have j:=h.q.he.2
  have YA:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,M,o⟩|⟨C,E,M⟩|⟨C,E,M⟩|⟨C,E⟩|⟨C,E,M,o⟩|⟨C,E,M⟩|⟨C,E,M,_⟩|⟨C,E⟩
   ·linarith only[B,N,YA,R,V,s,hw,A,C]
   ·linarith only[B,N,YA,R,V,s,hw,A,C]
   ·rcases ubS h.q.hp (by decide) (31) with J|J
    ·linarith only[j,B,N,YA,R,V,s,A,C,J]
    ·linarith only[B,N,R,V,d,hw,C,J]
   ·rcases ubS h.q.hp (by decide) (28) with J|J
    ·linarith only[D,P,j,B,R,Q,un,n,s,A,la,C,E,J]
    ·rcases step53 k (35) with K|K
     ·linarith only[D,P,B,R,V,m,n,d,A,F,C,E,J,K]
     ·linarith only[D,P,I,R,V,m,n,d,A,F,C,E,J,K]
   ·rcases ubS h.q.hp (by decide) (25) with J|J
    ·linarith only[D,j,B,R,Q,un,n,s,A,la,C,E,o,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[D,O,I,W,m,n,ay,d,A,F,C,E,o,J,K]
     ·rcases ubS h.q.hp (by decide) (26) with S|S
      ·linarith only[D,I,B,R,V,m,n,ya,s,A,C,E,o,K,S]
      ·linarith only[D,O,I,R,V,m,uv,d,F,C,E,o,S]
   ·rcases ubS h.q.hp (by decide) (21) with J|J
    ·linarith only[j,B,N,YA,R,V,s,A,C,J]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·rcases ubS h.q.hp (by decide) (22) with S|S
      ·rcases step53 i (0) with l|l
       ·linarith only[D,P,B,YA,R,W,Q,n,s,A,la,C,M,S]
       ·linarith only[D,P,B,W,m,n,ay,d,A,F,C,M,J,K,l]
      ·linarith only[D,P,O,I,W,m,n,ay,d,A,F,C,M,K,S]
     ·rcases ubS h.q.hp (by decide) (22) with S|S
      ·linarith only[j,B,N,R,V,ya,s,A,C,K,S]
      ·linarith only[D,P,O,I,R,V,m,n,ya,s,A,C,M,K,S]
   ·rcases h.ubv high with ⟨J,f⟩|⟨J,f,x,YB⟩|⟨J,f,x,YB⟩|⟨J,f,x,YB,YC⟩|⟨J,f,x,YB,YC⟩
    ·linarith only[D,I,W,uv,n,d,A,U,lm,F,C,E,M,J]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·rcases step53 i (0) with S|S
      ·linarith only[D,B,W,m,yn,ya,s,A,C,E,M,J,x,K,S]
      ·rcases ubS h.q.hp (by decide) (20) with l|l
       ·linarith only[j,B,N,YA,s,lm,l]
       ·linarith only[D,N,W,m,d,A,F,C,E,M,J,f,S,l]
     ·linarith only[D,I,W,m,d,A,F,C,E,M,J,f,x,K]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·linarith only[D,I,W,un,m,n,A,U,lm,F,C,E,M,K]
     ·linarith only[D,I,W,m,U,high.w5,F,C,E,M,J,f,K]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·linarith only[B,N,s,d,A,lm,f,K]
     ·linarith only[D,I,W,m,d,A,lm,F,C,E,M,J,x,K]
    ·rcases ubS h.q.hp (by decide) (21) with K|K
     ·linarith only[B,N,s,d,A,lm,f,K]
     ·linarith only[D,I,W,m,d,A,lm,F,C,E,M,J,x,K]
   ·rcases se F C with ⟨J,f⟩|J
    ·simp only at f
     linarith only[D,P,O,I,W,Q,m,n,A,U,lm,F,C,f]
    ·linarith only[D,P,O,I,W,Q,m,n,A,U,lm,F,E,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,O,I,B,R,V,m,n,A,U,la,F,g,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,O,I,B,R,V,m,n,cm,A,U,la,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,O,I,R,V,Q,n,A,U,lm,la,F,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6009 (z:Site74) (pay:∀ (d:Line53),ub6 .f 64 d → 0≤T0 64 z d):F6009 z:=by
 have h:=pay ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩ ⟨by decide,by decide,by decide,cast76xa163k1⟩
 dsimp only [F6009,holds,coords,R6009,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb616k5:EvenRules53 256 ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,L,um,n,g,av,uk,ur,ue,yn,Q,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.limit
  have E:=h.q.hi
  have G:=h.bi
  have I:=h.so
  have M:=h.q.he.2
  have P:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,O,l,YB,az,ar⟩:=h.noG hz
  rcases cost with N|N|N
  ·rcases h.vCases with F|⟨F,J,W,f,YC,YD⟩
   ·rcases ubS h.q.hp (by decide) (3) with K|K
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (5) with d|d
     ·rcases ubS h.q.hp (by decide) (2) with YA|YA
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with x|x
       ·rcases ubS h.q.hp (by decide) (1) with s|s
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with V|V
         ·rcases ubS h.q.hp (by decide) (0) with j|j
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
           ·linarith only[B,h.q.hr,G,I,A,L,O,YB,F,j,o]
           ·linarith only[B,G,I,A,D,L,Q,O,N,F,j,o]
          ·linarith only[B,E,P,I,A,L,ay,az,N,F,V,j]
         ·linarith only[B,P,G,I,A,D,L,Q,O,N,F,V]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with V|V
         ·linarith only[B,C,G,I,A,L,ay,az,N,F,s,V]
         ·linarith only[B,M,E,P,I,A,L,N,F,x,s]
       ·linarith only[B,M,P,G,I,A,D,L,Q,N,F,x]
      ·linarith only[B,M,E,P,I,A,L,N,F,d,YA]
     ·linarith only[B,M,E,P,I,A,D,L,Q,N,F,d]
    ·linarith only[B,M,E,P,I,A,D,L,Q,N,F,K]
   ·rcases h.ucJ with ⟨K,S⟩|⟨K,S⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩
    ·linarith only[YC,K]
    ·linarith only[B,C,E,G,A,L,Q,U,N,F,J,S]
    ·linarith only[B,C,E,G,A,L,Q,U,l,F,J,R]
    ·linarith only[B,C,E,G,A,L,Q,U,l,F,J,R]
    ·linarith only[B,C,E,G,A,L,Q,U,l,F,J,R]
    ·linarith only[B,C,E,G,A,L,Q,U,l,F,J,R]
    ·linarith only[B,C,E,G,A,L,Q,U,l,F,J,R]
  ·rcases h.ucJ with ⟨F,J⟩|⟨F,J⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩
   ·linarith only[B,C,E,G,I,D,L,Q,ez,O,N,F]
   ·linarith only[B,P,G,I,D,L,n,g,Q,ez,N,J]
   ·linarith only[B,C,E,G,I,D,L,n,g,Q,O,N]
   ·linarith only[B,C,P,G,I,D,L,n,g,Q,O,N]
   ·linarith only[B,C,P,G,I,D,L,n,g,Q,O,N]
   ·linarith only[B,C,E,G,I,D,L,n,g,Q,O,N]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
    ·linarith only[B,C,h.q.hv.2,G,L,n,ay,O,hz.hw,N,W,K]
    ·linarith only[B,C,P,G,I,D,L,n,g,Q,O,N]
  ·linarith only[B,M,P,G,I,A,D,L,Q,ez,l,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,M,K,J,S,N,L,F,I,B,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pole.1,h.limit,C,F,B,E,D,A]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,C,B,E,D,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,P,um,V,uv,av,uk,ur,ue,yn,O,ay,U,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hi
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.pay.pole.1
  have L:=high.w2
  have M:=h.so
  have N:=h.b0
  have Q:=h.q.hv.2
  have m:=high.w5
  have x:=h.bi
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have W:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with S|⟨S,l,Z2,Z3,Z4,Z5⟩
  ·rcases h.ubv high.toHigh53 with ⟨R,K⟩|⟨R,K,s,g⟩|⟨R,K,s,g⟩|⟨R,K,s,g,YA⟩|⟨R,K,s,g,YA⟩
   ·linarith only[E,C,N,M,P,O,U,W,A,L,n,S,R]
   ·rcases ubV hb0 (by decide) (2) with B|B
    ·rcases ubS h.q.hp (by decide) (102) with I|I
     ·linarith only[D,N,M,P,V,O,U,W,j,A,la,B,I]
     ·linarith only[E,C,N,M,P,V,O,U,W,A,S,B,I]
    ·rcases ubS h.q.hp (by decide) (85) with I|I
     ·rcases h.bucket W with J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩
      ·linarith only[h.q.hc,x,P,V,O,A,L,n,S,K,B,I,J]
      ·linarith only[d,D,Q,h.q.ha,n,I,J]
      ·linarith only[d,D,Q,h.q.ha,n,I,J]
      ·linarith only[d,D,Q,h.q.ha,n,I,J]
     ·rcases h.bucket W with J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩
      ·linarith only[h.q.hc,E,C,x,P,V,O,A,S,K,B,I,J]
      ·linarith only[E,C,N,M,P,V,O,A,L,S,K,J,f]
      ·linarith only[E,C,N,M,P,V,O,U,A,L,S,K,J]
      ·linarith only[E,C,N,M,P,V,O,U,A,la,S,K,f]
   ·rcases ubV hb0 (by decide) (2) with B|B
    ·linarith only[d,C,D,N,M,P,V,O,U,W,A,s,B]
    ·linarith only[C,x,P,V,O,U,W,A,m,n,S,K,B]
   ·rcases ubV hb0 (by decide) (2) with B|B
    ·linarith only[D,Q,N,M,P,V,O,U,W,j,A,K,B]
    ·linarith only[E,x,P,V,O,U,W,j,A,m,n,S,B]
   ·rcases high.step66 (0) C E F with B|B|B
    ·rcases ubV hb0 (by decide) (2) with I|I
     ·linarith only[D,Q,N,M,P,V,O,U,W,j,A,K,I]
     ·rcases ubS h.q.hp (by decide) (86) with J|J
      ·linarith only[x,P,V,O,U,W,j,m,n,S,B,I,J]
      ·linarith only[x,P,V,O,U,W,j,A,m,S,B,I,J]
    ·linarith only[D,j,A,n,K,B]
    ·rcases ubV hb0 (by decide) (2) with I|I
     ·linarith only[D,Q,N,M,P,V,O,U,W,j,A,K,I]
     ·linarith only[E,x,P,V,O,U,W,j,A,m,n,S,I]
  ·rcases ubV hb0 (by decide) (2) with R|R
   ·linarith only[C,N,M,F,P,O,U,W,j,A,S,l,R]
   ·rcases h.bucket W with B|⟨B,o⟩|⟨B,o⟩|⟨B,o⟩
    ·linarith only[h.q.hc,C,x,F,P,O,j,A,L,S,l,R,B]
    ·linarith only[C,N,M,F,P,O,j,A,L,S,l,B,o]
    ·linarith only[C,N,M,F,P,O,U,j,A,L,S,l,B]
    ·linarith only[C,N,M,F,P,O,U,j,A,L,S,l,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6015 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6015 z:=by
 have h:=pay ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb616k5⟩⟩
 dsimp only [F6015,holds,coords,R6015,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1063k9:JRulesB72 .z .skip 256 ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,V,um,U,s,av,uk,ur,j,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hi
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.bi
  have K:=h.q.hL
  have R:=h.q.hr
  have S:=h.q.he.2
  have W:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,P,M,d,n,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,I,l,g⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩
  ·rcases h.vCases with N|⟨N,o,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩
    ·linarith only[A,C,B,F,x,uk,P,M,D,I,N,G]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[A,C,B,h.q.hs,F,V,U,j,M,D,I,N]
     ·linarith only[A,C,B,F,h.limit,x,U,ya,M,D,I,N,G,f]
    ·linarith only[A,C,S,B,F,U,M,D,I,N,G,J,O]
    ·linarith only[A,C,S,B,F,U,M,D,I,N,G,J,O]
    ·linarith only[A,C,S,B,F,U,M,D,I,N,G,J,O]
    ·linarith only[A,C,S,B,F,U,M,D,I,N,G,J,O]
    ·linarith only[A,C,S,B,F,U,M,D,I,N,G,J,O]
   ·linarith only[A,C,B,F,W,V,m,P,d,D,I,N]
  ·rcases h.noGPay with N|⟨N,o⟩|N
   ·linarith only[A,E,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,D,N]
   ·linarith only[A,C,K,E,B,R,F,V,P,M,D,N]
   ·rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩
    ·linarith only[A,C,K,E,B,R,F,V,P,M,D,G]
    ·linarith only[A,C,K,B,F,h.limit,V,U,s,m,P,D,J]
    ·linarith only[A,C,K,E,B,R,F,V,U,P,M,D]
    ·linarith only[A,C,K,E,B,R,F,V,U,P,M,D]
    ·linarith only[A,C,K,E,B,R,F,V,U,P,M,D]
    ·linarith only[A,C,K,E,B,F,V,U,j,P,M,D]
    ·linarith only[A,C,K,E,B,F,V,U,j,P,M,D]
  ·linarith only[A,C,K,E,B,R,F,W,V,P,M,D]
  ·linarith only[A,C,K,E,B,R,F,W,V,P,M,D]
  ·linarith only[A,C,K,B,h.q.hv.2,F,U,s,m,d,n,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 P J hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,U,V,I,N,n,O,S,W,Q,R,m,K,j⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hv.2
  have E:=h.q.hi
  have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩
  ·linarith only[A,F,E,C,h.b0,h.so,h.pay.pole.1,I,O,K,J,gr,her]
  ·linarith only[A,F,E,C,h.b0,h.so,I,N,K,J,gr,her,B]
  ·linarith only[A,F,E,C,h.b0,h.so,I,N,K,J,gr,her,B]
  ·linarith only[A,F,E,C,h.bi,I,N,K,J,hw,gr,her,B]
  ·linarith only[A,F,E,C,h.bi,I,N,K,J,hw,gr,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q P hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,U,x,R,W,V,d,j,g,o,s,ay,m,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hc
  have N:=h.so
  have O:=h.b0
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,K⟩|⟨C,K,S,f⟩|⟨C,K,S,f⟩|⟨C,K,S⟩
   ·have lh:=(logs rfl F).1 hL
    rcases nu with E|E
    ·linarith only[A,J,I,D,O,N,B,U,V,Q,P,hk,C,lh,E]
    ·linarith only[A,J,D,n,O,N,R,W,Q,P,hk,C,lh,E]
   ·rcases nu with E|E
    ·linarith only[A,J,I,D,O,N,B,U,V,Q,P,hk,C,K,E]
    ·linarith only[A,J,D,n,O,N,R,W,Q,P,hk,C,K,E]
   ·rcases nu with E|E
    ·linarith only[A,J,I,D,O,N,B,U,V,Q,P,hk,C,K,E]
    ·linarith only[A,J,D,n,O,N,R,W,Q,P,hk,C,K,E]
   ·have lz:=(logs rfl F).2 C
    linarith only[A,J,I,D,O,N,B,R,j,hk,rv,F,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,I,D,O,N,B,U,V,m,P,hs,rv,lmu,F,C]
   ·linarith only[A,I,D,O,N,R,j,m,P,hk,rv,lmu,F,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,o,uv,f,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=high.eq
  have F:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hc
  have K:=h.q.hL
  have N:=h.so
  have O:=h.b0
  have Q:=high.w2
  have V:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have W:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket n with E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,M,S,l⟩|⟨D,M,S⟩|⟨D,M,S⟩|⟨D,M⟩|⟨D,M,S,l⟩|⟨D,M,S⟩|⟨D,M,S,_⟩|⟨D,M⟩
   ·have lz:=(logs rfl E).1 M
    linarith only[A,V,h.q.hv.2,h.q.ha,O,N,n,hw,C,D]
   ·linarith only[A,V,h.q.hv.2,h.q.ha,O,N,n,hw,C,D]
   ·have lz:=(logs rfl E).1 M
    linarith only[A,J,V,O,N,B,m,f,n,W,hw,C,D,lz]
   ·linarith only[A,J,K,I,F,O,N,B,m,f,n,W,C,D]
   ·have lz:=(logs rfl E).1 M
    linarith only[A,J,I,F,O,N,B,m,f,n,W,C,D,lz]
   ·rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[A,J,K,V,O,N,B,m,f,n,C,la,D,P]
    ·rcases h.ueM high with ⟨U,x⟩|U|⟨U,x,g,YA⟩|⟨U,x,g,YA⟩
     ·linarith only[A,J,K,F,O,N,uv,f,W,C,E,D,P,U]
     ·linarith only[A,J,K,I,F,h.bi,o,f,W,C,E,D,P,U]
     ·rcases ubS h.q.hp (by decide) (90) with s|s
      ·linarith only[A,J,K,h.q.he.2,h.q.hv.2,O,N,o,n,C,D,U,x,s]
      ·linarith only[A,J,K,F,O,N,m,o,uv,W,E,D,s]
     ·linarith only[A,J,K,h.q.he.2,F,V,O,N,o,n,C,D,U,g]
   ·have lz:=(logs rfl E).1 M
    rcases h.vCases with P|⟨P,d,YF,YE,YD,YB⟩
    ·linarith only[A,J,I,F,h.bi,o,f,yn,ya,Q,lm,E,D,lz,P]
    ·linarith only[A,J,F,h.bi,B,W,C,Q,E,D,lz,P,d,YB]
   ·rcases se E D with ⟨P,d⟩|P
    ·simp only at d
     linarith only[A,J,K,I,F,h.bi,B,o,f,W,Q,lm,E,D]
    ·linarith only[A,J,K,I,F,h.bi,B,o,f,W,Q,lm,E,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with j|⟨j,YC⟩|j
   ·linarith only[A,K,I,F,O,N,B,m,f,W,C,E,R,j]
   ·linarith only[A,I,F,O,N,B,m,f,W,C,E,R,j,YC]
   ·linarith only[A,K,I,F,h.bi,B,o,f,W,Q,lm,E,R,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,I,F,O,N,B,m,f,cm,W,C,Q,E]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,K,I,F,O,N,B,m,f,W,C,Q,E,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6020 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6020 z:=by
 have h:=pay ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1063k9⟩
 dsimp only [F6020,holds,coords,R6020,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1401k0:Rules53 .p 64 ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,R,um,o,n,av,uk,ur,ue,yn,P,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.limit
  have G:=h.q.hi
  have O:=h.q.hL
  have Q:=h.bi
  have S:=h.cz
  have W:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨V,K,N,s,f,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,E,J⟩|⟨B,C,E,J,U⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩
  ·rcases h.vCases with I|⟨I,j,l,g,d,x⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[D,G,h.q.hs,Q,S,A,R,ue,N,B,C,E,J,I,M]
    ·rcases step53 i (0) with m|m
     ·linarith only[D,h.b0,Q,S,A,F,R,P,K,N,B,C,E,J,I,M]
     ·linarith only[D,h.q.hv.1,h.q.hK,h.so,S,A,F,R,P,V,K,B,C,E,J,m]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·linarith only[D,G,Q,S,A,R,V,K,s,B,C,E,J,I,M]
    ·linarith only[P,j,M]
  ·rcases h.vCases with I|⟨I,j,l,g,d,x⟩
   ·linarith only[D,G,h.q.hs,Q,A,F,R,ue,P,N,B,C,E,J,U,I]
   ·linarith only[D,G,Q,A,R,P,V,K,s,B,C,E,J,U,I,j]
  ·linarith only[D,O,W,h.q.he.1,G,Q,S,A,F,R,n,P,K,N,B,C]
  ·linarith only[D,O,W,h.q.he.1,G,Q,A,F,R,n,P,K,N,B,C,E]
  ·linarith only[D,O,W,h.q.he.1,G,Q,S,A,F,R,n,P,K,N,B,C]
  ·rcases ubS h.q.hp (by decide) (7) with I|I
   ·linarith only[h.q.hv.1,V,f,B,I]
   ·linarith only[D,O,G,Q,h.so,S,F,o,n,P,V,s,B,C,E,I]
  ·linarith only[D,O,W,h.q.he.2,G,h.b0,h.so,F,o,uk,P,V,f,B,C,E]
  ·linarith only[D,O,W,h.q.he.2,G,h.b0,h.so,S,F,o,uk,P,V,f,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 P K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,S,j,R,O,V,U,f,m,W,J,s,M,o⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hX
  have N:=h.limit
  have Q:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside P hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩
  ·linarith only[h.q.hL,F,E,Q,h.b0,h.so,h.cz,A,N,O,U,J,M,K,gr,her,B]
  ·linarith only[h.q.hL,F,E,h.b0,h.so,h.cz,A,N,R,O,J,M,K,gr,her,B,D]
  ·rcases hf with I|I
   ·linarith only[F,E,Q,h.b0,h.so,h.cz,A,N,O,J,M,P,K,C,B,D,I]
   ·linarith only[F,h.q.he.1,E,h.b0,h.so,h.cz,A,S,V,J,M,K,her,C,B,D,I]
  ·linarith only[h.q.hL,F,E,Q,h.bi,h.cz,A,N,O,J,M,K,hw,ef,gr,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev V U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,W,x,m,j,f,d,n,g,s,S,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.he.1
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  have R:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,F⟩|⟨B,F,K,Q⟩|⟨B,F,K,Q⟩|⟨B,F,K⟩
   ·rcases nu with D|D
    ·linarith only[I,E,C,h.q.ha,P,N,O,A,f,S,V,U,hs,hL,hX,B,F,D]
    ·linarith only[I,C,P,N,O,A,R,W,j,S,V,U,hk,hL,hX,B,F,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,h.q.ha,P,N,O,A,f,S,V,U,hs,B,F,K,Q,D]
    ·linarith only[I,C,P,N,O,A,R,W,j,S,V,U,hk,B,F,K,Q,D]
   ·rcases nu with D|D
    ·linarith only[I,E,C,h.q.ha,P,N,O,A,f,S,V,U,hs,B,F,K,Q,D]
    ·linarith only[I,C,P,N,O,A,R,W,j,S,V,U,hk,B,F,K,Q,D]
   ·linarith only[I,E,C,P,N,O,R,m,n,S,U,hk,rv,J,B,F,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[E,C,P,N,O,A,W,f,S,o,U,hs,hX,lmu,xmu,J,y,B]
   ·linarith only[E,C,P,N,O,R,m,n,S,o,U,hk,rv,lmu,xmu,J,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,d,uk,ur,ue,yn,f,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.he.1
  have M:=h.cz
  have O:=h.q.hL
  have Q:=high.w2
  have U:=h.bi
  have V:=h.q.hv.1
  have W:=h.b0
  have j:=h.so
  have m:=h.q.hv.2
  have YB:=high.w5
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,N,YC⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,YC⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩
   ·linarith only[V,m,YD,W,j,hg,hw,A,C]
   ·linarith only[V,m,YD,W,j,hg,hw,A,C]
   ·linarith only[D,J,V,W,j,M,B,un,d,f,hg,n,hw,A,C,E,N]
   ·linarith only[D,O,J,K,F,W,j,M,B,un,d,f,hg,n,A,C,E]
   ·rcases ubS h.q.hp (by decide) (25) with R|R
    ·linarith only[D,V,W,j,M,B,un,d,f,hg,n,A,C,E,N,YC,R]
    ·linarith only[D,K,F,W,j,M,l,d,f,n,A,I,C,E,N,YC,R]
   ·rcases ubS h.q.hp (by decide) (22) with R|R
    ·rcases step53 i (0) with P|P
     ·linarith only[D,O,V,W,M,B,un,d,f,hg,A,la,C,E,N,R,P]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
      ·linarith only[D,O,V,W,j,M,B,d,hg,n,A,la,C,E,N,P,g]
      ·linarith only[h.q.he.2,V,m,W,j,f,hg,A,C,R,g]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[D,O,K,F,U,M,l,d,ay,n,A,I,C,E,N,R,P]
     ·linarith only[D,O,K,F,W,j,M,l,d,f,n,A,I,C,E,N,R]
   ·rcases h.vCases with R|⟨R,YF,YL,YK,YJ,YG⟩
    ·rcases h.ubv high with ⟨P,S⟩|⟨P,S,o,s⟩|⟨P,S,o,s⟩|⟨P,S,o,s,YE⟩|⟨P,S,o,s,YE⟩
     ·linarith only[D,J,K,F,U,M,d,f,A,Q,lm,I,C,E,N,R,P]
     ·linarith only[D,J,K,F,U,M,l,f,A,Q,I,C,E,N,R,P,S]
     ·linarith only[D,J,F,YD,U,M,l,f,A,lm,I,C,E,N,R,P,S]
     ·linarith only[D,J,K,U,M,l,f,n,A,lm,I,C,E,N,R,P,S]
     ·rcases ubS h.q.hp (by decide) (22) with g|g
      ·linarith only[D,J,K,U,M,l,f,n,A,lm,I,C,E,N,R,P,S]
      ·linarith only[D,J,K,F,U,M,l,f,A,YB,I,C,E,N,R,P,g]
    ·linarith only[D,J,F,U,M,B,f,n,A,Q,I,C,E,N,R,YF,YG]
   ·rcases se I C with ⟨R,YF⟩|R
    ·simp only at YF
     rcases h.ubv high with ⟨P,S⟩|⟨P,S,o,s⟩|⟨P,S,o,s⟩|⟨P,S,o,s,YE⟩|⟨P,S,o,s,YE⟩
     ·linarith only[D,O,J,F,m,U,M,uv,f,n,A,Q,YB,I,C,E,P]
     ·linarith only[D,O,J,F,U,M,l,f,n,A,Q,I,C,E,P,S,o]
     ·linarith only[D,O,J,F,U,M,un,l,uv,f,n,A,Q,YB,I,C,E]
     ·linarith only[D,O,J,F,U,M,l,f,n,A,lm,I,C,E,P,S,o]
     ·linarith only[D,O,J,F,U,M,l,f,n,A,lm,I,C,E,P,S,o]
    ·linarith only[D,O,J,F,m,U,M,B,uv,f,n,A,Q,YB,I,E,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,J,K,F,YD,W,j,M,B,d,f,n,A,Q,I,x,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with YA|⟨YA,YI,YH⟩|YA
   ·linarith only[O,J,K,F,W,j,M,B,un,d,f,cm,n,A,I,y,YA]
   ·linarith only[F,W,j,M,B,un,d,f,cm,n,Q,lm,I,y,YA,YI,YH]
   ·linarith only[O,J,F,m,U,M,B,uv,f,cm,n,A,Q,YB,I,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,J,K,F,YD,W,j,M,B,d,f,cm,n,A,Q,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6029 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F6029 z:=by
 have h:=pay ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩ ⟨by decide,by decide,by decide,cast76xa1401k0⟩
 dsimp only [F6029,holds,coords,R6029,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa135k7:Rules53 .f 256 ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,S,uv,av,uk,ur,ue,yn,R,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have C:=h.q.hi
  have D:=h.q.hL
  have I:=h.limit
  have J:=h.q.he.2
  have K:=h.pay.pos
  have Q:=h.q.he.1
  have o:=h.pay.pole.1
  have YA:=h.b0
  have YD:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,M,N,kz,YG,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨G,F,YH,j⟩|⟨G,F⟩|⟨tn71,F⟩
  ·rcases h.neg hz with V|⟨V,YF⟩
   ·rcases h.vCases with O|⟨O,U,g,m,YJ,YI⟩
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
      ·rcases h.ucJ with ⟨W,f⟩|⟨W,f⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩
       ·linarith only[A,C,B,YA,YD,K,re,M,N,G,F,j,YC,W]
       ·linarith only[A,C,h.q.hK,K,re,S,N,G,F,j,O,YC,W]
       ·linarith only[J,G,E,f,s]
       ·linarith only[J,G,E,f,s]
       ·linarith only[J,G,E,f,s]
       ·linarith only[J,G,E,f,s]
       ·linarith only[J,G,E,f,s]
      ·rcases step53 i (0) with W|W
       ·rcases step53 e (0) with YE|YE
        ·linarith only[I,R,E,YC,W,YE]
        ·linarith only[A,B,YA,h.bi,K,o,re,R,M,N,ar,G,F,j,YE]
       ·linarith only[A,B,h.q.hr,h.q.hK,K,o,R,l,M,ar,G,F,j,W]
     ·linarith only[A,J,C,K,I,um,S,uk,R,G,F,j,O,E]
    ·linarith only[A,C,K,o,n,R,l,M,N,kz,F,j,O,U]
   ·linarith only[A,C,K,o,I,n,ue,R,M,G,F,j,V,YF]
  ·rcases h.noGPay with V|⟨V,YF⟩|V
   ·linarith only[Q,B,h.q.hv.2,YA,YD,az,hz.hw,G,V]
   ·linarith only[A,D,Q,B,h.q.hr,h.pay.floor,av,R,l,M,N,G,F,YF]
   ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩
    ·linarith only[A,D,Q,B,h.q.hr,av,R,l,M,N,G,F,V,U]
    ·linarith only[A,D,J,B,I,n,S,R,l,M,G,F,V,U]
    ·rcases h.ucM with E|E|E|E|⟨E,P⟩|E|E|E
     ·linarith only[O,E]
     ·linarith only[U,E]
     ·linarith only[A,D,Q,C,B,h.q.hr,S,R,N,G,F,O,m,E]
     ·linarith only[A,D,Q,C,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,P]
     ·linarith only[A,D,Q,C,n,S,R,M,N,hz.hw,G,F,g,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
    ·linarith only[A,D,J,C,B,I,n,S,R,M,N,G,F,m]
    ·linarith only[A,D,C,B,n,S,R,M,N,hz.hw,G,F,g,m]
    ·rcases h.zero67 with E|E|E|⟨E,P⟩|E|E|E
     ·linarith only[O,E]
     ·linarith only[U,E]
     ·linarith only[A,D,Q,C,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,P]
     ·linarith only[A,D,B,n,S,ue,R,M,N,hz.hw,G,F,m,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
    ·rcases h.zero67 with E|E|E|⟨E,P⟩|E|E|E
     ·linarith only[O,E]
     ·linarith only[U,E]
     ·linarith only[A,D,Q,C,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,P]
     ·linarith only[A,D,B,n,S,ue,R,M,N,hz.hw,G,F,m,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
     ·linarith only[A,D,C,B,I,n,S,R,M,N,hz.hw,G,F,E]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases ubS h.q.hp (by decide) (31) with V|V
   ·linarith only[B,l,YG,tf,V]
   ·rcases ubV hb0 (by decide) (-2) with O|O
    ·linarith only[A,D,J,C,K,h.pay.floor,S,uv,uk,R,l,YG,F,O]
    ·rcases h.ucJ with ⟨E,P⟩|⟨E,P⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩
     ·linarith only[A,D,C,YA,YD,K,uv,av,uk,R,l,F,V,O,P]
     ·linarith only[A,D,C,K,h.pay.floor,S,uv,R,l,kz,F,V,O,E]
     ·linarith only[A,D,J,C,YA,YD,h.pay.floor,S,R,l,F,tf,E,P,x]
     ·linarith only[A,D,J,C,YA,YD,S,R,l,F,tf,E,P,x,d]
     ·linarith only[A,D,J,C,YA,YD,h.pay.floor,S,R,l,F,tf,E,P,x]
     ·linarith only[A,D,J,C,YA,YD,S,R,l,F,tf,E,P,x,d]
     ·linarith only[A,D,J,C,YA,YD,S,R,l,F,tf,E,P,x,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 N o hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,M,Q,R,f,U,j,S,K,s,O,n⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.pay.pole.1
  have I:=h.q.hi
  have J:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with P|P
   ·rcases more (by omega) with D|D
    ·linarith only[J,E,I,h.q.ha,h.b0,h.so,B,F,M,R,K,O,N,A,P,D]
    ·linarith only[J,E,I,h.b0,h.so,B,F,h.pay.floor,M,Q,K,O,N,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[J,E,I,h.q.hv.1,h.q.ha,h.b0,h.so,B,M,R,K,O,N,C,A,D]
    ·linarith only[J,E,I,h.b0,h.so,B,F,h.pay.floor,M,Q,K,O,N,C,A,D]
  ·linarith only[J,E,I,h.q.hv.2,h.b0,h.so,B,h.pay.floor,M,Q,K,O,gr,her,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,d,um,Q,V,W,uk,ur,j,yn,N,ay,m,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have R:=h.q.hv.1
  have x:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,O,P⟩|⟨F,K,O,P⟩|⟨F,K,O⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,x,h.b0,h.so,A,Q,W,N,S,hs,hL,F,K,E]
    ·linarith only[I,B,D,A,C,h.pay.floor,Q,V,N,S,hk,hs,hL,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,x,h.b0,h.so,A,Q,W,N,S,hs,F,K,P,E]
    ·linarith only[I,B,D,A,C,h.pay.floor,Q,V,N,S,hk,hs,F,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,x,h.b0,h.so,A,Q,W,N,S,hs,F,K,P,E]
    ·linarith only[I,B,D,A,C,h.pay.floor,Q,V,N,S,hk,hs,F,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,A,C,d,W,j,N,hk,hs,rv,lmu,J,O,E]
    ·rcases uca nuq with f|⟨f,YC⟩
     ·linarith only[I,B,D,A,C,h.pay.floor,Q,V,N,hk,hs,J,F,O,E,f]
     ·rcases h.vCases with U|⟨U,o,YB,YA,l,n⟩
      ·linarith only[I,B,D,A,C,h.limit,d,j,N,hk,hs,J,F,O,U]
      ·linarith only[I,B,D,h.b0,h.so,A,C,N,hk,rv,J,F,O,U,o,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,R,x,h.b0,h.so,A,C,g,W,N,m,hs,lmu,J,y,F]
   ·rcases uca nuq with E|⟨E,s⟩
    ·linarith only[B,D,h.q.hv.2,A,h.pay.floor,Q,V,N,m,hk,hs,lmu,J,y,F,E]
    ·linarith only[B,D,A,h.limit,g,Q,j,N,m,hk,hs,rv,J,y,E,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,o,uk,ur,ue,yn,U,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.2
  have D:=h.q.hv.1
  have I:=h.q.hv.2
  have J:=h.pay.pos
  have K:=h.q.hc
  have O:=high.w2
  have P:=h.q.ha
  have Q:=h.q.hL
  have S:=h.b0
  have m:=h.q.hi
  have g:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with E|⟨E,j⟩|⟨E,j⟩|⟨E,j⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,M,l⟩|⟨C,F,M⟩|⟨C,F,M⟩|⟨C,F⟩|⟨C,F,M,l⟩|⟨C,F,M⟩|⟨C,F,M,_⟩|⟨C,F⟩
   ·linarith only[D,I,P,S,h.so,x,hw,A,C]
   ·linarith only[D,I,P,S,h.so,x,hw,A,C]
   ·linarith only[K,B,D,P,S,J,n,o,U,x,hw,A,la,C,F,M]
   ·linarith only[K,Q,B,m,D,P,S,J,n,o,U,x,A,la,C,F]
   ·linarith only[K,B,m,D,P,S,J,n,o,U,x,A,la,C,F,l]
   ·rcases ubS h.q.hp (by decide) (88) with N|N
    ·linarith only[B,D,I,P,S,h.so,x,A,C,N]
    ·rcases step53 i (0) with W|W
     ·rcases ubS h.q.hp (by decide) (89) with V|V
      ·linarith only[B,D,P,S,x,A,la,C,W,V]
      ·linarith only[K,Q,B,I,S,h.bi,h.so,J,n,uv,U,A,E,C,M,V]
     ·rcases step53 k (165) with V|V
      ·linarith only[D,I,S,h.so,ie,C,N,V]
      ·linarith only[K,Q,B,I,J,n,o,U,A,E,C,M,N,W,V]
   ·rcases h.ubv high with ⟨N,R⟩|⟨N,R,d,f⟩|⟨N,R,d,f⟩|⟨N,R,d,f,YA⟩|⟨N,R,d,f,YA⟩
    ·linarith only[K,B,h.pay.floor,un,o,U,ie,A,O,s,E,C,F,M,R]
    ·rcases ubS h.q.hp (by decide) (84) with W|W
     ·linarith only[B,D,I,P,x,s,W]
     ·linarith only[K,B,n,o,U,A,O,E,C,F,M,N,d,f,W]
    ·linarith only[K,B,m,n,U,A,O,high.w5,s,E,C,F,M,N,f]
    ·linarith only[K,D,I,n,U,ie,A,s,E,C,F,M,N,R,f]
    ·linarith only[K,D,I,n,U,ie,A,s,E,C,F,M,N,R,f]
   ·rcases se E C with ⟨N,R⟩|N
    ·simp only at R
     linarith only[K,Q,B,g,h.pay.floor,un,o,U,ie,A,O,s,E,C,R]
    ·linarith only[K,Q,B,g,h.pay.floor,un,o,U,ie,A,O,s,E,F,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,B,m,S,J,un,n,o,U,A,O,s,la,E,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,B,m,S,J,un,n,o,U,cm,A,O,s,la,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,B,m,S,J,g,un,o,U,A,O,s,la,E,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6040 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6040 z:=by
 have h:=pay ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩ ⟨by decide,by decide,by decide,cast76xa135k7⟩
 dsimp only [F6040,holds,coords,R6040,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa465k13:Rules53 .p 256 ⟨77516202,77516202,-45158492,11518135,40719131,-52237126,-12522572,0,4285768,80433652,1409826,14098249,-19163273,0,691828,1603941,1930710⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.limit
  have N:=h.pay.pos
  have P:=h.q.hr
  have YA:=h.so
  have YB:=h.b0
  have YC:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,x,O,kz,d,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,E,S,m⟩|⟨D,E,S,m,s⟩|⟨D,E⟩|⟨D,E,S⟩|⟨D,E⟩|⟨D,E,S⟩|⟨D,E,S⟩|⟨D,E⟩
  ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩
   ·linarith only[B,C,A,N,ur,ue,O,d,D,E,S,m,M]
   ·rcases ubS h.q.hp (by decide) (0) with Q|Q
    ·linarith only[B,C,A,YB,YA,N,re,V,O,D,E,S,m,M]
    ·linarith only[B,C,A,YB,YA,N,V,O,D,E,S,m,M,Q]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,m,M,U,j]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,m,M,U,j]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,m,M,U,j]
   ·linarith only[B,J,C,A,V,O,D,E,S,m,M,U,j,n]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
    ·linarith only[B,J,C,A,V,O,D,E,S,m,M,U,j,n]
    ·linarith only[B,A,YB,YA,V,ya,g,O,D,E,S,m,M,U,n,Q]
  ·rcases h.ucJ with ⟨M,U⟩|⟨M,U⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩
   ·linarith only[B,C,A,N,ur,ue,O,d,D,E,S,s,M]
   ·linarith only[B,C,A,N,un,V,ue,O,d,D,E,S,s]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,s,M,U,j]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,s,M,U,j]
   ·linarith only[B,J,C,A,N,V,O,D,E,S,s,M,U,j]
   ·linarith only[B,J,C,A,V,O,D,E,S,s,M,U,j,n]
   ·linarith only[B,J,C,A,V,O,D,E,S,s,M,U,j,n]
  ·rcases h.noGPay with M|⟨M,U⟩|M
   ·linarith only[G,A,YC,YB,YA,az,hz.hw,D,M]
   ·linarith only[B,F,I,G,A,YC,P,h.pay.floor,av,x,O,D,E,U]
   ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩
    ·linarith only[B,F,I,G,A,P,av,yn,ya,g,O,D,E,M,W]
    ·linarith only[B,F,I,J,C,K,un,V,g,x,D,E,M,W]
    ·linarith only[B,F,I,G,C,A,K,re,V,O,D,E,Q,f]
    ·rcases h.zero67 with R|R|R|⟨R,l⟩|R|R|R
     ·linarith only[Q,R]
     ·linarith only[W,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,l]
     ·linarith only[B,F,I,G,C,A,P,V,O,D,E,Q,f,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
    ·linarith only[B,F,I,A,un,V,ue,yn,ya,x,O,D,E,o,f]
    ·rcases h.zero67 with R|R|R|⟨R,l⟩|R|R|R
     ·linarith only[Q,R]
     ·linarith only[W,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,l]
     ·linarith only[B,F,I,G,C,A,P,V,O,D,E,Q,f,R]
     ·linarith only[B,F,I,C,A,P,K,V,O,hz.hw,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
    ·rcases h.zero67 with R|R|R|⟨R,l⟩|R|R|R
     ·linarith only[Q,R]
     ·linarith only[W,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,l]
     ·linarith only[B,F,I,G,C,A,P,V,O,D,E,Q,f,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
     ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,R]
  ·linarith only[B,F,I,G,A,um,V,rb,g,x,O,D,S]
  ·rcases h.noGPay with M|⟨M,U⟩|M
   ·linarith only[G,A,YC,YB,YA,az,hz.hw,D,M]
   ·linarith only[B,F,I,G,A,YC,P,h.pay.floor,av,x,O,D,E,U]
   ·rcases h.ucJ with ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩
    ·linarith only[B,F,I,G,A,P,av,yn,ya,g,O,D,E,M,W]
    ·linarith only[B,F,I,J,C,K,un,V,g,x,D,E,M,W]
    ·linarith only[B,F,I,G,C,A,P,K,V,O,D,E,Q,f]
    ·linarith only[B,F,I,J,C,A,K,un,V,x,O,D,E,f]
    ·linarith only[B,F,I,A,re,un,V,ue,yn,ya,O,D,E,o,f]
    ·linarith only[B,F,I,J,C,K,un,V,g,x,D,E,M,f]
    ·linarith only[B,F,I,J,C,K,un,V,g,x,D,E,M,f]
  ·linarith only[B,F,J,C,YB,YA,N,V,uk,g,d,D,E,S]
  ·linarith only[B,F,I,J,C,YB,YA,N,V,uk,g,d,D,S]
  ·rcases ubS h.q.hp (by decide) (63) with M|M
   ·linarith only[A,g,d,D,M]
   ·linarith only[B,F,I,J,C,YB,YA,N,V,uk,g,kz,E,M]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M Q hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,n,o,P,W,R,j,m,s,S,U,g,N,d⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hX
  have O:=h.q.hL
  have V:=h.b0
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,K⟩|⟨E,A,K⟩|⟨E,A⟩
  ·rcases hf with D|D
   ·linarith only[O,J,F,I,V,h.so,C,B,P,j,N,M,Q,A,D]
   ·linarith only[O,J,F,I,f,V,h.so,C,B,R,S,U,N,M,E,A,D]
  ·rcases hf with D|D
   ·linarith only[O,J,F,I,V,h.so,C,P,W,N,M,Q,A,K,D]
   ·linarith only[O,J,F,I,f,V,h.so,C,B,R,S,U,N,M,A,K,D]
  ·rcases hf with D|D
   ·linarith only[J,F,I,V,h.so,C,P,W,N,M,Q,E,A,K,D]
   ·linarith only[J,F,I,f,V,C,B,R,S,U,N,M,ef,E,A,K,D]
  ·linarith only[O,J,I,h.q.hv.2,B,h.pay.floor,P,R,N,Q,hw,gr,her,E,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S m hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,j,W,x,f,o,n,g,U,V,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have P:=h.so
  have Q:=h.b0
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,O⟩|⟨F,J,N,O⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,Q,P,A,W,f,U,V,S,hs,hL,hX,F,J,E]
    ·linarith only[I,B,D,Q,P,A,j,W,S,m,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,Q,P,A,C,f,U,V,S,hs,F,J,N,O,E]
    ·linarith only[I,B,D,Q,P,A,j,W,S,m,hs,F,J,N,O,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,Q,P,A,C,f,U,V,S,hs,F,J,N,O,E]
    ·linarith only[I,B,D,Q,P,A,j,W,S,m,hs,F,J,N,O,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hr,Q,P,A,C,f,o,U,V,hs,lmu,xmu,K,N,E]
    ·linarith only[I,B,D,h.q.hr,h.q.hs,A,C,n,hs,rv,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,R,Q,P,A,C,f,U,V,s,hs,hX,lmu,xmu,K,y,F]
   ·linarith only[B,D,A,C,W,o,n,s,hs,rv,lmu,xmu,K,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,o,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hX
  have E:=h.q.hc
  have F:=h.pay.pos
  have I:=h.q.hL
  have N:=h.q.hi
  have P:=high.w2
  have R:=h.pay.pole.1
  have V:=h.b0
  have m:=h.so
  have YG:=h.q.hv.2
  have YL:=h.q.he.2
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,n⟩|⟨M,n⟩|⟨M,n⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,K,S,YD⟩|⟨J,K,S⟩|⟨J,K,S⟩|⟨J,K⟩|⟨J,K,S,YD⟩|⟨J,K,S⟩|⟨J,K,S,_⟩|⟨J,K⟩
   ·linarith only[B,YG,YM,V,m,hg,hw,A,J]
   ·linarith only[B,YG,YM,V,m,hg,hw,A,J]
   ·linarith only[E,D,B,V,m,F,R,av,hg,s,hw,A,la,J,K,S]
   ·rcases ubS h.q.hp (by decide) (115) with Q|Q
    ·linarith only[E,I,D,B,V,F,R,av,yn,ya,hg,s,A,la,J,K,Q]
    ·linarith only[E,I,D,C,N,V,m,F,o,av,s,A,M,J,K,Q]
   ·rcases ubS h.q.hp (by decide) (102) with Q|Q
    ·rcases step53 i (0) with O|O
     ·linarith only[E,B,V,F,R,av,yn,ya,hg,A,la,J,K,S,YD,Q,O]
     ·linarith only[E,B,V,m,F,o,av,yn,ya,hg,s,A,J,K,S,YD,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[E,C,N,F,o,av,ay,s,A,M,J,K,S,YD,Q,O]
     ·linarith only[E,C,N,B,V,m,F,o,av,ya,hg,A,J,K,S,YD,O]
   ·rcases ubS h.q.hp (by decide) (89) with Q|Q
    ·rcases step53 i (0) with O|O
     ·linarith only[YL,B,YM,V,hg,A,la,J,Q,O]
     ·linarith only[E,I,B,V,m,F,o,av,yn,ya,hg,s,A,J,K,S,O]
    ·rcases h.ueM high with ⟨O,f⟩|O|⟨O,f,d,x⟩|⟨O,f,d,x⟩
     ·linarith only[E,I,C,N,B,V,m,F,av,A,M,J,K,S,Q,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
      ·linarith only[E,I,C,N,F,o,av,s,A,M,J,K,S,Q,O]
      ·linarith only[ya,O,U]
     ·rcases ubS h.q.hp (by decide) (90) with U|U
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
       ·linarith only[ay,f,W]
       ·rcases step53 e (0) with YE|YE
        ·linarith only[B,V,m,hg,s,A,J,f,U,YE]
        ·linarith only[E,I,N,V,m,F,o,ya,hg,A,J,K,S,Q,O,W,YE]
      ·linarith only[E,I,C,N,V,m,F,o,s,M,J,K,S,O,U]
     ·linarith only[E,I,YL,B,V,m,h.pay.floor,o,hg,s,A,J,K,S,O,d]
   ·rcases h.ubv high with ⟨Q,g⟩|⟨Q,g,YK,YC⟩|⟨Q,g,YK,YC⟩|⟨Q,g,YK,YC,YS⟩|⟨Q,g,YK,YC,YS⟩
    ·linarith only[E,D,C,h.pay.floor,av,yn,ya,s,A,P,l,M,J,K,S,g]
    ·rcases ubS h.q.hp (by decide) (85) with O|O
     ·linarith only[E,D,B,o,yn,ya,A,P,l,M,J,K,S,Q,YC,O]
     ·linarith only[E,D,N,o,s,A,M,J,K,S,Q,g,YK,YC,O]
    ·rcases h.ueM high with ⟨O,f⟩|O|⟨O,f,d,x⟩|⟨O,f,d,x⟩
     ·linarith only[Q,O]
     ·linarith only[E,D,N,o,A,P,l,M,J,K,S,Q,g,YC,O]
     ·linarith only[E,D,N,o,s,A,M,J,K,S,Q,g,f,d,x]
     ·linarith only[E,D,N,o,s,P,high.w5,l,M,J,K,S,Q,g,x]
    ·linarith only[E,D,C,B,o,s,A,l,M,J,K,S,Q,g,YC]
    ·linarith only[E,D,C,B,o,s,A,l,M,J,K,S,Q,g,YC]
   ·rcases se M J with ⟨Q,g⟩|Q
    ·simp only at g
     rcases h.ubv high with ⟨O,f⟩|⟨O,f,d,x⟩|⟨O,f,d,x⟩|⟨O,f,d,x,YR⟩|⟨O,f,d,x,YR⟩
     ·linarith only[E,I,D,C,h.pay.floor,av,yn,ya,s,A,P,l,M,J,K,f]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·rcases step53 p (2114) with W|W
       ·rcases step53 i (0) with YE|YE
        ·linarith only[B,YM,J,d,x,U,W,YE]
        ·linarith only[E,I,D,YL,YG,o,yn,ya,A,M,J,K,O,f,x,YE]
       ·linarith only[E,I,D,un,o,av,yn,ya,hg,A,l,J,K,d,U,W]
      ·rcases h.ueM high with ⟨W,YJ⟩|W|⟨W,YJ,YP,YI⟩|⟨W,YJ,YP,YI⟩
       ·linarith only[O,W]
       ·linarith only[E,I,D,C,N,o,s,A,M,J,K,O,x,U,W]
       ·linarith only[E,I,D,N,o,s,A,M,J,K,O,f,d,U,YI]
       ·linarith only[E,I,D,N,o,s,A,M,J,K,O,f,d,U,YI]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·rcases step53 e (0) with W|W
       ·linarith only[N,hg,P,l,f,d,U,W]
       ·linarith only[E,I,D,N,o,A,P,l,M,J,K,O,x,U,W]
      ·rcases h.vCases with W|⟨W,YJ,YP,YI,YV,YU⟩
       ·linarith only[E,I,D,N,o,A,high.w5,M,J,K,O,f,x,U,W]
       ·linarith only[N,A,P,M,d,U,W,YJ]
     ·rcases ubS h.q.hp (by decide) (85) with U|U
      ·linarith only[B,YG,hg,s,A,l,f,U]
      ·linarith only[E,I,D,C,B,o,s,A,l,M,J,K,O,x,U]
     ·linarith only[E,I,D,C,B,o,s,A,l,M,J,K,O,f,x]
    ·rcases ubS h.q.hp (by decide) (84) with O|O
     ·linarith only[YL,B,YG,YM,hg,l,O]
     ·rcases h.ubv high with ⟨U,YB⟩|⟨U,YB,YN,YF⟩|⟨U,YB,YN,YF⟩|⟨U,YB,YN,YF,YQ⟩|⟨U,YB,YN,YF,YQ⟩
      ·linarith only[E,I,D,C,h.pay.floor,av,yn,ya,s,A,P,l,M,K,Q,YB]
      ·linarith only[E,I,D,C,N,B,o,A,P,M,K,Q,U,YB,YF]
      ·linarith only[E,I,D,N,o,s,P,high.w5,l,M,K,Q,U,YB,YF]
      ·linarith only[E,I,D,C,B,o,s,A,l,M,K,Q,U,YB,YF]
      ·linarith only[E,I,D,C,B,o,s,A,l,M,K,Q,U,YB,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 M with j|⟨j,YA⟩|j
   ·linarith only[I,D,C,N,B,V,m,F,R,av,A,la,M,n,y,j]
   ·rcases ubS h.q.hp (by decide) (179) with Q|Q
    ·linarith only[D,B,V,F,R,av,yn,ya,s,A,la,M,n,y,j,YA,Q]
    ·linarith only[D,C,N,V,m,F,o,av,s,A,M,n,y,j,YA,Q]
   ·linarith only[I,D,C,R,h.pay.floor,av,yn,ya,s,A,P,l,M,n,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 M with j|⟨j,YA,YH⟩|j
   ·linarith only[I,D,C,N,B,V,m,F,R,av,cm,A,la,M,y,j]
   ·linarith only[C,N,B,V,m,F,R,av,cm,P,l,M,y,j,YA,YH]
   ·linarith only[I,D,C,R,h.pay.floor,av,yn,ya,cm,s,A,P,l,M,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨j,YA⟩|⟨j,YA,YH,YO⟩|⟨j,YA,YH,YO⟩|⟨j,YA,YH,YO,YT⟩|⟨j,YA,YH,YO,YT⟩
   ·linarith only[I,D,C,N,B,V,m,F,av,cm,A,P,l,n,y,j]
   ·linarith only[I,D,C,N,B,V,F,o,yn,ya,cm,P,l,la,n,y,j]
   ·linarith only[I,D,N,V,F,un,o,av,cm,A,P,l,la,n,y,YA]
   ·linarith only[I,D,C,N,V,m,F,o,cm,s,A,l,n,y,j,YA]
   ·linarith only[I,D,C,N,V,m,F,o,cm,s,A,l,n,y,j,YA]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6048 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤T0 256 z d):F6048 z:=by
 have h:=pay ⟨77516202,77516202,-45158492,11518135,40719131,-52237126,-12522572,0,4285768,80433652,1409826,14098249,-19163273,0,691828,1603941,1930710⟩ ⟨by decide,by decide,by decide,cast76xa465k13⟩
 dsimp only [F6048,holds,coords,R6048,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa508k0:Rules53 .a 1024 ⟨12708951,8472801,-42635254,10625501,10692251,-21317612,-2082997,0,4000000010,45368128,0,4304596,-10087821,3159238,568357,0,520967⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.bi
  have E:=h.q.hL
  have F:=h.cz
  have G:=h.q.hv.2
  have I:=h.q.hr
  have J:=h.q.hv.1
  have Q:=h.q.he.2
  have S:=h.pay.pole.1
  have j:=h.q.he.1
  have x:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,P,M,kz,d,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,W,N⟩|⟨B,C,W,N,l⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C,W⟩|⟨B,C⟩
  ·rcases h.vCases with R|⟨R,YA,YF,YE,YD,YC⟩
   ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩
    ·linarith only[A,J,D,h.so,F,o,n,P,M,B,C,N,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·rcases ubS h.q.hp (by decide) (0) with s|s
      ·rcases step53 i (0) with g|g
       ·linarith only[A,I,D,F,re,f,M,B,C,N,R,K,g]
       ·linarith only[A,G,I,h.so,F,S,n,P,hz.hw,B,C,N,g]
      ·linarith only[A,j,x,D,F,f,ay,B,C,N,R,K,O,V,s]
     ·rcases step53 i (0) with s|s
      ·linarith only[A,D,F,h.limit,re,f,ya,M,B,C,N,R,K,V,s]
      ·linarith only[A,G,I,h.q.hK,h.so,F,f,n,B,C,N,K,s]
    ·linarith only[A,Q,D,F,f,n,M,B,C,N,R,K,O,U]
    ·linarith only[A,Q,D,F,f,n,M,B,C,N,R,K,O,U]
    ·linarith only[A,Q,D,F,f,n,M,B,C,N,R,K,O,U]
    ·linarith only[A,Q,D,F,f,n,M,B,C,N,R,K,O,U]
    ·linarith only[A,Q,D,F,f,n,M,B,C,N,R,K,O,U]
   ·linarith only[A,x,D,F,S,o,n,P,kz,B,C,N,R]
  ·linarith only[A,D,h.so,S,re,o,n,P,M,B,C,N,l]
  ·rcases h.noGPay with R|⟨R,YA⟩|R
   ·linarith only[j,J,G,h.b0,h.so,az,hz.hw,B,R]
   ·linarith only[A,E,j,I,D,F,o,n,P,M,B,C,R]
   ·rcases h.ucJ with ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩
    ·linarith only[A,E,j,I,D,F,o,n,P,M,B,C,K]
    ·linarith only[A,E,x,D,F,h.limit,o,f,uv,n,P,B,C,O]
    ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
    ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
    ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
    ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
    ·rcases h.zero67 with V|V|V|⟨V,YB⟩|V|V|V
     ·linarith only[K,V]
     ·linarith only[O,V]
     ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
     ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
     ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
     ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
     ·linarith only[A,E,J,G,I,D,F,o,f,P,M,B,C]
  ·linarith only[A,E,j,I,D,S,o,n,P,M,B,C,W]
  ·linarith only[A,E,j,I,D,F,S,o,n,P,M,B,C]
  ·linarith only[A,E,Q,x,D,F,f,uk,n,kz,d,B,W]
  ·linarith only[A,E,Q,x,D,f,uk,n,kz,d,B,C,W]
  ·linarith only[A,E,Q,x,D,F,f,uk,n,kz,d,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 I K hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,R,N,S,f,U,j,P,Q,o,M,n⟩:=h.basics
  have A:=h.pay.pole.1
  have F:=h.q.hi
  have J:=h.q.hL
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside I hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩
  ·rcases hf with D|D
   ·linarith only[J,h.q.he.2,F,h.q.hK,h.bi,h.so,O,A,N,M,I,K,B,D]
   ·linarith only[J,h.q.he.1,F,h.b0,h.so,O,A,S,P,Q,M,I,K,C,B,D]
  ·rcases hf with D|D
   ·linarith only[J,F,h.b0,h.so,O,A,R,N,M,I,K,C,E,D]
   ·linarith only[J,h.q.he.1,F,h.b0,h.so,O,A,S,P,Q,M,I,K,B,E,D]
  ·linarith only[F,h.bi,O,R,N,M,I,K,ef,gr,her,C,B,E]
  ·linarith only[J,F,h.q.hv.2,h.bi,O,A,N,M,I,K,hw,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,n,x,j,f,U,d,m,o,V,W,ay,s,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have E:=h.q.hc
  have J:=h.q.he.1
  have K:=h.so
  have N:=h.cz
  have R:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q⟩
   ·rcases nu with C|C
    ·linarith only[E,J,B,R,K,N,A,U,V,W,S,P,hk,hL,D,I,C]
    ·linarith only[E,B,R,K,N,A,j,f,S,P,hk,hL,D,I,C]
   ·rcases nu with C|C
    ·linarith only[E,J,B,R,K,N,A,U,V,W,S,P,hk,D,I,O,C]
    ·linarith only[E,B,R,K,N,A,j,f,S,P,hk,D,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,J,B,R,K,N,A,U,V,W,S,P,hk,D,I,O,C]
    ·linarith only[E,B,R,K,N,A,j,f,S,P,hk,D,I,O,C]
   ·rcases nu with C|C
    ·linarith only[E,J,B,h.q.hr,R,K,N,A,U,m,P,hk,lmu,F,Q,C]
    ·linarith only[E,B,h.q.hs,h.bi,K,N,A,n,o,P,hk,F,D,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[J,B,R,K,N,A,U,m,V,W,s,P,hs,lmu,F,y,D]
   ·linarith only[B,h.q.hs,h.bi,K,N,A,n,o,s,P,hk,lmu,F,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,m,uv,W,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have I:=h.pay.pole.1
  have K:=h.q.hi
  have N:=h.cz
  have P:=h.q.hv.1
  have Q:=high.w2
  have R:=h.q.hL
  have V:=h.b0
  have f:=h.so
  have n:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have U:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with F|⟨F,j⟩|⟨F,j⟩|⟨F,j⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,D,J,s⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,s⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩
   ·linarith only[P,h.q.hv.2,h.q.ha,V,f,x,hw,A,B]
   ·linarith only[P,h.q.hv.2,h.q.ha,V,f,x,hw,A,B]
   ·linarith only[C,P,V,f,N,I,d,W,x,U,hw,A,B,D,J]
   ·linarith only[C,R,E,K,V,f,N,I,d,W,x,U,A,B,D]
   ·rcases ubS h.q.hp (by decide) (409) with M|M
    ·linarith only[C,P,V,f,N,I,d,W,x,U,A,B,D,s,M]
    ·linarith only[C,E,K,V,f,N,m,W,U,A,F,B,D,s,M]
   ·rcases ubS h.q.hp (by decide) (358) with M|M
    ·rcases step53 i (0) with O|O
     ·linarith only[C,R,P,V,N,I,d,W,x,A,la,B,J,M,O]
     ·linarith only[C,R,P,V,N,m,W,yn,ya,x,U,A,la,B,J,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[C,R,E,K,n,N,m,W,ay,U,A,F,B,J,M,O]
     ·linarith only[C,R,E,K,V,f,N,m,W,ya,x,U,A,B,J,O]
   ·rcases h.ubv high with ⟨M,S⟩|⟨M,S,o,l⟩|⟨M,S,o,l⟩|⟨M,S,o,l,YB⟩|⟨M,S,o,l,YB⟩
    ·linarith only[C,E,K,n,N,W,U,A,Q,g,F,B,D,J,M]
    ·rcases ubS h.q.hp (by decide) (341) with O|O
     ·linarith only[C,P,n,N,m,yn,ya,U,Q,g,F,B,D,J,M,O]
     ·linarith only[C,K,n,N,m,U,A,F,B,D,J,M,S,o,O]
    ·linarith only[C,K,n,N,m,U,Q,high.w5,F,B,D,J,M,S]
    ·rcases ubS h.q.hp (by decide) (341) with O|O
     ·linarith only[P,h.q.hv.2,x,U,A,g,S,O]
     ·linarith only[C,K,n,N,m,U,A,g,F,B,D,J,M,o,O]
    ·rcases h.vCases with O|⟨O,YA,YF,YE,YD,YC⟩
     ·linarith only[C,E,n,N,m,U,A,g,F,B,D,J,M,S,O]
     ·linarith only[U,Q,S,O,YA]
   ·rcases se F B with ⟨M,S⟩|M
    ·simp only at S
     linarith only[C,R,E,K,n,N,m,W,U,A,Q,g,F,B,D]
    ·linarith only[C,R,E,K,n,N,m,W,U,A,Q,g,F,D,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,E,K,V,f,N,I,d,W,U,A,Q,F,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,E,K,V,f,N,I,d,W,cm,U,A,Q,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,E,K,V,f,N,I,d,W,U,A,Q,F,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6062 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤T0 1024 z d):F6062 z:=by
 have h:=pay ⟨12708951,8472801,-42635254,10625501,10692251,-21317612,-2082997,0,4000000010,45368128,0,4304596,-10087821,3159238,568357,0,520967⟩ ⟨by decide,by decide,by decide,cast76xa508k0⟩
 dsimp only [F6062,holds,coords,R6062,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa530k0:Rules53 .a 2048 ⟨26683805,500,-90203523,21088639,24013248,-45101747,-5594714,0,20019184,72414683,0,9209236,-20019054,6139338,1189904,0,1017303⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  obtain ⟨re,m,um,f,uv,av,g,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.bi
  have E:=h.cz
  have F:=h.q.hL
  have I:=h.q.hv.1
  have M:=h.q.he.1
  have O:=h.pay.pole.1
  have W:=h.so
  have j:=h.q.hv.2
  have n:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,Q,N,l,o,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,S,K⟩|⟨B,C,S,K,d⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩
  ·rcases h.vCases with R|⟨R,YA,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩
    ·linarith only[lev,A,I,D,W,E,m,U,Q,N,B,C,K,G]
    ·rcases step53 i (0) with x|x
     ·linarith only[lev,A,h.q.hK,D,E,re,f,N,B,C,K,R,G,x]
     ·rcases step53 k (-1) with s|s
      ·linarith only[lev,A,I,j,n,W,E,O,g,U,B,C,K,s]
      ·linarith only[lev,A,j,n,D,E,f,U,B,C,K,G,x,s]
    ·linarith only[lev,A,D,W,E,f,U,N,B,C,K,R,G,J,P]
    ·linarith only[lev,A,D,W,E,f,U,N,B,C,K,R,G,J,P]
    ·linarith only[lev,A,D,W,E,f,U,N,B,C,K,R,G,J,P]
    ·linarith only[lev,A,D,W,E,f,U,N,B,C,K,R,G,J,P]
    ·linarith only[lev,A,D,W,E,f,U,N,B,C,K,R,G,J,P]
   ·linarith only[lev,A,h.q.hi,D,E,O,m,U,Q,l,B,C,K,R]
  ·linarith only[lev,A,D,W,O,re,m,U,Q,N,B,C,K,d,lev]
  ·rcases h.noGPay with R|⟨R,YA⟩|R
   ·linarith only[lev,M,I,j,h.b0,W,az,hz.hw,B,lev,R]
   ·linarith only[lev,A,F,j,D,E,m,U,Q,N,hz.hw,B,C,lev,R]
   ·rcases h.ucJ with ⟨G,J⟩|⟨G,J⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩
    ·linarith only[lev,A,F,M,D,E,m,U,Q,N,hz.hw,B,C,lev,G]
    ·linarith only[lev,A,F,h.q.hi,D,E,h.limit,m,f,uv,U,Q,B,C,lev,J]
    ·linarith only[lev,A,F,I,j,n,D,E,m,f,Q,N,B,C,lev]
    ·linarith only[lev,A,F,M,I,D,E,m,f,U,Q,N,B,C,lev]
    ·linarith only[lev,A,F,M,I,D,E,m,f,U,Q,N,B,C,lev]
    ·linarith only[lev,A,F,M,D,E,m,f,U,Q,N,hz.hw,B,C,lev]
    ·linarith only[lev,A,F,M,D,E,m,f,U,Q,N,hz.hw,B,C,lev]
  ·linarith only[lev,A,F,M,I,n,D,O,U,Q,N,B,C,S,lev]
  ·linarith only[lev,A,F,M,I,n,D,E,O,U,Q,N,B,C,lev]
  ·linarith only[lev,A,F,h.q.he.2,D,W,E,f,g,U,l,o,B,S,lev]
  ·linarith only[lev,A,F,h.q.hi,D,W,f,g,U,l,o,B,C,S,lev]
  ·linarith only[lev,A,F,h.q.he.2,I,D,E,f,g,U,l,o,B,C,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K F hw hf hp cost
  norm_num[ubJ] at lev
  obtain ⟨m,W,f,I,J,U,S,V,j,Q,R,o,M,n⟩:=h.basics
  have D:=h.q.hc
  have N:=h.q.hi
  have O:=h.q.hL
  have P:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[lev,D,O,N,P,h.bi,h.so,h.cz,h.pay.pole.1,I,S,K,F,A,lev,E]
   ·linarith only[lev,D,O,h.q.hv.1,P,h.bi,h.so,h.cz,h.pay.pole.1,U,Q,R,K,F,B,A,lev,E]
  ·linarith only[lev,D,O,N,h.bi,h.so,h.cz,I,J,M,F,gr,her,B,C,lev]
  ·linarith only[lev,D,N,h.bi,h.so,h.cz,I,J,M,F,ef,her,B,A,C,lev]
  ·linarith only[lev,D,O,N,P,h.bi,h.cz,I,J,M,F,hw,her,B,A,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R P hk hs hv hL hX cost
  norm_num[ubJ] at lev
  obtain ⟨n,x,d,W,f,S,g,j,l,U,V,ay,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.hv.2
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have m:=h.q.hr
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,Q,O⟩|⟨C,I,Q,O⟩|⟨C,I,Q⟩
   ·rcases nu with B|B
    ·linarith only[lev,D,s,E,N,J,K,A,S,U,V,R,P,hk,hL,C,I,lev,B]
    ·linarith only[lev,D,E,N,J,K,A,W,f,R,P,hk,hL,C,I,lev,B]
   ·rcases nu with B|B
    ·linarith only[lev,D,s,E,N,J,K,A,S,U,V,R,P,hk,C,I,O,lev,B]
    ·linarith only[lev,D,E,N,J,K,A,W,f,R,P,hk,C,I,O,lev,B]
   ·rcases nu with B|B
    ·linarith only[lev,D,s,E,N,J,K,A,S,U,V,R,P,hk,lmu,C,O,lev,B]
    ·linarith only[lev,D,E,N,J,K,A,W,f,R,P,hk,lmu,C,O,lev,B]
   ·rcases nu with B|B
    ·linarith only[lev,D,h.q.he.1,m,N,J,K,A,S,j,P,hk,rv,lmu,F,Q,lev,B]
    ·linarith only[lev,D,h.q.he.1,m,N,J,K,A,j,P,hk,rv,F,C,Q,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[lev,m,N,J,K,A,n,S,U,V,o,P,hs,rv,lmu,F,y,lev,C]
   ·linarith only[lev,N,J,K,A,n,W,j,o,P,hk,rv,lmu,F,y,lev,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  obtain ⟨re,d,um,o,uv,V,uk,ur,ue,s,x,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hv.1
  have I:=h.q.hc
  have M:=h.cz
  have N:=high.w2
  have O:=h.bi
  have P:=h.q.hL
  have S:=h.so
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have j:=high.hi
  have R:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket j with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,D,J,m⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,m⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩
   ·linarith only[lev,E,l,h.q.ha,h.b0,S,j,hw,A,B,lev]
   ·linarith only[lev,E,l,h.q.ha,h.b0,S,j,hw,A,B,lev]
   ·linarith only[lev,I,E,S,M,C,V,s,x,j,R,hw,A,la,B,D,J,lev]
   ·linarith only[lev,I,P,E,O,S,M,C,V,s,x,j,R,A,la,B,D,lev]
   ·linarith only[lev,I,E,O,S,M,C,V,s,x,j,R,A,la,B,D,m,lev]
   ·rcases ubS h.q.hp (by omega) (716) with K|K
    ·linarith only[lev,I,P,E,l,S,M,C,V,s,x,j,A,la,B,J,lev,K]
    ·linarith only[lev,I,P,E,O,S,M,C,V,s,x,j,R,A,la,B,J,K]
   ·rcases h.ubv high with ⟨K,Q⟩|⟨K,Q,W,n⟩|⟨K,Q,W,n⟩|⟨K,Q,W,n,g⟩|⟨K,Q,W,n,g⟩
    ·linarith only[lev,I,h.q.hi,O,M,uv,V,R,A,N,f,F,B,D,J,lev,K]
    ·linarith only[lev,I,h.q.he.1,E,O,M,o,R,A,N,F,B,D,J,lev,K,Q]
    ·linarith only[lev,I,O,M,o,R,A,N,high.w5,f,F,B,D,J,lev,K,Q]
    ·linarith only[lev,I,h.q.hi,O,M,o,R,A,f,F,B,D,J,lev,K,Q,W]
    ·linarith only[lev,I,h.q.hi,O,M,o,R,A,f,F,B,D,J,lev,K,Q,W]
   ·rcases se F B with ⟨K,Q⟩|K
    ·simp only at Q
     linarith only[lev,I,P,h.q.he.1,E,O,M,o,V,R,A,N,f,F,B,D,lev]
    ·linarith only[lev,I,P,h.q.he.1,E,O,M,o,V,R,A,N,f,F,D,K,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,P,O,S,M,C,d,V,R,A,N,f,la,F,U,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,P,O,S,M,C,d,V,cm,R,A,N,f,la,F,y,lev]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,P,O,S,M,C,d,V,R,A,N,f,la,F,U,y,lev]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6069 (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤T0 2048 z d):F6069 z:=by
 have h:=pay ⟨26683805,500,-90203523,21088639,24013248,-45101747,-5594714,0,20019184,72414683,0,9209236,-20019054,6139338,1189904,0,1017303⟩ ⟨by decide,by decide,by decide,cast76xa530k0⟩
 dsimp only [F6069,holds,coords,R6069,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76tb1253k0:uAos .skip 64 ⟨106637159,38560772,-131187718,35799245,39287155,-75086260,-22041210,0,24143609,107828490,0,6748395,-21681530,5165019,3483532,0,0⟩ 0 2582507:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,l,V,g,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have B:=h.q.hc
  have C:=h.q.hv.1
  have D:=h.cz
  have F:=h.bi
  have G:=h.q.hL
  have P:=h.pay.pole.1
  have U:=h.q.hr
  have W:=h.q.hv.2
  have f:=h.q.he.1
  have j:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨R,O,K,kz,o,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨A,I,d,x⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩
  ·have N:0≤yJ+2*z:=by clear * - jet A h;have:=h.cz;omega
   rcases h.vCases with S|⟨S,s,YD,YC,YB,YA⟩
   ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩
    ·linarith only[B,C,F,j,D,n,R,O,K,A,I,N,E]
    ·rcases step53 i (0) with m|m
     ·linarith only[B,h.q.hs,F,D,re,V,K,A,I,N,S,E,m]
     ·linarith only[B,C,U,F,j,D,V,R,A,I,N,E,m]
    ·linarith only[B,C,F,j,D,V,R,K,A,I,N,E,J,M]
    ·linarith only[B,C,F,j,D,V,R,K,A,I,N,E,J,M]
    ·linarith only[B,C,F,j,D,V,R,K,A,I,N,E,J,M]
    ·linarith only[B,C,F,j,D,V,R,K,A,I,N,E,J,M]
    ·linarith only[B,C,F,j,D,V,R,K,A,I,N,E,J,M]
   ·linarith only[B,h.q.hi,F,D,P,n,R,O,kz,A,I,N,S]
  ·have N:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   rcases h.noGPay with S|⟨S,s⟩|S
   ·linarith only[B,G,f,C,F,D,l,V,R,az,hz.hw,A,N,S]
   ·linarith only[B,G,f,U,F,D,R,O,K,hz.hw,A,N,S]
   ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩
    ·linarith only[B,G,f,U,F,D,R,O,K,hz.hw,A,N,E]
    ·linarith only[B,G,h.q.hi,F,D,h.limit,n,V,g,R,O,A,N,J]
    ·linarith only[B,G,C,W,F,D,n,V,O,K,hz.hw,A,N]
    ·linarith only[B,G,C,W,U,F,D,V,R,K,A,N,E]
    ·linarith only[B,G,C,W,U,F,D,V,R,K,A,N,E]
    ·linarith only[B,G,C,W,F,D,n,V,O,K,hz.hw,A,N]
    ·linarith only[B,G,C,W,F,D,n,V,O,K,hz.hw,A,N]
  ·have N:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[B,G,f,U,F,D,P,R,O,K,hz.hw,A,N]
  ·have N:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[B,G,f,U,F,D,P,R,O,K,hz.hw,A,N]
  ·have N:-128≤yJ:=by clear * - jet A h;have:=h.cz;omega
   linarith only[B,G,h.q.hi,F,j,D,P,V,uk,R,o,A,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E J hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,R,S,N,I,m,U,Q,V,O,P,j,K,f⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  have F:-128≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,M⟩|⟨A,B,M⟩|⟨A,B⟩
  ·linarith only[D,C,h.bi,h.so,h.cz,N,I,K,E,J,gr,her,A,F]
  ·linarith only[D,C,h.bi,h.so,h.cz,N,I,K,E,J,gr,her,A,F]
  ·linarith only[D,C,h.bi,h.cz,N,I,K,E,J,ef,gr,her,A,F]
  ·linarith only[D,C,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,I,K,E,J,hw,her,A,F]
  ·linarith only[D,C,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,I,K,E,J,hw,her,A,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,l,d,f,m,uk,j,ue,V,W,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.bi
  have R:=h.q.he.1
  have o:=h.q.hr
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 F
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨B,J⟩,K⟩|⟨⟨B,J,U,n⟩,K⟩|⟨⟨B,J,U,n⟩,K⟩|⟨⟨B,J,U⟩,K⟩
   ·rcases nu with C|C
    ·linarith only[I,R,E,P,N,O,A,m,V,W,S,Q,hk,hL,B,K,C]
    ·linarith only[I,E,x,P,N,O,A,f,S,Q,hk,hL,B,K,C]
   ·rcases nu with C|C
    ·linarith only[I,R,E,P,N,O,A,m,V,W,S,Q,hk,B,J,K,C]
    ·linarith only[I,E,x,P,N,O,A,f,S,Q,hk,B,J,K,C]
   ·rcases nu with C|C
    ·linarith only[I,R,E,P,N,O,A,m,V,W,S,Q,hk,B,J,K,C]
    ·linarith only[I,E,x,P,N,O,A,f,S,Q,hk,B,J,K,C]
   ·linarith only[I,R,o,P,N,O,A,j,Q,hk,rv,F,B,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have K:=rest3 (by omega)
   norm_num[urn,urj] at K
   rcases nu with B|B
   ·linarith only[E,o,P,N,O,A,j,V,W,s,Q,hs,rv,lmu,F,K,B]
   ·linarith only[E,o,P,N,O,A,j,s,Q,hk,rv,lmu,F,K,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hc
  have F:=h.q.he.1
  have J:=h.cz
  have K:=h.bi
  have O:=h.q.hL
  have Q:=high.w2
  have R:=h.so
  have S:=h.q.hi
  have U:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with D|⟨D,V⟩|⟨D,V⟩|⟨D,V⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   rcases one with ⟨B,I,j,YC⟩|⟨B,I,j⟩|⟨B,I,j⟩|⟨B,I⟩|⟨B,I,j,YC⟩|⟨B,I,j⟩|⟨B,I,j,_⟩|⟨B,I⟩
   ·have N:-128≤yJ:=by clear * - jm B;omega
    linarith only[U,h.q.hv.2,h.q.ha,h.b0,R,d,hw,A,B]
   ·have N:-128≤yJ:=by clear * - jm B;omega
    linarith only[U,h.q.hv.2,h.q.ha,h.b0,R,d,hw,A,B]
   ·have N:-128≤yJ:=by clear * - jm B;omega
    linarith only[E,U,R,J,C,n,yn,ya,d,f,hw,A,la,B,I,N]
   ·have N:-128≤yJ:=by clear * - jm B;omega
    linarith only[E,O,F,K,R,J,C,un,n,d,f,A,la,B,N]
   ·have N:-64≤yJ:=by clear * - jm B;omega
    rcases ubS h.q.hp (by decide) (25) with M|M
    ·linarith only[E,U,R,J,C,n,yn,ya,d,f,A,la,B,I,N,M]
    ·linarith only[E,F,S,K,R,J,m,n,f,A,D,B,I,N,M]
   ·have N:64≤yJ:=by clear * - jm B;omega
    rcases h.vCases with M|⟨M,o,YG,YF,YE,YB⟩
    ·rcases ubS h.q.hp (by decide) (22) with P|P
     ·linarith only[E,O,U,R,J,m,n,yn,ya,d,f,A,la,B,N,P]
     ·linarith only[E,O,F,K,R,J,m,n,f,A,D,B,N,M,P]
    ·linarith only[E,O,S,K,R,J,C,d,f,A,B,N,M,o,YB]
   ·have N:-128≤yJ:=by clear * - jm B;omega
    rcases h.vCases with M|⟨M,o,YG,YF,YE,YB⟩
    ·rcases h.ubv high with ⟨P,W⟩|⟨P,W,YA,l⟩|⟨P,W,YA,l⟩|⟨P,W,YA,l,YD⟩|⟨P,W,YA,l,YD⟩
     ·linarith only[E,F,K,J,n,f,A,Q,x,D,B,I,N,M,P]
     ·rcases ubS h.q.hp (by decide) (21) with g|g
      ·linarith only[E,U,K,J,m,yn,ya,A,Q,D,B,I,N,P,W,g]
      ·linarith only[E,F,S,K,J,m,A,D,B,I,N,M,P,W,g]
     ·linarith only[E,S,K,J,m,yn,ya,A,x,D,B,I,N,M,P,W]
     ·linarith only[E,F,K,J,m,f,A,x,D,B,I,N,M,P,W]
     ·linarith only[E,F,K,J,m,f,A,x,D,B,I,N,M,P,W]
    ·linarith only[E,S,K,J,C,f,A,Q,D,B,I,N,M,o,YB]
   ·have N:-128≤yJ:=by clear * - jm B;omega
    rcases se D B with ⟨M,o⟩|M
    ·simp only at o
     linarith only[E,O,S,K,J,m,uv,f,A,Q,high.w5,x,D,B,N]
    ·linarith only[E,O,S,K,J,m,uv,f,A,Q,high.w5,x,D,M,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   rcases hb2 D with s|⟨s,YH⟩|s
   ·linarith only[O,F,K,R,J,C,un,n,f,A,la,D,V,N,s]
   ·linarith only[F,K,R,J,C,un,n,f,A,la,D,V,N,s,YH]
   ·linarith only[O,S,K,J,m,uv,f,A,Q,high.w5,x,D,V,N,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   linarith only[O,F,K,R,J,C,un,n,cm,f,A,Q,x,D,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   linarith only[O,F,K,R,J,C,un,n,cm,f,A,Q,x,V,N]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6080 (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E → 0≤T0 64 z d+C*z.mix+E*J):F6080 z:=by
 have h:=pay ⟨106637159,38560772,-131187718,35799245,39287155,-75086260,-22041210,0,24143609,107828490,0,6748395,-21681530,5165019,3483532,0,0⟩ (0) (2582507) ⟨by decide,by decide,by decide,jet76tb1253k0⟩
 dsimp only [F6080,holds,coords,R6080,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (2582507:ℚ)/1*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb295k53:JRulesB72 .e .psi 256 ⟨100000500,97895237,-95070155,19699874,57493224,-77192957,-14348107,0,2919696,10,1409826,12456364,-31329219,96377,3044482,0,1765830⟩ 0 814734:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,av,uk,ur,g,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.limit
  have K:=h.q.hr
  have N:=h.cz
  have O:=h.q.he.1
  have S:=h.q.he.2
  have V:=h.pay.pos
  have YD:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨l,n,Q,kz,YE,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨E,G,YJ,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩
  ·have U:0≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqn (mix) E (by decide) with ⟨YC,j,YH,YI⟩|⟨YC,j,YH,YI,YK⟩
   ·rcases h.ucJ with ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩
    ·linarith only[A,C,F,I,N,V,un,g,n,Q,YE,E,G,x,U,P]
    ·rcases step53 i (0) with M|M
     ·linarith only[A,C,B,h.b0,I,h.so,N,V,un,W,n,Q,E,G,x,U]
     ·rcases h.noGPay with R|⟨R,d⟩|R
      ·linarith only[A,C,YD,K,h.q.hs,h.so,N,V,W,l,E,G,x,U,P,M]
      ·linarith only[A,P,R]
      ·linarith only[A,C,YD,K,h.q.hs,h.so,N,V,W,l,E,G,x,U,P,M]
    ·linarith only[A,C,S,F,I,N,V,W,l,Q,E,G,x,U,P,f,s]
    ·linarith only[A,C,S,F,I,N,V,W,l,Q,E,G,x,U,P,f,s]
    ·linarith only[A,C,S,F,I,N,V,W,l,Q,E,G,x,U,P,f,s]
    ·linarith only[A,C,S,F,B,I,N,W,Q,E,G,x,U,P,f,s,o]
    ·rcases ubS h.q.hp (by decide) (0) with M|M
     ·linarith only[A,S,E,f,s,M]
     ·linarith only[A,C,F,h.b0,h.so,N,W,Q,az,E,G,x,U,P,f,o,M]
   ·linarith only[A,C,F,I,V,h.pay.pole.1,un,g,n,Q,YE,E,G,x,YI,U]
  ·have U:-512≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uhz (mix) E (by decide) with ⟨YC,j⟩|⟨YC,j,YH⟩
   ·rcases h.ucJ with ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩
    ·linarith only[A,C,D,O,B,K,I,N,h.pay.floor,yn,ya,l,n,Q,E,G,U,f]
    ·linarith only[A,C,D,F,I,N,J,W,uv,rb,l,n,E,G,U,P,f]
    ·linarith only[A,C,D,O,F,B,K,I,N,J,W,Q,E,G,U,P,o]
    ·rcases h.ucM with M|M|M|M|⟨M,m⟩|M|M|M
     ·linarith only[A,P,M]
     ·linarith only[A,f,M]
     ·rcases h.zero67 with R|R|R|⟨R,d⟩|R|R|R
      ·linarith only[A,P,R]
      ·linarith only[A,f,R]
      ·linarith only[A,C,D,O,F,B,K,I,N,W,Q,E,G,U,P,M,R]
      ·linarith only[A,C,D,F,B,K,I,N,W,g,Q,E,G,U,P,M,d]
      ·linarith only[A,C,D,F,B,K,h.q.ha,I,N,W,Q,E,G,U,P,o,R]
      ·linarith only[A,C,D,F,B,K,I,N,W,g,Q,E,G,U,P,M,R]
      ·linarith only[A,C,D,F,B,K,I,N,W,g,Q,E,G,U,P,M,R]
     ·linarith only[A,C,D,O,F,B,K,I,N,J,W,Q,E,G,U,P,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,m]
     ·linarith only[A,C,D,O,B,I,N,W,yn,ya,Q,az,E,G,U,P,s,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
      ·linarith only[A,C,D,F,B,K,I,N,W,g,ay,Q,E,G,U,P,M,R]
      ·linarith only[A,C,D,B,I,N,J,re,W,g,ya,Q,E,G,U,P,M,R]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,M]
    ·linarith only[A,C,D,B,I,N,re,W,g,yn,ya,Q,E,G,U,P,s,o]
    ·rcases h.zero67 with M|M|M|⟨M,m⟩|M|M|M
     ·linarith only[A,P,M]
     ·linarith only[A,f,M]
     ·linarith only[A,C,D,O,F,B,K,I,N,J,W,Q,E,G,U,P,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,m]
     ·linarith only[A,C,D,O,F,B,K,I,N,W,Q,E,G,U,P,o,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,M]
    ·rcases h.zero67 with M|M|M|⟨M,m⟩|M|M|M
     ·linarith only[A,P,M]
     ·linarith only[A,f,M]
     ·linarith only[A,C,D,O,F,B,K,I,N,J,W,Q,E,G,U,P,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,m]
     ·linarith only[A,C,D,O,F,B,K,I,N,W,Q,E,G,U,P,o,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,M]
     ·linarith only[A,C,D,F,B,K,I,N,J,W,g,Q,E,G,U,P,M]
   ·rcases h.noGPay with P|⟨P,f⟩|P
    ·linarith only[A,O,B,YD,h.b0,h.so,az,hz.hw,E,P]
    ·linarith only[A,C,D,O,B,K,I,h.pay.floor,yn,ya,l,n,Q,E,G,j,U,f]
    ·rcases h.ucJ with ⟨M,m⟩|⟨M,m⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩
     ·linarith only[A,C,D,O,B,YD,I,av,yn,ya,n,Q,E,G,j,U,P,m]
     ·linarith only[A,C,D,S,F,I,J,un,W,l,n,E,G,j,U,P,m]
     ·linarith only[A,C,D,O,F,B,K,I,J,W,Q,E,G,j,U,M,YB]
     ·linarith only[A,C,D,S,F,B,I,J,un,W,n,Q,E,G,j,U,YB]
     ·linarith only[A,C,D,B,I,re,W,g,yn,ya,Q,E,G,j,U,M,YG,YB]
     ·rcases h.zero67 with R|R|R|⟨R,d⟩|R|R|R
      ·linarith only[A,M,R]
      ·linarith only[A,m,R]
      ·linarith only[A,C,D,O,F,B,K,I,J,W,Q,E,G,j,U,M,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,d]
      ·linarith only[A,C,D,O,F,B,K,I,W,Q,E,G,j,U,M,YB,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,R]
     ·rcases h.zero67 with R|R|R|⟨R,d⟩|R|R|R
      ·linarith only[A,M,R]
      ·linarith only[A,m,R]
      ·linarith only[A,C,D,O,F,B,K,I,J,W,Q,E,G,j,U,M,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,d]
      ·linarith only[A,C,D,O,F,B,K,I,W,Q,E,G,j,U,M,YB,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,R]
      ·linarith only[A,C,D,F,B,K,I,J,W,g,Q,E,G,j,U,M,R]
  ·have U:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YC,j⟩:=ugc (mix) E (by decide)
   rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with P|P
   ·rcases h.noGPay with M|⟨M,m⟩|M
    ·linarith only[A,O,B,YD,ay,az,hz.hw,E,P,M]
    ·linarith only[A,C,D,O,B,K,h.q.ha,I,N,h.pay.floor,l,n,Q,E,G,U,m]
    ·rcases h.ucJ with ⟨R,d⟩|⟨R,d⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩
     ·linarith only[A,C,D,O,B,h.q.ha,I,N,av,l,n,Q,E,G,U,M,d]
     ·linarith only[A,C,D,S,F,I,N,J,un,W,l,n,E,G,U,M,d]
     ·linarith only[A,C,D,F,B,I,N,J,re,W,Q,hz.hw,E,G,U,R,YA]
     ·linarith only[A,C,D,S,F,B,I,N,J,un,W,n,Q,E,G,U,YA]
     ·linarith only[A,C,D,B,h.q.ha,I,N,re,W,g,Q,E,G,U,R,YF,YA]
     ·linarith only[A,C,D,S,F,I,N,J,un,W,l,n,E,G,U,M,YA]
     ·linarith only[A,C,D,S,F,I,N,J,un,W,l,n,Q,E,G,U,YA]
   ·linarith only[A,C,D,S,B,I,N,h.pay.floor,J,um,W,ya,l,Q,E,G,U,P]
  ·have U:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   obtain ⟨YC,j⟩:=ugT (mix) E (by decide)
   linarith only[A,C,D,O,B,I,N,um,W,rb,l,n,Q,E,G,U]
  ·have U:-1024≤yJ:=by clear * - jet E h;have:=h.cz;omega
   rcases uqo (mix) E (by decide) with ⟨YC,j,YH⟩|⟨YC,j,YH⟩|⟨YC,j⟩
   ·linarith only[A,C,D,S,F,I,N,V,W,uk,l,kz,YE,E,G,U]
   ·linarith only[A,C,D,S,F,I,V,W,uk,l,kz,YE,E,G,j,U]
   ·linarith only[A,C,D,S,F,I,N,V,W,uk,l,kz,YE,G,YC,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 U g hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,j,V,l,ur,ue,x,d,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.he.2
  have D:=h.q.hi
  have E:=h.pay.pole.1
  have I:=h.q.hL
  have J:=h.pay.pos
  have M:=h.cz
  have W:=h.q.hv.2
  have f:=h.q.hv.1
  have n:=h.so
  have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside U hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have R:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,O⟩|⟨N,O,s⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with Q|Q
     ·linarith only[A,I,B,D,h.q.hK,h.bi,M,E,l,S,U,g,lf,F,R,K,Q]
     ·linarith only[A,I,B,D,h.bi,M,E,h.pay.floor,un,V,l,S,U,g,F,R,K,Q]
    ·linarith only[A,I,B,D,f,o,n,M,J,E,V,x,d,S,U,C,F,R,K]
   ·rcases hf with K|K
    ·linarith only[A,I,B,D,o,n,M,J,m,j,S,U,g,F,N,R,K]
    ·linarith only[A,I,B,D,f,o,n,M,J,E,V,x,d,S,U,C,F,R,K]
  ·obtain ⟨N,O,s⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,I,B,D,o,n,M,J,m,j,S,U,g,C,F,R,K]
   ·rcases h.far1 U more C with Q|Q
    ·linarith only[A,I,B,D,f,o,n,M,J,E,V,x,d,S,U,C,F,R,K]
    ·linarith only[A,I,B,D,f,o,n,M,J,E,V,x,d,S,C,F,R,K,Q]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,O,s⟩|⟨N,O⟩
   ·linarith only[A,B,D,W,o,n,M,J,m,j,S,gr,her,C,P,O,R]
   ·linarith only[A,I,B,D,W,h.bi,M,h.pay.floor,m,j,V,S,hw,gr,her,P,N,R]
  ·obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,I,B,D,W,h.bi,M,h.pay.floor,m,j,V,S,hw,gr,her,C,P,R]
  ·obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,I,B,D,W,h.bi,M,h.pay.floor,m,j,V,S,hw,gr,her,C,F,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev W ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,s,um,ut,o,d,uk,ur,ue,g,l,ay,x,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.q.hi
  have K:=h.q.hc
  have N:=h.cz
  have O:=h.so
  have P:=h.b0
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 I
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,S,P,O,N,C,B,d,g,l,W,hs,hL,wx0,wx1,Q,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,s,o,W,hs,hL,wx0,wx1,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,S,P,O,N,C,B,d,g,l,W,hs,wx0,wx1,wx3,Q,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,s,o,W,hs,wx0,wx1,wx3,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,S,P,O,N,C,B,d,g,l,W,hs,wx0,wx1,wx3,Q,J]
    ·linarith only[A,K,E,F,P,O,N,C,B,s,o,W,hs,wx0,wx1,wx3,Q,J]
   ·rcases nu with J|J
    ·linarith only[A,K,E,F,P,O,N,C,s,ut,d,ue,hs,rv,lmu,I,wx2,Q,J]
    ·rcases step53 k (0) with V|V
     ·rcases step53 i (0) with U|U
      ·linarith only[A,K,S,P,O,N,C,B,re,uk,hk,I,wx0,wx2,Q,V,U]
      ·linarith only[A,K,E,h.q.hv.2,O,N,C,re,ut,uk,hk,hs,I,wx0,wx2,Q,U]
     ·rcases uca nuq with U|⟨U,YG⟩
      ·linarith only[A,K,E,F,P,O,N,C,B,s,o,hs,I,wx0,wx2,Q,J,U]
      ·rcases h.vCases with j|⟨j,YF,YE,YD,YC,YA⟩
       ·linarith only[A,K,E,F,h.bi,N,C,B,ue,hk,I,wx0,wx2,Q,V,j]
       ·rcases ubS h.q.hp (by decide) (0) with f|f
        ·linarith only[A,E,rv,j,f]
        ·linarith only[A,K,E,F,h.q.hv.2,P,O,N,C,B,hs,I,wx0,wx2,Q,YA,f]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with n|n
   ·linarith only[A,E,F,S,P,O,N,C,ut,d,g,l,x,hs,hL,lmu,I,y71,Q,n]
   ·rcases uca nuq with J|⟨J,m⟩
    ·linarith only[A,E,F,P,O,N,C,B,o,x,ie,hs,lmu,I,y71,Q,n,J]
    ·rcases h.vCases with V|⟨V,YK,YJ,YI,YH,YB⟩
     ·rcases step53 k (0) with U|U
      ·linarith only[A,E,S,P,O,N,C,re,ut,ue,x,hk,I,y71,Q,J,m,U]
      ·linarith only[A,E,F,h.bi,N,C,B,ue,x,hk,I,y71,Q,J,m,V,U]
     ·linarith only[A,E,F,P,O,N,C,B,x,hs,rv,I,y71,Q,J,m,V,YB]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.2
  have E:=h.q.hv.1
  have F:=h.q.hv.2
  have J:=h.q.hc
  have K:=h.pay.pos
  have M:=h.pay.pole.1
  have N:=h.cz
  have O:=h.q.hL
  have S:=high.w2
  have U:=h.b0
  have V:=h.bi
  have s:=h.q.hi
  have g:=h.so
  have YA:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,W,YC⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YC⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ,YW⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,E,F,YA,U,g,hg,hw,B,D]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,E,F,YA,U,g,hg,hw,B,D]
   ·have f:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ⟩:=uqj (extra) D (by decide)
    linarith only[A,J,C,E,U,N,K,M,d,av,hg,hw,B,la,D,P,W,f]
   ·have f:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (114) with R|R
    ·linarith only[A,C,E,F,YA,U,g,hg,B,D,R]
    ·rcases h.vCases with Q|⟨Q,m,YB,o,YK,YU⟩
     ·linarith only[A,J,O,C,s,U,g,N,K,d,av,B,I,D,P,f,R,Q]
     ·linarith only[A,J,O,C,s,F,U,g,N,K,M,hg,B,D,P,f,m,YU]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ,YW⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (101) with R|R
    ·linarith only[A,C,E,F,YA,U,g,hg,B,D,R]
    ·rcases step53 i (0) with Q|Q
     ·linarith only[A,J,C,E,U,V,N,K,M,d,av,hg,B,la,D,P,YC,f]
     ·rcases h.ueM high with ⟨j,YN⟩|j|⟨j,YN,YS,YT⟩|⟨j,YN,YS,YT⟩
      ·linarith only[A,J,C,F,U,g,N,K,av,B,I,D,P,YC,f,R,Q,j]
      ·linarith only[A,J,F,N,K,d,av,ie,B,la,I,D,P,YC,f,R,Q,j]
      ·linarith only[A,J,C,F,U,g,N,K,d,hg,B,D,P,YC,f,Q,j,YN]
      ·linarith only[A,J,C,E,U,g,N,h.pay.floor,d,hg,B,D,P,YC,f,Q,j,YS]
   ·have f:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (88) with R|R
    ·linarith only[A,C,E,F,YA,U,g,hg,B,D,R]
    ·rcases step53 i (0) with Q|Q
     ·rcases ubS h.q.hp (by decide) (89) with j|j
      ·linarith only[A,C,E,YA,U,hg,B,la,D,Q,j]
      ·rcases h.vCases with x|⟨x,YI,YR,YQ,YP,YM⟩
       ·linarith only[A,J,O,C,U,V,g,N,K,d,av,B,I,D,W,f,j,x]
       ·linarith only[A,J,O,C,U,V,N,K,M,ie,B,I,D,W,f,j,YI,YM]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·rcases step53 k (165) with x|x
       ·linarith only[A,E,F,U,g,ie,D,R,x]
       ·linarith only[A,J,O,C,F,V,N,K,d,av,B,I,D,W,f,R,Q,x]
      ·linarith only[A,J,O,C,E,U,g,N,K,d,av,ya,hg,B,D,W,f,Q,j]
   ·have f:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF,YJ,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨R,n⟩|⟨R,n,YH,YE⟩|⟨R,n,YH,YE⟩|⟨R,n,YH,YE,YV⟩|⟨R,n,YH,YE,YV⟩
    ·linarith only[A,J,C,V,N,h.pay.floor,uv,av,ie,B,S,lm,I,D,P,W,f,n]
    ·rcases ubS h.q.hp (by decide) (84) with Q|Q
     ·linarith only[A,C,E,F,YA,hg,lm,Q]
     ·rcases step53 p (834) with j|j
      ·rcases h.vCases with x|⟨x,YI,YR,YQ,YP,YM⟩
       ·linarith only[A,J,V,N,d,yn,ya,B,lm,I,D,P,W,f,R,YH,YE,Q,x]
       ·linarith only[A,F,B,S,I,D,YE,j,x,YI]
      ·linarith only[A,J,C,V,N,un,d,av,B,S,I,D,P,W,f,YH,YE,j]
    ·rcases ubS h.q.hp (by decide) (84) with Q|Q
     ·linarith only[A,C,F,YA,hg,lm,n,Q]
     ·rcases step53 i (0) with j|j
      ·rcases h.vCases with x|⟨x,YI,YR,YQ,YP,YM⟩
       ·rcases step53 k (213) with YL|YL
        ·linarith only[A,B,lm,I,D,n,j,x,YL]
        ·linarith only[A,J,C,U,V,N,d,yn,ya,B,I,D,P,W,f,R,YE,x,YL]
       ·linarith only[A,C,s,S,YH,x,YI]
      ·linarith only[A,C,F,n,j]
    ·linarith only[A,J,E,F,V,N,d,ie,B,lm,I,D,P,W,f,R,n,YE]
    ·linarith only[A,J,E,F,V,N,d,ie,B,lm,I,D,P,W,f,R,n,YE]
   ·have f:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,YF⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨R,n⟩|R
    ·simp only at n
     rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o,YK⟩|⟨Q,m,YB,o,YK⟩
     ·linarith only[A,J,O,C,V,N,h.pay.floor,uv,av,ie,B,S,lm,I,D,n,f,m]
     ·linarith only[A,J,O,C,E,V,N,d,yn,ya,B,S,I,D,n,f,Q,YB,o]
     ·linarith only[A,J,O,C,s,V,N,d,uv,B,S,high.w5,I,D,n,f,Q,o]
     ·linarith only[A,J,O,E,F,V,N,d,ie,B,lm,I,D,n,f,Q,m,o]
     ·linarith only[A,J,O,E,F,V,N,d,ie,B,lm,I,D,n,f,Q,m,o]
    ·rcases h.ubv high with ⟨Q,m⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o,YK⟩|⟨Q,m,YB,o,YK⟩
     ·linarith only[A,J,O,C,V,N,h.pay.floor,uv,av,ie,B,S,lm,I,P,R,f,m]
     ·linarith only[A,J,O,C,E,V,N,d,yn,ya,B,S,I,P,R,f,Q,YB,o]
     ·linarith only[A,J,O,C,s,V,N,d,uv,B,S,high.w5,I,P,R,f,Q,o]
     ·linarith only[A,J,O,E,F,V,N,d,ie,B,lm,I,P,R,f,Q,m,o]
     ·linarith only[A,J,O,E,F,V,N,d,ie,B,lm,I,P,R,f,Q,m,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   rcases hb2 I with l|⟨l,YO⟩|l
   ·linarith only[A,O,C,s,E,U,N,K,M,d,av,B,la,I,YD,y,f,l]
   ·linarith only[A,C,s,E,U,N,K,M,d,av,B,la,I,YD,y,f,l,YO]
   ·linarith only[A,O,C,V,N,M,h.pay.floor,d,av,ie,B,S,lm,I,YD,y,f,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   rcases hb3 I with l|⟨l,YO,Yf⟩|l
   ·linarith only[A,O,C,s,E,U,N,K,M,d,av,cm,B,la,I,y,f,l]
   ·linarith only[A,C,s,E,U,N,K,M,d,av,cm,B,la,I,y,f,l,YO]
   ·linarith only[A,O,C,V,N,M,h.pay.floor,d,av,cm,ie,B,S,lm,I,y,f,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   linarith only[A,O,C,s,U,N,K,M,d,av,B,S,lm,la,I,YD,y,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6090 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6090 z:=by
 have h:=pay ⟨100000500,97895237,-95070155,19699874,57493224,-77192957,-14348107,0,2919696,10,1409826,12456364,-31329219,96377,3044482,0,1765830⟩ (0) (814734) ⟨by decide,by decide,by decide,jet76eb295k53⟩
 dsimp only [F6090,holds,coords,R6090,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3258936:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb28k10:Rules53 .a 512 ⟨4583640,4583640,-7919914,651485,3443079,-4094424,651438,0,3147885,-43500458,175886,1189083,-3107142,1080879,124700,0,180145⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pos
  have E:=h.q.he.1
  have G:=h.cz
  have I:=h.q.hi
  have J:=h.q.hL
  have N:=h.q.hv.2
  have P:=h.pay.pole.1
  have V:=h.q.hv.1
  have n:=h.q.hr
  have g:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,Q,R,kz,l,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,C,U,K⟩|⟨B,C,U,K,YC⟩|⟨B,C⟩|⟨B,C,U⟩|⟨B,C⟩|⟨B,C,U⟩|⟨B,C,U⟩|⟨B,C⟩
  ·rcases h.vCases with M|⟨M,YA,YF,YE,YD,YB⟩
   ·rcases h.ucJ with ⟨F,S⟩|⟨F,S⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩
    ·linarith only[A,I,h.q.hs,G,D,ur,ue,l,B,C,K,M,F]
    ·rcases ubS h.q.hp (by decide) (0) with O|O
     ·rcases step53 i (0) with x|x
      ·linarith only[A,n,h.b0,h.bi,G,D,re,j,R,B,C,K,M,F]
      ·linarith only[A,N,n,G,D,P,o,Q,hz.hw,B,C,K,x]
     ·linarith only[A,E,I,h.b0,h.so,G,D,j,B,C,K,M,F,O]
    ·linarith only[A,h.q.he.2,I,G,D,j,R,B,C,K,M,F,S,f]
    ·linarith only[A,h.q.he.2,I,G,D,j,R,B,C,K,M,F,S,f]
    ·linarith only[A,h.q.he.2,I,G,D,j,R,B,C,K,M,F,S,f]
    ·linarith only[A,I,G,j,o,R,B,C,K,M,F,S,f,s]
    ·linarith only[A,G,D,j,o,R,B,C,K,M,F,S,f,s]
   ·rcases step53 k (3) with F|F
    ·linarith only[A,E,I,G,D,P,un,Q,kz,B,C,K,M]
    ·rcases h.noGPay with O|⟨O,m⟩|O
     ·linarith only[A,N,G,D,P,o,B,C,K,M,YA,YB,F,O]
     ·linarith only[YD,O]
     ·linarith only[A,I,N,G,P,o,Q,B,C,K,YA,YB,F,O]
  ·linarith only[A,I,D,P,un,ur,ue,Q,kz,B,C,K,YC]
  ·rcases h.cash67 with M|⟨M,YA⟩
   ·rcases h.noGPay with F|⟨F,S⟩|F
    ·linarith only[E,V,N,h.b0,h.so,az,hz.hw,B,F]
    ·linarith only[M,F]
    ·rcases h.ucJ with ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩
     ·linarith only[M,O]
     ·linarith only[A,J,E,n,G,g,un,j,o,Q,B,C,F,m]
     ·linarith only[A,J,E,V,N,n,G,g,j,R,B,C,M,W]
     ·linarith only[A,J,E,n,G,g,un,j,o,Q,B,C,F,W]
     ·rcases step53 p (2810) with x|x
      ·linarith only[A,J,N,n,G,j,o,Q,R,B,C,M,d,W]
      ·linarith only[A,J,I,V,n,G,un,j,Q,R,B,C,x]
     ·linarith only[A,J,N,G,g,un,j,uv,o,Q,B,C,F,W]
     ·linarith only[A,J,N,G,g,un,j,uv,o,Q,B,C,F,W]
   ·linarith only[A,J,E,I,V,G,ur,yn,ya,R,az,B,C,M,YA]
  ·linarith only[A,J,E,V,h.pay.floor,um,rb,o,Q,R,az,B,C,U]
  ·linarith only[A,J,E,V,G,h.pay.floor,um,rb,o,Q,R,az,B,C]
  ·linarith only[A,J,E,I,G,D,j,uv,o,kz,l,B,U]
  ·linarith only[A,J,E,I,D,j,uv,o,kz,l,B,C,U]
  ·linarith only[A,J,E,I,G,D,j,uv,o,kz,l,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,S,j,R,P,Q,m,f,n,V,W,x,N,s⟩:=h.basics
  have C:=h.q.he.2
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have M:=h.q.hL
  have U:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[M,C,I,h.q.hK,U,D,h.pay.floor,R,P,Q,N,K,O,A,E]
   ·linarith only[M,C,I,h.b0,h.so,U,D,J,S,Q,N,K,O,B,A,E]
  ·rcases hf with E|E
   ·linarith only[M,C,I,h.b0,h.so,U,D,J,S,P,N,K,B,F,E]
   ·linarith only[M,C,I,h.b0,h.so,U,D,J,S,Q,N,K,O,A,F,E]
  ·linarith only[C,I,h.b0,h.so,U,D,R,P,N,K,O,her,B,A,F]
  ·linarith only[M,C,I,U,h.pay.floor,R,P,Q,N,K,O,hw,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,o,V,j,uk,l,s,d,g,ay,n,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have J:=h.q.hc
  have K:=h.so
  have N:=h.cz
  have O:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,P⟩|⟨F,P,S,R⟩|⟨F,P,S,R⟩|⟨F,P,S⟩
   ·rcases nu with E|E
    ·linarith only[J,C,D,O,K,N,B,A,U,j,W,f,hs,hL,F,P,E]
    ·linarith only[J,C,D,O,K,N,B,A,U,V,W,hk,hL,F,P,E]
   ·rcases nu with E|E
    ·linarith only[J,C,D,O,K,N,B,A,U,j,W,f,hs,F,P,R,E]
    ·linarith only[J,C,D,O,K,N,B,A,U,V,W,hk,F,P,R,E]
   ·rcases nu with E|E
    ·linarith only[J,C,D,O,K,N,B,A,U,j,W,f,hs,F,P,R,E]
    ·linarith only[J,C,D,O,K,N,B,A,U,V,W,hk,F,P,R,E]
   ·rcases nu with E|E
    ·linarith only[J,C,D,O,K,N,B,o,V,j,f,hk,rv,lmu,I,S,E]
    ·rcases uca nuq with Q|⟨Q,x⟩
     ·linarith only[J,C,D,O,K,N,B,A,U,V,hk,I,F,S,E,Q]
     ·linarith only[J,C,D,O,K,N,B,o,V,s,hk,rv,I,F,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[C,D,O,K,N,B,A,U,j,n,f,hs,rv,lmu,I,y,F]
   ·rcases uca nuq with E|⟨E,m⟩
    ·linarith only[C,D,O,K,N,B,A,U,V,n,hk,lmu,I,y,F,E]
    ·rcases ubS h.q.hp (by decide) (0) with Q|Q
     ·linarith only[C,D,O,K,N,B,A,s,n,hk,rv,I,y,E,m,Q]
     ·linarith only[C,D,O,K,N,B,o,V,n,f,hk,I,y,E,m,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2
  have B:=h.pay.pole.1
  have C:=high.eq
  have D:=h.q.hv.2
  have F:=h.pay.pos
  have K:=h.q.hc
  have M:=h.q.hv.1
  have N:=h.cz
  have P:=high.w2
  have Q:=h.q.hL
  have U:=h.q.hi
  have W:=h.so
  have f:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,J,O,YA⟩|⟨E,J,O⟩|⟨E,J,O⟩|⟨E,J⟩|⟨E,J,O,YA⟩|⟨E,J,O⟩|⟨E,J,O,_⟩|⟨E,J⟩
   ·linarith only[M,D,h.q.ha,f,W,hg,hw,C,E]
   ·linarith only[M,D,h.q.ha,f,W,hg,hw,C,E]
   ·linarith only[K,A,f,W,N,F,B,un,s,hg,hw,C,la,E,J,O]
   ·rcases ubS h.q.hp (by decide) (230) with V|V
    ·linarith only[K,Q,A,f,W,N,F,B,un,s,hg,C,la,E,J,V]
    ·linarith only[K,Q,A,U,f,W,N,F,d,uv,ie,I,E,J,V]
   ·linarith only[K,A,U,D,f,W,N,F,B,un,s,hg,C,E,J,YA]
   ·rcases ubS h.q.hp (by decide) (179) with V|V
    ·rcases h.vCases with S|⟨S,R,n,j,l,YG⟩
     ·rcases ubS h.q.hp (by decide) (178) with g|g
      ·linarith only[A,M,D,h.q.ha,f,W,hg,C,E,g]
      ·rcases h.cash67 with YB|⟨YB,YF⟩
       ·linarith only[K,Q,A,U,f,W,N,F,d,I,E,O,S,g,YB]
       ·linarith only[K,Q,A,U,f,W,N,F,s,C,I,E,O,S,g,YB]
     ·linarith only[A,hg,C,E,V,R,j]
    ·linarith only[K,Q,A,U,f,W,N,F,d,uv,ie,I,E,O,V]
   ·rcases h.vCases with V|⟨V,x,YI,YH,YD,YC⟩
    ·rcases h.ubv high with ⟨S,R⟩|⟨S,R,n,j⟩|⟨S,R,n,j⟩|⟨S,R,n,j,l⟩|⟨S,R,n,j,l⟩
     ·linarith only[K,A,M,D,N,h.pay.floor,s,C,P,lm,I,E,J,O,R]
     ·linarith only[K,A,M,D,N,d,C,P,I,E,J,O,S,R,j]
     ·linarith only[K,A,N,d,yn,ya,C,lm,I,E,J,O,V,S,R,j]
     ·linarith only[K,A,M,D,N,d,C,lm,I,E,J,O,S,R,j]
     ·linarith only[K,A,M,D,N,d,C,lm,I,E,J,O,S,R,j]
    ·rcases h.ubv high with ⟨S,R⟩|⟨S,R,n,j⟩|⟨S,R,n,j⟩|⟨S,R,n,j,l⟩|⟨S,R,n,j,l⟩
     ·linarith only[YD,S]
     ·linarith only[K,A,D,N,B,C,P,I,E,J,O,V,x,YC,j]
     ·linarith only[A,U,P,V,x,n]
     ·linarith only[ie,P,V,x,R]
     ·linarith only[ie,P,V,x,R]
   ·rcases se I E with ⟨V,x⟩|V
    ·simp only at x
     linarith only[K,Q,A,M,D,N,B,h.pay.floor,d,s,P,lm,I,E,J]
    ·linarith only[K,Q,A,M,D,N,B,h.pay.floor,d,s,P,lm,I,J,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 I with o|⟨o,YE⟩|o
   ·linarith only[Q,A,U,D,f,W,N,F,B,un,s,C,I,m,y,o]
   ·linarith only[A,U,D,f,W,N,F,B,un,s,C,I,m,y,o,YE]
   ·linarith only[Q,A,M,D,N,B,h.pay.floor,d,s,P,lm,I,m,y,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,A,U,D,f,W,N,F,B,un,s,cm,C,P,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (21) with o|o
   ·linarith only[Q,A,U,f,W,N,F,B,un,s,ie,C,I,m,y,o]
   ·linarith only[Q,A,U,f,W,N,F,B,un,s,ie,C,P,m,y,o]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6108 (z:Site74) (pay:∀ (d:Line53),ub6 .a 512 d → 0≤T0 512 z d):F6108 z:=by
 have h:=pay ⟨4583640,4583640,-7919914,651485,3443079,-4094424,651438,0,3147885,-43500458,175886,1189083,-3107142,1080879,124700,0,180145⟩ ⟨by decide,by decide,by decide,cast76xb28k10⟩
 dsimp only [F6108,holds,coords,R6108,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb414k1:Rules53 .p 128 ⟨31061123,23928725,-30254924,6193317,18267524,-24460701,-6200844,0,1991075,30254954,611012,6033309,-8554760,4000000002,312042,698351,868610⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.q.he.1
  have G:=h.q.hX
  have I:=h.bi
  have J:=h.cz
  have K:=h.pay.pos
  have M:=h.limit
  have Q:=h.q.hi
  have R:=h.q.he.2
  have V:=h.q.hr
  have s:=h.q.hv.2
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,d,P,kz,YC,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨C,D,U,j⟩|⟨C,D,U,j,YF⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩
  ·rcases h.cash67 with S|⟨S,YE⟩
   ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩
    ·linarith only[S,O]
    ·rcases step53 i (0) with f|f
     ·linarith only[A,B,h.b0,I,YA,J,K,un,m,d,P,C,D,U,j]
     ·linarith only[A,B,V,I,YA,J,K,m,o,C,D,U,j,S,f]
    ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
    ·rcases h.zero67 with f|f|f|⟨f,l⟩|f|f|f
     ·linarith only[S,f]
     ·linarith only[W,f]
     ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
     ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
     ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
     ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
     ·linarith only[A,R,Q,I,J,K,m,o,P,C,D,U,j,S,W,n]
    ·rcases ubS h.q.hp (by decide) (0) with f|f
     ·linarith only[R,C,W,n,f]
     ·linarith only[A,Q,I,YA,J,K,m,o,kz,C,D,U,j,S,f]
    ·linarith only[A,B,I,J,K,m,o,P,C,D,U,j,S,W,n,x]
    ·linarith only[A,B,I,YA,J,m,o,P,C,D,U,j,S,W,n,x]
   ·linarith only[A,Q,B,I,YA,J,K,un,d,P,C,D,U,j,S]
  ·linarith only[A,Q,I,YA,K,h.pay.pole.1,un,ue,d,P,C,D,U,j,YF]
  ·rcases h.noGPay with S|⟨S,YE⟩|S
   ·linarith only[F,B,s,h.b0,YA,az,hz.hw,C,S]
   ·linarith only[A,E,G,F,B,s,V,I,J,h.pay.floor,av,d,P,C,D,YE]
   ·rcases h.cash67 with O|⟨O,W⟩
    ·rcases h.ucJ with ⟨f,l⟩|⟨f,l⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩
     ·linarith only[O,f]
     ·linarith only[A,E,G,Q,I,J,M,un,m,uv,o,d,C,D,S,l]
     ·rcases h.ucM with N|N|N|N|⟨N,YD⟩|N|N|N
      ·linarith only[O,N]
      ·linarith only[l,N]
      ·linarith only[A,E,G,F,B,V,I,J,m,P,C,D,O,YB,g,N]
      ·linarith only[A,E,G,F,B,I,J,h.pay.floor,M,m,o,P,C,D,O,N]
      ·linarith only[A,E,G,B,s,I,J,M,un,m,d,P,hz.hw,C,D,N]
      ·linarith only[A,E,G,F,s,I,J,un,m,d,P,hz.hw,C,D,YB,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
     ·linarith only[A,E,G,R,B,I,J,M,un,m,o,d,P,C,D,g]
     ·linarith only[A,E,G,F,B,V,I,J,m,o,P,C,D,O,YB,g]
     ·rcases h.zero67 with N|N|N|⟨N,YD⟩|N|N|N
      ·linarith only[O,N]
      ·linarith only[l,N]
      ·linarith only[A,E,G,F,I,J,M,m,o,P,hz.hw,C,D,O,g,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,YD]
      ·linarith only[A,E,G,F,B,V,I,J,m,o,P,C,D,O,g,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
     ·rcases h.zero67 with N|N|N|⟨N,YD⟩|N|N|N
      ·linarith only[O,N]
      ·linarith only[l,N]
      ·linarith only[A,E,G,F,B,I,J,M,m,o,P,C,D,O,g,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,YD]
      ·linarith only[A,E,G,F,B,V,I,J,m,o,P,C,D,O,g,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
      ·linarith only[A,E,G,F,B,V,I,J,M,m,o,P,C,D,O,N]
    ·linarith only[A,E,G,F,Q,B,I,J,av,yn,ya,P,az,C,D,O,W]
  ·linarith only[A,E,G,F,B,s,I,h.pay.floor,um,m,rb,P,az,C,D,U]
  ·rcases h.noGPay with S|⟨S,YE⟩|S
   ·linarith only[F,B,s,h.b0,YA,az,hz.hw,C,S]
   ·linarith only[A,E,G,F,B,s,V,I,J,h.pay.floor,av,d,P,C,D,YE]
   ·rcases h.ucJ with ⟨O,W⟩|⟨O,W⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩
    ·linarith only[A,E,G,F,B,I,J,av,yn,ya,o,P,az,C,D,S,W]
    ·linarith only[A,E,G,Q,I,J,M,un,m,uv,o,d,C,D,S,W]
    ·linarith only[A,E,G,B,s,I,J,M,m,P,hz.hw,C,D,S,O,x]
    ·linarith only[A,E,G,R,B,I,J,M,un,m,o,d,P,C,D,x]
    ·linarith only[A,E,G,F,B,V,I,J,m,o,P,C,D,O,n,x]
    ·linarith only[A,E,G,Q,I,J,M,un,m,uv,o,d,C,D,S,x]
    ·linarith only[A,E,G,Q,I,J,M,un,m,uv,o,d,P,C,D,x]
  ·linarith only[A,E,R,Q,I,YA,J,K,m,uk,o,YC,C,D,U]
  ·linarith only[A,E,G,R,Q,I,YA,K,m,uk,o,YC,C,D,U]
  ·rcases ubS h.q.hp (by decide) (31) with S|S
   ·linarith only[B,o,YC,C,S]
   ·rcases ubV hb0 (by decide) (-3) with O|O
    ·linarith only[A,E,G,R,Q,I,YA,J,K,m,uk,o,YC,D,O]
    ·linarith only[A,E,G,Q,I,YA,J,K,m,uv,o,kz,C,D,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J M hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,f,j,O,N,R,V,W,m,S,U,s,K,o⟩:=h.basics
  have D:=h.pay.pos
  have E:=h.pay.pole.1
  have F:=h.q.hX
  have P:=h.q.hi
  have Q:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with I|I
   ·linarith only[Q,F,P,h.q.hv.2,h.bi,h.so,h.cz,D,E,N,V,K,J,M,A,I]
   ·linarith only[Q,F,h.q.he.1,P,h.q.hv.1,h.b0,h.so,h.cz,D,E,R,S,U,K,J,B,A,I]
  ·linarith only[Q,F,P,h.bi,h.so,h.cz,D,O,N,K,J,M,gr,her,A,C]
  ·linarith only[F,P,h.bi,h.so,h.cz,D,O,N,K,J,M,gr,her,B,A,C]
  ·linarith only[Q,F,h.q.hv.2,h.b0,h.bi,h.cz,E,h.pay.floor,O,R,K,M,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,l,V,n,W,uk,s,ue,j,m,ay,d,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.hi
  have F:=h.q.he.1
  have I:=h.q.hc
  have O:=h.so
  have P:=h.cz
  have Q:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,J⟩|⟨E,J,N,R⟩|⟨E,J,N,R⟩|⟨E,J,N⟩
   ·rcases nu with D|D
    ·linarith only[I,F,C,S,Q,O,P,B,A,W,j,m,U,hs,hL,hX,E,J,D]
    ·linarith only[I,C,Q,O,P,B,A,V,n,U,o,hs,hL,hX,E,J,D]
   ·rcases nu with D|D
    ·linarith only[I,F,C,S,Q,O,P,B,A,W,j,m,U,hs,E,J,N,R,D]
    ·linarith only[I,C,Q,O,P,B,A,V,n,U,o,hs,E,J,N,R,D]
   ·rcases nu with D|D
    ·linarith only[I,F,C,S,Q,O,P,B,A,W,j,m,U,hs,E,J,N,R,D]
    ·linarith only[I,C,Q,O,P,B,A,V,n,U,o,hs,E,J,N,R,D]
   ·rcases nu with D|D
    ·linarith only[I,F,C,Q,O,P,B,A,x,W,s,hs,rv,lmu,xmu,K,N,D]
    ·rcases uca nuq with f|⟨f,g⟩
     ·linarith only[I,C,Q,O,P,B,A,V,n,o,hs,K,E,J,N,D,f]
     ·linarith only[I,F,C,Q,O,P,B,A,x,s,hs,rv,K,E,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[F,C,S,Q,O,P,B,A,W,j,m,d,hs,hL,hX,xmu,K,y,E]
   ·linarith only[F,C,Q,O,P,B,A,V,s,d,hk,rv,lmu,xmu,K,y,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.pay.pos
  have D:=h.q.hX
  have E:=h.q.he.1
  have F:=h.q.hc
  have M:=h.q.hL
  have N:=h.cz
  have O:=h.bi
  have P:=high.w2
  have Q:=h.q.hi
  have V:=h.q.hv.2
  have W:=h.pay.pole.1
  have x:=h.so
  have d:=h.b0
  have YF:=h.q.he.2
  have YG:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,K,S,YE⟩|⟨I,K,S⟩|⟨I,K,S⟩|⟨I,K⟩|⟨I,K,S,YE⟩|⟨I,K,S⟩|⟨I,K,S,_⟩|⟨I,K⟩
   ·linarith only[B,V,YG,d,x,hg,hw,A,I]
   ·linarith only[B,V,YG,d,x,hg,hw,A,I]
   ·linarith only[F,D,B,d,x,N,C,s,av,hg,g,hw,A,la,I,K,S]
   ·linarith only[F,M,D,E,Q,B,d,N,C,W,s,av,hg,A,la,I,K]
   ·rcases ubS h.q.hp (by decide) (51) with U|U
    ·rcases step53 i (0) with R|R
     ·rcases ubS h.q.hp (by decide) (50) with m|m
      ·linarith only[YF,B,YG,d,hg,A,la,I,R,m]
      ·rcases h.cash67 with YC|⟨YC,YM⟩
       ·rcases step53 e (0) with YJ|YJ
        ·linarith only[B,YG,d,hg,A,la,I,U,R,YJ]
        ·linarith only[F,d,O,N,C,un,s,av,hg,A,la,I,K,S,YE,m,YJ]
       ·linarith only[F,B,d,N,C,un,av,hg,A,la,I,K,S,YE,U,R,YC]
     ·rcases ubS h.q.hp (by decide) (50) with m|m
      ·linarith only[YF,B,V,YG,d,x,hg,A,I,m]
      ·linarith only[F,B,O,x,N,C,s,av,g,A,J,I,K,S,YE,R,m]
    ·linarith only[F,E,Q,O,x,N,C,s,av,g,A,J,I,K,S,YE,U]
   ·rcases ubS h.q.hp (by decide) (44) with U|U
    ·linarith only[F,M,B,d,x,N,C,W,un,av,hg,A,la,I,K,S,U]
    ·rcases h.cash67 with R|⟨R,f⟩
     ·rcases step53 e (0) with m|m
      ·rcases step53 k (83) with YC|YC
       ·linarith only[B,d,x,g,I,U,m,YC]
       ·linarith only[F,M,Q,O,N,C,s,g,J,I,K,S,U,R,m,YC]
      ·rcases h.vCases with YC|⟨YC,YM,YT,YS,YR,YN⟩
       ·linarith only[F,M,Q,O,x,N,C,s,J,I,K,S,U,R,m,YC]
       ·linarith only[F,M,Q,V,O,N,C,W,A,J,I,K,S,U,m,YM,YN]
     ·rcases h.uCases with m|⟨m,YW,YO,YV,YU⟩
      ·linarith only[F,M,E,Q,O,x,N,C,g,J,I,K,S,U,R,m]
      ·linarith only[F,M,E,Q,B,d,x,N,C,uv,hg,A,I,K,S,R,YO]
   ·rcases h.ubv high with ⟨U,l⟩|⟨U,l,YH,YD⟩|⟨U,l,YH,YD⟩|⟨U,l,YH,YD,YP⟩|⟨U,l,YH,YD,YP⟩
    ·rcases h.cash67 with R|⟨R,f⟩
     ·linarith only[U,R]
     ·linarith only[F,D,E,Q,O,N,av,g,A,P,lm,J,I,K,S,l,f]
    ·rcases ubS h.q.hp (by decide) (42) with R|R
     ·linarith only[F,D,B,V,O,N,s,A,P,J,I,K,S,U,YH,YD,R]
     ·linarith only[F,D,Q,O,N,s,g,A,J,I,K,S,U,l,YH,YD,R]
    ·rcases h.ueM high with ⟨R,f⟩|R|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩
     ·linarith only[U,R]
     ·linarith only[F,D,YF,O,N,s,A,P,lm,J,I,K,S,U,l,YD,R]
     ·linarith only[F,D,Q,O,N,s,g,A,J,I,K,S,U,l,f,YB,n]
     ·linarith only[F,D,V,O,N,un,s,uv,g,A,P,high.w5,J,I,K,S,n]
    ·linarith only[F,D,E,B,O,N,s,g,A,lm,J,I,K,S,U,l,YD]
    ·linarith only[F,D,E,B,O,N,s,g,A,lm,J,I,K,S,U,l,YD]
   ·rcases se J I with ⟨U,l⟩|U
    ·simp only at l
     rcases h.ubv high with ⟨R,f⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n,YK⟩|⟨R,f,YB,n,YK⟩
     ·linarith only[F,M,D,V,O,N,h.pay.floor,av,yn,ya,g,A,P,lm,J,I,K,f]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,P,J,I,K,R,f,n]
     ·rcases ubS h.q.hp (by decide) (42) with m|m
      ·linarith only[YF,YG,hg,A,P,lm,f,m]
      ·linarith only[F,M,D,V,O,N,un,s,uv,g,A,P,high.w5,J,I,K,n]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,lm,J,I,K,R,f,n]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,lm,J,I,K,R,f,n]
    ·rcases h.ubv high with ⟨R,f⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n,YK⟩|⟨R,f,YB,n,YK⟩
     ·linarith only[F,M,D,B,V,O,N,h.pay.floor,av,g,A,P,lm,J,K,U,f]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,P,J,K,U,R,f,n]
     ·linarith only[F,M,D,V,O,N,un,s,uv,g,A,P,high.w5,J,K,U,n]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,lm,J,K,U,R,f,n]
     ·linarith only[F,M,D,E,B,O,N,s,g,A,lm,J,K,U,R,f,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 J with j|⟨j,YA⟩|j
   ·linarith only[M,D,E,Q,B,d,N,C,W,s,av,A,la,J,o,y,j]
   ·rcases ubS h.q.hp (by decide) (90) with U|U
    ·linarith only[D,E,Q,B,d,N,C,W,s,av,A,la,J,o,y,j,YA]
    ·linarith only[D,E,Q,O,x,N,C,s,uv,g,J,o,y,j,YA,U]
   ·linarith only[M,D,YF,B,O,N,h.pay.floor,s,av,g,A,P,lm,J,o,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with j|⟨j,YA,YI⟩|j
   ·linarith only[M,D,E,Q,B,d,N,C,W,s,av,cm,A,la,J,y,j]
   ·linarith only[E,Q,x,N,C,W,av,cm,A,P,lm,la,J,y,j,YA,YI]
   ·linarith only[M,D,B,V,O,N,h.pay.floor,s,av,cm,g,A,P,lm,J,y,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨j,YA⟩|⟨j,YA,YI,YL⟩|⟨j,YA,YI,YL⟩|⟨j,YA,YI,YL,YQ⟩|⟨j,YA,YI,YL,YQ⟩
   ·linarith only[M,D,E,Q,O,x,N,C,un,av,cm,P,lm,la,o,y,j]
   ·linarith only[M,D,E,Q,O,N,C,s,yn,ya,cm,A,P,lm,la,o,y,j]
   ·linarith only[M,D,Q,O,N,C,un,s,av,cm,A,P,lm,la,o,y,YA]
   ·linarith only[M,D,E,Q,O,x,N,C,s,cm,g,A,lm,o,y,j,YA]
   ·linarith only[M,D,E,Q,O,x,N,C,s,cm,g,A,lm,o,y,j,YA]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6120 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F6120 z:=by
 have h:=pay ⟨31061123,23928725,-30254924,6193317,18267524,-24460701,-6200844,0,1991075,30254954,611012,6033309,-8554760,4000000002,312042,698351,868610⟩ ⟨by decide,by decide,by decide,cast76xb414k1⟩
 dsimp only [F6120,holds,coords,R6120,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb60k3:EvenRules53 512 ⟨30665822,27088107,-2441471,10844800,8099600,-13493336,-10824995,1192461,2706588,8995584,0,-2384914,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,K,d,O,s,av,f,x,j,S,o,Q,cm,l⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have D:=h.q.hi
  have I:=h.so
  have J:=h.bi
  have N:=h.pay.pole.1
  have W:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,n,E,kz,U,P,ar⟩:=h.noG hz
  rcases cost with G|G|G
  ·rcases h.neg hz with R|⟨R,V⟩
   ·rcases h.ucJ with ⟨F,C⟩|⟨F,C⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩
    ·linarith only[B,D,A,J,I,K,f,S,E,G,F]
    ·linarith only[B,D,A,h.q.hs,J,I,K,O,S,E,G]
    ·linarith only[B,D,A,J,I,K,O,Q,E,P,G,C]
    ·linarith only[B,W,A,J,I,K,O,Q,E,P,G,C]
    ·linarith only[B,W,A,J,I,K,O,Q,m,E,P,C]
    ·linarith only[B,D,A,J,I,K,O,Q,E,P,G,C]
    ·linarith only[B,D,A,J,I,K,O,Q,E,P,G,C]
   ·linarith only[B,D,A,J,N,K,j,S,G,R,V]
  ·linarith only[B,h.q.he.1,D,A,J,I,N,K,Q,E,P,G]
  ·linarith only[B,W,D,A,h.b0,I,N,K,S,U,G]
 ·intro k r e w a H G c b v i p T u h lev hb0 D P hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨N,C,L,J,I,S,M,K,E,B,F,R,Q,O⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,C,E,B,D,hw,A]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,C,B,D,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,J,W,U,S,o,f,V,j,K,R,Q,M,n⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hv.1
  have D:=high.eq
  have F:=h.q.he.2
  have I:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have P:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨L,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with N|N
  ·rcases ubS h.q.hp (by decide) (204) with B|B
   ·linarith only[F,C,h.b0,h.so,A,J,K,M,O,D,la,N,B]
   ·linarith only[h.q.he.1,I,C,h.b0,h.so,A,J,K,M,O,N,B]
  ·rcases h.bucket O with B|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩
   ·linarith only[h.q.hc,h.q.he.1,I,h.bi,A,J,Q,P,D,high.w5,L,N,B]
   ·linarith only[F,I,C,h.b0,h.so,A,J,K,D,L,la,B,E]
   ·linarith only[F,I,C,h.b0,h.so,A,J,K,M,D,L,la,B]
   ·linarith only[F,I,C,h.b0,h.so,A,J,K,M,D,L,la,E]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6129 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F6129 z:=by
 have h:=pay ⟨30665822,27088107,-2441471,10844800,8099600,-13493336,-10824995,1192461,2706588,8995584,0,-2384914,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb60k3⟩⟩
 dsimp only [F6129,holds,coords,R6129,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xrr39k0wide:EvenRules53 1024 ⟨66852068,18043588,-47341797,13540876,10130147,-5627796,-13523802,324739,20305580,43141599,0,-649470,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨L,E,m,f,W,d,n,j,o,F,V,N,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨G,O,D,K,I,M,g⟩:=h.noG hz
  rcases cost with C|C|C
  ·rcases h.vCases with B|⟨B,U,S,R,Q,P⟩
   ·linarith only[J,h.bi,h.so,A,L,E,F,D,hz.hw,C,B]
   ·linarith only[J,h.q.hi,h.bi,h.so,A,E,F,G,K,C,B]
  ·linarith only[J,h.q.he.1,h.bi,h.so,A,E,N,G,D,M,hz.hw,C]
  ·linarith only[J,h.q.hi,h.bi,h.so,A,E,F,G,K,I,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,L,J,I,S,M,K,N,B,F,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with A|A
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pole.1,C,B,E,D,A]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,C,B,E,D,hw,A]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,B,O,M,L,U,P,N,Q,F,K,J,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨I,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with A|A
  ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,B,F,E,D,C,high.eq,la,A]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,B,J,E,D,C,high.eq,high.w5,I,A]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6136 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F6136 z:=by
 have h:=pay ⟨66852068,18043588,-47341797,13540876,10130147,-5627796,-13523802,324739,20305580,43141599,0,-649470,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xrr39k0wide⟩⟩
 dsimp only [F6136,holds,coords,R6136,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt650k0:EvenRules53 64 ⟨111838556,73643864,-113613805,32570423,24236604,-56806887,-32864217,10571819,8921527,61458585,0,-10461227,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,O,g,av,f,l,ue,R,d,P,cm,rb⟩:=h.basics
  have A:=h.q.hi
  have B:=h.q.hc
  have C:=h.q.he.2
  have G:=h.bi
  have N:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,V,I,m,U,S,ar⟩:=h.noG hz
  rcases cost with L|L|L
  ·rcases h.vCases with F|⟨F,x,s,o,n,W⟩
   ·rcases h.ucJ with ⟨K,D⟩|⟨K,D⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩
    ·linarith only[B,A,G,f,R,P,V,I,S,L,F,K]
    ·rcases ubS h.q.hp (by decide) (0) with J|J
     ·linarith only[B,A,h.q.hv.1,h.q.hs,G,Q,O,R,I,L,J]
     ·linarith only[B,C,A,G,h.so,Q,O,P,L,F,D,J]
    ·linarith only[B,C,A,G,Q,O,P,I,L,F,D,E]
    ·rcases ubS h.q.hp (by decide) (0) with J|J
     ·linarith only[C,L,D,E,J]
     ·linarith only[B,C,A,G,h.so,Q,O,P,S,L,F,J]
    ·linarith only[B,C,A,G,Q,O,P,I,L,F,D,E]
    ·linarith only[B,C,A,G,Q,O,P,I,L,F,D,E]
    ·linarith only[B,C,A,G,Q,O,P,I,L,F,D,E]
   ·linarith only[B,A,G,h.so,N,R,j,m,L,F,W]
  ·linarith only[B,h.q.he.1,A,G,N,O,R,P,I,S,hz.hw,L]
  ·linarith only[B,C,A,G,h.so,N,f,R,j,U,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 J N hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,S,d,R,s,V,W,x,f,I,o,U,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hv.2
  have L:=h.bi
  have Q:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with M|M
  ·rcases step53 k (0) with K|K
   ·rcases ubV hb0 (by decide) (-1) with D|D
    ·linarith only[B,E,F,L,Q,A,S,W,I,J,N,D]
    ·linarith only[B,h.q.he.1,h.q.hv.1,h.q.hr,L,Q,S,R,I,J,K,D]
   ·rcases step53 k (1) with D|D
    ·rcases h.vCases with C|⟨C,n,P,m,j,O⟩
     ·linarith only[B,h.q.he.1,E,L,Q,A,R,I,J,M,K,C]
     ·linarith only[B,E,L,Q,A,I,J,N,D,C,P,O]
    ·rcases ubS h.q.hp (by decide) (0) with C|C
     ·linarith only[B,h.q.he.2,E,F,L,A,f,I,J,M,D,C]
     ·linarith only[B,E,F,L,Q,A,V,I,U,J,N,M,C]
  ·linarith only[B,E,F,L,Q,A,V,I,U,J,N,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,uv,av,uk,ur,ue,f,ya,g,d,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.q.hi
  have E:=h.q.he.1
  have J:=h.q.hv.2
  have K:=h.q.hv.1
  have L:=h.q.hc
  have N:=h.bi
  have O:=h.q.ha
  have Q:=h.so
  have V:=high.w2
  have j:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have n:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with U|⟨U,s,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with F|F
   ·rcases ubS h.q.hp (by decide) (25) with M|M
    ·linarith only[K,O,h.b0,Q,A,W,f,d,o,B,la,F,M]
    ·rcases h.bucket o with C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩
     ·rcases ubV hb0 (by decide) (1) with I|I
      ·linarith only[L,K,O,h.b0,Q,A,W,f,o,n,hw,B,I]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
       ·linarith only[L,E,D,N,A,W,g,B,U,M,C,I,P]
       ·linarith only[L,E,D,N,Q,A,W,ya,o,B,U,F,P]
     ·linarith only[K,O,h.b0,Q,A,W,f,n,hw,B,F,C,S]
     ·linarith only[K,J,O,h.b0,Q,hw,B,F,C]
     ·linarith only[K,J,O,h.b0,Q,hw,B,F,C]
   ·rcases ubS h.q.hp (by decide) (21) with M|M
    ·rcases h.bucket o with C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩
     ·rcases step53 e (0) with I|I
      ·linarith only[K,O,o,n,m,M,I]
      ·rcases step53 k (53) with P|P
       ·rcases step53 i (0) with R|R
        ·linarith only[B,m,F,C,I,P,R]
        ·linarith only[L,J,N,un,W,f,g,B,m,F,C,I,R]
       ·linarith only[L,D,N,un,W,f,B,m,U,M,C,I,P]
     ·linarith only[j,K,J,O,m,M,C]
     ·linarith only[j,K,J,O,m,M,C]
     ·linarith only[j,K,J,O,m,M,C]
    ·rcases h.bucket o with C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
      ·linarith only[L,E,D,N,A,W,g,B,U,F,M,C,I]
      ·rcases high.step66 (0) D E A with P|P|P
       ·rcases step53 i (0) with R|R
        ·rcases step53 k (53) with l|l
         ·linarith only[E,B,m,F,C,R,l]
         ·linarith only[L,E,h.b0,N,W,g,B,m,U,C,I,P,l]
        ·linarith only[L,J,N,un,W,g,n,B,high.w5,F,M,C,R]
       ·linarith only[ya,I,P]
       ·rcases ubS h.q.hp (by decide) (22) with R|R
        ·linarith only[L,N,A,W,g,n,high.w5,m,U,F,C,P,R]
        ·linarith only[L,E,D,N,A,W,g,B,high.w5,U,F,C,R]
     ·linarith only[E,D,N,Q,A,W,f,B,V,m,U,C,S]
     ·rcases ubV hb0 (by decide) (7) with I|I
      ·linarith only[E,D,O,N,Q,A,W,f,d,B,U,C,I]
      ·linarith only[E,D,N,Q,A,W,f,d,B,V,m,U,C]
     ·linarith only[E,D,N,Q,A,W,av,f,d,B,m,U,S]
  ·rcases h.bucket o with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
   ·rcases ubV hb0 (by decide) (2) with M|M
    ·rcases ubS h.q.hp (by decide) (25) with C|C
     ·linarith only[j,o,B,s,Z3,M,C]
     ·rcases ubV hb0 (by decide) (1) with I|I
      ·linarith only[o,hw,B,s,Z3,I]
      ·linarith only[L,D,N,A,f,n,B,U,s,Z5,F,C,I]
    ·rcases ubS h.q.hp (by decide) (21) with C|C
     ·linarith only[j,J,o,B,V,U,s,C]
     ·linarith only[L,D,N,A,f,n,B,U,s,Z5,F,M,C]
   ·linarith only[D,N,Q,A,f,n,B,V,U,s,Z5,F,x]
   ·rcases ubV hb0 (by decide) (7) with M|M
    ·linarith only[D,J,N,Q,A,f,d,n,B,s,Z5,F,M]
    ·linarith only[D,N,A,f,d,n,B,V,U,s,Z5,F,M]
   ·linarith only[D,N,Q,A,f,d,n,B,V,U,s,Z5,x]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6142 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F6142 z:=by
 have h:=pay ⟨111838556,73643864,-113613805,32570423,24236604,-56806887,-32864217,10571819,8921527,61458585,0,-10461227,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt650k0⟩⟩
 dsimp only [F6142,holds,coords,R6142,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xu629k43:EvenRules53 32 ⟨22309619,10869045,-37917310,11450834,7507947,-12257733,-10858332,0,2758005,19612422,0,2696710,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,O,um,o,uv,av,uk,ur,ue,yn,f,d,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.he.2
  have F:=h.bi
  have J:=h.q.hv.1
  have P:=h.so
  have n:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨Q,V,R,m,j,x,ar⟩:=h.noG hz
  rcases cost with I|I|I
  ·rcases ubS h.q.hp (by decide) (0) with E|E
   ·rcases h.neg hz with M|⟨M,W⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·rcases h.ucJ with ⟨D,G⟩|⟨D,G⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩
      ·linarith only[B,F,P,s,O,Q,V,R,I,D]
      ·rcases step53 i (0) with K|K
       ·linarith only[B,J,h.q.hr,F,O,o,R,I,E,K]
       ·rcases step53 k (-1) with U|U
        ·linarith only[B,J,h.q.hr,P,A,O,Q,I,K,U]
        ·linarith only[B,n,F,A,O,Q,I,E,K,U]
      ·linarith only[C,I,E,G,L]
      ·linarith only[C,I,E,G,L]
      ·linarith only[C,I,E,G,L]
      ·linarith only[C,I,E,G,L]
      ·linarith only[C,I,E,G,L]
     ·rcases step53 i (0) with D|D
      ·linarith only[B,J,F,A,h.limit,O,f,R,I,E,N,D]
      ·rcases step53 k (-1) with K|K
       ·linarith only[B,J,h.q.hr,P,A,O,Q,I,D,K]
       ·linarith only[B,n,F,A,O,Q,I,E,D,K]
    ·linarith only[B,h.q.hi,F,A,O,V,j,I,E,M]
   ·rcases h.vCases with M|⟨M,W,YB,YA,l,g⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with N|N
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
      ·linarith only[B,F,P,A,O,d,Q,x,I,E,M,D]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with K|K
       ·linarith only[B,C,F,P,A,O,Q,I,E,M]
       ·linarith only[B,C,F,P,A,O,Q,I,E,M]
     ·linarith only[B,C,F,P,A,h.limit,O,f,Q,I,M,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
     ·linarith only[B,h.q.hi,F,P,A,O,Q,m,I,M]
     ·linarith only[f,W,N]
  ·linarith only[B,J,n,F,P,A,O,R,hz.hw,I]
  ·linarith only[B,C,J,F,P,A,O,Q,m,I]
 ·intro k r e w a H G c b v i p T u h lev hb0 M O hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨S,L,x,o,n,av,V,s,d,m,U,ay,l,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.q.hv.2
  have J:=h.q.hi
  have K:=h.bi
  have N:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-1) with P|P
  ·linarith only[B,J,E,K,N,A,L,V,M,O,P]
  ·rcases h.vCases with I|⟨I,j,R,Q,f,W⟩
   ·rcases ubV hb0 (by decide) (0) with C|C
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
     ·rcases step53 k (0) with D|D
      ·linarith only[B,h.q.hs,K,N,A,S,L,M,O,I,C]
      ·linarith only[B,h.q.he.1,J,K,N,A,L,M,I,C,D]
     ·rcases step53 e (0) with D|D
      ·linarith only[B,J,K,N,A,h.limit,L,U,M,O,C,F,D]
      ·linarith only[B,E,K,N,A,S,L,M,I,C,D]
    ·linarith only[B,E,K,N,A,L,M,O,hw,I,C]
   ·rcases ubV hb0 (by decide) (0) with C|C
    ·rcases step53 k (1) with F|F
     ·linarith only[P,R,Q,F]
     ·rcases ubS h.q.hp (by decide) (0) with D|D
      ·linarith only[B,J,E,K,A,L,M,O,C,F,D]
      ·linarith only[B,J,K,N,A,L,M,O,I,C,D]
    ·linarith only[B,J,E,K,N,A,L,M,O,hw,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,ut,uv,av,uk,ur,ue,yn,s,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.bi
  have F:=h.q.hv.1
  have I:=h.q.hi
  have J:=h.q.hc
  have N:=h.q.hv.2
  have Q:=h.so
  have R:=high.w5
  have S:=high.w2
  have x:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:=high.hi
  have W:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with U|⟨U,d,Z2,Z3,Z4,Z5⟩
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases ubS h.q.hp (by decide) (12) with D|D
    ·linarith only[F,Q,A,O,yn,s,m,o,W,B,la,K,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with L|L
     ·rcases step53 e (0) with P|P
      ·rcases step53 k (19) with M|M
       ·linarith only[I,F,E,Q,A,O,m,o,W,D,M]
       ·linarith only[I,E,Q,A,O,ay,m,W,B,K,L,P,M]
      ·linarith only[N,E,Q,A,O,ay,m,B,U,K,D,L,P]
     ·linarith only[C,F,E,Q,A,O,s,m,o,W,B,K,L]
   ·rcases h.bucket o with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
    ·rcases ubS h.q.hp (by decide) (10) with L|L
     ·linarith only[J,x,F,N,E,A,O,o,S,K,L]
     ·rcases ubS h.q.hp (by decide) (12) with P|P
      ·rcases high.step66 (1) I C A with M|M|M
       ·rcases ubS h.q.hp (by decide) (11) with V|V
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
         ·linarith only[J,E,A,O,W,B,n,U,K,D,M,V]
         ·linarith only[J,N,E,O,ut,s,R,n,U,K,D,V,f]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with f|f
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with l|l
          ·linarith only[J,C,I,E,O,ay,B,U,K,D,M,V,l]
          ·rcases step53 i (0) with g|g
           ·linarith only[J,E,O,s,B,R,U,K,D,P,M,l,g]
           ·linarith only[J,F,E,O,ut,ay,W,B,K,D,V,f,g]
         ·linarith only[x,F,N,s,o,B,R,P,f]
       ·rcases ubS h.q.hp (by decide) (11) with V|V
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
         ·linarith only[J,C,E,A,O,W,B,n,U,K,D,V]
         ·linarith only[J,N,E,O,ut,s,B,n,U,K,D,V,f]
        ·linarith only[J,C,I,E,A,O,B,U,K,D,M,V]
       ·linarith only[x,F,N,o,B,R,P,M]
      ·rcases high.step66 (2) I C A with M|M|M
       ·linarith only[J,C,E,O,W,R,U,K,D,P,M]
       ·linarith only[J,C,I,E,A,O,B,U,K,D,P,M]
       ·linarith only[J,C,E,A,O,W,B,R,U,K,D,M]
    ·linarith only[C,F,E,Q,A,O,W,B,S,n,D,j]
    ·rcases ubV hb0 (by decide) (8) with L|L
     ·rcases ubS h.q.hp (by decide) (31) with P|P
      ·linarith only[x,F,N,h.q.ha,n,D,P]
      ·linarith only[C,F,E,Q,A,O,m,W,S,D,L]
     ·linarith only[C,E,A,O,m,W,B,R,n,U,D,L]
    ·rcases ubV hb0 (by decide) (13) with L|L
     ·linarith only[C,E,Q,A,O,W,B,n,la,U,j,L]
     ·linarith only[C,E,Q,A,O,yn,s,m,W,B,n,U,L]
  ·rcases ubV hb0 (by decide) (2) with K|K
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
    ·linarith only[I,E,Q,A,O,m,o,W,B,U,d,K]
    ·linarith only[s,d,D]
   ·rcases h.bucket o with D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩
    ·linarith only[J,I,E,A,O,W,B,S,U,d,K,D]
    ·linarith only[I,E,Q,A,O,W,B,S,U,d,D,j]
    ·rcases ubV hb0 (by decide) (7) with L|L
     ·linarith only[I,E,Q,A,O,m,W,B,U,d,D,L]
     ·linarith only[I,E,A,O,m,W,B,S,U,d,D,L]
    ·linarith only[I,E,Q,A,O,m,W,B,S,U,d,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6153 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6153 z:=by
 have h:=pay ⟨22309619,10869045,-37917310,11450834,7507947,-12257733,-10858332,0,2758005,19612422,0,2696710,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xu629k43⟩⟩
 dsimp only [F6153,holds,coords,R6153,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa1031k0:MixRules62 .aux 256 ⟨25198570,500,-82582761,19260983,22030523,-41291366,-5937134,0,4000000010,123874182,0,8399360,-17563904,5213226,1082186,0,65756⟩ 842897:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,n,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have D:=h.pay.pole.1
  have E:=h.bi
  have F:=h.q.hL
  have G:=h.cz
  have J:=h.q.hv.2
  have K:=h.q.hv.1
  have M:=h.q.hr
  have f:=h.so
  have x:=h.q.he.1
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,R,O,kz,g,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,C,YD,P⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩
  ·rcases uqn (mix) B (by decide) with ⟨W,I,s,V⟩|⟨W,I,s,V,YC⟩
   ·rcases h.vCases with U|⟨U,YB,YH,YG,YF,YE⟩
    ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩
     ·linarith only[A,K,E,f,G,o,j,R,O,B,C,P,V,Q]
     ·rcases step53 i (0) with YA|YA
      ·linarith only[A,h.q.hK,E,G,re,o,n,O,B,C,P,V,U,YA]
      ·rcases step53 k (-1) with l|l
       ·linarith only[A,K,J,M,f,G,D,uk,j,C,P,W,V,l]
       ·linarith only[A,J,M,E,G,o,n,j,B,C,P,V,YA,l]
     ·linarith only[A,E,f,G,o,n,j,O,B,C,P,V,U,N,S]
     ·linarith only[A,E,f,G,o,n,j,O,B,C,P,V,U,N,S]
     ·linarith only[A,E,f,G,o,n,j,O,B,C,P,V,U,N,S]
     ·linarith only[A,E,f,G,o,n,j,O,B,C,P,V,U,N,S]
     ·linarith only[A,E,f,G,o,n,j,O,B,C,P,V,U,N,S]
    ·linarith only[A,d,E,G,D,o,j,R,kz,B,C,P,V,U]
   ·linarith only[A,E,f,D,re,o,j,R,O,B,C,P,V,YC]
  ·rcases uhz (mix) B (by decide) with ⟨W,I⟩|⟨W,I,s⟩
   ·rcases h.noGPay with U|⟨U,YB⟩|U
    ·linarith only[x,K,J,h.b0,f,az,hz.hw,B,U]
    ·linarith only[A,F,x,M,E,G,j,R,O,hz.hw,B,C,I,U]
    ·rcases h.ucJ with ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩
     ·linarith only[A,F,K,J,M,E,G,j,R,O,B,C,I,Q]
     ·linarith only[A,F,d,E,G,h.limit,o,n,uv,j,R,B,C,I,N]
     ·linarith only[A,F,K,J,M,E,G,o,n,R,O,B,C,I]
     ·linarith only[A,F,K,J,M,E,G,o,n,R,O,B,C,I]
     ·linarith only[A,F,K,J,M,E,G,o,n,R,O,B,C,I]
     ·linarith only[A,F,K,J,M,E,G,o,n,R,O,B,C,I]
     ·linarith only[A,F,K,J,M,E,G,o,n,R,O,B,C,I]
   ·linarith only[A,F,x,M,E,D,j,R,O,hz.hw,B,C,I,s]
  ·obtain ⟨W,I⟩:=ugc (mix) B (by decide)
   linarith only[A,F,x,M,E,G,D,j,R,O,hz.hw,B,C,I]
  ·obtain ⟨W,I⟩:=ugT (mix) B (by decide)
   linarith only[A,F,x,M,E,G,D,j,R,O,hz.hw,B,C,I]
  ·rcases uqo (mix) B (by decide) with ⟨W,I,s⟩|⟨W,I,s⟩|⟨W,I⟩
   ·linarith only[A,F,d,E,f,G,D,n,j,kz,g,B,C,s]
   ·linarith only[A,F,d,E,f,D,n,j,kz,g,B,C,I,s]
   ·linarith only[A,F,d,E,f,G,D,n,j,kz,g,C,W,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 N O hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,S,m,j,f,n,x,V,W,l,P,g⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside N hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨B,D⟩|⟨B,D⟩|⟨B,D,K⟩|⟨B,D,K⟩|⟨B,D⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨F,E⟩|⟨F,E,M⟩
   ·rcases hf with U|U
    ·linarith only[J,C,I,R,h.so,Q,A,S,f,P,N,O,D,E,U]
    ·linarith only[J,C,h.q.hv.1,R,h.so,Q,A,j,V,W,P,N,O,B,D,E,U]
   ·linarith only[J,C,I,R,h.so,Q,A,S,P,N,O,gr,D,F,M]
  ·obtain ⟨F,E,M⟩:=uet (ucN mix hp) B (by decide)
   linarith only[J,C,I,R,h.so,Q,A,S,P,N,O,gr,B,D,M]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨F,E,M⟩|⟨F,E⟩
   ·linarith only[C,I,R,h.so,Q,A,S,P,N,O,gr,B,K,E,M]
   ·linarith only[J,C,I,R,Q,A,S,P,N,O,hw,gr,K,F,E]
  ·obtain ⟨F,E⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[J,C,I,R,Q,A,S,P,N,O,hw,gr,B,K,E]
  ·obtain ⟨F,E⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[J,C,I,R,Q,A,S,P,N,O,hw,gr,B,D,E]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,n,s,W,o,j,x,f,d,U,V,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have C:=h.q.hc
  have F:=h.cz
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·rcases ubS h.q.hp (by decide) (134) with N|N
     ·linarith only[C,O,I,J,F,A,j,U,V,Q,P,hk,hL,wx0,wx1,wx3,D,N]
     ·linarith only[C,B,K,I,J,F,A,W,P,hk,hL,E,wx1,wx3,N]
    ·linarith only[C,B,K,I,J,F,A,W,Q,P,hk,hL,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[C,B,O,I,J,F,A,j,U,V,Q,P,hk,wx0,wx1,wx3,wx7,D]
    ·linarith only[C,B,K,I,J,F,A,W,Q,P,hk,wx0,wx1,wx3,wx7,D]
   ·rcases nu with D|D
    ·linarith only[C,B,O,I,J,F,A,j,U,V,Q,P,hk,wx0,wx1,wx3,wx7,D]
    ·rcases step53 k (42) with N|N
     ·linarith only[C,O,I,J,F,A,W,Q,P,hk,wx0,wx1,wx3,wx7,D,N]
     ·linarith only[C,B,K,I,F,A,W,Q,P,hk,wx0,wx1,wx3,wx7,D,N]
   ·rcases nu with D|D
    ·linarith only[C,B,K,h.q.hr,I,J,F,A,f,U,V,P,hk,lmu,E,wx2,wx5,D]
    ·linarith only[C,B,K,h.q.hr,I,J,F,A,f,P,hk,E,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[B,O,I,J,F,A,j,f,U,V,m,P,hs,lmu,E,y71,w71,S]
   ·linarith only[B,K,I,J,F,A,n,f,m,P,hk,lmu,E,y71,w71,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have D:=h.q.hc
  have E:=h.q.he.1
  have K:=h.q.hv.1
  have M:=h.cz
  have N:=h.q.hL
  have Q:=h.bi
  have R:=h.so
  have W:=high.w2
  have n:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨B,J,F,YB⟩|⟨B,J,F⟩|⟨B,J,F⟩|⟨B,J⟩|⟨B,J,F,YB⟩|⟨B,J,F⟩|⟨B,J,F,_⟩|⟨B,J⟩
   ·obtain ⟨s,f,O,YF⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[K,h.q.hv.2,h.q.ha,h.b0,R,d,hw,A,B]
   ·obtain ⟨s,f,O⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[K,h.q.hv.2,h.q.ha,h.b0,R,d,hw,A,B]
   ·obtain ⟨s,f,O⟩:=uqj (extra) B (by decide)
    linarith only[D,K,h.b0,R,M,C,av,d,j,hw,A,la,B,J,F,O]
   ·obtain ⟨s,f⟩:=uqk (extra) B (by decide)
    linarith only[D,N,E,K,Q,R,M,C,av,d,j,A,la,B,J,f]
   ·obtain ⟨s,f,O,YF⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (102) with P|P
    ·linarith only[D,K,R,M,C,o,av,d,j,A,la,B,J,YB,YF,P]
    ·linarith only[D,E,n,Q,R,M,C,x,j,I,B,J,YB,YF,P]
   ·obtain ⟨s,f,O⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (89) with P|P
    ·linarith only[D,N,K,R,M,C,o,av,d,j,A,la,B,F,O,P]
    ·rcases h.ueM high with ⟨V,U⟩|V|⟨V,U,m,YA⟩|⟨V,U,m,YA⟩
     ·linarith only[D,N,E,n,Q,R,M,av,j,A,I,B,F,O,P,V]
     ·linarith only[D,N,E,n,Q,M,C,x,j,A,I,B,F,O,P,V]
     ·linarith only[D,N,E,n,Q,R,M,o,x,d,j,A,B,F,O,U]
     ·rcases h.ubv high with ⟨S,l⟩|⟨S,l,YE,YD⟩|⟨S,l,YE,YD⟩|⟨S,l,YE,YD,YG⟩|⟨S,l,YE,YD,YG⟩
      ·linarith only[V,S]
      ·linarith only[D,N,h.q.he.2,K,h.b0,Q,R,M,o,x,d,A,B,F,O,m]
      ·linarith only[D,N,h.q.he.2,K,h.b0,Q,R,M,o,x,d,A,B,F,O,m]
      ·linarith only[D,N,K,h.b0,R,M,o,x,d,j,A,B,F,O,m,l]
      ·linarith only[D,N,K,h.b0,R,M,o,x,d,j,A,B,F,O,m,l]
   ·obtain ⟨s,f,O,_⟩:=uiO (extra) B (by decide)
    rcases h.vCases with P|⟨P,YC,YL,YK,YJ,YI⟩
    ·rcases h.ubv high with ⟨V,U⟩|⟨V,U,m,YA⟩|⟨V,U,m,YA⟩|⟨V,U,m,YA,YH⟩|⟨V,U,m,YA,YH⟩
     ·linarith only[D,E,Q,M,av,j,A,W,lm,I,B,J,F,O,P,V]
     ·rcases ubS h.q.hp (by decide) (85) with S|S
      ·linarith only[D,Q,M,o,x,yn,ya,d,A,lm,B,J,F,O,P,U,S]
      ·linarith only[D,E,n,Q,M,o,x,A,I,B,J,F,O,P,U,S]
     ·linarith only[D,n,Q,M,o,x,yn,ya,A,lm,I,B,J,F,O,P,U]
     ·rcases ubS h.q.hp (by decide) (85) with S|S
      ·linarith only[K,h.q.hv.2,d,j,A,lm,U,S]
      ·linarith only[D,E,Q,M,o,x,j,A,lm,I,B,J,F,O,P,S]
     ·linarith only[D,E,Q,M,o,x,j,A,lm,I,B,J,F,O,P,U]
    ·linarith only[D,n,Q,M,C,j,A,W,I,B,J,F,O,P,YC,YI]
   ·obtain ⟨s,f⟩:=ued (extra) B (by decide)
    rcases se I B with ⟨P,YC⟩|P
    ·simp only at YC
     linarith only[D,N,E,Q,M,C,x,av,j,A,W,lm,I,B,f,YC]
    ·linarith only[D,N,E,Q,M,C,x,av,j,A,W,lm,I,J,f,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[N,E,Q,R,M,C,o,av,j,A,W,lm,I,g,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[N,E,Q,R,M,C,o,av,cm,j,A,W,lm,I,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[N,E,Q,R,M,C,o,av,j,A,W,lm,I,g,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6170 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F6170 z:=by
 have h:=pay ⟨25198570,500,-82582761,19260983,22030523,-41291366,-5937134,0,4000000010,123874182,0,8399360,-17563904,5213226,1082186,0,65756⟩ (842897) ⟨by decide,by decide,by decide,cast76xa1031k0⟩
 dsimp only [F6170,holds,coords,R6170,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1368k1:Rules53 .p 32 ⟨125608619,92852946,-149337126,44818924,48173981,-88375561,-31036480,-1154299,7916151,116216591,0,9723021,-22698010,36074,1437841,2478775,1591086⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨U,g,l,m,uv,av,d,n,ue,yn,R,ay,cm,rb⟩:=h.basics
  have C:=h.limit
  have D:=h.q.hc
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hv.1
  have J:=h.q.hL
  have K:=h.bi
  have N:=h.q.hX
  have S:=h.cz
  have W:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,O,P,kz,V,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,A,G,Q⟩|⟨B,A,G,Q,s⟩|⟨B,A⟩|⟨B,A,G⟩|⟨B,A⟩|⟨B,A,G⟩|⟨B,A,G⟩|⟨B,A⟩
  ·rcases h.vCases with M|⟨M,j,YD,YC,YB,YA⟩
   ·rcases ubS h.q.hp (by decide) (0) with o|o
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
     ·linarith only[D,F,I,K,S,E,U,O,P,V,B,A,G,Q,f]
     ·linarith only[D,F,I,K,S,E,C,U,R,O,P,B,A,G,Q,f]
    ·linarith only[D,W,F,K,h.so,S,C,l,m,R,B,A,G,Q,M,o]
   ·linarith only[D,F,K,S,E,g,R,x,O,kz,B,A,G,Q,M,j]
  ·linarith only[D,F,I,K,h.so,E,C,U,R,O,P,B,A,G,Q,s]
  ·rcases h.noGPay with M|⟨M,j⟩|M
   ·linarith only[D,J,N,h.q.he.1,K,S,C,U,m,R,O,P,hz.hw,B,A,M]
   ·linarith only[D,J,N,F,I,K,S,C,U,n,R,O,P,B,A,M]
   ·linarith only[D,J,N,F,I,K,S,E,C,U,n,R,O,P,B,A]
  ·rcases h.noGPay with M|⟨M,j⟩|M
   ·linarith only[D,J,N,h.q.he.1,K,C,U,m,R,O,P,hz.hw,B,A,G,M]
   ·linarith only[D,J,N,F,I,K,C,U,n,R,O,P,B,A,G,M]
   ·linarith only[D,J,N,F,I,K,E,C,U,n,R,O,P,B,A,G]
  ·linarith only[D,J,N,F,I,K,S,E,C,U,n,R,O,P,B,A]
  ·linarith only[D,J,W,F,K,h.so,S,C,m,d,R,x,V,B,A,G]
  ·linarith only[D,J,N,W,F,K,h.so,C,m,d,R,x,V,B,A,G]
  ·linarith only[D,J,N,W,F,K,h.so,S,C,m,d,R,x,V,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,R,f,Q,M,U,S,W,j,V,I,o,J,n⟩:=h.basics
  have D:=h.pay.pole.1
  have E:=h.q.hX
  have K:=h.limit
  have P:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩
  ·rcases hf with F|F
   ·linarith only[P,E,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,D,K,M,S,I,J,O,N,A,F]
   ·linarith only[P,E,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,D,R,U,I,J,O,B,A,F]
  ·linarith only[P,E,h.b0,h.bi,h.so,h.cz,K,Q,M,I,J,O,N,gr,her,A,C]
  ·linarith only[E,h.b0,h.bi,h.so,h.cz,K,Q,M,I,J,N,ef,gr,her,B,A,C]
  ·linarith only[P,E,h.q.hv.2,h.b0,h.bi,h.cz,D,K,M,I,J,N,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U V hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,S,d,x,f,W,g,n,o,s,R,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have F:=h.q.hc
  have K:=h.q.he.1
  have N:=h.so
  have O:=h.cz
  have Q:=h.limit
  have j:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,E⟩|⟨B,E,J,P⟩|⟨B,E,J,P⟩|⟨B,E,J⟩
   ·rcases nu with D|D
    ·linarith only[F,K,C,j,h.b0,N,O,A,S,W,R,U,hk,hL,hX,B,E,D]
    ·linarith only[F,C,h.bi,N,O,A,Q,S,f,R,U,V,hk,hL,hX,B,E,D]
   ·rcases nu with D|D
    ·linarith only[F,K,C,j,h.b0,N,O,A,S,W,R,U,hk,B,E,J,P,D]
    ·linarith only[F,C,h.bi,N,O,A,Q,S,f,R,U,V,hk,B,E,J,P,D]
   ·rcases nu with D|D
    ·linarith only[F,K,C,j,h.b0,N,O,A,S,W,R,U,hk,B,E,J,P,D]
    ·linarith only[F,C,h.bi,N,O,A,Q,S,f,R,U,V,hk,B,E,J,P,D]
   ·linarith only[F,K,C,h.q.hr,h.bi,N,O,A,Q,n,R,hk,rv,I,B,E,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B
   ·linarith only[K,C,j,h.b0,N,O,A,W,R,m,V,hk,hX,lmu,xmu,I,y,B]
   ·linarith only[C,h.q.hr,h.bi,N,O,A,Q,S,o,R,m,V,hk,lmu,xmu,I,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,l,uk,ur,ue,yn,j,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have D:=h.q.hc
  have I:=h.pay.pole.1
  have J:=h.q.hX
  have K:=h.q.he.1
  have M:=h.q.hi
  have O:=h.cz
  have P:=h.q.ha
  have Q:=high.w2
  have S:=h.bi
  have U:=h.q.hL
  have V:=h.q.hv.1
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,C,F,x⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F,x⟩|⟨B,C,F⟩|⟨B,C,F,_⟩|⟨B,C⟩
   ·linarith only[V,h.q.hv.2,P,h.b0,f,hg,hw,A,B]
   ·linarith only[V,h.q.hv.2,P,h.b0,f,hg,hw,A,B]
   ·linarith only[D,J,V,P,h.b0,f,O,I,l,j,hg,ie,hw,A,B,C,F]
   ·linarith only[D,U,J,K,M,P,h.b0,f,O,I,un,l,j,hg,A,B,C]
   ·rcases ubS h.q.hp (by decide) (12) with N|N
    ·linarith only[D,h.q.he.2,V,P,h.b0,f,O,I,l,j,hg,A,B,C,F,x,N]
    ·linarith only[D,K,M,S,f,O,d,l,j,ie,A,E,B,C,F,x,N]
   ·rcases ubS h.q.hp (by decide) (11) with N|N
    ·rcases h.vCases with R|⟨R,W,s,o,YB,YD⟩
     ·rcases step53 e (0) with m|m
      ·linarith only[V,P,h.b0,f,hg,ie,A,B,N,m]
      ·linarith only[D,U,M,h.b0,f,O,d,l,j,hg,A,la,B,C,F,R,m]
     ·linarith only[h.q.he.2,hg,A,B,N,W,o]
    ·linarith only[D,U,K,M,S,f,O,d,l,j,ie,A,E,B,C,F,N]
   ·rcases h.vCases with N|⟨N,YA,YG,YF,YE,YC⟩
    ·rcases h.ubv high with ⟨R,W⟩|⟨R,W,s,o⟩|⟨R,W,s,o⟩|⟨R,W,s,o,YB⟩|⟨R,W,s,o,YB⟩
     ·linarith only[D,J,K,M,S,O,l,j,A,Q,g,E,B,C,F,N,R]
     ·rcases ubS h.q.hp (by decide) (10) with m|m
      ·linarith only[D,J,V,P,S,O,d,j,Q,g,E,B,C,F,R,s,m]
      ·linarith only[D,J,K,M,S,O,d,j,A,E,B,C,F,N,R,W,m]
     ·linarith only[D,J,M,P,S,O,d,j,A,g,E,B,C,F,N,R,W]
     ·linarith only[D,J,K,S,O,d,j,ie,A,g,E,B,C,F,N,R,W]
     ·linarith only[D,J,K,S,O,d,j,ie,A,g,E,B,C,F,N,R,W]
    ·linarith only[D,J,M,S,O,I,j,ie,A,Q,E,B,C,F,N,YA,YC]
   ·rcases se E B with ⟨N,YA⟩|N
    ·simp only at YA
     linarith only[D,U,J,M,S,O,d,uv,j,ie,A,Q,high.w5,g,E,B,C]
    ·linarith only[D,U,J,M,S,O,d,uv,j,ie,A,Q,high.w5,g,E,C,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,J,K,M,P,S,f,O,I,l,j,A,Q,g,E,n,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,J,K,M,P,S,f,O,I,l,j,cm,A,Q,g,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[U,J,K,M,P,S,f,O,I,l,j,cm,A,Q,g,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6183 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6183 z:=by
 have h:=pay ⟨125608619,92852946,-149337126,44818924,48173981,-88375561,-31036480,-1154299,7916151,116216591,0,9723021,-22698010,36074,1437841,2478775,1591086⟩ ⟨by decide,by decide,by decide,cast76xt1368k1⟩
 dsimp only [F6183,holds,coords,R6183,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb50k6:EvenRules53 256 ⟨49832273,49832273,-52962933,24863159,18698389,-43561408,-24968661,4786871,4000000010,83930063,0,-9573734,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,j,uv,av,x,ur,ue,U,ya,R,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.2
  have G:=h.b0
  have K:=h.q.hi
  have N:=h.so
  have S:=h.q.hv.2
  have f:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,m,L,kz,g,V,ar⟩:=h.noG hz
  rcases cost with P|P|P
  ·rcases h.cash67 with F|⟨F,s⟩
   ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩
    ·linarith only[F,E]
    ·rcases step53 i (0) with D|D
     ·rcases ubS h.q.hp (by decide) (0) with M|M
      ·linarith only[B,A,f,G,h.bi,j,U,L,P,F,M]
      ·linarith only[B,C,A,G,h.bi,N,j,R,P,F,J,M]
     ·rcases step53 k (-1) with M|M
      ·linarith only[B,A,f,G,N,h.pay.pole.1,x,R,n,J,D,M]
      ·linarith only[B,S,j,U,R,n,P,F,J,D,M]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,P,J,O,D]
     ·linarith only[B,C,K,A,G,N,j,R,L,V,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,P,J,O,D]
     ·linarith only[B,C,K,A,G,N,j,R,L,V,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,P,J,O,D]
     ·linarith only[B,C,K,A,G,N,j,R,L,V,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,P,J,O,D]
     ·linarith only[B,C,K,A,G,N,j,R,L,V,F,D]
    ·rcases ubS h.q.hp (by decide) (0) with D|D
     ·linarith only[C,P,J,O,D]
     ·linarith only[B,C,K,A,G,N,j,R,L,V,F,D]
   ·rcases h.uCases with E|⟨E,J,O,W,l⟩
    ·rcases ubS h.modT (by decide) (0) with D|D
     ·linarith only[F,E,D]
     ·rcases ubS h.modT (by decide) (1) with M|M
      ·rcases step53 i (0) with Q|Q
       ·rcases ubS h.q.hp (by decide) (0) with I|I
        ·rcases step53 e (0) with o|o
         ·linarith only[B,d,U,m,g,hz.hw,D,Q,I,o]
         ·linarith only[B,A,G,h.bi,U,L,P,E,D,I,o]
        ·linarith only[B,A,G,h.bi,N,R,L,V,P,E,D,I]
       ·rcases step53 k (-1) with I|I
        ·linarith only[B,A,f,G,N,U,n,E,D,Q,I]
        ·linarith only[B,S,U,R,n,V,P,E,D,Q,I]
      ·rcases step53 i (0) with Q|Q
       ·rcases ubS h.q.hp (by decide) (0) with I|I
        ·linarith only[B,A,f,G,h.bi,U,L,P,E,M,I]
        ·linarith only[B,C,A,G,h.bi,N,R,L,V,E,M,I]
       ·rcases step53 k (-1) with I|I
        ·linarith only[B,A,f,G,N,U,n,E,M,Q,I]
        ·linarith only[B,S,U,R,n,V,P,E,M,Q,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
     ·linarith only[h.q.he.1,C,f,S,n,L,d,um,j,uv,av,ur,ue,U,ya,F,J,O,W,l,B,K,A,h.pay.pos,x,R,m,V,P,s,E,D]
     ·linarith only[B,C,K,G,N,uv,x,P,F,E,D]
  ·rcases h.noGPay with F|⟨F,s⟩|F
   ·linarith only[h.q.he.1,A,S,G,N,V,hz.hw,P,F]
   ·linarith only[B,K,A,U,R,m,L,V,hz.hw,P,F]
   ·linarith only[B,K,A,j,U,R,m,L,V,hz.hw,P]
  ·linarith only[B,C,K,G,N,h.pay.pole.1,d,x,U,n,P]
 ·intro k r e w a H G c b v i p T u h lev hb0 F M hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,W,f,O,L,s,P,V,j,K,U,N,o,n⟩:=h.basics
  have B:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.cash67 with D|⟨D,x⟩
  ·linarith only[J,B,I,h.q.hr,h.b0,h.so,O,K,F,M,hw,D]
  ·rcases h.uCases with A|⟨A,S,E,R,Q⟩
   ·linarith only[J,B,I,h.q.hr,h.b0,h.so,K,F,M,hw,D,A]
   ·rcases ubV hb0 (by decide) (0) with C|C
    ·linarith only[J,B,I,h.b0,h.so,L,P,N,F,D,A,E,C]
    ·linarith only[J,B,I,h.b0,h.so,L,N,F,hw,D,A,E,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,yn,ya,Q,N,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hi
  have L:=high.w5
  have S:=h.b0
  have f:=h.so
  have j:=h.pay.pole.1
  have n:=high.step66
  have s:=h.q.he.2
  have YB:=h.q.hv.2
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have M:=high.hi
  have P:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  rcases h.ubv high.toHigh53 with ⟨O,W⟩|⟨O,W,l,Z3⟩|⟨O,W,l,Z3⟩|⟨O,W,l,Z3,Z4⟩|⟨O,W,l,Z3,Z4⟩
  ·rcases ubV hb0 (by decide) (2) with J|J
   ·rcases h.uCases with F|⟨F,YF,YE,YM,YL⟩
    ·rcases ubS h.q.hp (by decide) (102) with E|E
     ·rcases ubS h.modT (by decide) (0) with I|I
      ·linarith only[O,F,I]
      ·rcases step53 i (0) with K|K
       ·linarith only[B,YC,S,yn,N,M,A,la,J,F,E,I,K]
       ·linarith only[B,S,f,yn,N,M,P,A,la,J,F,I,K]
     ·rcases ubS h.modT (by decide) (0) with I|I
      ·linarith only[O,F,I]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
       ·linarith only[C,D,S,f,Q,N,M,P,A,F,E,I,K]
       ·linarith only[C,D,B,S,f,N,M,J,F,E,I,K]
    ·linarith only[C,B,S,f,uv,Q,N,M,P,A,O,J,YE]
   ·rcases ubS h.q.hp (by decide) (85) with F|F
    ·rcases h.cash67 with E|⟨E,YA⟩
     ·linarith only[O,E]
     ·linarith only[un,av,yn,N,M,P,A,high.w2,x,O,J,F]
    ·rcases h.uCases with E|⟨E,YA,YD,YK,YJ⟩
     ·rcases ubS h.modT (by decide) (0) with I|I
      ·linarith only[O,E,I]
      ·rcases h.cash67 with K|⟨K,YH⟩
       ·linarith only[O,K]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
        ·linarith only[C,D,Q,N,M,P,A,J,F,E,I,R]
        ·rcases ubS h.q.hp (by decide) (86) with m|m
         ·rcases h.fix with g|⟨g,d,YG⟩
          ·linarith only[K,g]
          ·rcases step53 k (213) with o|o
           ·linarith only[B,Q,N,M,P,A,L,J,F,E,I,o]
           ·rcases ubV hb0 (by decide) (3) with V|V
            ·linarith only[C,D,N,M,E,I,R,m,d,o,V]
            ·linarith only[C,D,N,M,A,x,E,I,R,m,d,V]
         ·rcases h.fix with g|⟨g,d,YG⟩
          ·linarith only[K,g]
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with o|o
           ·linarith only[C,D,Q,N,M,A,J,E,I,m,d,o]
           ·rcases step53 k (213) with V|V
            ·linarith only[B,YB,Q,N,P,A,L,J,E,I,m,V]
            ·linarith only[C,D,Q,N,M,A,L,E,I,d,o,V]
     ·rcases ubS h.q.hp (by decide) (86) with I|I
      ·rcases h.cash67 with K|⟨K,YH⟩
       ·linarith only[YA,K]
       ·rcases step53 i (0) with R|R
        ·rcases step53 e (0) with m|m
         ·linarith only[M,x,YD,I,R,m]
         ·linarith only[S,h.bi,uv,Q,N,M,A,L,O,J,F,E,m]
        ·linarith only[B,um,Q,N,M,P,A,L,O,J,F,R]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with K|K
       ·linarith only[C,D,uv,Q,N,M,A,O,J,E,I,K]
       ·rcases step53 k (213) with R|R
        ·linarith only[B,YB,uv,Q,N,P,A,L,O,J,I,R]
        ·linarith only[C,D,uv,Q,N,M,A,L,O,E,K,R]
  ·rcases ubV hb0 (by decide) (2) with J|J
   ·rcases ubS h.q.hp (by decide) (102) with F|F
    ·rcases step53 i (0) with E|E
     ·linarith only[B,YC,S,U,yn,N,M,A,la,O,J,F,E]
     ·linarith only[B,YC,S,f,U,yn,N,M,P,A,O,J,E]
    ·rcases ubV hb0 (by decide) (1) with E|E
     ·linarith only[B,YC,S,f,U,yn,N,M,P,hw,A,O,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
      ·linarith only[C,D,U,Q,N,M,P,A,O,F,E,I]
      ·linarith only[C,D,B,S,f,U,N,M,O,J,F,I]
   ·rcases ubS h.q.hp (by decide) (85) with F|F
    ·linarith only[B,U,av,yn,N,M,A,high.w2,x,O,J,F]
    ·rcases step53 p (839) with E|E
     ·linarith only[D,U,Q,N,M,P,A,O,W,l,J,F]
     ·linarith only[D,U,Q,N,M,P,A,O,W,l,J,F]
  ·rcases ubV hb0 (by decide) (2) with J|J
   ·linarith only[s,D,B,S,f,U,Q,N,M,A,O,l,J]
   ·rcases h.vCases with F|⟨F,YF,YE,YM,YL,YS⟩
    ·rcases ubS h.q.hp (by decide) (85) with E|E
     ·linarith only[YC,U,yn,N,M,A,x,O,W,J,F,E]
     ·linarith only[D,U,Q,N,M,A,L,O,W,J,F,E]
    ·linarith only[s,D,high.w2,l,F,YF]
  ·rcases n (0) D C j with J|J|J
   ·rcases ubV hb0 (by decide) (2) with F|F
    ·linarith only[B,YB,S,f,U,Q,N,M,P,A,O,W,F]
    ·rcases ubS h.q.hp (by decide) (86) with E|E
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
      ·linarith only[B,Q,P,A,x,W,I]
      ·rcases step53 i (0) with K|K
       ·linarith only[B,M,P,A,O,W,J,E,K]
       ·linarith only[B,U,Q,N,M,P,A,x,O,F,I,K]
     ·linarith only[D,U,Q,N,M,P,A,O,l,J,F,E]
   ·linarith only[B,P,A,x,W,J]
   ·rcases ubV hb0 (by decide) (2) with F|F
    ·linarith only[s,B,S,f,U,Q,N,M,P,A,O,W,F]
    ·rcases ubS h.q.hp (by decide) (86) with E|E
     ·rcases h.vCases with I|⟨I,YI,YQ,YP,YO,YN⟩
      ·linarith only[U,Q,N,M,P,L,x,O,J,F,E,I]
      ·linarith only[J,YI]
     ·rcases n (1) D C j with I|I|I
      ·linarith only[D,U,Q,N,M,P,A,O,l,F,E,I]
      ·linarith only[C,D,U,Q,N,P,A,O,W,F,E,I]
      ·linarith only[C,D,U,Q,N,M,P,A,L,O,F,I]
  ·rcases n (0) D C j with J|J|J
   ·rcases ubV hb0 (by decide) (2) with F|F
    ·linarith only[s,B,S,f,U,Q,N,M,P,A,O,W,F]
    ·rcases ubS h.q.hp (by decide) (85) with E|E
     ·linarith only[B,YB,M,P,A,x,W,E]
     ·rcases ubS h.q.hp (by decide) (86) with I|I
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
       ·linarith only[B,Q,P,A,x,W,K]
       ·rcases step53 i (0) with R|R
        ·linarith only[B,M,P,A,O,W,J,I,R]
        ·linarith only[B,U,Q,N,M,P,A,L,O,F,E,R]
      ·linarith only[D,U,Q,N,M,P,A,O,l,J,F,I]
   ·linarith only[B,P,A,x,W,J]
   ·rcases ubV hb0 (by decide) (2) with F|F
    ·linarith only[s,B,S,f,U,Q,N,M,P,A,O,W,F]
    ·rcases h.vCases with E|⟨E,YA,YD,YK,YJ,YR⟩
     ·rcases ubS h.q.hp (by decide) (86) with I|I
      ·linarith only[U,Q,N,M,P,L,x,O,J,F,E,I]
      ·rcases n (1) D C j with K|K|K
       ·linarith only[C,U,Q,N,M,P,A,O,F,E,I,K]
       ·linarith only[C,D,U,Q,N,A,O,W,F,E,I,K]
       ·linarith only[C,U,Q,N,M,P,A,L,O,F,E,K]
     ·linarith only[J,YA]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6197 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F6197 z:=by
 have h:=pay ⟨49832273,49832273,-52962933,24863159,18698389,-43561408,-24968661,4786871,4000000010,83930063,0,-9573734,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb50k6⟩⟩
 dsimp only [F6197,holds,coords,R6197,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa183k5:MixRules62 .psi 1024 ⟨97895237,97895237,-95070155,18984494,58208603,-77192957,-14721417,0,4000000010,177697877,1409826,21743562,-31009624,97187,3002411,0,1532856⟩ 867397:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.hi
  have G:=h.cz
  have I:=h.limit
  have J:=h.q.he.1
  have O:=h.q.hr
  have P:=h.pay.pos
  have Q:=h.q.he.2
  have n:=h.q.hv.2
  have YE:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,U,N,kz,YA,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,E,YG,j⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩
  ·rcases uqn (mix) C (by decide) with ⟨g,M,l,o⟩|⟨g,M,l,o,YF⟩
   ·rcases h.ucJ with ⟨S,m⟩|⟨S,m⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩
    ·linarith only[B,F,G,P,x,ue,U,N,YA,C,E,j,o,S]
    ·rcases h.noGPay with R|⟨R,V⟩|R
     ·rcases step53 i (0) with K|K
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
       ·linarith only[B,A,h.b0,h.bi,h.so,G,P,x,f,U,N,C,E,j,o]
       ·linarith only[B,A,h.b0,h.bi,G,P,I,x,f,ya,U,N,C,E,j,o,YC]
      ·linarith only[B,n,O,h.q.hs,G,P,f,ez,C,E,j,o,S,K]
     ·linarith only[S,R]
     ·linarith only[B,F,A,G,P,x,f,U,N,YA,C,E,j,o]
    ·linarith only[B,Q,F,G,P,f,ez,N,C,E,j,o,S,m,d]
    ·linarith only[B,Q,F,G,P,f,ez,N,C,E,j,o,S,m,d]
    ·linarith only[B,Q,F,G,P,f,ez,N,C,E,j,o,S,m,d]
    ·rcases ubS h.q.hp (by decide) (0) with R|R
     ·linarith only[Q,C,m,d,R]
     ·linarith only[B,J,F,h.b0,h.so,G,f,N,C,E,j,o,S,m,YB,R]
    ·linarith only[B,Q,F,A,G,f,N,C,E,j,o,S,m,d,YB]
   ·linarith only[B,F,P,YE,x,ue,U,N,YA,C,E,j,o,YF]
  ·rcases uhz (mix) C (by decide) with ⟨g,M⟩|⟨g,M,l⟩
   ·rcases h.noGPay with S|⟨S,m⟩|S
    ·linarith only[J,A,n,h.b0,h.so,az,hz.hw,C,S]
    ·linarith only[B,D,J,A,n,O,G,h.pay.floor,av,U,N,C,E,M,m]
    ·rcases h.ucJ with ⟨R,V⟩|⟨R,V⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩
     ·linarith only[B,D,A,O,G,av,ez,U,N,hz.hw,C,E,M,S,V]
     ·linarith only[B,D,Q,F,G,I,x,f,ez,U,C,E,M,S,V]
     ·linarith only[B,D,J,F,A,O,G,I,f,N,C,E,M,R,W]
     ·rcases h.zero67 with K|K|K|⟨K,YD⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[V,K]
      ·linarith only[B,D,J,F,A,O,G,I,f,N,C,E,M,R,K]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,YD]
      ·linarith only[B,D,F,A,O,G,f,yn,ya,N,C,E,M,R,W,K]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,K]
      ·linarith only[B,D,F,A,O,G,I,re,f,N,C,E,M,R,K]
     ·linarith only[B,D,A,G,x,f,ue,yn,ya,U,N,C,E,M,s,W]
     ·rcases h.zero67 with K|K|K|⟨K,YD⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[V,K]
      ·linarith only[B,D,J,F,A,O,G,I,f,N,C,E,M,R,K]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,YD]
      ·rcases step53 i (0) with YC|YC
       ·linarith only[B,D,J,A,h.b0,h.bi,G,x,f,U,N,C,E,M,W,K]
       ·linarith only[B,D,J,A,O,G,f,N,C,E,M,R,W,K,YC]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,K]
      ·linarith only[B,D,J,F,A,G,I,x,f,U,N,C,E,M,K]
     ·rcases h.zero67 with K|K|K|⟨K,YD⟩|K|K|K
      ·linarith only[R,K]
      ·linarith only[V,K]
      ·linarith only[B,D,J,F,A,G,I,x,f,U,N,C,E,M,K]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,YD]
      ·linarith only[B,D,J,F,A,O,G,f,N,C,E,M,R,W,K]
      ·linarith only[B,D,F,A,O,G,I,x,f,ue,N,C,E,M,K]
      ·linarith only[B,D,J,F,A,G,I,x,f,U,N,C,E,M,K]
   ·linarith only[B,D,J,A,n,YE,f,rb,U,N,C,E,M,l]
  ·obtain ⟨g,M⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with S|⟨S,m⟩|S
   ·linarith only[J,A,n,h.b0,h.so,az,hz.hw,C,S]
   ·linarith only[B,D,J,A,n,O,G,h.pay.floor,av,U,N,C,E,M,m]
   ·rcases h.ucJ with ⟨R,V⟩|⟨R,V⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩
    ·linarith only[B,D,A,O,G,av,ez,U,N,hz.hw,C,E,M,S,V]
    ·linarith only[B,D,Q,F,G,I,x,f,ez,U,C,E,M,S,V]
    ·linarith only[B,D,J,F,A,O,G,I,f,N,C,E,M,R,W]
    ·linarith only[B,D,Q,F,A,G,I,x,f,U,N,C,E,M,W]
    ·linarith only[B,D,A,G,x,f,ue,yn,ya,U,N,C,E,M,s,W]
    ·linarith only[B,D,Q,F,G,I,x,f,ez,U,C,E,M,S,W]
    ·linarith only[B,D,Q,F,G,I,x,f,ez,U,N,C,E,M,W]
  ·obtain ⟨g,M⟩:=ugT (mix) C (by decide)
   linarith only[B,D,J,A,n,G,YE,f,rb,U,N,C,E,M]
  ·rcases uqo (mix) C (by decide) with ⟨g,M,l⟩|⟨g,M,l⟩|⟨g,M⟩
   ·linarith only[B,D,Q,F,G,P,f,uk,ez,kz,YA,C,E,l]
   ·linarith only[B,D,Q,F,P,f,uk,ez,kz,YA,C,E,M,l]
   ·linarith only[B,D,Q,F,G,P,f,uk,ez,kz,YA,E,g,M]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 Q U hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,n,s,W,x,l,ue,j,m,ay,S,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hL
  have I:=h.pay.pos
  have M:=h.cz
  have V:=h.q.hv.1
  have o:=h.b0
  have d:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside Q hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,D⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨O,J⟩|⟨O,J,N⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with P|P
     ·linarith only[F,B,E,h.q.hK,M,A,x,S,Q,U,lf,D,J,K,P]
     ·rcases ubS h.q.hp (by decide) (1023) with f|f
      ·linarith only[F,h.q.he.2,M,A,h.pay.floor,g,x,j,m,S,Q,U,D,J,K,P,f]
      ·linarith only[F,B,E,M,A,h.pay.floor,g,x,j,m,S,Q,U,D,J,P,f]
    ·linarith only[F,B,E,V,o,d,M,I,A,W,j,m,S,Q,C,D,J,K]
   ·rcases hf with K|K
    ·linarith only[F,B,E,o,d,M,I,n,s,S,Q,U,D,O,N,K]
    ·linarith only[F,B,E,V,o,d,M,I,A,W,j,m,S,Q,C,D,N,K]
  ·obtain ⟨O,J,N⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[F,B,E,o,d,M,I,n,s,S,Q,U,C,D,N,K]
   ·rcases h.far1 Q more C with P|P
    ·linarith only[F,B,E,V,o,d,M,I,A,W,j,m,S,Q,C,D,N,K]
    ·linarith only[F,B,E,V,o,d,M,I,A,W,j,m,S,C,D,N,K,P]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨O,J,N⟩|⟨O,J⟩
   ·linarith only[B,E,o,M,I,n,s,S,Q,U,ef,gr,C,R,J,N]
   ·linarith only[F,B,E,M,A,h.pay.floor,n,W,S,Q,U,hw,gr,R,O,J]
  ·obtain ⟨O,J⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[F,B,E,M,A,h.pay.floor,n,W,S,Q,U,hw,gr,C,R,J]
  ·obtain ⟨O,J⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[F,B,E,M,A,h.pay.floor,n,W,S,Q,U,hw,gr,C,D,J]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev O S hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,o,x,j,n,U,d,m,g,W,f,ay,s,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have F:=h.q.hc
  have J:=h.cz
  have K:=h.so
  have N:=h.b0
  have P:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step O with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·linarith only[F,C,D,P,N,K,J,B,A,U,W,f,O,hs,hL,wx0,wx1,wx3,E]
    ·rcases step53 k (514) with V|V
     ·linarith only[F,C,D,N,K,J,B,x,j,O,S,hk,hL,wx0,wx1,wx3,E]
     ·linarith only[F,C,D,J,A,h.pay.floor,j,U,O,S,hk,hL,wx0,wx1,wx3,E,V]
   ·rcases nu with E|E
    ·linarith only[F,C,D,P,N,K,J,B,A,U,W,f,O,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[F,C,D,N,K,J,B,j,n,O,S,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[F,C,D,P,N,K,J,B,A,U,W,f,O,hs,wx0,wx1,wx3,wx7,E]
    ·linarith only[F,C,D,N,K,J,B,j,n,O,S,hs,wx0,wx1,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[F,C,D,h.q.hs,N,K,J,B,A,U,m,hs,rv,lmu,I,wx2,wx5,E]
    ·linarith only[F,C,D,N,K,J,B,A,o,m,S,hs,I,wx0,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Q|Q
   ·linarith only[C,D,P,N,K,J,B,A,U,W,f,s,hs,hL,lmu,I,y71,w71,Q]
   ·linarith only[C,D,N,K,J,B,A,o,m,s,S,hs,lmu,I,y71,w71,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,l,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.he.1
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.pay.pos
  have P:=h.pay.pole.1
  have U:=high.w2
  have m:=h.b0
  have s:=h.so
  have d:=h.q.hv.2
  have YI:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YE⟩|⟨F,YE⟩|⟨F,YE⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,O,R,YH⟩|⟨B,O,R⟩|⟨B,O,R⟩|⟨B,O⟩|⟨B,O,R,YH⟩|⟨B,O,R⟩|⟨B,O,R,_⟩|⟨B,O⟩
   ·obtain ⟨YD,f,V,YN⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[D,d,h.q.ha,m,s,hg,hw,A,B]
   ·obtain ⟨YD,f,V⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[D,d,h.q.ha,m,s,hg,hw,A,B]
   ·obtain ⟨YD,f,V⟩:=uqj (extra) B (by decide)
    linarith only[C,D,m,s,M,N,P,l,yn,ya,hg,o,hw,A,B,O,R,V]
   ·obtain ⟨YD,f⟩:=uqk (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (460) with Q|Q
    ·linarith only[C,K,D,m,s,M,N,P,l,yn,ya,hg,o,A,B,O,f,Q]
    ·rcases step53 k (563) with I|I
     ·linarith only[C,K,D,m,s,M,N,x,l,o,A,F,B,O,f,Q,I]
     ·linarith only[C,K,E,J,M,N,P,un,l,hg,o,A,B,O,f,I]
   ·obtain ⟨YD,f,V,YN⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (409) with Q|Q
    ·linarith only[C,D,m,s,M,N,P,l,yn,ya,hg,o,A,B,O,YH,YN,Q]
    ·linarith only[C,E,J,m,s,M,N,x,l,o,A,F,B,O,YH,YN,Q]
   ·obtain ⟨YD,f,V⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (358) with Q|Q
    ·rcases step53 i (0) with I|I
     ·rcases step53 p (54102) with S|S
      ·linarith only[C,K,D,m,M,N,P,l,yn,ya,hg,A,la,B,R,V,Q,I]
      ·linarith only[C,K,D,m,M,P,l,yn,ya,hg,A,la,B,R,V,Q,I,S]
     ·rcases ubS h.q.hp (by decide) (357) with S|S
      ·linarith only[YI,D,d,h.q.ha,m,s,hg,A,B,S]
      ·rcases h.ueM high with ⟨YA,YK⟩|YA|⟨YA,YK,YO,YP⟩|⟨YA,YK,YO,YP⟩
       ·linarith only[C,K,D,m,s,M,N,l,o,A,F,B,R,V,I,S,YA]
       ·linarith only[C,K,D,M,N,x,l,o,A,F,B,R,V,I,S,YA]
       ·linarith only[YI,D,d,m,s,hg,A,B,Q,YK]
       ·linarith only[YI,D,m,s,hg,A,B,Q,YO]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with I|I
     ·linarith only[C,K,E,J,M,N,x,l,ay,o,A,F,B,R,V,Q,I]
     ·linarith only[C,K,E,J,m,s,M,N,x,l,ya,hg,o,A,B,R,V,I]
   ·obtain ⟨YD,f,V,_⟩:=uiO (extra) B (by decide)
    rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YF,g⟩|⟨Q,W,YF,g⟩|⟨Q,W,YF,g,YS⟩|⟨Q,W,YF,g,YS⟩
    ·linarith only[C,E,J,M,h.pay.floor,l,o,A,U,lm,F,B,O,R,V,W]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·rcases step53 i (0) with S|S
      ·linarith only[C,D,M,x,yn,ya,hg,A,B,O,R,V,Q,YF,g,I,S]
      ·linarith only[C,D,M,x,o,A,U,F,B,O,R,V,Q,W,g,S]
     ·rcases h.ueM high with ⟨S,YC⟩|S|⟨S,YC,YL,YG⟩|⟨S,YC,YL,YG⟩
      ·linarith only[Q,S]
      ·linarith only[C,E,J,M,x,o,A,F,B,O,R,V,Q,g,I,S]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
       ·linarith only[ay,YC,YA]
       ·rcases step53 p (3389) with YJ|YJ
        ·linarith only[C,J,M,x,o,A,F,B,O,R,V,Q,W,I,YG,YJ]
        ·linarith only[C,J,M,x,ya,o,A,F,B,O,R,V,Q,W,I,YA,YJ]
      ·linarith only[C,J,M,x,o,A,F,B,O,R,V,Q,W,YF,I,YG]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·linarith only[C,M,un,x,l,A,U,lm,F,B,O,R,V,W,g,I]
     ·rcases h.vCases with S|⟨S,YC,YL,YG,YR,YQ⟩
      ·linarith only[C,J,M,x,A,high.w5,F,B,O,R,V,Q,W,g,I,S]
      ·linarith only[J,A,U,F,YF,I,S,YC]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·linarith only[D,d,hg,o,A,lm,W,I]
     ·linarith only[C,E,J,M,x,o,A,lm,F,B,O,R,V,Q,g,I]
    ·rcases ubS h.q.hp (by decide) (341) with I|I
     ·linarith only[D,d,hg,o,A,lm,W,I]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
      ·linarith only[E,ay,A,F,W,I,S]
      ·linarith only[C,E,J,M,x,o,A,lm,F,B,O,R,V,Q,g,I]
   ·obtain ⟨YD,f⟩:=ued (extra) B (by decide)
    rcases se F B with ⟨Q,W⟩|Q
    ·simp only at W
     rcases h.ubv high with ⟨I,j⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n,YM⟩|⟨I,j,YB,n,YM⟩
     ·linarith only[C,K,E,J,M,h.pay.floor,l,o,A,U,lm,F,B,f,W,j]
     ·rcases ubS h.q.hp (by decide) (341) with S|S
      ·linarith only[C,K,D,M,x,yn,ya,o,A,U,F,B,f,W,I,n,S]
      ·linarith only[C,K,E,J,M,x,o,A,F,B,f,W,I,j,n,S]
     ·rcases h.vCases with S|⟨S,YC,YL,YG,YR,YQ⟩
      ·linarith only[C,K,J,M,x,yn,ya,A,lm,F,B,f,W,I,j,n,S]
      ·linarith only[YI,J,U,YB,S,YC]
     ·linarith only[C,K,E,D,M,x,o,A,lm,F,B,f,W,I,j,n]
     ·linarith only[C,K,E,D,M,x,o,A,lm,F,B,f,W,I,j,n]
    ·rcases h.ubv high with ⟨I,j⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n,YM⟩|⟨I,j,YB,n,YM⟩
     ·linarith only[C,K,E,J,M,h.pay.floor,l,o,A,U,lm,F,O,f,Q,j]
     ·linarith only[C,K,E,J,D,M,x,A,U,F,O,f,Q,I,j,n]
     ·linarith only[C,K,J,M,x,o,U,high.w5,lm,F,O,f,Q,I,j,n]
     ·linarith only[C,K,E,D,M,x,o,A,lm,F,O,f,Q,I,j,n]
     ·linarith only[C,K,E,D,M,x,o,A,lm,F,O,f,Q,I,j,n]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,E,J,m,s,M,N,P,un,l,A,U,lm,F,YE,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,E,J,m,s,M,N,P,un,l,cm,A,U,lm,F,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,E,J,m,s,M,N,P,un,l,A,U,lm,F,YE,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6217 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤T0 1024 z d+C*z.mix):F6217 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,18984494,58208603,-77192957,-14721417,0,4000000010,177697877,1409826,21743562,-31009624,97187,3002411,0,1532856⟩ (867397) ⟨by decide,by decide,by decide,cast76xa183k5⟩
 dsimp only [F6217,holds,coords,R6217,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt757k11:Rules53 .f 32 ⟨36710869,36710869,20,45,70,25,-2,0,10,-23559394,0,0,736351,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,N,R,Q,s,F,M,U,O,P,o,m,W⟩:=h.basics
  have J:=h.q.hv.1
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨j,D,E,f,C,n,x⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨A,B,I,G⟩|⟨A,B⟩|⟨tn71,B⟩
  ·linarith only[h.q.hc,K,h.q.hi,J,h.q.hr,F,M,A]
  ·linarith only[h.q.hc,K,h.q.hi,J,h.q.hr,D,E,A]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   linarith only[h.q.hc,K,h.q.hi,J,N,F,C,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 C R hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,N,D,K,J,V,E,M,O,F,I,U,S,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,D,E,C,her]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,D,C,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step K with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,D,A,I,J,Q,hk,hs,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket O with F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[J,D,A,N,f,P,O,hw,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,P,Q,R,O,B,S,C]
   ·rcases se F C with ⟨U,W⟩|U
    ·simp only at W
     linarith only[J,D,E,A,P,Q,R,O,B,S,C]
    ·linarith only[J,D,E,A,P,Q,R,O,B,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,j,B,S,la,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6238 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤T0 32 z d):F6238 z:=by
 have h:=pay ⟨36710869,36710869,20,45,70,25,-2,0,10,-23559394,0,0,736351,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast76xt757k11⟩
 dsimp only [F6238,holds,coords,R6238,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa314k2:MixRules62 .aux 32 ⟨36466569,27827216,-31504186,8657726,17024787,-25682373,-3428529,0,2880989,51364807,581900,6596385,-12530868,1519699,1231793,148904,413590⟩ 228985:=by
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
  have J:=h.bi
  have K:=h.limit
  have M:=h.pay.pos
  have N:=h.q.hv.2
  have P:=h.cz
  have m:=h.q.he.2
  have d:=h.q.hi
  have YF:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨x,g,S,kz,YI,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨F,G,o,n⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩
  ·rcases uqn (mix) F (by decide) with ⟨YD,R,YA,l⟩|⟨YD,R,YA,l,YG⟩
   ·rcases h.cash67 with V|⟨V,YB⟩
    ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
     ·linarith only[V,O]
     ·rcases step53 i (0) with Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
       ·linarith only[B,A,h.q.hK,h.b0,J,P,M,un,j,g,S,F,G,o,n,l]
       ·linarith only[B,A,h.b0,J,P,M,K,un,j,ya,g,S,F,G,o,n,l,f]
      ·rcases step53 k (-1) with f|f
       ·linarith only[B,A,I,YF,P,M,h.pay.pole.1,uk,x,G,o,n,YD,l,Q,f]
       ·linarith only[B,N,I,J,P,M,j,x,F,G,o,n,l,V,Q,f]
     ·linarith only[B,m,d,J,P,M,j,x,S,F,G,o,n,l,V,U,s]
     ·linarith only[B,m,d,J,P,M,j,x,S,F,G,o,n,l,V,U,s]
     ·linarith only[B,m,d,J,P,M,j,x,S,F,G,o,n,l,V,U,s]
     ·linarith only[B,m,A,J,P,j,x,S,F,G,o,n,l,V,U,s,W]
     ·linarith only[B,A,J,YF,P,j,x,S,F,G,o,n,l,V,U,s,W]
    ·linarith only[B,C,d,J,P,M,un,ue,g,S,F,G,o,n,l,V]
   ·rcases h.ucJ with ⟨V,YB⟩|⟨V,YB⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩
    ·linarith only[B,C,d,J,M,un,ue,g,S,F,G,o,n,l,YG,V]
    ·rcases step53 i (0) with O|O
     ·linarith only[B,A,h.b0,J,YF,M,un,j,g,S,F,G,o,n,l,YG]
     ·linarith only[B,A,I,J,YF,M,j,x,F,G,o,n,l,YG,V,O]
    ·linarith only[B,m,d,J,M,j,x,S,F,G,o,n,l,YG,V,YB,YE]
    ·linarith only[B,m,d,J,M,j,x,S,F,G,o,n,l,YG,V,YB,YE]
    ·linarith only[B,m,d,J,M,j,x,S,F,G,o,n,l,YG,V,YB,YE]
    ·linarith only[B,m,A,J,j,x,S,F,G,o,n,l,YG,V,YB,YE,YH]
    ·linarith only[B,A,J,YF,j,x,S,F,G,o,n,l,YG,V,YB,YE,YH]
  ·rcases uhz (mix) F (by decide) with ⟨YD,R⟩|⟨YD,R,YA⟩
   ·rcases h.noGPay with V|⟨V,YB⟩|V
    ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
     ·linarith only[B,D,E,C,A,N,I,J,P,M,av,g,S,F,G,R,U]
     ·linarith only[B,D,E,C,A,YF,P,M,K,j,x,F,G,R,V,O,U]
     ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,W]
     ·linarith only[B,D,E,J,P,K,re,un,j,x,g,S,F,G,R,V,W]
     ·linarith only[B,D,E,C,A,I,J,P,j,x,S,F,G,R,O,s,W]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[U,Q]
      ·rcases h.ucM with f|f|f|f|⟨f,YJ⟩|f|f|f
       ·linarith only[O,f]
       ·linarith only[U,f]
       ·linarith only[B,D,E,I,J,P,re,un,j,g,S,F,G,R,V,W,f]
       ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,f]
       ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,YJ]
       ·linarith only[B,D,E,C,A,I,J,P,j,x,S,F,G,R,O,W,f]
       ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,f]
       ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,f]
      ·linarith only[B,D,E,A,N,I,J,P,K,j,S,F,G,R,O,Q,YC]
      ·linarith only[B,D,E,C,A,N,I,J,P,j,S,F,G,R,O,W,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[U,Q]
      ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,YC]
      ·linarith only[B,D,E,C,A,N,I,J,P,j,S,F,G,R,O,W,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
    ·linarith only[B,D,E,C,A,I,J,P,M,av,x,g,S,F,G,R,YB]
    ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
     ·linarith only[B,D,E,C,A,I,J,P,av,x,g,S,F,G,R,V,U]
     ·linarith only[B,D,E,m,d,J,P,K,un,j,x,g,F,G,R,V,U]
     ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,W]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[U,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,A,I,J,P,K,j,x,S,F,G,R,O,W,YC]
      ·linarith only[B,D,E,C,A,I,J,P,j,x,S,F,G,R,O,W,Q]
      ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
     ·linarith only[B,D,E,C,A,I,J,P,j,x,S,F,G,R,O,s,W]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[U,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,I,J,P,K,j,x,S,F,G,R,O,Q,YC]
      ·linarith only[B,D,E,C,A,N,I,J,P,j,S,F,G,R,O,W,Q]
      ·rcases h.ucM with f|f|f|f|⟨f,YJ⟩|f|f|f
       ·linarith only[O,f]
       ·linarith only[U,f]
       ·linarith only[B,D,E,I,J,P,re,un,j,g,S,F,G,R,W,Q,f]
       ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,f]
       ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,YJ]
       ·linarith only[B,D,E,C,A,N,I,J,P,j,S,F,G,R,O,W,f]
       ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,f]
       ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,f]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YC⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[U,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,I,J,P,K,j,x,S,F,G,R,O,YC]
      ·linarith only[B,D,E,C,A,N,I,J,P,j,S,F,G,R,O,W,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
      ·linarith only[B,D,E,C,A,N,I,J,P,K,j,S,F,G,R,O,Q]
   ·rcases h.noGPay with V|⟨V,YB⟩|V
    ·rcases h.ucJ with ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩
     ·linarith only[B,D,E,C,A,N,I,J,M,av,g,S,F,G,R,YA,U]
     ·linarith only[B,D,E,C,A,YF,M,K,j,x,F,G,R,YA,V,O,U]
     ·linarith only[B,D,E,C,A,N,I,J,K,j,S,F,G,R,YA,O,W]
     ·linarith only[B,D,E,J,K,re,un,j,x,g,S,F,G,R,YA,V,W]
     ·linarith only[B,D,E,C,A,I,J,j,x,S,F,G,R,YA,O,s,W]
     ·linarith only[B,D,E,C,I,J,K,un,j,x,g,F,G,R,YA,V,W]
     ·linarith only[B,D,E,J,K,re,un,j,x,g,S,F,G,R,YA,V,W]
    ·linarith only[B,D,E,C,A,I,J,M,av,x,g,S,F,G,R,YA,YB]
    ·linarith only[B,D,E,C,A,I,J,h.pay.pole.1,j,av,x,S,F,G,R,YA,V]
  ·obtain ⟨YD,R⟩:=ugc (mix) F (by decide)
   linarith only[B,D,E,C,J,P,h.pay.floor,j,rb,x,g,S,az,hz.hw,F,G,R]
  ·obtain ⟨YD,R⟩:=ugT (mix) F (by decide)
   linarith only[B,D,E,C,J,P,um,j,rb,x,g,S,hz.hw,F,G,R]
  ·rcases uqo (mix) F (by decide) with ⟨YD,R,YA⟩|⟨YD,R,YA⟩|⟨YD,R⟩
   ·rcases ubS h.q.hp (by decide) (3) with V|V
    ·linarith only[A,x,YI,F,V]
    ·rcases step53 k (0) with O|O
     ·linarith only[B,D,A,h.b0,YF,P,M,j,uk,x,G,YD,R,YA,V,O]
     ·rcases h.neg hz with Q|⟨Q,YC⟩
      ·linarith only[B,D,d,J,YF,P,M,j,uv,x,F,G,R,YA,O,Q]
      ·linarith only[B,D,d,J,P,M,j,uv,x,F,G,R,YA,V,Q,YC]
   ·linarith only[B,D,E,m,d,J,YF,M,j,uk,x,YI,F,G,R,YA]
   ·linarith only[B,D,E,m,d,J,YF,P,M,j,uk,x,YI,G,YD,R]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 n V hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,l,m,uk,ur,ue,x,d,ay,j,rb⟩:=h.basics
  have A:=h.pay.pos
  have C:=h.q.hi
  have D:=h.q.hL
  have E:=h.q.he.1
  have J:=h.q.hX
  have K:=h.cz
  have M:=h.bi
  have Q:=h.so
  have R:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside n hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,auxSpec] at mix
  rcases cost with ⟨B,F⟩|⟨B,F⟩|⟨B,F,f⟩|⟨B,F,f⟩|⟨B,F⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨S,O⟩|⟨S,O,N⟩
   ·rcases hf with I|I
    ·linarith only[D,J,C,h.q.hv.2,h.q.hK,M,K,A,R,h.pay.floor,U,m,j,n,V,F,O,I]
    ·linarith only[D,J,E,C,M,Q,K,A,U,m,x,d,j,n,V,B,F,O,I]
   ·rcases hf with I|I
    ·linarith only[D,J,E,C,M,Q,K,A,U,l,j,n,V,F,S,N,I]
    ·linarith only[D,J,E,C,M,Q,K,A,U,m,x,d,j,n,V,B,F,N,I]
  ·obtain ⟨S,O,N⟩:=uet (ucN mix hp) B (by decide)
   rcases hf with I|I
   ·linarith only[D,J,E,C,M,Q,K,A,U,l,j,n,V,B,F,N,I]
   ·rcases h.far1 n more B with W|W
    ·rcases ubS h.q.hp (by decide) (17) with s|s
     ·rcases step53 i (0) with P|P
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,Q,n,B,I,s,P]
      ·linarith only[D,h.q.hv.1,M,Q,K,A,U,m,x,d,j,n,V,B,F,N,I,W,P]
     ·rcases h.bucket n with P|⟨P,o⟩|⟨P,o⟩|⟨P,o⟩
      ·rcases step53 k (14) with g|g
       ·linarith only[h.q.hc,D,h.q.hv.1,h.b0,Q,K,A,um,U,V,B,F,N,W,s,P,g]
       ·linarith only[h.q.hc,D,E,C,M,K,A,U,m,V,B,F,N,I,W,s,P,g]
      ·linarith only[D,E,C,M,Q,K,A,U,m,x,d,V,B,F,N,I,W,P,o]
      ·linarith only[D,E,C,M,Q,K,A,U,m,x,d,j,V,B,F,N,I,W,P]
      ·linarith only[D,E,C,M,Q,K,A,U,m,x,d,V,B,F,N,I,W,P,o]
    ·linarith only[D,J,E,C,M,Q,K,A,U,m,x,d,j,V,B,F,N,I,W]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨S,O,N⟩|⟨S,O⟩
   ·rcases hf with I|I
    ·linarith only[J,E,C,M,Q,K,A,U,l,j,n,V,B,f,O,N,I]
    ·linarith only[J,E,C,M,Q,K,A,U,m,x,d,j,n,V,f,S,O,N,I]
   ·linarith only[D,J,C,h.q.hv.2,M,K,R,h.pay.floor,U,m,j,V,hw,gr,her,f,S,O]
  ·obtain ⟨S,O⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[D,J,h.q.he.2,C,M,K,R,h.pay.floor,U,m,j,V,hw,gr,her,B,f,O]
  ·obtain ⟨S,O⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[D,J,h.q.he.2,C,M,K,R,h.pay.floor,U,m,j,V,hw,gr,her,B,F,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev U P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,o,s,S,l,f,uk,n,ue,j,W,ay,m,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.q.hi
  have E:=h.q.hc
  have F:=h.so
  have J:=h.cz
  have N:=h.bi
  have O:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,auxSpec] at eqn2
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with D|D
    ·linarith only[E,B,C,N,F,J,A,S,f,j,W,U,P,hk,hL,hX,wx0,wx1,wx3,D]
    ·linarith only[E,B,C,N,F,J,A,s,S,U,P,hk,hL,hX,wx0,wx1,wx3,D]
   ·rcases nu with D|D
    ·linarith only[E,B,C,N,F,J,A,S,f,j,W,U,P,hk,wx0,wx1,wx2,wx3,wx7,D]
    ·rcases step53 k (9) with K|K
     ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,F,U,hk,wx0,D,K]
     ·linarith only[E,B,C,N,F,J,A,S,l,U,P,hk,wx0,wx1,wx2,wx3,wx7,D]
   ·rcases nu with D|D
    ·linarith only[E,B,C,N,F,J,A,S,f,j,W,U,P,hk,wx0,wx1,wx2,wx3,wx7,D]
    ·rcases h.cash67 with K|⟨K,d⟩
     ·rcases step53 k (4) with Q|Q
      ·linarith only[E,h.q.hv.1,h.b0,F,J,A,S,U,P,hk,wx0,wx1,wx2,wx3,wx7,D,K,Q]
      ·linarith only[E,B,C,N,F,J,A,S,U,P,hk,wx0,wx1,wx2,wx3,wx7,D,K]
     ·linarith only[E,B,C,N,F,J,A,s,U,P,hk,wx0,wx1,wx2,wx3,wx7,D,K]
   ·rcases nu with D|D
    ·linarith only[E,B,C,N,F,J,A,O,o,f,n,P,hs,lmu,xmu,I,wx2,wx5,D]
    ·rcases uca nuq with K|⟨K,d⟩
     ·linarith only[E,B,C,N,F,J,A,s,S,P,hk,I,wx0,wx1,wx2,wx5,D,K]
     ·linarith only[E,B,C,N,F,J,A,O,o,n,P,hk,I,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-128+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with V|V
   ·linarith only[B,C,h.q.hv.1,N,F,J,A,O,f,j,W,m,hs,hL,hX,lmu,I,y71,w71,V]
   ·rcases uca nuq with D|⟨D,g⟩
    ·linarith only[B,C,N,F,J,A,S,l,m,P,hk,lmu,xmu,I,y71,w71,V,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[B,C,N,F,J,A,O,o,n,m,P,hk,xmu,I,y71,w71,V,D]
     ·rcases h.vCases with Q|⟨Q,x,YD,YC,YB,YA⟩
      ·linarith only[B,C,N,F,J,A,h.limit,S,uk,W,m,hk,xmu,I,y71,w71,D,g,K,Q]
      ·linarith only[W,K,x]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.pay.pos
  have E:=h.q.hc
  have F:=h.q.hX
  have K:=h.q.hL
  have M:=h.cz
  have O:=h.q.hi
  have Q:=h.bi
  have U:=high.w2
  have W:=h.pay.pole.1
  have o:=h.so
  have g:=h.b0
  have YJ:=h.q.hv.2
  have YR:=h.q.he.2
  have YS:=h.q.ha
  have Ym:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,auxSpec] at extra
   rcases one with ⟨I,N,R,YO⟩|⟨I,N,R⟩|⟨I,N,R⟩|⟨I,N⟩|⟨I,N,R,YO⟩|⟨I,N,R⟩|⟨I,N,R,_⟩|⟨I,N⟩
   ·obtain ⟨YG,s,V,Yf⟩:=compatibleMain67x0 (extra) I (by decide)
    linarith only[B,YJ,YS,g,o,hg,hw,A,I]
   ·obtain ⟨YG,s,V⟩:=compatibleMain67x1 (extra) I (by decide)
    linarith only[B,YJ,YS,g,o,hg,hw,A,I]
   ·obtain ⟨YG,s,V⟩:=uqj (extra) I (by decide)
    linarith only[E,F,B,g,o,M,D,d,av,hg,l,hw,A,la,I,N,R,V]
   ·obtain ⟨YG,s⟩:=uqk (extra) I (by decide)
    rcases h.cash67 with S|⟨S,m⟩
    ·rcases ubS h.q.hp (by decide) (14) with P|P
     ·linarith only[E,K,F,B,g,o,M,D,d,yn,ya,hg,l,A,I,N,s,S,P]
     ·linarith only[E,K,F,C,O,Q,o,M,D,d,l,J,I,N,s,S,P]
    ·rcases ubS h.q.hp (by decide) (14) with P|P
     ·linarith only[E,K,F,B,g,M,D,av,yn,ya,hg,l,A,la,I,N,s,S,P]
     ·linarith only[E,K,F,C,O,Q,o,M,D,av,l,A,J,I,N,s,S,P]
   ·obtain ⟨YG,s,V,Yf⟩:=uql (extra) I (by decide)
    rcases ubS h.q.hp (by decide) (12) with S|S
    ·linarith only[E,B,g,M,D,W,un,av,hg,l,A,la,I,N,R,YO,Yf,S]
    ·linarith only[E,C,O,Q,o,M,D,d,av,l,A,J,I,N,R,YO,Yf,S]
   ·obtain ⟨YG,s,V⟩:=uqm (extra) I (by decide)
    rcases ubS h.q.hp (by decide) (10) with S|S
    ·linarith only[YR,B,YJ,YS,g,o,hg,A,I,S]
    ·rcases h.cash67 with P|⟨P,n⟩
     ·rcases ubS h.q.hp (by decide) (11) with f|f
      ·rcases step53 i (0) with j|j
       ·rcases step53 e (0) with YA|YA
        ·linarith only[B,YS,g,hg,A,la,I,f,j,YA]
        ·rcases h.vCases with YE|⟨YE,YH,YT,YK,Yd,Yx⟩
         ·linarith only[E,K,g,Q,M,D,d,A,la,J,I,N,R,V,S,P,YA,YE]
         ·linarith only[YR,hg,A,I,f,YH,YK]
       ·linarith only[E,K,B,Q,o,M,D,d,l,J,I,N,R,V,S,P,j]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
       ·linarith only[E,K,C,O,Q,M,D,d,ay,l,A,J,I,N,R,V,P,f,j]
       ·rcases step53 k (21) with YA|YA
        ·linarith only[E,K,B,g,o,M,D,d,l,J,I,N,R,V,P,f,YA]
        ·rcases h.vCases with YE|⟨YE,YH,YT,YK,Yd,Yx⟩
         ·linarith only[E,K,C,O,Q,M,D,d,ya,hg,A,I,N,R,V,P,j,YA,YE]
         ·linarith only[ya,j,YH]
     ·rcases ubS h.q.hp (by decide) (11) with f|f
      ·rcases ubS h.modT (by decide) (0) with j|j
       ·linarith only[YR,B,YJ,g,o,av,hg,A,I,P,f,j]
       ·linarith only[E,K,B,g,o,M,D,un,av,hg,l,A,I,N,R,V,f,j]
      ·rcases h.uCases with j|⟨j,YP,YU,Ys,Yo⟩
       ·linarith only[E,K,C,O,Q,o,M,D,l,J,I,N,R,V,P,f,j]
       ·rcases ubS h.q.hp (by decide) (12) with YA|YA
        ·linarith only[E,K,B,g,o,M,D,uv,hg,l,A,I,N,R,V,P,YU,YA]
        ·linarith only[E,K,C,O,B,g,o,M,uv,A,J,I,N,R,V,P,n,YA]
   ·obtain ⟨YG,s,V,_⟩:=uiO (extra) I (by decide)
    rcases h.ubv high with ⟨S,m⟩|⟨S,m,YM,YF⟩|⟨S,m,YM,YF⟩|⟨S,m,YM,YF,Yg⟩|⟨S,m,YM,YF,Yg⟩
    ·rcases h.cash67 with P|⟨P,n⟩
     ·linarith only[S,P]
     ·linarith only[E,F,C,O,Q,M,av,l,A,U,lm,J,I,N,R,V,m,n]
    ·rcases step53 p (53) with P|P
     ·linarith only[E,F,B,YJ,Q,M,d,A,J,I,N,R,V,S,m,YM,YF,P]
     ·rcases ubS h.q.hp (by decide) (10) with f|f
      ·linarith only[E,F,B,Q,M,d,yn,ya,hg,l,U,lm,I,N,R,V,S,P,f]
      ·rcases h.vCases with j|⟨j,YP,YU,Ys,Yo,Yn⟩
       ·rcases step53 p (79) with YA|YA
        ·rcases h.ueM high with ⟨YE,YH⟩|YE|⟨YE,YH,YT,YK⟩|⟨YE,YH,YT,YK⟩
         ·linarith only[S,YE]
         ·linarith only[E,F,B,Q,M,d,l,A,J,I,N,R,V,S,YF,f,YA,YE]
         ·linarith only[E,F,Q,M,d,l,A,J,I,N,R,V,S,m,j,YA,YH,YK]
         ·linarith only[E,F,Q,M,d,A,J,I,N,R,V,S,m,YM,j,YA,YH,YK]
        ·linarith only[E,F,C,O,Q,M,d,A,J,I,N,R,V,S,m,f,j,YA]
       ·linarith only[E,F,O,Q,M,W,l,A,J,I,N,R,V,YF,f,j,YP,Yn]
    ·rcases ubS h.q.hp (by decide) (10) with P|P
     ·linarith only[YR,YS,hg,A,U,lm,m,P]
     ·rcases h.ueM high with ⟨f,YL⟩|f|⟨f,YL,YV,YQ⟩|⟨f,YL,YV,YQ⟩
      ·linarith only[S,f]
      ·linarith only[O,A,U,J,m,YM,P,f]
      ·linarith only[E,F,O,Q,M,d,l,A,J,I,N,R,V,S,m,YL,YV,YQ]
      ·rcases h.vCases with j|⟨j,YP,YU,Ys,Yo,Yn⟩
       ·linarith only[E,F,O,Q,M,d,A,lm,J,I,N,R,V,S,m,P,YQ,j]
       ·linarith only[YL,YP]
    ·rcases ubS h.q.hp (by decide) (11) with P|P
     ·rcases h.vCases with f|⟨f,YL,YV,YQ,Z54,Yq⟩
      ·linarith only[E,F,B,Q,M,d,l,A,lm,J,I,N,R,V,S,m,YF,P]
      ·linarith only[l,U,m,f,YL]
     ·linarith only[E,F,C,O,Q,M,d,l,A,Ym,J,I,N,R,V,S,YF,P]
    ·rcases ubS h.q.hp (by decide) (11) with P|P
     ·linarith only[E,F,B,Q,M,d,l,A,lm,J,I,N,R,V,S,m,YF,P]
     ·linarith only[E,F,C,O,Q,M,d,l,A,Ym,J,I,N,R,V,S,YF,P]
   ·obtain ⟨YG,s⟩:=ued (extra) I (by decide)
    rcases se J I with ⟨S,m⟩|S
    ·simp only at m
     rcases h.ubv high with ⟨P,n⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC,YW⟩|⟨P,n,YI,YC,YW⟩
     ·linarith only[E,K,F,C,B,Q,M,h.pay.floor,av,l,A,U,lm,J,I,s,m,n]
     ·linarith only[E,K,F,C,O,B,Q,M,d,A,U,J,I,s,m,P,n,YC]
     ·linarith only[E,K,F,O,Q,M,d,l,U,Ym,lm,J,I,s,m,P,n,YC]
     ·linarith only[E,K,F,C,B,Q,M,d,l,A,lm,J,I,s,m,P,n,YC]
     ·linarith only[E,K,F,C,B,Q,M,d,l,A,lm,J,I,s,m,P,n,YC]
    ·rcases h.ubv high with ⟨P,n⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC,YW⟩|⟨P,n,YI,YC,YW⟩
     ·linarith only[E,K,F,C,B,Q,M,h.pay.floor,av,l,A,U,lm,J,N,s,S,n]
     ·linarith only[E,K,F,C,O,B,Q,M,d,A,U,J,N,s,S,P,n,YC]
     ·linarith only[E,K,F,O,Q,M,d,l,U,Ym,lm,J,N,s,S,P,n,YC]
     ·linarith only[E,K,F,C,B,Q,M,d,l,A,lm,J,N,s,S,P,n,YC]
     ·linarith only[E,K,F,C,B,Q,M,d,l,A,lm,J,N,s,S,P,n,YC]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb2 J with x|⟨x,YD⟩|x
   ·linarith only[K,F,C,O,B,g,M,D,W,d,av,A,la,J,YB,y,y2,x]
   ·linarith only[F,C,O,B,g,M,D,W,d,av,A,la,J,YB,y,y2,x,YD]
   ·linarith only[K,F,C,O,Q,M,D,W,d,av,A,U,lm,J,YB,y,y2,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases hb3 J with x|⟨x,YD,YN⟩|x
   ·linarith only[K,F,C,O,B,g,M,D,W,d,av,cm,A,la,J,y,y2,x]
   ·linarith only[C,O,Q,o,M,D,W,av,cm,U,lm,la,J,y,y2,x,YD,YN]
   ·linarith only[K,F,C,B,Q,M,h.pay.floor,d,av,cm,l,A,U,lm,J,y,y2,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   rcases h.ubv high with ⟨x,YD⟩|⟨x,YD,YN,Yj⟩|⟨x,YD,YN,Yj⟩|⟨x,YD,YN,Yj,Yl⟩|⟨x,YD,YN,Yj,Yl⟩
   ·linarith only[K,F,C,O,Q,o,M,D,av,A,U,lm,la,J,YB,y,y2,x]
   ·linarith only[K,F,C,O,Q,o,M,D,d,yn,ya,A,U,lm,J,YB,y,y2,x]
   ·linarith only[K,F,O,g,M,D,un,d,av,A,U,la,J,YB,y,y2,YD,YN]
   ·rcases ubV hb0 (by decide) (26) with YG|YG
    ·linarith only[K,F,C,B,Q,o,M,D,d,l,A,lm,J,YB,y,y2,x,YD]
    ·linarith only[K,F,C,O,Q,o,M,D,d,cm,l,A,lm,y,y2,x,YD,YG]
   ·linarith only[K,F,C,B,Q,o,M,D,d,l,A,lm,J,YB,y,y2,x,YD]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6249 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C → 0≤T0 32 z d+C*z.mix):F6249 z:=by
 have h:=pay ⟨36466569,27827216,-31504186,8657726,17024787,-25682373,-3428529,0,2880989,51364807,581900,6596385,-12530868,1519699,1231793,148904,413590⟩ (228985) ⟨by decide,by decide,by decide,cast76xa314k2⟩
 dsimp only [F6249,holds,coords,R6249,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
