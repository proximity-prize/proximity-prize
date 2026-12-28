import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.SpRateF73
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
private theorem _lC {z:wb9} {r:R} {P:ℤ} (mR:ℕ) (d:Line53) (C:ℤ) (hc:Lift85.chk r mR d.n d.b d.v d.k d.r d.e d.w d.a d.c d.j d.p d.t d.g d.z d.l d.x d.s P C 0 0 0 0 false false=true) (h:0<=d.total P z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):holds (coords z) r:=Lift85.lfC hc h
private abbrev T0 (g:ℤ) (z:wb9) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem give0 (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 16 d E -> 0<=T0 16 z d+E*z.x23):F276 z:=le_refl (0:ℚ)
theorem jxA (z:wb9) (pay:∀ (d:Line53),ub6 .f 16 d -> 0<=T0 16 z d):FFQ z:=
 let d:Line53:=⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDCu⟩)
theorem give2 (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .p 16 d E -> 0<=T0 16 z d+E*z.x23):F278 z:=le_refl (0:ℚ)
theorem xZ4 (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):VXH z:=
 let d:Line53:=⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSa⟩)
theorem jKi (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):F353 z:=
 let d:Line53:=⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩)
theorem xF5 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F354 z:=
 let d:Line53:=⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uB7t⟩)
theorem jAz (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F355 z:=
 let d:Line53:=⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQ4⟩)
theorem xdB (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):xgN z:=
 let d:Line53:=⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSd⟩)
theorem xFz (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F357 z:=
 let d:Line53:=⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQj⟩)
theorem jju (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F358 z:=
 let d:Line53:=⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQ6⟩)
theorem xpc (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):VZA z:=
 let d:Line53:=⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSZ⟩)
theorem qk2 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=T0 64 z d+C*z.mix):xIl z:=
 let d:Line53:=⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩
 _lC 2 d 929 (by decide +kernel) (pay d 929 ⟨by decide,by decide,by decide,uBRn⟩)
theorem zIk (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=T0 128 z d+C*z.mix):xxV z:=
 let d:Line53:=⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBRz⟩)
theorem zgN (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):qmi z:=
 let d:Line53:=⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩
 _l0 4 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBRx⟩)
theorem qDi (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):xsx z:=
 let d:Line53:=⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBcA⟩)
theorem xcX (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):F364 z:=
 let d:Line53:=⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩
 _lC 1 d 259 (by decide +kernel) (pay d 259 ⟨by decide,by decide,by decide,uBb6⟩)
theorem xoP (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):Fg1 z:=
 let d:Line53:=⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBSY⟩)
theorem xNG (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=T0 16 z d+C*z.mix):F366 z:=
 let d:Line53:=⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩
 _lC 1 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBb9⟩)
theorem qAG (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F367 z:=
 let d:Line53:=⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uBR0⟩)
theorem xiz (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):jLa z:=
 let d:Line53:=⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩
 _lC 1 d 2694 (by decide +kernel) (pay d 2694 ⟨by decide,by decide,by decide,uBb7⟩)
theorem qEM (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=T0 16 z d+C*z.mix):Fbd z:=
 let d:Line53:=⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩
 _lC 1 d 2999 (by decide +kernel) (pay d 2999 ⟨by decide,by decide,by decide,uBb8⟩)
theorem xVQ (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):F370 z:=le_refl (0:ℚ)
theorem xe3 (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):VdF z:=
 let d:Line53:=⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩
 _lC 2 d 16302 (by decide +kernel) (pay d 16302 ⟨by decide,by decide,by decide,uBR1⟩)
theorem xof (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=T0 128 z d+C*z.mix):Fh1 z:=
 let d:Line53:=⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩
 _lC 2 d 14654 (by decide +kernel) (pay d 14654 ⟨by decide,by decide,by decide,uBR2⟩)
theorem Vj2 (z:wb9) (pay:∀ (d:Line53),ub6 .a 64 d -> 0<=T0 64 z d):Xeu z:=
 let d:Line53:=⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQi⟩)
theorem zeQ (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):qfd z:=
 let d:Line53:=⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR4⟩)
theorem qy9 (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):F375 z:=
 let d:Line53:=⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQ7⟩)
theorem zjM (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):qK4 z:=
 let d:Line53:=⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBR5⟩)
theorem xnQ (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):F377 z:=
 let d:Line53:=⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBQ5⟩)
theorem xRu (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):xgx z:=
 let d:Line53:=⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩)
theorem FuI (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):xgx z:=
 let d:Line53:=⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩)
theorem xU1 (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xgx z:=
 let d:Line53:=⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩)
theorem Vvm (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):xgx z:=
 let d:Line53:=⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩)
theorem xOV (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=T0 128 z d+C*z.mix):F379 z:=
 let d:Line53:=⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩
 _lC 2 d 0 (by decide +kernel) (pay d 0 ⟨by decide,by decide,by decide,uCXa⟩)
theorem xU0 (z:wb9) (pay:∀ (d:Line53),ub6 .p 512 d -> 0<=T0 512 z d):F380 z:=
 let d:Line53:=⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBWx⟩)
theorem xoq (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):FL7 z:=
 let d:Line53:=⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYf⟩)
theorem Fru (z:wb9) (pay:∀ (d:Line53),ub6 .a 32 d -> 0<=T0 32 z d):F382 z:=
 let d:Line53:=⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uCrL⟩)
theorem Fgg (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):F383 z:=
 let d:Line53:=⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrR⟩⟩)
theorem zU5 (z:wb9) (pay:∀ (d:Line53),ub6 .g 64 d -> 0<=T0 64 z d):ViD z:=
 let d:Line53:=⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYZ⟩)
theorem FFZ (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):F385 z:=
 let d:Line53:=⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC9K⟩)
theorem xm2 (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):F386 z:=
 let d:Line53:=⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(VOF (P:=128) (by decide))⟩)
theorem xWo (z:wb9) (pay:∀ (d:Line53),ub6 .g 256 d -> 0<=T0 256 z d):F387 z:=
 let d:Line53:=⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(VOF (P:=256) (by decide))⟩)
theorem xaL (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):F388 z:=
 let d:Line53:=⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(VOF (P:=512) (by decide))⟩)
theorem xhL (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F389 z:=
 let d:Line53:=⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(VOF (P:=1024) (by decide))⟩)
theorem xQC (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):F390 z:=
 let d:Line53:=⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uBYe⟩)
theorem zHY (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):xmw z:=
 let d:Line53:=⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩
 _l0 2 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uC9D⟩)
theorem xS3 (z:wb9) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0<=T0 2048 z d):F392 z:=
 let d:Line53:=⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBSi (P:=2048) (by decide))⟩⟩)
theorem qAQ (z:wb9) (pay:∀ (d:Line53),ub6 .g 128 d -> 0<=T0 128 z d):FLO z:=
 let d:Line53:=⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩)
theorem xOi (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):FQd z:=
 let d:Line53:=⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩)
theorem xQ4 (z:wb9) (pay:∀ (d:Line53),ub6 .a 128 d -> 0<=T0 128 z d):F395 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩)
theorem FTH (z:wb9) (pay:∀ (d:Line53),ub6 .f 128 d -> 0<=T0 128 z d):F396 z:=
 let d:Line53:=⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uDdu (P:=128) (by decide))⟩)
theorem zrl (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):xqN z:=
 let d:Line53:=⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,uDdv⟩)
theorem qCq (z:wb9) (pay:∀ (d:Line53),ub6 .g 512 d -> 0<=T0 512 z d):F398 z:=
 let d:Line53:=⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYx (P:=512) (by decide))⟩)
theorem qzL (z:wb9) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0<=T0 1024 z d):F399 z:=
 let d:Line53:=⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩)
theorem zUf (z:wb9) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0<=T0 2048 z d):F400 z:=
 let d:Line53:=⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩
 _l0 1 d (by decide +kernel) (pay d ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩)
end uga.Frame
section
namespace ube.ubf
theorem qb0:MixRules62 .psi 32 ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ 483343:=by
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
  obtain ⟨G,n,YM,YL⟩|⟨G,n⟩|⟨G,n⟩|⟨G,n⟩|⟨G,n⟩:=cost
  obtain ⟨YA,M,YG,YI⟩|⟨YA,M,YG,YI,YC⟩:=uqn (mix) G (by decide);obtain S|⟨S,l,YB,YF,YO,YN⟩:=h.vCases;obtain J|J:=ubS h.q.hp (by decide) (0);obtain ⟨N,j⟩|⟨N,j⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩|⟨N,j,g,YE⟩:=h.ucJ;exact ZcJ 16 YH m G O re C P YI n N B f;obtain K|K:=step53 i (0);exact ZcJ 17 E G O re C P YI n R N S h.bi h.b0;exact ZcJ 23 C P YI d n m s B G hz.hw E K;exact Zab 21 W g J G j;exact Zab 21 W g J G j;exact Zab 21 W g J G j;exact Zab 21 W g J G j;exact Zab 21 W g J G j
  exact ZcJ 24 C P YI R n O J W uk um f S;exact ZcJ 22 C P YI d n G m un s kz f S;obtain ⟨S,l⟩|⟨S,l⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩|⟨S,l,YB,YF⟩:=h.ucJ;exact ZcJ 15 YH G O m ue C P YC n S un f;obtain J|J:=step53 i (0);exact ZcJ 14 h.so G O m C P YC R n B h.bi h.b0 un;exact ZcJ 12 G h.q.hs C P n YC s F R S E J;exact Zaw 7 YB l G O C P YC n s W R S f;exact Zaw 7 YB l G O C P YC n s W R S f;exact Zaw 7 YB l G O C P YC n s W R S f;exact Zaw 8 YB YF l G O C YC s n W B R S
  exact Zaw 9 YB YF l G O s P C n YC R S B;obtain ⟨YA,M⟩|⟨YA,M,YG⟩:=uhz (mix) G (by decide);obtain S|⟨S,l⟩|S:=h.noGPay;obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩:=h.ucJ;obtain N|⟨N,j⟩:=h.cash67;exact yk 6 J N;exact ZdX 7 S j G O C P D M m E yn ya A B;exact Zaw 0 G S V I C P M D R J s B A;obtain N|N|N|N|⟨N,j⟩|N|N|N:=h.ucM;exact yk 8 J N;exact gk 0 V N;exact Zbn 5 C U M G O o D A R J N E B;obtain K|K:=ubS h.q.hp (by decide) (2);exact Zaw 17 N I G O E C M D F R J A B
  exact Zbn 10 az N S O G C P D M K A R J;exact Zbn 1 C j M D G O A I F E R J B;exact Zbn 0 C N M D G o O E F R J A B;exact Zaw 22 N C D M I G O A F B E R J;exact Zaw 25 N C D I M G O F A E R J B;obtain N|⟨N,j,g,YE,YK,YJ⟩:=h.vCases;obtain K|K|K|⟨K,x⟩|K|K|K:=h.zero67;exact yk 8 J K;exact gk 0 V K;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 J Q;exact gk 0 V Q;exact Zaw 3 S U O G C D M R J Q re E N;exact Zaw 17 Q I G O E C M D F R J A B;exact Zbn 1 C YD M D G O A I F E R J B
  exact Zbn 24 U Q C M D G O F A B R J E;exact Zaw 22 Q C D M I G O A F B E R J;exact Zaw 25 Q C D I M G O F A E R J B;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 J Q;exact gk 0 V Q;exact Zaw 2 S K O G C D M re R J Q N E;exact Zaw 17 Q I G O E C M D F R J A B;exact Zbn 1 C YD M D G O A I F E R J B;exact Zbn 24 U Q C M D G O F A B R J E;exact Zaw 22 Q C D M I G O A F B E R J;exact Zaw 25 Q C D I M G O F A E R J B;exact Zbn 26 U K C M D G O F A B R J E;exact Zaw 23 K C D M I G O A F B E R J
  exact Zaw 26 K C D I M G O F A E R J B;exact Zap 8 A S o G O j F N;exact Zbn 4 C U M D G o O E s A R J B;obtain N|N|N|⟨N,j⟩|N|N|N:=h.zero67;exact yk 8 J N;exact gk 0 V N;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM;exact yk 8 J K;exact gk 0 V K;exact Zaw 20 N U S G C D R M m re un E K;exact Zaw 17 K I G O E C M D F R J A B;exact Zaw 10 O x I G hz.hw s m C M D R A un;exact Zbn 14 U K C D M G O F A E R J B;exact Zaw 22 K C D M I G O A F B E R J;exact Zaw 25 K C D I M G O F A E R J B;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM
  exact yk 8 J K;exact gk 0 V K;exact Zbn 16 U N S G C R M D m re un E K;exact Zaw 11 O K I G hz.hw m s C M D R J A;exact Zaw 16 K x G O F I A C D M E R J;exact Zbn 14 U K C D M G O F A E R J B;exact Zaw 4 F K I O hz.hw G C A D M E R J;exact Zaw 25 K C D I M G O F A E R J B;exact Zbn 15 U N C D M G O F A E R J B;exact Zaw 5 F N I O hz.hw G C A D M E R J;exact Zaw 26 N C D I M G O F A E R J B;obtain N|⟨N,j,g,YE,YK,YJ⟩:=h.vCases;obtain K|K|K|⟨K,x⟩|K|K|K:=h.zero67;exact yk 8 J K;exact gk 0 V K
  obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 J Q;exact gk 0 V Q;exact Zaw 12 O U S G C D M R J re E N Q;exact Zaw 17 Q I G O E C M D F R J A B;exact Zbn 1 C YD M D G O A I F E R J B;exact Zbn 18 U Q C D M G O F R J A E B;exact Zaw 22 Q C D M I G O A F B E R J;exact Zaw 25 Q C D I M G O F A E R J B;obtain Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q:=h.ucM;exact yk 8 J Q;exact gk 0 V Q;exact Zaw 12 O U S G C D M R J re E N Q;exact Zaw 17 Q I G O E C M D F R J A B;exact Zbn 1 C YD M D G O A I F E R J B
  exact Zbn 18 U Q C D M G O F R J A E B;exact Zaw 22 Q C D M I G O A F B E R J;exact Zaw 25 Q C D I M G O F A E R J B;exact Zbn 19 U K C D M G O F R J A E B;exact Zaw 23 K C D M I G O A F B E R J;exact Zaw 26 K C D I M G O F A E R J B;exact Zap 8 A S o G O j F N;obtain J|⟨J,V⟩:=h.cash67;exact yk 6 S J;exact ZdX 9 h.pay.floor V G O P C D M m E yn ya A B;obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩:=h.ucJ;obtain N|⟨N,j⟩:=h.cash67;exact yk 6 J N;exact Zbn 12 az j S av m G O C D M s A B
  exact Zaw 13 ue G S V I m s C D R M f un;obtain N|N|N|N|⟨N,j⟩|N|N|N:=h.ucM;exact yk 8 J N;exact gk 0 V N;exact Zbn 5 C U M G O o D A R J N E B;obtain K|K:=ubS h.q.hp (by decide) (2);exact Zaw 18 N I G O E C M D R s J A B;exact Zbn 11 az N h.pay.floor O G C P D M K A R J;exact Zbn 1 C j M D G O A I F E R J B;exact Zbn 0 C N M D G o O E F R J A B;exact Zaw 22 N C D M I G O A F B E R J;exact Zaw 25 N C D I M G O F A E R J B;obtain N|N|N|N|⟨N,j⟩|N|N|N:=h.ucM;exact yk 8 J N;exact gk 0 V N
  obtain K|K|K|⟨K,x⟩|K|K|K:=h.zero67;exact yk 8 J K;exact gk 0 V K;exact Zbn 27 U K G O C D M R J N E A B;exact Zaw 19 K x G O C D B M A R J N E;exact Zbn 25 U K G O C A D B M N R J E;exact ZgH 0 U K G O m C M D A N R J E;exact Zaw 27 K U G O C D A B M N R J E;exact Zaw 18 N I G O E C M D R s J A B;exact Zbn 2 C j M D I G O E R s J A B;exact Zbn 23 U N C M D G O s A B R J E;exact Zaw 21 N C D M I G O s A B E R J;exact Zaw 24 N C D I M G O s E R J A B;exact Zbn 4 C U M D G o O E s A R J B
  obtain N|N|N|⟨N,j⟩|N|N|N:=h.zero67;exact yk 8 J N;exact gk 0 V N;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM;exact yk 8 J K;exact gk 0 V K;exact Zbn 17 U N G O C D M R J K E A B;exact Zaw 18 K I G O E C M D R s J A B;exact Zaw 10 O x I G hz.hw s m C M D R A un;exact Zbn 14 U K C D M G O F A E R J B;exact Zaw 22 K C D M I G O A F B E R J;exact Zaw 25 K C D I M G O F A E R J B;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM;exact yk 8 J K;exact gk 0 V K;exact Zaw 19 N j G O C D B M A R J K E
  exact Zaw 11 O K I G hz.hw m s C M D R J A;exact Zaw 15 K x G O s I C D M A E R J;exact Zbn 14 U K C D M G O F A E R J B;exact Zaw 21 K C D M I G O s A B E R J;exact Zaw 24 K C D I M G O s E R J A B;exact Zbn 15 U N C D M G O F A E R J B;exact Zaw 5 F N I O hz.hw G C A D M E R J;exact Zaw 26 N C D I M G O F A E R J B;obtain N|N|N|⟨N,j⟩|N|N|N:=h.zero67;exact yk 8 J N;exact gk 0 V N;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM;exact yk 8 J K;exact gk 0 V K;exact Zbn 21 U N G O C D M R J K E A B
  exact Zaw 18 K I G O E C M D R s J A B;exact Zaw 10 O x I G hz.hw s m C M D R A un;exact Zbn 18 U K C D M G O F R J A E B;exact Zaw 22 K C D M I G O A F B E R J;exact Zaw 25 K C D I M G O F A E R J B;obtain K|K|K|K|⟨K,x⟩|K|K|K:=h.ucM;exact yk 8 J K;exact gk 0 V K;exact Zbn 20 U j G O C D M A B R J K E;exact Zaw 11 O K I G hz.hw m s C M D R J A;exact Zbn 1 C x M D G O A I F E R J B;exact Zbn 18 U K C D M G O F R J A E B;exact Zaw 22 K C D M I G O A F B E R J;exact Zaw 25 K C D I M G O F A E R J B
  exact Zbn 19 U N C D M G O F R J A E B;exact Zaw 23 N C D M I G O A F B E R J;exact Zaw 26 N C D I M G O F A E R J B;exact ZdX 8 h.pay.floor G O C P yn ya D d YG m un E B
  obtain ⟨YA,M⟩:=ugc (mix) G (by decide);obtain S|⟨S,l⟩|S:=h.noGPay;exact Zbn 9 az S G O C P M D R um s A B;obtain J|⟨J,V⟩:=h.cash67;exact yk 6 S J;exact ZdX 10 C V h.pay.floor M D m G O E yn ya s A B;obtain ⟨J,V⟩|⟨J,V⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩|⟨J,V,o,U⟩:=h.ucJ;exact Zaw 6 av V S az G m O C D M s A B;exact Zaw 1 G S V C D I m s W R M f un;exact Zbn 22 U I G O E C M D F R J A B;exact Zbn 6 C U M D R G O I f m B W un;exact Zbn 3 C U M D G o O E s F R J B
  exact Zaw 14 ue S U G I m s C D R M un f;exact Zbn 8 S U G C I m s W D R M un f
  obtain ⟨YA,M⟩:=ugT (mix) G (by decide);exact Zbn 13 rb C h.pay.floor av D M G m O E s A B;obtain ⟨YA,M,YG⟩|⟨YA,M,YG⟩|⟨YA,M⟩:=uqo (mix) G (by decide);exact ZcJ 25 kz R G YH uk uv s C P YG D f;obtain S|S:=ubS h.q.hp (by decide) (3);exact Zai 3 B G YH s S;exact ZcJ 26 uk G R kz uv s S C P YG D f;obtain S|S:=ubS h.q.hp (by decide) (7);exact Zai 6 B YA YH s S;obtain J|⟨J,V⟩:=h.cash67;obtain N|⟨N,j,g,YE,YK,YJ⟩:=h.vCases;obtain K|K:=ubV hb0 (by decide) (-3);exact ZcJ 21 C P M D K YH h.q.hK f R J W N
  obtain Q|Q:=step53 k (0);exact ZcJ 20 C P M D S K h.so f B R J h.b0 Q;exact ZcJ 13 M YA C P D R J S W Q f N;obtain K|⟨K,x⟩:=h.neg hz;exact ZcJ 19 C P M D d YA YJ K s kz f N;exact ZcJ 18 C P M D d YA x kz YJ s N f;obtain N|⟨N,j,g⟩:=h.fix;exact yk 6 J N;exact Zbn 7 V g av M YA uk C D P S W f j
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
  obtain ⟨A,N⟩|⟨A,N⟩|⟨A,N,f⟩|⟨A,N,f⟩|⟨A,N⟩:=cost
  obtain ⟨K,F⟩|⟨K,F,M⟩:=ulh (ucN mix hp) A (by decide);obtain I|I:=hf;exact Zny 3 F U V O C E J s P I W D Q B;exact ZtP 27 A F U I O C E J D S n V Q B o;obtain I|I:=hf;exact Zny 11 A U O E C R M P h.q.hv.2 V I D B Q;exact Zpw 20 A U I O C E J M S n j m D V Q B
  obtain ⟨K,F,M⟩:=uet (ucN mix hp) A (by decide);obtain I|I:=hf;exact ZkC 24 A U O E C R M P h.q.hv.2 V I D B Q;exact Zpw 9 A U I O C E J M S n j m D V Q B;obtain ⟨K,F,M⟩|⟨K,F⟩:=umh (ucN mix hp) A (by decide);exact ZkC 25 K U O C R F M V P W gr her B D;exact ZiX 6 O h.pay.floor S F E R K gr hw her P W D B
  obtain ⟨K,F⟩:=uqh (ucN mix hp) A (by decide);exact ZiX 7 O h.pay.floor S F E R A gr hw her P W D B
  obtain ⟨K,F⟩:=uqi (ucN mix hp) A (by decide);exact ZiX 8 O h.pay.floor S F E R A gr hw her P W D B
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain F|F:=h.step j
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 F;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain N|N:=nu;exact ZjZ 17 N J hs C A D hL wx3 g I O wx0 l m E j B;exact ZtP 16 C J hs A D hL wx3 O d un N E wx0 B j;obtain N|N:=nu;exact ZjZ 18 N J hs C A D wx1 wx7 g I O wx0 l m E j B
  exact ZtP 17 C J hs A D wx1 wx7 O d un N E wx0 B j;obtain N|N:=nu;exact ZjZ 19 N J hs C A D wx1 wx7 g I O wx0 l m E j B;obtain V|V:=ubS h.q.hp (by decide) (7);obtain Q|⟨Q,f⟩:=h.cash67;exact ZtP 19 C J hs A wx1 wx7 O n Q S N wx0 V B j;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);obtain K|K:=step53 b (0);exact ZtP 21 C J hs A wx1 wx7 Q O d ie N V wx0 B j;exact Zpw 10 hk f J C N h.bi A g wx1 wx7 I um wx0 K B j;obtain K|K:=step53 b (0);obtain P|P:=step53 a (6)
  exact ZtP 20 C J hs A wx1 wx7 Q d S O N V wx0 B j;exact Zpw 19 C f A J hs N V wx1 wx7 P I O wx0 um B j;exact ZjZ 16 hk f J C N h.bi A U m wx1 wx7 I wx0 K um B j;obtain Q|⟨Q,f,YL,YK,YJ,YE⟩:=h.vCases;exact Zny 6 C J hs A n wx1 wx7 O V B F E um Q;exact Zny 5 C J hs A D wx1 wx7 O V B F S YE E;obtain N|N:=nu;exact Zpw 15 C A D lmu wx5 N J O hs F g rv ue un E B;obtain V|⟨V,YM⟩:=uca nuq;exact ZtP 18 C J hs A D wx0 wx5 O d un N E V F B;obtain Q|⟨Q,f⟩:=h.cash67;obtain U|⟨U,s,YD,YC,YI,YB⟩:=h.vCases
  obtain K|K:=step53 e (0);obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zny 8 C A wx5 hs wx0 uk n Q h.q.hr F ie E K;exact Zpw 14 C J hs A wx0 wx5 O h.limit n P m F Q ie E K;obtain P|P:=step53 k (0);obtain W|W:=step53 i (0);exact Zap 20 I J O hk re K P W;obtain o|o:=step53 k (-1);exact Zap 17 I J hk re ie S O o;exact Zny 9 C A wx5 wx0 hk n Q re B F o S W;exact Zny 10 C A wx5 wx0 hk n Q re B F P E U;obtain K|K:=ubS h.q.hp (by decide) (0);exact gk 12 B K rv U
  obtain P|P:=step53 k (2);exact Zad 18 E ie K hk U YC P;exact Zny 7 C A wx5 D wx0 hk K B F YB P S E;obtain U|⟨U,s,YD⟩:=h.fix;exact yk 6 Q U;obtain K|⟨K,YH,YA,YG,YF⟩:=h.uCases;obtain P|P:=ubS h.modT (by decide) (0);exact Zac 2 Q P K;obtain W|W:=step53 k (0);exact Zny 4 ue J hk re C A wx5 wx0 P I O F K W;exact Zpw 18 C f A wx5 l m wx0 hk ue K B F s W E;exact ZtP 25 C f A wx5 wx0 YA hk ur uk E F B s K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-64+2*U67<=yW:=Zaf 18 y2 ur67;obtain x|x:=nu;exact ZjZ 20 x J hs cm w71 lmu hL A D g I O l m E F B;exact ZtP 26 rv J hs n lmu w71 x d ue cm A O F E B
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,x⟩|⟨E,x⟩|⟨E,x⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY E;simp only[Main,ubq,psiSpec] at extra;obtain ⟨F,f,YH,Ym⟩|⟨F,f,YH⟩|⟨F,f,YH⟩|⟨F,f⟩|⟨F,f,YH,Ym⟩|⟨F,f,YH⟩|⟨F,f,YH,_⟩|⟨F,f⟩:=one
  obtain ⟨o,U,g,YM⟩:=wcn (extra) F (by decide);exact Zaa 6 D YG F A s C hw S hg
  obtain ⟨o,U,g⟩:=wco (extra) F (by decide);exact Zaa 13 D YG F A s C hw S hg
  obtain ⟨o,U,g⟩:=uqj (extra) F (by decide);exact ZtP 9 s hw la F A ut av K I f g D hg B S
  obtain ⟨o,U⟩:=uqk (extra) F (by decide);obtain N|N:=ubS h.q.hp (by decide) (14);obtain M|⟨M,V,YE,YB,YI,YQ⟩:=h.vCases;obtain P|P:=step53 i (0);exact Zqm 23 F av la A K I U J R D h.bi N hg B S;obtain j|j:=ubS h.q.hp (by decide) (13);exact Zah 13 B F s S A j C YG D hg;obtain n|⟨n,Yo⟩:=h.cash67;obtain ⟨YD,YP⟩|YD|⟨YD,YP,YO,YV⟩|⟨YD,YP,YO,YV⟩:=h.ueM high;exact yk 8 n YD;exact ZtP 22 K I U J F ut n A j ie YD C E P;exact Zay 9 B F s S A N C YP D hg;exact Zay 11 B F N s YO A S D hg
  obtain YD|⟨YD,YP,YO,YV,Ys⟩:=h.uCases;obtain YS|YS:=ubS h.modT (by decide) (0);exact Zac 2 n YS YD;obtain YN|YN:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpw 16 K I U J F YS A YN ay j ie YD C E P;exact ZaH 14 B F s S A N C YN ya D hg;exact Zay 10 B F s S A N C YO D hg;exact Zai 22 B F YB A N V hg;obtain M|⟨M,V,YE,YB,YI,YQ⟩:=h.vCases;exact ZkC 26 F s K J I ut U S N B E Q um M;exact ZtP 23 K I U J R F A N ie V YQ C E Q
  obtain ⟨o,U,g,YM⟩:=uql (extra) F (by decide);obtain N|N:=ubS h.q.hp (by decide) (12);exact ZtP 24 K I YM R f la F A av un D N S B hg;exact ZtP 10 s ut av la F A K I f YM N Q hg B S
  obtain ⟨o,U,g⟩:=uqm (extra) F (by decide);obtain N|⟨N,W,YF,YC,YK,YT⟩:=h.vCases;obtain M|⟨M,V⟩:=h.cash67;obtain P|P:=ubS h.q.hp (by decide) (11);obtain j|j:=step53 e (0);exact Zam 17 D F s ie S A YG hg P j;obtain n|n:=ubS h.q.hp (by decide) (10);exact Zah 22 B F s S A n C YG D hg;exact ZkC 27 F s K J I g S n B ut E M Q N;exact Zny 0 F s K J I g S P B ut E M Q N;obtain P|P:=ubS h.q.hp (by decide) (11);obtain j|j:=ubS h.q.hp (by decide) (10);exact Zah 22 B F s S A j C YG D hg
  obtain n|⟨n,Yo,Yn,Yd,Yx⟩:=h.uCases;exact Zny 1 F s K J I g M S j B E Q N n;exact Zay 16 B F s S A P C Yn D hg;exact Zqm 24 F V A s K I J g D P B S Q um E;obtain M|M:=ubS h.q.hp (by decide) (11);exact Zal 1 B F YC A M W hg;exact ZtP 15 K h.pay.floor g J R F A M ie C YT W Q E
  obtain ⟨o,U,g,_⟩:=uiO (extra) F (by decide);obtain N|⟨N,W,YF,YC,YK,YT⟩:=h.vCases;obtain M|⟨M,V⟩:=h.cash67;obtain ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩:=h.ubv high;exact yk 8 M P;obtain j|j:=step53 p (53);exact ZtP 14 m d YA F A K f g ut M j C D E;obtain n|n:=ubS h.q.hp (by decide) (10);exact Zpw 17 K g j F f YA A hg n B ut M N yn ya;exact ZtP 13 m YA d F A n K f g Q ut M E N;exact Zpw 21 d F A lm yn ya K g f m ut M E B N;exact ZiX 0 m d F A lm K f g ut M ie C D E
  exact ZiX 0 m d F A lm K f g ut M ie C D E;exact Zpw 13 h.pay.floor V F lm A I K f g av yn ya B E N;obtain ⟨M,V⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB,YI⟩|⟨M,V,YE,YB,YI⟩:=h.ubv high;exact yk 8 YK M;exact ZtP 2 A YB F O K C g R f W YT B E N;exact Zag 9 B YE O Q W N;exact Zad 0 ie O V W N;exact Zad 0 ie O V W N
  obtain ⟨o,U⟩:=ued (extra) F (by decide);obtain ⟨N,W⟩|N:=se E F;simp only at W;obtain M|⟨M,V,YE,YB,YI,YQ⟩:=h.vCases;obtain ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩:=h.ubv high;obtain j|⟨j,YJ⟩:=h.cash67;exact yk 6 P j;exact ZiX 10 O YJ h.pay.floor av F A lm K J U C M B E;exact ZtP 3 A d F YA O K U J C ut P B D E;exact Zpw 22 d F A lm yn ya K U J m ut P E B M;exact ZiX 1 m d F A lm K J U ut P ie C D E;exact ZiX 1 m d F A lm K J U ut P ie C D E
  obtain ⟨P,m⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d⟩|⟨P,m,YA,d,YL⟩|⟨P,m,YA,d,YL⟩:=h.ubv high;exact yk 8 YI P;exact ZtP 4 A d F O K C U J R V YQ B E M;exact Zag 9 B YA O Q V M;exact Zad 0 ie O m V M;exact Zad 0 ie O m V M;obtain ⟨M,V⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB⟩|⟨M,V,YE,YB,YI⟩|⟨M,V,YE,YB,YI⟩:=h.ubv high;exact ZiX 9 O V h.pay.floor av N A lm K J U C D B E;exact ZtP 5 A YB N YE O K U J C ut M B D E;exact ZiX 11 O YB A N high.w5 K U J ie uv ut M B E;exact ZiX 3 V YB N A lm K J U ut M ie B D E;exact ZiX 2 V YB N A lm K J U ut M ie C D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YR⟩|l:=hb2 E;exact ZtP 11 s l la A ut av x J I y2 D Q B S E;exact ZtP 8 s l la A ut av x I y2 YR D Q B S E;obtain o|⟨o,U,g,YM,Yj,YU⟩:=h.vCases;obtain ⟨N,W⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC,YK⟩|⟨N,W,YF,YC,YK⟩:=h.ubv high;obtain M|⟨M,V⟩:=h.cash67;exact yk 6 N M;exact Zpw 11 x V I J y2 av l A lm yn ya B Q E o;obtain M|M:=ubS h.q.hp (by decide) (20);exact Zal 21 B lm M C D YG E;obtain P|P:=step53 i (0)
  exact Zpw 12 lm YC l YF A x J y2 ut yn ya N o P E;exact ZtP 0 A l W x I y2 J ut N M B C E P;obtain M|M:=ubS h.q.hp (by decide) (20);exact Zaj 23 B C W lm M YG E;obtain P|P:=step53 i (0);obtain ⟨j,YJ⟩|j|⟨j,YJ,Yf,YW⟩|⟨j,YJ,Yf,YW⟩:=h.ueM high;exact yk 8 N j;obtain n|n:=ubS h.q.hp (by decide) (21);obtain YD|YD:=step53 k (45);exact Zae 5 A O n W lm l E P YD;exact ZiX 5 YC A lm M x y2 J ut N h.bi S E YD B o;exact ZaC 13 Q W YF A n E o j;exact ZtP 1 A YW l Yf x J y2 W ut N o P YJ E
  obtain n|n:=ubS h.q.hp (by decide) (21);exact Zab 15 B lm n P YJ E;exact Zny 2 x I J y2 l high.w5 n B ut N h.bi S E o;exact gk 8 B W o P;exact ZiX 4 W YC l A lm x J y2 ut N ie C D E;exact ZiX 4 W YC l A lm x J y2 ut N ie C D E;obtain ⟨N,W⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC⟩|⟨N,W,YF,YC,YK⟩|⟨N,W,YF,YC,YK⟩:=h.ubv high;exact yk 8 Yj N;obtain M|M:=ubS h.q.hp (by decide) (21);exact Zch 4 B C O A U M E o;exact ZtP 6 x YC y2 J R l A M ie C YU U Q E;exact Zag 9 B YF O Q U o;exact Zad 0 ie O W U o;exact Zad 0 ie O W U o
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;obtain l|⟨l,YR,Yg⟩|l:=hb3 E;exact ZtP 12 s l la A ut av cm J I y2 D Q B S E;obtain o|⟨o,U,g,YM,Yj,YU⟩:=h.vCases;exact Zqm 25 l la A lm ut av D cm I y2 YR Q S E B;exact Zqm 26 A l O cm I R y2 YR U E Q o YU B;exact ZtP 7 h.pay.floor lm ut l av A O C I cm J y2 B E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact Zqm 27 A la O lm av ut R x I J E y2 S Q B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zKV (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=T0 32 z d+C*z.mix):zXT z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,qb0⟩
 dsimp only [zXT,holds,coords,zVK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xTF (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=T0 256 z d+C*z.mix):jnn z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qcy:Rules53 .p 64 ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩:=by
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
  obtain ⟨D,F,V,g⟩|⟨D,F,V,g,x⟩|⟨D,F⟩|⟨D,F,V⟩|⟨D,F⟩|⟨D,F,V⟩|⟨D,F,V⟩|⟨D,F⟩:=cost
  obtain W|⟨W,n,d,l,YI,YH⟩:=h.vCases;obtain m|m:=ubS h.q.hp (by decide) (0);obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩:=h.ucJ;exact Ztl 21 YB s D Q re F K V J g A M B E;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztl 24 h.q.hK M o D Q re F K V J g W A E;exact ZbD 11 P M N ya o D Q re F K V J g W A E;exact Zab 21 R f m D U;exact Zab 21 R f m D U;exact Zab 21 R f m D U;exact Zab 21 R f m D U;exact Zab 21 R f m D U;exact Ztl 19 h.so uk o D Q m F K V J g W A E
  obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztl 22 F K V J g A S D s un ez kz E W;exact Zac 3 ya m n;obtain ⟨W,n⟩|⟨W,n⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩|⟨W,n,d,l⟩:=h.ucJ;exact Ztl 20 YB D Q s ue F K un V J x A W E;obtain m|m:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ztl 23 kz D Q s F K V J x A o E B un;exact ZbD 10 P m ya D Q s F K V J x A o E B un;exact ZiC 26 W d o n D Q F K V J ez x A R E;exact ZiC 26 W d o n D Q F K V J ez x A R E
  exact ZiC 26 W d o n D Q F K V J ez x A R E;exact ZiC 27 W d o l n D Q F V J x A E R B;exact ZiC 14 D W o l n d Q F V J x A ez E B;obtain W|⟨W,n⟩|W:=h.noGPay;exact ZiC 25 um az o W D Q G I K J F A ez C B;exact ZbD 7 n h.pay.floor s D Q O G I J F A yn ya ez C B;obtain m|⟨m,YA,YG,YF,YD,YE⟩:=h.vCases;obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩:=h.ucJ;exact ZiC 17 U W av s G I D Q O J F A C h.q.hv.2 B;exact ZiC 16 D W U G I J F A o P ue ez R un m
  exact Zbo 2 M o G j J P D Q E I O F A C B;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 U N;exact Zbo 1 M o G N J P D Q E I O F A C B;exact Zbo 0 M o G YC J P D Q E I F A C B O;exact Zbo 7 M j N o G I D Q C J F A E B O;exact Zbo 3 M o N G J P D Q E I F A C B O;exact Zbo 4 M o N G J P D Q E I F A C O B;exact ZbD 9 yn ya j J D f Q ue re G o un I F A B;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 U N;exact Zbo 1 M o G N J P D Q E I O F A C B
  exact Zbo 0 M o G YC J P D Q E I F A C B O;exact Zbo 5 M j N o G I J D Q E F A C O B;exact Zbo 3 M o N G J P D Q E I F A C B O;exact Zbo 4 M o N G J P D Q E I F A C O B;obtain N|N|N|⟨N,YC⟩|N|N|N:=h.zero67;exact yk 8 M N;exact gk 0 U N;exact Zbo 1 M o G N J P D Q E I O F A C B;exact Zbo 0 M o G YC J P D Q E I F A C B O;exact Zbo 6 M j N o G J D Q E I F A C O B;exact Zbo 3 M o N G J P D Q E I F A C B O;exact Zbo 4 M o N G J P D Q E I F A C O B
  obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩|⟨M,U,f,j⟩:=h.ucJ;exact yk 8 YD M;exact ZiC 15 D W U G I J F A S E s C YA m un;exact ZiC 21 G j I J F A S D f s C E YA m un;exact ZiC 22 G j I J F A S D f s C YA E un m;exact ZiC 19 G j I J F A S D f s C E m YA un;exact ZiC 18 G j I D f J F A S s C YA E un m;exact ZiC 20 G j I J F A S D f s C E YA un m;exact ZiC 24 rb h.pay.floor az o s D Q G I J V A ez C B;obtain W|⟨W,n⟩|W:=h.noGPay;exact Zaq 8 C D W az h.so hz.hw h.b0 h.q.hv.2 B
  exact ZbD 8 n h.pay.floor s D Q O G I J F A yn ya ez C B;exact ZiC 23 W G I J D Q s av o F A S ez C B;exact Ztl 25 uk o G K F J D YB kz ez V A E R;exact Ztl 26 uk o G I K J D YB kz ez V A E R;exact Ztl 27 uk o G I K J F D YB kz ez A E R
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
  obtain ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩:=ucN cost hp
  obtain D|D:=hf;exact Zse 13 O I C A h.so m Q B N P K S D F M;exact Zpj 14 E A h.so D O C I R N F h.q.hv.1 S B U V f M;obtain D|D:=hf;exact Zse 12 W A h.so Q O I P K C J N S D F M;exact Zpj 15 A h.so D O C I J R N F h.q.hv.1 S B U V f M;obtain D|D:=hf;exact Zse 11 W E h.so Q A I P K C J N S D F M;exact ZrG 14 E ef D R P A I C J N S B F M f j;exact ZjO 6 O I h.pay.floor R h.bi Q B A N E gr hw her P K F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,N,Q⟩|⟨D,J,N,Q⟩|⟨D,J,N⟩:=eqn;obtain E|E:=nu;exact ZfU 15 hs O E hL A hX J I P f D C R B V U F S;exact ZjO 2 n W hL O hs m d A hX J I P E C D S;obtain E|E:=nu;exact ZfU 16 hs O E J A N Q I P f D C R B V U F S;exact ZjO 3 n W J O hs m d A N Q I P E C D S;obtain E|E:=nu;exact ZfU 17 hs O E J A N Q I P f D C R B V U F S;exact ZjO 4 n W J O hs m d A N Q I P E C D S;obtain E|E:=nu
  exact ZfU 14 O lmu xmu E h.q.hs f hs rv P V U A K N I B F C;obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zse 14 h.q.hs s o hs rv D A J h.bi N I B K F C;exact Zpj 13 o W O hs m rv D A J N I P h.limit j U K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZfU 18 hs O D xmu y lmu hL A P f x C R B V U F K;exact ZrG 22 O lmu xmu y hs D rv A P s W B x K F C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,YB⟩|⟨K,YB⟩|⟨K,YB⟩:=h.bucket hg
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,F,R,d⟩|⟨E,F,R⟩|⟨E,F,R⟩|⟨E,F⟩|⟨E,F,R,d⟩|⟨E,F,R⟩|⟨E,F,R,_⟩|⟨E,F⟩:=one;exact Zaa 7 J h.q.ha E A n YH hw f hg;exact Zaa 14 J h.q.ha E A n YH hw f hg;exact Zpj 3 A ie n E hw F I C R B av M f yn ya hg J;obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain Q|⟨Q,j,YD,l,YG,YF⟩:=h.vCases;obtain P|P:=ubS h.q.hp (by decide) (28);exact ZjO 0 av s O I C F B n E A P YC J f h.q.ha hg;exact ZrG 23 av E A n s O I C F B f K N Q P D
  exact ZrG 15 E n A O C I F B f M hg ie Q j YF N;exact Zpj 7 av E s n A O I C J F B D N f W ya hg;obtain W|W:=ubS h.q.hp (by decide) (25);exact Zpj 12 la n E A W F C R d B M av J f yn ya hg;obtain Q|⟨Q,j,YD,l,YG,YF⟩:=h.vCases;obtain ⟨P,V⟩|P|⟨P,V,x,m⟩|⟨P,V,x,m⟩:=h.ueM high;exact ZrG 16 E av A n F C R K d B f Q P W D N;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZjO 1 av s F U C R d B E A P W D N K Q;exact Zac 4 ya o P;obtain o|o:=ubS h.q.hp (by decide) (26)
  obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay g V;exact Zpj 0 E P s n A o F C R d B N J f g ya hg;exact Zse 10 E P n s F C R d B f K Q o D N;exact ZrG 19 A P s h.pay.floor x E n F R d B YH f YC J hg;exact ZjO 7 F C R U d B E M YF A W ie Q j K N;obtain W|⟨W,YE,YN,YL,YM,YJ⟩:=h.vCases;obtain Q|Q:=ubS h.q.hp (by decide) (22);obtain P|P:=step53 i (0);exact Zpj 10 av E s la A Q O C F R B yn ya J f P hg;exact Zpj 8 av E s A la O C F yn ya R B hg ie J f P
  obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpj 11 av s O U C F R B E A P ay Q D N K W;exact Zpj 9 av E s n A O C F J R B D N f P ya hg;obtain Q|Q:=ubS h.q.hp (by decide) (22);exact Zal 2 YC E YL A Q YE hg;exact ZjO 5 O C F U R B E M YJ A Q ie W YE K N;obtain W|⟨W,YE,YN,YL,YM,YJ⟩:=h.vCases;obtain ⟨Q,j⟩|⟨Q,j,YD,l⟩|⟨Q,j,YD,l⟩|⟨Q,j,YD,l,YG⟩|⟨Q,j,YD,l,YG⟩:=h.ubv high;exact ZjO 8 S j h.pay.floor av E A lm F I U R B ie W D K;obtain P|P:=ubS h.q.hp (by decide) (21)
  exact Zpj 6 lm Q s l U E S A P yn ya F I R B K J;exact ZrG 20 A Q s l E j F I U R B P D N K W;exact Zpj 18 Q s F l I E A lm yn ya U R B j N K W;exact ZjO 12 Q j s l E A lm F I U R B ie W D K;exact ZjO 12 Q j s l E A lm F I U R B ie W D K;exact ZrG 17 A h.pay.floor E S F I U R B M YE ie N YJ K W;obtain ⟨W,YE⟩|W:=se K E;simp only at YE;obtain Q|⟨Q,j,YD,l,YG,YF⟩:=h.vCases;obtain ⟨P,V⟩|⟨P,V,x,m⟩|⟨P,V,x,m⟩|⟨P,V,x,m,YI⟩|⟨P,V,x,m,YI⟩:=h.ubv high;exact ZjO 9 S V h.pay.floor av E A lm O I U F B ie Q D K
  obtain o|o:=ubS h.q.hp (by decide) (21);obtain g|g:=step53 i (0);exact Zpj 5 A P s m E x o O I U F B J hg yn ya g;exact Zpj 4 A P s m E V O I U F B YC yn ya K YH g;exact ZrG 21 A P s m E V O I U F B o D N K Q;obtain o|o:=ubS h.q.hp (by decide) (21);obtain g|g:=step53 e (0);exact Zap 0 N lm x S V hg o g;exact ZjO 11 P s m U E A lm V O h.q.ha I F B g K Q;exact ZjO 10 P s O m I U F B A E high.w5 o V N K Q;exact ZjO 13 P V s m E A lm O I U F B ie Q D K;exact ZjO 13 P V s m E A lm O I U F B ie Q D K
  obtain ⟨P,V⟩|⟨P,V,x,m⟩|⟨P,V,x,m⟩|⟨P,V,x,m,YI⟩|⟨P,V,x,m,YI⟩:=h.ubv high;exact yk 8 YG P;exact ZrG 18 A m E S O I U F B M j ie YF N K Q;exact Zag 9 YC x S N j Q;exact Zad 0 ie S V j Q;exact Zad 0 ie S V j Q;exact ZrG 25 av lm s h.pay.floor W A S O I U F B ie D J K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YK⟩|YA:=hb2 K;exact Zpj 16 YA n A O C I y av YB N J f M yn ya D K;exact Zpj 1 YA n A YK C I y av YB N J f M yn ya D K;exact ZrG 26 av lm s h.pay.floor YA A S O I U y ie YB D J K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YK,YO⟩|YA:=hb3 K;exact Zpj 17 YA n A O C I y av cm N J f M yn ya D K;exact ZrG 24 av YA S A lm YK C U y YO s M cm D N K;exact ZrG 27 av lm s h.pay.floor YA A S O I U y cm ie D J K
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zpj 2 A n S av yn ya O I C cm y YB f M D N J
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qAs (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):qOY z:=by
 have h:=pay ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩ ⟨by decide,by decide,by decide,qcy⟩
 dsimp only [qOY,holds,coords,qGs,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qzb (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):xf2 z:=le_refl (0:ℚ)
end uga.Frame
section
namespace ube.ubf
theorem qfX:uAos .skip 64 ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ 0 1263574:=by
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
  obtain ⟨A,O,YC,YB⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩|⟨A,O⟩:=cost
  ·have S:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain ⟨D,M⟩|⟨D,M⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩:=h.ucJ
   ·exact Zem 2 d C S A P j ue F g O D N J B
   ·obtain K|K:=ubS h.q.hp (by decide) (0)
    ·exact Zem 5 h.q.hs C S A P j re F O f D N B J
    ·exact Zem 3 d C S A P K F uv f D O N B J
   ·exact ZbX 1 C A S M R P F O W f D I N B J
   ·exact ZbX 1 C A S M R P F O W f D I N B J
   ·exact ZbX 1 C A S M R P F O W f D I N B J
   ·exact ZbX 2 C R S Q M A P N W I O f D B G
   ·exact Zkw 26 o C R S Q M A P N W O f D B G
  ·have S:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain ⟨D,M⟩|⟨D,M⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩|⟨D,M,R,Q⟩:=h.ucJ
   ·exact Zkw 24 W M h.pay.floor av j N A P hz.hw E S h.q.hr C G B
   ·exact Zkw 23 A rb M s j S E N W U C uv f D B
   ·exact ZbX 12 Q s A P h.q.hr E S C f D d N U B G
   ·exact ZbX 13 Q N A P s W E S j I C f B G g
   ·exact ZbX 10 Q E A R P h.q.hr W S C f D N U B G
   ·obtain K|⟨K,V⟩|K:=h.noGPay
    ·exact ZbX 9 Q K A hz.hw F S E C f D N B W U G
    ·exact yk 8 D K
    ·exact ZbX 8 K Q A P s j W E S C f N g B J
   ·exact ZbX 11 Q E A P s j W I S C f N g B J
  ·have S:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|⟨D,M⟩|D:=h.noGPay
   ·exact Zae 12 d A D l o hz.hw x U G
   ·exact Zkw 25 W M h.pay.floor av j N A P hz.hw E S h.q.hr C G B
   ·exact Zkw 27 U P D N l A hz.hw W j re f S E C B
  ·have S:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZbX 0 P rb h.pay.floor l A hz.hw j W U N S E C um B
  ·have S:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain D|D:=ubS h.q.hp (by decide) (7)
   ·exact Zai 2 G A YA W D
   ·obtain ⟨K,V⟩|⟨K,V⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩|⟨K,V,m,n⟩:=h.ucJ
    ·exact ZbX 3 A V av o uk W D x F K E S C B J
    ·exact Zem 4 A o kz W D F S E C f K B N x
    ·exact ZbX 4 A m V o x F S E C f K B W I J
    ·exact ZbX 7 A n m V o x S E C f K W B I J
    ·exact ZbX 4 A m V o x F S E C f K B W I J
    ·exact ZbX 5 A n m V o E x S C f K W J B I
    ·exact ZbX 6 A n m V o W G S E C x f K B I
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
  have I:-128<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨B,C⟩|⟨B,C⟩|⟨B,C,N⟩|⟨B,C,N⟩|⟨B,C⟩:=cost
  exact ZpW 9 B h.so h.b0 P her K J O A M F I E h.cz D;exact ZpW 5 B h.so h.b0 P her K J O A M F I E h.cz D;exact ZpW 10 ef h.so h.bi P her K J O A E M F I h.cz D;exact ZiP 26 h.pay.floor B hw her K Q E M F I h.cz A h.bi J h.q.hv.2 D;exact ZiP 27 h.pay.floor B hw her K Q E M F I h.cz A h.bi J h.q.hv.2 D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 J;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨E,N⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U,o⟩,O⟩|⟨⟨E,N,U⟩,O⟩:=wms eqn lo eqn3 ud (by decide);obtain I|I:=nu;exact Zli 17 I hk P B O Q hL E j d R A C F V W S K;exact ZiP 18 hk P R B m f O I F Q hL A C E K S;obtain I|I:=nu;exact Zli 18 I hk P B O Q E N j d R A C F V W S K;exact ZiP 19 hk P R B m f O I F Q N A C E K S;obtain I|I:=nu;exact Zli 19 I hk P B O Q E N j d R A C F V W S K;exact ZiP 20 hk P R B m f O I F Q N A C E K S
  exact ZpW 8 g hk P s n l rv R B O Q E J K F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have O:=rest3 (by omega);norm_num[urn,urj] at O;obtain E|E:=nu;exact Zli 16 P h.bi B lmu E hs j V W O Q A n C F f x J;exact ZiP 21 hk P R B lmu E rv n s A O Q C F x J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,W⟩|⟨I,W⟩|⟨I,W⟩:=h.bucket d
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm I
   simp only[Main,urn,urj] at jm
   obtain ⟨B,K,m,YC⟩|⟨B,K,m⟩|⟨B,K,m⟩|⟨B,K⟩|⟨B,K,m,YC⟩|⟨B,K,m⟩|⟨B,K,m,_⟩|⟨B,K⟩:=one
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    exact Zaa 7 F h.q.ha B A h.so M hw U d
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    exact Zaa 14 F h.q.ha B A h.so M hw U d
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    exact Zti 0 h.so hw la B A n f E Q C F N K J U d
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    exact ZiP 16 B la A n f D S E R C Q F N J U d
   ·have Q:-64<=yJ:=by clear*-jm B;omega
    obtain O|O:=ubS h.q.hp (by decide) (25)
    ·exact Zti 2 E la B A n f D K Q O C F N J U d
    ·exact ZpW 6 B h.so U E f uv O ie M Q N K I J S
   ·have Q:64<=yJ:=by clear*-jm B;omega
    obtain O|O:=ubS h.q.hp (by decide) (22)
    ·obtain o|⟨o,YB⟩:=h.cash67
     ·exact Zqw 26 B la A F S E R C yn ya Q N f o J U d
     ·obtain YA|YA:=ubS h.modT (by decide) (0)
      ·exact Zue 1 C B h.so U A O M n d YA o F
      ·exact Zqw 25 B A la YA n yn ya E S Q R C F N d J U
    ·exact ZpW 7 B h.so U E O ie uv f D Q R N I J S
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    obtain ⟨O,V⟩|⟨O,V,g,j⟩|⟨O,V,g,j⟩|⟨O,V,g,j,YE⟩|⟨O,V,g,j,YE⟩:=h.ubv high
    ·exact Zti 8 P V h.pay.floor B A l n uv ie s M Q N K J I
    ·obtain o|⟨o,YB,YI,YH,YG,YD⟩:=h.vCases
     ·exact Zti 1 V g j B A P s Q N K f O C J F I
     ·exact ZiP 24 A j B P s M Q N K D C YB J YD I o
    ·exact Zti 9 P j A B high.w5 Q N s f M uv un K C J I
    ·exact Zti 4 V j B A l Q N K s ie M f O F J I
    ·exact Zti 5 V j B A l Q N K s ie C f O F J I
   ·have Q:-128<=yJ:=by clear*-jm B;omega
    obtain ⟨O,V⟩|O:=se I B
    ·simp only at V
     exact Zti 6 P h.pay.floor s B A l n M f Q R C N D J I
    ·exact Zti 7 P h.pay.floor s O A l n M f Q R C N D J I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   obtain x|⟨x,YF⟩|x:=hb2 I
   ·exact Zti 3 x la A n f D S E R C Q F N U W I
   ·exact ZiP 17 x la A n f D S E C Q YF F N U W I
   ·exact ZiP 25 h.pay.floor n x P A l s f D E R Q N W I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZiP 22 A la P l n E f D Q R N C U S cm I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have Q:=jr (by omega)
   norm_num[urn,urj] at Q
   exact ZiP 23 A la P l n cm E f D Q R N C U S W
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qaV (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E -> 0<=T0 64 z d+C*z.mix+E*J):jps z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,qfX⟩
 dsimp only [jps,holds,coords,xAp,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (1263574:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem qbM:weh .f 512 ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ 3798034471:=by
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
  obtain ⟨E,I,o,n⟩|⟨E,I⟩|⟨tn71,I⟩:=cost
  obtain D|⟨D,m,YC,YB,YA,l⟩:=h.vCases;obtain ⟨J,C⟩|⟨J,C⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩:=h.ucJ;exact Ziq 20 h.q.hs P x E N I B G A D J;obtain W|W:=ubS h.q.hp (by decide) (0);exact Ziq 19 h.q.hK E N d I B G A Q D P;exact Ziq 13 E R I B W M G A Q P D;exact ZaX 21 E C F N I B M G A Q D P;exact ZaX 21 E C F N I B M G A Q D P;exact ZaX 21 E C F N I B M G A Q D P;exact ZaX 21 E C F N I B M G A Q D P;exact ZaX 21 E C F N I B M G A Q D P;exact Ziq 17 I B E U P G h.pay.pole.1 S f D A
  obtain D|⟨D,m⟩|D:=h.noGPay;exact Zaq 6 s E D g R hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Ziq 16 s h.q.hr E N U K B P G A D;exact Ziq 15 s h.q.hr E N U K B P G A h.pay.pole.1
  have tf:4*(k-r+w)<= -512:=(by omega);obtain D|D:=ubS h.q.hp (by decide) (63);exact Zad 27 h.q.hv.1 tf j S D;obtain ⟨J,C⟩|⟨J,C⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩|⟨J,C,F,O⟩:=h.ucJ;exact Ziq 18 tf R V f S D K B G A J;exact Ziq 14 R tf D S f K B G A Q P;exact ZaX 22 tf F C R S V K B G Q A P;exact ZaX 22 tf F C R S V K B G Q A P;exact ZaX 22 tf F C R S V K B G Q A P;exact ZaX 22 tf F C R S V K B G Q A P;exact ZaX 22 tf F C R S V K B G Q A P
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 J D hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,I,O,F,C,V,P,N,Q,K,M,U,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,B⟩|⟨A,B⟩:=cost
  exact ZmH 10 A h.so sB h.q.hL h.b0 E gr F C her D h.q.he.2 h.q.hi;exact ZmH 9 h.q.hL E ef h.bi gr h.pay.pole.1 sB hw her D h.q.hi C I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step O
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,K⟩|⟨D,K,Q,V⟩|⟨D,K,Q,V⟩|⟨D,K,Q⟩:=eqn;obtain E|E:=nu;exact Zjq 5 hs N hk sB E I hL B D A S C F R O;exact Zfp 4 hL I N hk sB hs P U A E D C O F;obtain E|E:=nu;exact Zjq 6 hs N hk sB E I K B D A S C F R O;exact Zfp 5 K I N hk sB hs P U A E D C O F;obtain E|E:=nu;exact Zjq 7 hs N hk sB E I K B D A S C F R O;exact Zfp 6 K I N hk sB hs P U A E D C O F;exact ZmH 8 f hk N rv P D I h.bi B J A F sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact Zjq 8 sB lmu D hk N h.bi W S C B R J A F sn;exact Zos 22 hk N P lmu D W rv J C B A h.bi h.b0 sn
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain K|⟨K,m⟩|⟨K,m⟩|⟨K,m⟩:=h.bucket x
  specialize one K;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,M,W,YC⟩|⟨D,M,W⟩|⟨D,M,W⟩|⟨D,M⟩|⟨D,M,W,YC⟩|⟨D,M,W⟩|⟨D,M,W,_⟩|⟨D,M⟩:=one;exact Zaa 10 h.q.hv.1 h.q.ha D A j N hw h.b0 x;exact Zaa 17 h.q.hv.1 h.q.ha D A j N hw h.b0 x;exact Zos 26 j D sB l la A hw N C M F B h.b0 x;exact Zos 27 j D la sB A l F Q C B N E h.b0 x;exact Zfp 0 j D la sB A l F M C B N E h.b0 x;obtain P|P:=ubS h.q.hp (by decide) (179);obtain I|⟨I,O,S,U,f,g⟩:=h.vCases;exact Zjq 9 P la sB j D A Q F s l yn ya h.b0 x I
  exact Zal 3 C D U A P O x;obtain I|⟨I,O,S,U,f,g⟩:=h.vCases;exact Zos 21 D j sB A l s Q F h.b0 K P YA E I;exact Zfp 3 Q D F R B sB A P ie N O g K E;obtain P|⟨P,o,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨I,O⟩|⟨I,O,S,U⟩|⟨I,O,S,U⟩|⟨I,O,S,U,f⟩|⟨I,O,S,U,f⟩:=h.ubv high;exact Zjq 3 D sB A lm C M F R l yn ya K I E P;obtain V|V:=ubS h.q.hp (by decide) (170);exact Zjq 10 J D R sB S lm V F M s I x yn ya P;exact Zos 23 A D sB O M F s I V YA R K E P;exact Zjq 2 D sB A lm C M F s I R yn ya K E P
  exact Zfp 7 O D sB A lm M F s I R ie YA K P;exact Zfp 7 O D sB A lm M F s I R ie YA K P;obtain ⟨I,O⟩|⟨I,O,S,U⟩|⟨I,O,S,U⟩|⟨I,O,S,U,f⟩|⟨I,O,S,U,f⟩:=h.ubv high;exact yk 8 YF I;exact Zos 24 A D J M o F P YE R C E B K sn;exact Zag 9 C S J E o P;exact Zad 0 ie J O o P;exact Zad 0 ie J O o P;obtain ⟨P,o⟩|P:=se K D;simp only at o;exact ZmH 11 high.w5 D J Q s F N R B C E K sn;obtain I|⟨I,O,S,U,f,g⟩:=h.vCases;exact Zjq 4 Q P sB A lm C s l F R yn ya K E I
  obtain ⟨V,n⟩|⟨V,n,d,YB⟩|⟨V,n,d,YB⟩|⟨V,n,d,YB,YD⟩|⟨V,n,d,YB,YD⟩:=h.ubv high;exact yk 8 f V;exact Zos 25 A P J Q O F I g R C E B K sn;exact Zag 9 C d J E O I;exact Zad 0 ie J n O I;exact Zad 0 ie J n O I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 1 j la A J Q s m K R N B C E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 2 j la A J Q s cm K R N B C E sn
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zfp 8 J j A cm Q m l N un R C E B sn
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xQI (z:wb9) (pay:∀ (d:Line53) (E:ℤ),0<=d.n -> 0<=d.p -> 0<=d.l -> weh .f 512 d E -> 0<=T0 512 z d+E*z.x23):xwF z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) qbM
 dsimp only [xwF,holds,coords,xvE,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zRA:Rules53 .g 32 ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩:=by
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
  obtain ⟨C,B,O,N⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩|⟨C,B⟩:=cost
  obtain I|⟨I,W,YA,l,g,d⟩:=h.vCases;obtain V|V:=ubS h.q.hp (by decide) (0);obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZcX 1 U O J h.so K s N B D A h.q.hr M G I;exact ZbY 22 h.so J C K V F M O N B D A U R I;exact ZcX 2 o C n h.so F R O N D B V E M G I;exact ZbY 23 O R C J m I W N E B D A M G S;obtain I|⟨I,W⟩|I:=h.noGPay;exact ZbY 21 I C M K h.q.ha P R B D Q J h.q.hr A S E;exact ZbY 25 P F R C K J f B Q D I M G S E;exact ZbY 24 P F R C K J h.q.hv.2 B Q D A M G S E
  exact ZbY 26 P F R C K J f B Q D A M G S E;exact ZbY 27 P F R C K J h.q.hv.2 B Q D A M G S E;exact ZcX 0 P F R B Q C x j m f S D A M G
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
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩:=cost
  exact Zol 6 M N I D K B J P h.so gr her O C h.q.hK h.bi F;exact Zol 3 M A N h.so I D K B P gr her O C J h.bi F;exact Zol 5 M A N E h.so I D K P gr her O C J h.bi F;exact Zol 8 M N I D K E J P A gr hw her O C h.bi F;exact Zol 7 M N I D K B J P A gr hw her O C h.bi F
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step U
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,K,P⟩|⟨B,F,K,P⟩|⟨B,F,K⟩:=eqn;obtain D|D:=nu;exact ZsW 13 D hk N R hX F hL I B A V S E j O U C;exact ZsW 9 hk N Q R hX F I S W f hL A D B O C U;obtain D|D:=nu;exact ZsW 14 D hk N R K P F I B A V S E j O U C;exact ZsW 10 hk N Q R K P I S W f F A D B O C U;obtain D|D:=nu;exact ZsW 15 D hk N R K P F I B A V S E j O U C;exact ZsW 11 hk N Q R K P I S W f F A D B O C U;exact Zol 13 s hk n N Q R F K rv S I B J E O C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZsW 16 R xmu y lmu B N hs h.q.hr m V S E j A J O C;exact ZsW 12 hk N Q R xmu y m lmu B o rv S E J A O C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩:=h.bucket g
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,D,M,d⟩|⟨C,D,M⟩|⟨C,D,M⟩|⟨C,D⟩|⟨C,D,M,d⟩|⟨C,D,M⟩|⟨C,D,M,_⟩|⟨C,D⟩:=one;exact Zaa 6 U o C A S h.q.hv.2 hw h.b0 g;exact Zaa 13 U o C A S h.q.hv.2 hw h.b0 g;exact Zot 27 j A n W S C hw K V M F D h.b0 o g U;obtain N|N:=ubS h.q.hp (by decide) (15);exact Zot 20 C S A K V D F Q J j W B O g E un;exact Zol 14 um C n A S K V D F Q N W B I O E;obtain N|N:=ubS h.q.hp (by decide) (12);exact Zot 24 S la C A N M V d D F h.q.hv.2 J j U un g
  exact Zot 25 j C n A S M V d D F N W B I O E;obtain N|N:=ubS h.q.hp (by decide) (11);obtain P|P:=step53 e (0);exact Zam 17 U C S W h.b0 A o g N P;exact Zol 9 E la j C A V D M F Q h.b0 J un N P g;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zot 26 j A C P n S D M Q F N W B I O E;exact Zol 4 uv C n S A D M F Q W B O P V g E;obtain N|⟨N,l,YJ,YI,YH,YE⟩:=h.vCases;obtain ⟨P,f⟩|⟨P,f,YC,YB⟩|⟨P,f,YC,YB⟩|⟨P,f,YC,YB,YD⟩|⟨P,f,YC,YB,YD⟩:=h.ubv high
  exact Zol 15 R j C A s K V M F D O E P I B N;obtain YA|YA:=ubS h.q.hp (by decide) (10);exact Zol 17 P n K V M F D C O R s YA h.q.he.2 g o U;exact Zot 23 A P n C f K V M D F YA B O E I N;exact Zol 16 P n K V M F D C A s o f O E I N;exact Zol 18 P f n C A s K V M D F O W I B N;exact Zol 18 P f n C A s K V M D F O W I B N;exact Zot 22 A C R K V M D F J l YE I O W E N;obtain ⟨N,l⟩|N:=se I C;simp only at l;exact Zol 0 j s n C A R K V l F Q W B O I E;exact Zol 1 j s n N A R K V D F Q W B O I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zol 11 K V y Q S R s m I J j W B un O E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain x|⟨x,YG,YF⟩|x:=hb3 I;exact Zol 12 x S A K V y Q cm J j W B O I E un;exact Zot 21 x S YF V s j W B y YG cm J I O un E;exact Zol 2 j s n x A R K V y Q cm W B O I E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zol 10 K V S R s cm y Q m J j W B un O E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zgJ (z:wb9) (pay:∀ (d:Line53),ub6 .g 32 d -> 0<=T0 32 z d):zIm z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,zRA⟩
 dsimp only [zIm,holds,coords,zLA,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zWf:EvenRules53 512 ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩:=by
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
  obtain G|G|G:=cost
  obtain N|N:=ubS h.q.hp (by decide) (9);obtain F|F:=ubS h.q.hp (by decide) (0);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcj 23 R A D K hz.hw L h.q.hK J C I B;exact Zcj 22 h.bi A L G K E F D M C I B;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zcj 21 A F G L B U J h.b0 D V C I;exact Zcj 18 G A L E J M C F P h.b0 I B;exact Zcj 19 G A L E J M C N P h.b0 I B;exact Zcj 24 hz.hw A E K G L h.b0 J M C I B;exact Zcj 20 S A E G L O Q M h.b0 C P I
 ·intro k r e w a H G c b v i p T u h lev hb0 E I hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,Q,K,C,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain F|F:=ubV hb0 (by decide) (0)
  obtain B|B:=step53 e (0);exact ZnM 20 A E h.limit hw h.so h.b0 C h.q.hK h.q.hc D I h.q.hv.1 h.q.hi;exact ZnM 21 F A h.so E h.limit h.q.hi C h.q.hc h.b0 J D h.q.hv.1 B;exact ZnM 23 F A h.limit h.so hw E h.b0 C h.q.hc D I h.q.he.1 h.q.hi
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
  have hw:r+1<=w:=high.hw
  obtain ⟨M,la,lb⟩:=h.peak high.toHigh53
  obtain O|O:=ubV hb0 (by decide) (2)
  obtain D|D:=ubV hb0 (by decide) (1);exact ZnM 18 la A K Q B D hw I J N R P S;obtain E|E:=ubS h.q.hp (by decide) (206);exact ZnM 17 la A B O Q I N K R J C S P;exact ZnM 22 O A B Q L I N E R J P S C;obtain D|⟨D,F⟩|⟨D,F⟩|⟨D,F⟩:=h.bucket P;obtain E|E:=ubS h.q.hp (by decide) (170);exact ZnM 24 high.w2 A h.bi O K M B E I h.q.hc h.q.ha J D;exact ZnM 19 C M A B O high.w5 K I h.q.hc h.bi J L D;exact ZnM 14 M A B la Q K L I F D R J C;exact ZnM 15 M A B la Q K L I N D R J C
  exact ZnM 16 M A B la Q K L I N F R J C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zJZ (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):qba z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zWf⟩⟩
 dsimp only [qba,holds,coords,zYk,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qaZ:EvenRules53 1024 ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩:=by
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
  obtain J|J|J:=cost
  obtain C|⟨C,D,L,K,V,U⟩:=h.vCases;exact Zuc 5 h.q.hs F J G I h.b0 C M A;exact Zuc 6 I G J M P O E C A;obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩|⟨C,D,L,K⟩:=h.ucJ;linarith only[A,B,E,I,G,M,F,hz.hw,J];linarith only[A,h.b0,I,G,h.limit,M,Q,P,J,D];linarith only[A,B,E,N,I,G,M,F,J];linarith only[A,B,N,h.b0,I,G,M,F,J];linarith only[A,B,E,N,I,G,M,F,J];linarith only[A,B,E,I,G,M,F,hz.hw,J];linarith only[A,B,E,I,G,M,F,hz.hw,J];linarith only[A,h.q.he.2,E,N,I,G,M,O,J]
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
  have hw:r+1<=w:=high.hw
  obtain ⟨J,la,lb⟩:=h.peak high.toHigh53
  obtain A|A:=ubV hb0 (by decide) (2)
  exact ZaZ 24 high.eq A h.so C h.q.hi B F I h.b0 E D h.q.he.1;exact Zel 16 h.q.he.1 D high.w5 A high.eq J E C h.bi B h.q.hi
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zCV (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):zN3 z:=by
 have h:=pay ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qaZ⟩⟩
 dsimp only [zN3,holds,coords,zPs,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXI:Rules53 .f 64 ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩:=by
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
  obtain ⟨F,D,YA,Q⟩|⟨F,D⟩|⟨tn71,D⟩:=cost
  obtain ⟨M,S⟩|⟨M,S⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩|⟨M,S,W,s⟩:=h.ucJ;exact Zbj 15 h.q.hs f ue K F Q A D J M B C;obtain N|N:=ubS h.q.hp (by decide) (0);obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zbj 16 h.q.hs M O F K re Q A D J B C;exact Zis 17 h.limit M l ya O F K re Q A D J B C;exact Zag 0 G A j h.limit I ya N;exact Zbj 9 x M O F K N Q A D J B C;exact ZaE 3 F M O S W K Q A D J B G C
  exact ZaE 3 F M O S W K Q A D J B G C;exact ZaE 3 F M O S W K Q A D J B G C;exact ZaE 3 F M O S W K Q A D J B G C;exact ZaE 3 F M O S W K Q A D J B G C;obtain M|⟨M,S⟩|M:=h.noGPay;exact ZaE 6 um az O D M F K hz.hw E J B h.q.hv.2 A;exact Zbj 17 hz.hw D F K P E J M B f A C;obtain ⟨N,V⟩|⟨N,V⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩|⟨N,V,o,n⟩:=h.ucJ;exact Zbj 17 hz.hw D F K P E J N B f A C;exact ZaE 4 F D V E J h.limit P j G O B f C;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 11 h.q.he.1 D F K P E J O B A f C
  exact Zbj 18 hz.hw D F K P E J O B A f C;obtain I|I|I|⟨I,R⟩|I|I|I:=h.zero67;exact yk 8 N I;exact gk 0 V I;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 10 h.q.hr D F K ue E A J O B f C;obtain I|I|I|⟨I,R⟩|I|I|I:=h.zero67;exact yk 8 N I;exact gk 0 V I;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 18 hz.hw D F K P E J O B A f C
  exact Zbj 18 hz.hw D F K P E J O B A f C;exact Zbj 10 h.q.hr D F K ue E A J O B f C
  have tf:4*(k-r+w)<= -64:=(by omega);obtain M|M:=ubS h.q.hp (by decide) (7);exact Zai 2 A tf g j M;obtain N|N:=ubV hb0 (by decide) (-2);exact Zbj 12 D N g kz uk O h.pay.pole.1 E J B G C;obtain ⟨I,R⟩|⟨I,R⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩|⟨I,R,U,m⟩:=h.ucJ;exact Zbj 13 N D x uk uv j M E d I B C;exact Zbj 14 N I D x O E j M G d B C;exact ZaE 5 tf I D U R x O E d B j G C;exact ZaE 5 tf I D U R x O E d B j G C;exact ZaE 5 tf I D U R x O E d B j G C;exact ZaE 5 tf I D U R x O E d B j G C
  exact ZaE 5 tf I D U R x O E d B j G C
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨f,S,U,M,K,Q,V,R,W,O,P,m,I,j⟩:=h.basics
  have D:=h.q.hi
  have E:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨B,A⟩|⟨B,A⟩:=cost
  obtain J|J:=hf;obtain C|C:=more (by omega);exact ZdP 21 h.so A C E Q h.q.hv.1 h.b0 h.pay.pole.1 O P J h.q.he.1 I F D;exact Zif 16 K B A C h.so M N h.q.hv.2 E h.b0 I F D;obtain C|C:=more (by omega);exact ZdP 22 h.so A B C E Q h.q.hv.1 h.pay.pole.1 O P h.q.he.1 h.b0 I F D;exact Zif 16 K B A C h.so M N h.q.hv.2 E h.b0 I F D;exact Zif 15 K B h.so M A N her E h.b0 I gr F D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,J⟩|⟨D,J,P,O⟩|⟨D,J,P,O⟩|⟨D,J,P⟩:=eqn;obtain B|B:=nu;exact ZpL 5 B hk K J hL D S o A U V I E N R C;exact ZgO 22 W hk K f J j Q hL N I B D R C;obtain B|B:=nu;exact ZpL 6 B hk K O J D S o A U V I E N R C;exact ZgO 23 W hk K f O j Q J N I B D R C;obtain B|B:=nu;exact ZpL 7 B hk K O J D S o A U V I E N R C;exact ZgO 24 W hk K f O j Q J N I B D R C;obtain B|B:=nu;exact Zbg 0 h.q.hs hk lmu B K S m rv P N A F I E C
  exact Zif 13 hk K P D N I m rv h.q.hr A E F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZpL 8 h.q.hs y lmu D K hs rv S N A U V E n F C;obtain B|⟨B,s⟩:=uca nuq;exact ZgO 21 W hk K f y j Q lmu N n D B F C;exact ZgO 12 hk K y B D m rv h.q.hr N n F A E C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩:=h.bucket s
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,M,o⟩|⟨C,E,M⟩|⟨C,E,M⟩|⟨C,E⟩|⟨C,E,M,o⟩|⟨C,E,M⟩|⟨C,E,M,_⟩|⟨C,E⟩:=one;exact Zaa 7 B YA C A V N hw R s;exact Zaa 14 B YA C A V N hw R s;obtain J|J:=ubS h.q.hp (by decide) (31);exact Zah 7 j C V R A J N YA B s;exact Zap 25 B d C V N J hw R;obtain J|J:=ubS h.q.hp (by decide) (28);exact ZgO 25 E P la C A J j Q D n B R un s;obtain K|K:=step53 k (35);exact ZgO 17 n C A m V d J E P D F R K B;exact ZgO 18 n C A m V J d E R P D F K I
  obtain J|J:=ubS h.q.hp (by decide) (25);exact ZgO 26 o E la C A J j Q D n B R un s;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZdP 27 n m o E W C D A d J O K ay F I;obtain S|S:=ubS h.q.hp (by decide) (26);exact ZdP 23 n C m V S A o E D B R I K ya s;exact Zif 14 uv C V m o E R D d S O F I;obtain J|J:=ubS h.q.hp (by decide) (21);exact Zah 23 j C V R A J N YA B s;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain S|S:=ubS h.q.hp (by decide) (22)
  obtain l|l:=step53 i (0);exact ZgO 11 C la A S M P W n D YA Q B R s;exact ZdP 26 n m M P W C D A J d B K ay F l;exact ZdP 25 n m M P W C D A d S O K ay F I;obtain S|S:=ubS h.q.hp (by decide) (22);exact ZaH 22 j C V R A S N K ya B s;exact ZdP 24 n m M P V C A S D R K ya s O I;obtain ⟨J,f⟩|⟨J,f,x,YB⟩|⟨J,f,x,YB⟩|⟨J,f,x,YB,YC⟩|⟨J,f,x,YB,YC⟩:=h.ubv high;exact ZgO 27 U C A lm n uv d M E W J D F I;obtain K|K:=ubS h.q.hp (by decide) (21);obtain S|S:=step53 i (0)
  exact ZdP 20 A J m C x K M E W D B yn ya s S;obtain l|l:=ubS h.q.hp (by decide) (20);exact Zaj 6 j lm l N B YA s;exact ZgO 13 A J m C f M E W D l d N F S;exact Zll 1 J f x m C A K d M E W D F I;obtain K|K:=ubS h.q.hp (by decide) (21);exact Zll 0 U C n A lm K M E W m F D I un;exact Zif 17 high.w5 J m C U K f M E W D F I;obtain K|K:=ubS h.q.hp (by decide) (21);exact Zak 22 B A f lm K d N s;exact Zll 2 J x m C A lm K d M E W D F I;obtain K|K:=ubS h.q.hp (by decide) (21);exact Zak 22 B A f lm K d N s
  exact Zll 2 J x m C A lm K d M E W D F I;obtain ⟨J,f⟩|J:=se F C;simp only at f;exact ZgO 19 n C U A lm f P m Q W D O F I;exact ZgO 20 n J U A lm E P m Q W D O F I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgO 15 V n m la A U y P g F O B R I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgO 16 V n m la A U y P cm F O B R I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgO 14 V n la U A lm y P F Q g O R I
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qDk (z:wb9) (pay:∀ (d:Line53),ub6 .f 64 d -> 0<=T0 64 z d):qIr z:=by
 have h:=pay ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩ ⟨by decide,by decide,by decide,zXI⟩
 dsimp only [qIr,holds,coords,qL1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zVF:EvenRules53 256 ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩:=by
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
  obtain N|N|N:=cost
  obtain F|⟨F,J,W,f,YC,YD⟩:=h.vCases;obtain K|K:=ubS h.q.hp (by decide) (3);obtain d|d:=ubS (show (a-a%2)%2=0 by omega) (by decide) (5);obtain YA|YA:=ubS h.q.hp (by decide) (2);obtain x|x:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain s|s:=ubS h.q.hp (by decide) (1);obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);obtain j|j:=ubS h.q.hp (by decide) (0);obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zcq 21 G o I YB O j h.q.hr L F B A
  exact Zcq 19 G I N O D j o Q L F B A;exact Zcq 17 j N I P az V ay E L B F A;exact Zcq 6 N I O D V G P Q L F B A;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact Zcq 20 G I az N L s C V ay B F A;exact Zcq 10 N x I s M P E L F B A;exact Zcq 9 N I D G P x Q L M F B A;exact Zcq 11 N d I YA M P E L F B A;exact Zcq 7 N I D E P d Q L M F B A;exact Zcq 8 N I D Q E P K M L F B A;obtain ⟨K,S⟩|⟨K,S⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩|⟨K,S,R,m⟩:=h.ucJ;exact yk 8 YC K
  exact Zcq 12 N S Q G B E U C J F L A;exact Zcq 18 Q R U C G l E B F J L A;exact Zcq 18 Q R U C G l E B F J L A;exact Zcq 18 Q R U C G l E B F J L A;exact Zcq 18 Q R U C G l E B F J L A;exact Zcq 18 Q R U C G l E B F J L A;obtain ⟨F,J⟩|⟨F,J⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩|⟨F,J,W,f⟩:=h.ucJ;exact Zcq 16 N D I O G Q ez C E L B F;exact Zcq 13 I N J D Q ez G P B g n L;exact Zcq 14 N D I O G E Q C g B n L;exact Zcq 15 N D I O G P Q C g B n L;exact Zcq 15 N D I O G P Q C g B n L
  exact Zcq 14 N D I O G E Q C g B n L;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zcq 22 hz.hw W N O h.q.hv.2 G K ay B C n L;exact Zcq 15 N D I O G P Q C g B n L;exact Zcq 23 D Q N I l ez M G P L B A
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,M,K,J,S,N,L,F,I,B,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact Zdv 8 h.q.hr A h.so h.limit F D E B h.b0 h.q.hi C h.q.hc h.pay.pole.1;exact Zdv 14 A h.limit h.so hw E h.bi B C h.q.hc D h.q.he.2 h.q.hi h.pay.pole.1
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
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  obtain S|⟨S,l,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain ⟨R,K⟩|⟨R,K,s,g⟩|⟨R,K,s,g⟩|⟨R,K,s,g,YA⟩|⟨R,K,s,g,YA⟩:=h.ubv high.toHigh53;exact Zdv 6 n A L M N O C P E S U W R;obtain B|B:=ubV hb0 (by decide) (2);obtain I|I:=ubS h.q.hp (by decide) (102);exact Zdv 1 A B la M I j O D N U W V P;exact Zdv 12 B A M O C N I E S U W V P;obtain I|I:=ubS h.q.hp (by decide) (85);obtain J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩:=h.bucket W;exact Zdv 7 n K x L B A I O h.q.hc S J V P;exact Zal 27 d n I Q D h.q.ha J;exact Zaj 0 d n I Q D h.q.ha J;exact Zaj 1 d n I Q D h.q.ha J
  obtain J|⟨J,f⟩|⟨J,f⟩|⟨J,f⟩:=h.bucket W;exact Zdv 2 A B K I E O x h.q.hc C S J V P;exact Zso 26 A K L M N O E C S f J V P;exact Zso 27 A K L M N O E C S U J V P;exact Zso 25 A K la M O N U E C S f V P;obtain B|B:=ubV hb0 (by decide) (2);exact Zdv 5 A s B M O C D N d U W V P;exact Zdv 10 W n A B m U O x K C S V P;obtain B|B:=ubV hb0 (by decide) (2);exact Zdv 4 A K B M O j Q N U D W V P;exact Zdv 9 W n A B m U O x j E S V P;obtain B|B|B:=high.step66 (0) C E F;obtain I|I:=ubV hb0 (by decide) (2)
  exact Zdv 4 A K I M O j Q N U D W V P;obtain J|J:=ubS h.q.hp (by decide) (86);exact Zdv 13 m n I B J x j U W O S V P;exact Zdv 11 W m J A I B x j U O S V P;exact Zap 23 D j n A K B;obtain I|I:=ubV hb0 (by decide) (2);exact Zdv 4 A K I M O j Q N U D W V P;exact Zdv 9 W n A I m U O x j E S V P;obtain R|R:=ubV hb0 (by decide) (2);exact Zdv 0 A R M O j S l N C P U W F;obtain B|⟨B,o⟩|⟨B,o⟩|⟨B,o⟩:=h.bucket W;exact Zdv 3 A R L O P x j l h.q.hc C B S F;exact Zso 22 A M L N O l P j C S o B F
  exact Zso 23 A M L N O l P j C S U B F;exact Zso 24 A M L N O U l P j C S o F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qkw (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):qul z:=by
 have h:=pay ⟨164952783,128126117,-250487450,74033912,54091819,-43889613,-73154689,-5763761,110811823,79653325,0,1560326235,22635,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zVF⟩⟩
 dsimp only [qul,holds,coords,qsb,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zVI:JRulesB72 .z .skip 256 ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ 0 0:=by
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
  obtain ⟨D,I,l,g⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩|⟨D,I⟩:=cost
  obtain N|⟨N,o,YD,YC,YB,YA⟩:=h.vCases;obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩:=h.ucJ;exact Ziq 6 uk P D M x F I C G B N;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Ziq 4 h.q.hs D M j F I C B U V N;exact Zub 2 h.limit G f ya U D M x F I C B N;exact Zcq 4 D G U J O M F I C S B N;exact Zcq 4 D G U J O M F I C S B N;exact Zcq 4 D G U J O M F I C S B N;exact Zcq 4 D G U J O M F I C S B N;exact Zcq 4 D G U J O M F I C S B N;exact Ziq 5 F D I C W P m d N V B
  obtain N|⟨N,o⟩|N:=h.noGPay;exact Zae 9 E D N az h.so hz.hw h.b0 h.q.hv.2 h.q.hv.1;exact Ziq 0 E R D M P F K C N B V;obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩|⟨G,J,O,Q⟩:=h.ucJ;exact Ziq 0 E R D M P F K C G B V;exact Zcq 5 D J F K C h.limit U P m s B V;exact Ziq 1 E R D M P F K C U B V;exact Ziq 1 E R D M P F K C U B V;exact Ziq 1 E R D M P F K C U B V;exact Zel 27 j D M P E F K C U B V;exact Zel 27 j D M P E F K C U B V;exact Ziq 2 E R D M P F K C W B V;exact Ziq 3 E R D M P F K C W B V
  exact Zel 26 s U F K D n d m h.q.hv.2 C B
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
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,M⟩|⟨B,D,M⟩|⟨B,D⟩:=cost
  exact Znx 12 h.so h.b0 F K gr O I h.pay.pole.1 her J C E;exact Znx 14 N B h.so I F h.b0 K gr her J C E;exact Znx 15 N B h.so I F h.b0 K gr her J C E;exact Znx 16 N I h.bi F K gr B hw her J C E;exact Znx 17 N I h.bi F K gr B hw her J C E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step Q
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,K⟩|⟨C,K,S,f⟩|⟨C,K,S,f⟩|⟨C,K,S⟩:=eqn
  have lh:=(logs rfl F).1 hL;obtain E|E:=nu;exact Zbp 6 hk E N lh V P I C O B Q J U D;exact Zso 8 N W hk R O lh J E C P n Q D;obtain E|E:=nu;exact Zbp 7 hk E N K V P I C O B Q J U D;exact Zso 9 N W hk R O K J E C P n Q D;obtain E|E:=nu;exact Zbp 8 hk E N K V P I C O B Q J U D;exact Zso 10 N W hk R O K J E C P n Q D
  have lz:=(logs rfl F).2 C;exact Znx 13 N B j hk R rv O lz J I D F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact Zbp 10 lmu C N hs O rv V P I B U m F D;exact Zso 11 N j hk R O lmu C rv P I m F D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,R⟩|⟨E,R⟩|⟨E,R⟩:=h.bucket n
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨D,M,S,l⟩|⟨D,M,S⟩|⟨D,M,S⟩|⟨D,M⟩|⟨D,M,S,l⟩|⟨D,M,S⟩|⟨D,M,S,_⟩|⟨D,M⟩:=one
  have lz:=(logs rfl E).1 M;exact Zaa 9 V h.q.ha D C N h.q.hv.2 hw O n;exact Zaa 16 V h.q.ha D C N h.q.hv.2 hw O n
  have lz:=(logs rfl E).1 M;exact Zso 13 hw W N D C lz J B O f n V m;exact Zso 2 D N C K f W I O B n J m F
  have lz:=(logs rfl E).1 M;exact Zso 3 D N C lz f W I O B n J m F;obtain P|P:=ubS h.q.hp (by decide) (89);exact Zso 14 la N D C P K J f V O B m n;obtain ⟨U,x⟩|U|⟨U,x,g,YA⟩|⟨U,x,g,YA⟩:=h.ueM high;exact Zso 4 D N C f uv P W K E O U J F;exact Zso 15 I f o D C P W h.bi K J U E F;obtain s|s:=ubS h.q.hp (by decide) (90);exact Zso 12 h.q.hv.2 U o N K D J C s h.q.he.2 O x n;exact Znx 11 D N K O s W uv o m J E F;exact Zso 7 C U o g D N K J F O h.q.he.2 V n
  have lz:=(logs rfl E).1 M;obtain P|⟨P,d,YF,YE,YD,YB⟩:=h.vCases;exact Zbp 9 f o h.bi D Q lm yn ya lz J I E P F;exact Zso 6 C D Q h.bi d lz J B E W P YB F;obtain ⟨P,d⟩|P:=se E D;simp only at d;exact Zso 17 D Q lm h.bi K f o B J W I E F;exact Zso 18 P Q lm h.bi K f o B J W I E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain j|⟨j,YC⟩|j:=hb2 E;exact Zso 16 j N C K f W I O B m R E F;exact Zso 5 j N C YC f W I O B m R E F;exact Zso 19 j Q lm h.bi R E K f o B W I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zso 20 Q N C K O f W I B m cm E F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zso 21 Q N C K E O f W I B m R F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zbH (z:wb9) (J:ℚ) (b:J<=0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jvA z:=by
 have h:=pay ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,zVI⟩
 dsimp only [jvA,holds,coords,zme,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zRC:Rules53 .p 64 ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩:=by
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
  obtain ⟨B,C,E,J⟩|⟨B,C,E,J,U⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩:=cost
  obtain I|⟨I,j,l,g,d,x⟩:=h.vCases;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdr 8 h.q.hs M B N ue S Q G C R E J D A I;obtain m|m:=step53 i (0);exact Zdr 4 S C B N K F M P J E D A I Q h.b0 R;exact Zdr 5 S F P C J E D A h.so B K V h.q.hv.1 h.q.hK R m;obtain M|M:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zdr 10 M S C J E D A B K Q R V s G I;exact Zac 3 P M j;obtain I|⟨I,j,l,g,d,x⟩:=h.vCases;exact Zdr 9 h.q.hs F B N ue J R P C Q G U E D A I
  exact Zdr 7 J P C j U E D A B K Q R V s G I;exact Zdr 2 S O F P B N K h.q.he.1 C W n D A Q G R;exact Zdr 6 C O F P B N K h.q.he.1 E W n D A Q G R;exact Zdr 3 S O F P B N K h.q.he.1 C W n D A Q G R;obtain I|I:=ubS h.q.hp (by decide) (7);exact Zad 8 h.q.hv.1 B f V I;exact Zdr 1 n B o F h.so I V s S O P E Q C D G;exact ZcC 27 h.so uk o F B f C O P E W D V h.q.he.2 h.b0 G;exact Zdr 0 h.so uk o F C B f S O P W D V h.q.he.2 h.b0 G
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
  obtain ⟨C,B⟩|⟨C,B,D⟩|⟨C,B,D⟩|⟨C,B⟩:=ucN cost hp
  exact ZsE 23 h.cz h.q.hL N J B h.so U F M O gr her K Q h.b0 A E;exact ZsE 25 B h.so h.cz h.q.hL N M gr her K O R J D F h.b0 A E;obtain I|I:=hf;exact ZsE 7 C h.so h.cz N J B D F h.b0 A M O K Q I E P;exact ZsE 8 C M I h.so h.cz J B D F V her K h.q.he.1 h.b0 A S E;exact Zma 3 ef N M gr C hw h.cz h.q.hL J B F A O h.bi K Q E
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step V
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,F⟩|⟨B,F,K,Q⟩|⟨B,F,K,Q⟩|⟨B,F,K⟩:=eqn;obtain D|D:=nu;exact ZnX 12 D hs N O f U E hL S hX F P B I A h.q.ha V C;exact ZnX 8 hk N O R S hL F hX I P A D B U C j W V;obtain D|D:=nu;exact ZnX 13 D hs N O f U E F S K Q P B I A h.q.ha V C;exact ZnX 9 hk N O R S F Q K I P A D B U C j W V;obtain D|D:=nu;exact ZnX 14 D hs N O f U E F S K Q P B I A h.q.ha V C;exact ZnX 10 hk N O R S F Q K I P A D B U C j W V
  exact ZsE 24 n hk m N O R S B K rv U F I P J E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact ZnX 15 B hs N O lmu y xmu hX S P A o f U E C J W;exact ZnX 11 n hk m N O R S lmu y xmu P o B rv U E J C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,x⟩|⟨I,x⟩|⟨I,x⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,E,N,YC⟩|⟨C,E,N⟩|⟨C,E,N⟩|⟨C,E⟩|⟨C,E,N,YC⟩|⟨C,E,N⟩|⟨C,E,N,_⟩|⟨C,E⟩:=one;exact Zaa 7 V YD C A j m hw W hg;exact Zaa 14 V YD C A j m hw W hg;exact ZsE 14 A n j C hw M f E N J D B W d un hg V;exact ZsE 9 C A j M O f J E D B d n K W F hg un;obtain R|R:=ubS h.q.hp (by decide) (25);exact ZsE 19 n j C A R M f E YC N D B W d V un hg;exact ZsE 20 d C l A j M E f YC N D R n K W I F;obtain R|R:=ubS h.q.hp (by decide) (22);obtain P|P:=step53 i (0)
  exact ZsE 10 C la A R M O f N E D B d V W un P hg;obtain g|g:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsE 11 C g d A la j M O E N D B n V W hg P;exact ZaH 22 h.q.he.2 C j W A R m g f V hg;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsE 22 d l M O N E D U C A R n K P ay F I;exact ZsE 21 d C l A j M O f N E D R n K W I F;obtain R|⟨R,YF,YL,YK,YJ,YG⟩:=h.vCases;obtain ⟨P,S⟩|⟨P,S,o,s⟩|⟨P,S,o,s⟩|⟨P,S,o,s,YE⟩|⟨P,S,o,s,YE⟩:=h.ubv high
  exact Zma 4 Q d C A lm M f E N J D P U F I K R;exact ZsE 17 A P l C S Q M f E N J D K U F I R;exact Zma 6 P l M f E N J D C A lm YD U S F I R;exact Zma 7 P S l C A lm M f E N J D U n I K R;obtain g|g:=ubS h.q.hp (by decide) (22);exact Zma 7 P S l C A lm M f E N J D U n I K R;exact Zma 5 P l M E f A J N D C U YB F g I K R;exact ZsE 13 A C Q M f E N J D B YG U YF n I F R;obtain ⟨R,YF⟩|R:=se I C;simp only at YF;obtain ⟨P,S⟩|⟨P,S,o,s⟩|⟨P,S,o,s⟩|⟨P,S,o,s,YE⟩|⟨P,S,o,s,YE⟩:=h.ubv high
  exact ZsE 27 YB A C Q M O f E J D uv n m P U I F;exact ZsE 18 A P o l C S Q n M O f E J D U I F;exact Zma 0 YB A C Q M O f E J D l U n uv un I F;exact Zma 8 P S o l C A lm n M O f E J D U I F;exact Zma 8 P S o l C A lm n M O f E J D U I F;exact Zma 1 YB A R Q M O f E J D uv n m B U I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsE 15 A Q j M O f y J d YD W x I B n K F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain YA|⟨YA,YI,YH⟩|YA:=hb3 I;exact ZsE 26 YA A j M O f J y B cm d n K W F I un;exact ZsE 12 YA j Q lm d n M f YI y YH W B cm I un F;exact Zma 2 YB A YA Q M O f y J uv n m B cm U I F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZsE 16 A Q j M O f cm y J d YD W x B n K F
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zjO (z:wb9) (pay:∀ (d:Line53),ub6 .p 64 d -> 0<=T0 64 z d):zvg z:=by
 have h:=pay ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩ ⟨by decide,by decide,by decide,zRC⟩
 dsimp only [zvg,holds,coords,zx4,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbb:Rules53 .f 256 ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩:=by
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
  obtain ⟨G,F,YH,j⟩|⟨G,F⟩|⟨tn71,F⟩:=cost
  obtain V|⟨V,YF⟩:=h.neg hz;obtain O|⟨O,U,g,m,YJ,YI⟩:=h.vCases;obtain E|E:=ubS h.q.hp (by decide) (0);obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨W,f⟩|⟨W,f⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩|⟨W,f,s,YB⟩:=h.ucJ;exact Zdm 23 YA YC YD G N M re j K F B W A C;exact Zej 1 h.q.hK YC G N re j K F S W A O C;exact Zab 21 J s E G f;exact Zab 21 J s E G f;exact Zab 21 J s E G f;exact Zab 21 J s E G f;exact Zab 21 J s E G f;obtain W|W:=step53 i (0)
  obtain YE|YE:=step53 e (0);exact Zab 14 I YC R W E YE;exact Zdm 11 YE R ar G N M re j K F B o A h.bi YA;exact Zej 6 R ar j K G F h.q.hK o A M l B h.q.hr W;exact Zej 9 I R j K G F E J S uk um A C O;exact Zej 2 R U j K N F o M l kz A C n O;exact Zej 7 YF I R G M ue j K F o V A C n;obtain V|⟨V,YF⟩|V:=h.noGPay;exact Zaq 5 Q G V az YD hz.hw YA h.q.hv.2 B;exact Zej 3 R YF h.pay.floor F D av G M N h.q.hr A l Q B;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩|⟨O,U,g,m⟩:=h.ucJ
  exact Zej 4 R U V F D G av M N h.q.hr A l Q B;exact Zdm 24 G R V F U D I l M J B S A n;obtain E|E|E|E|⟨E,P⟩|E|E|E:=h.ucM;exact yk 8 O E;exact gk 0 U E;exact Zej 5 R F m G N Q D C E S O A h.q.hr B;exact Zdm 9 M R F E G I N hz.hw C D Q S n A;exact Zdm 20 N R F P G I M hz.hw C D S A B n;exact Zdm 19 N R F E G g M hz.hw C D Q S n A;exact Zdm 15 N R E F G I M hz.hw C D B S A n;exact Zdm 17 N R E F I G M hz.hw C D B S A n;exact Zdm 22 N R F m G D I M J C S A B n;exact Zej 8 hz.hw R F m G g N M C D S n A B
  obtain E|E|E|⟨E,P⟩|E|E|E:=h.zero67;exact yk 8 O E;exact gk 0 U E;exact Zdm 10 M R F E G I N hz.hw C D Q S n A;exact Zdm 21 N R F P G I M hz.hw C D S A B n;exact Zdm 13 N m E F G hz.hw ue M R B D S A n;exact Zdm 16 N R E F G I M hz.hw C D B S A n;exact Zdm 18 N R E F I G M hz.hw C D B S A n;obtain E|E|E|⟨E,P⟩|E|E|E:=h.zero67;exact yk 8 O E;exact gk 0 U E;exact Zdm 10 M R F E G I N hz.hw C D Q S n A;exact Zdm 21 N R F P G I M hz.hw C D S A B n;exact Zdm 14 N m E F G hz.hw ue M R D B S A n
  exact Zdm 16 N R E F G I M hz.hw C D B S A n;exact Zdm 18 N R E F I G M hz.hw C D B S A n
  have tf:4*(k-r+w)<= -256:=(by omega);obtain V|V:=ubS h.q.hp (by decide) (31);exact Zai 0 B tf YG l V;obtain O|O:=ubV hb0 (by decide) (-2);exact Zdm 7 h.pay.floor R F K D O S YG uk uv l J A C;obtain ⟨E,P⟩|⟨E,P⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩|⟨E,P,x,d⟩:=h.ucJ;exact Zdm 12 YD P F av O uk uv l V R K D YA A C;exact Zdm 8 h.pay.floor R F K D O V l kz uv S E A C;exact Zdm 25 tf R F h.pay.floor x P YD D l C YA S E A J;exact Zej 0 tf R F d x P YD D YA S E A l J C
  exact Zdm 25 tf R F h.pay.floor x P YD D l C YA S E A J;exact Zdm 26 tf R F d x P YD D YA S E A l J C;exact Zdm 27 tf R F d x P YD D l C YA S E A J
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
  obtain ⟨C,A⟩|⟨C,A⟩:=cost
  obtain P|P:=hf;obtain D|D:=more (by omega);exact ZlT 16 h.so K A D B R M F J h.b0 P I h.q.ha O E N;exact ZlT 20 C h.pay.floor K A D h.so I B Q M J h.b0 F O E N;obtain D|D:=more (by omega);exact ZlT 17 h.so K A C D J B M R h.q.hv.1 I h.q.ha h.b0 O E N;exact ZlT 20 C h.pay.floor K A D h.so I B Q M J h.b0 F O E N;exact ZlT 19 C h.pay.floor K h.so A B J h.b0 M Q h.q.hv.2 O gr her E I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step S
  specialize eqn J;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,K⟩|⟨F,K,O,P⟩|⟨F,K,O,P⟩|⟨F,K,O⟩:=eqn;obtain E|E:=nu;exact ZrD 7 hs N h.so E K A hL Q W R h.b0 F I D x S B;exact ZrD 2 h.pay.floor N hk hs E D K A V Q hL C I F B S;obtain E|E:=nu;exact ZrD 8 hs N h.so E P A K Q W R h.b0 F I D x S B;exact ZrD 3 h.pay.floor N hk hs E D P A V Q K C I F B S;obtain E|E:=nu;exact ZrD 9 hs N h.so E P A K Q W R h.b0 F I D x S B;exact ZrD 4 h.pay.floor N hk hs E D P A V Q K C I F B S;obtain E|E:=nu
  exact ZrD 11 N O A lmu E C W hk hs rv j d I D J B;obtain f|⟨f,YC⟩:=uca nuq;exact ZrD 5 h.pay.floor N hk hs E D O A V Q F C I f B J;obtain U|⟨U,o,YB,YA,l,n⟩:=h.vCases;exact ZrV 3 h.limit N hk hs j D O A F d B C I J U;exact ZlT 15 hk N o h.so O A F h.b0 C I B D rv J U n
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZrD 10 N y A lmu h.so F hs W R x h.b0 C g m D J B;obtain E|⟨E,s⟩:=uca nuq;exact ZrD 6 h.pay.floor N y A lmu hk hs Q V h.q.hv.2 F D m E J B;exact ZrD 12 h.limit N y A hk hs Q j rv g E s m J B D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨s,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,j⟩|⟨E,j⟩|⟨E,j⟩:=h.bucket x
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,F,M,l⟩|⟨C,F,M⟩|⟨C,F,M⟩|⟨C,F⟩|⟨C,F,M,l⟩|⟨C,F,M⟩|⟨C,F,M,_⟩|⟨C,F⟩:=one;exact Zaa 9 D P C A h.so I hw S x;exact Zaa 16 D P C A h.so I hw S x;exact ZlT 18 hw U la C A M J F n o P K D B S x;exact ZlT 12 C U la A F Q J m n o D P K S x B;exact ZlT 13 C U la A l J F m n o D P K S x B;obtain N|N:=ubS h.q.hp (by decide) (88);exact Zah 24 B C h.so S A N I P D x;obtain W|W:=step53 i (0);obtain V|V:=ubS h.q.hp (by decide) (89)
  exact Zar 7 B C la A V P S D x W;exact ZlT 14 C U A h.so M J Q V B n uv I K h.bi E S;obtain V|V:=step53 k (165);exact Zak 13 D C h.so N ie I S V;exact ZlT 23 U M Q J n o A C K E N B V I W;obtain ⟨N,R⟩|⟨N,R,d,f⟩|⟨N,R,d,f⟩|⟨N,R,d,f,YA⟩|⟨N,R,d,f,YA⟩:=h.ubv high;exact ZlT 26 O U R h.pay.floor C A s o ie M F K un B E;obtain W|W:=ubS h.q.hp (by decide) (84);exact Zaj 7 B s W I D P x;exact ZrV 2 O U f d o A C M F W B n N K E;exact ZlT 21 high.w5 U f C O A s m M F K n N B E
  exact ZlT 22 R U f C A s M F K n N ie I D E;exact ZlT 22 R U f C A s M F K n N ie I D E;obtain ⟨N,R⟩|N:=se E C;simp only at R;exact ZlT 24 O U h.pay.floor C A s o ie R Q g K un E B;exact ZlT 25 O U h.pay.floor N A s o ie F Q g K un E B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZlT 27 O U la A s o J y Q S n m j E B un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrV 0 O U la A s o J y Q S n m cm E B un
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZrV 1 O U la A s o J y Q E S g un m j B
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xU6 (z:wb9) (pay:∀ (d:Line53),ub6 .f 256 d -> 0<=T0 256 z d):xC7 z:=by
 have h:=pay ⟨65433574,65433574,-60503230,12705798,47202464,-59906064,-1392495,-684,21661134,10,1409826,9513009,-34544289,0,2409787,0,831398⟩ ⟨by decide,by decide,by decide,qbb⟩
 dsimp only [xC7,holds,coords,xH1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zOi:Rules53 .p 256 ⟨77516202,77516202,-45158492,11518135,40719131,-52237126,-12522572,0,4285768,80433652,1409826,14098249,-19163273,0,691828,1603941,1930710⟩:=by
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
  obtain ⟨D,E,S,m⟩|⟨D,E,S,m,s⟩|⟨D,E⟩|⟨D,E,S⟩|⟨D,E⟩|⟨D,E,S⟩|⟨D,E,S⟩|⟨D,E⟩:=cost
  obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩:=h.ucJ;exact Znc 0 ur d D ue O E N S m A B M C;obtain Q|Q:=ubS h.q.hp (by decide) (0);exact Znr 27 YB M YA V D O re E N S m A B C;exact Znr 26 YB M YA V D O Q E N S m A B C;exact ZbT 1 M j V U D O E N S m A B J C;exact ZbT 1 M j V U D O E N S m A B J C;exact ZbT 1 M j V U D O E N S m A B J C;exact ZbT 3 M j V n U D O E S m B J C A;obtain Q|Q:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZbT 5 M j V n U D O E S m J C B A
  exact Zbs 1 g M V n O YA D U E S m YB B Q ya A;obtain ⟨M,U⟩|⟨M,U⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩|⟨M,U,j,n⟩:=h.ucJ;exact Znc 1 ur d D ue O E N S s A B M C;exact Znr 25 d D O ue E N S s A B V C un;exact ZbT 2 M j V U D O E N S s A B J C;exact ZbT 2 M j V U D O E N S s A B J C;exact ZbT 2 M j V U D O E N S s A B J C;exact ZbT 4 M j V n U D O E S s B J C A;exact ZbT 6 M j V n U D O E S s J C B A;obtain M|⟨M,U⟩|M:=h.noGPay;exact Zae 9 G D M az YA hz.hw YB YC A
  exact ZcF 21 F U h.pay.floor I av x E B D O P YC G A;obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩:=h.ucJ;exact Zbs 4 P W M D O av yn ya F I E B g G A;exact ZcF 19 D M W F I E B K x g C V J un;exact ZbT 0 re Q V f K D O F I E C B G A;obtain R|R|R|⟨R,l⟩|R|R|R:=h.zero67;exact yk 8 Q R;exact gk 0 W R;exact ZcF 23 P Q V R K D O F I E C B G A;exact ZbT 7 Q V F l I E K D O C B G P A;exact ZbT 13 Q f R V F I E B D O G C A P;exact ZbT 8 Q V R F I E K D O C B G P A
  exact ZbT 10 Q V R F I E K D O C B G P A;exact Zbs 3 yn ya f D o O ue x F I E B V un A;obtain R|R|R|⟨R,l⟩|R|R|R:=h.zero67;exact yk 8 Q R;exact gk 0 W R;exact ZcF 23 P Q V R K D O F I E C B G A;exact ZbT 7 Q V F l I E K D O C B G P A;exact ZbT 11 Q f R V F I E B D O C P G A;exact ZbT 9 Q V R F I E K D O hz.hw C B A P;exact ZbT 10 Q V R F I E K D O C B G P A;obtain R|R|R|⟨R,l⟩|R|R|R:=h.zero67;exact yk 8 Q R;exact gk 0 W R;exact ZcF 23 P Q V R K D O F I E C B G A;exact ZbT 7 Q V F l I E K D O C B G P A
  exact ZbT 12 Q f R V F I D O C E B G P A;exact ZbT 8 Q V R F I E K D O C B G P A;exact ZbT 10 Q V R F I E K D O C B G P A;exact Znr 22 x rb D O F I S V B um g G A;obtain M|⟨M,U⟩|M:=h.noGPay;exact Zaq 10 G D M az YA hz.hw YB YC A;exact ZcF 20 F U h.pay.floor I av x E B D O P YC G A;obtain ⟨Q,W⟩|⟨Q,W⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩|⟨Q,W,o,f⟩:=h.ucJ;exact Zbs 5 P W M D O av yn ya F I E B g G A;exact ZcF 25 D M W F I E B K x g C V J un;exact ZcF 24 P Q V f K D O F I E C B G A
  exact ZcF 22 F f I E B D O K x J V C A un;exact Zbs 2 ue f O re D o yn ya F I E V un B A;exact ZcF 26 M f D F I E B K x g J C V un;exact ZcF 27 M f D F I E B K x g J C V un;exact Znr 23 YA uk V D d F N E S B YB g J C;exact Znr 24 YA uk V D d F I N S B YB g J C;obtain M|M:=ubS h.q.hp (by decide) (63);exact Zai 9 A D d g M;exact Znc 2 uk V F I N E B YA YB kz g M J C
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
  obtain ⟨E,A⟩|⟨E,A,K⟩|⟨E,A,K⟩|⟨E,A⟩:=ucN cost hp
  obtain D|D:=hf;exact Znd 7 O J C A h.so Q F V j P B N D I M;exact ZrC 20 E A h.so D O J C N R S U f V B F I M;obtain D|D:=hf;exact Znd 6 W A h.so P O J C K V N Q F D I M;exact ZrC 21 A h.so D O J C K N R S U f V B F I M;obtain D|D:=hf;exact Znd 5 W E h.so P A J C K V N Q F D I M;exact ZrC 9 E ef D A J C K N R f V B S U I M F;exact ZiB 27 O J h.pay.floor R A P B N E gr hw her Q h.q.hv.2 I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step S
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,J⟩|⟨F,J,N,O⟩|⟨F,J,N,O⟩|⟨F,J,N⟩:=eqn;obtain E|E:=nu;exact ZpO 14 f E W P hs hL A hX J I Q F R B D U V S;exact ZkN 1 j W hL A hX J P hs I Q m B E D F S;obtain E|E:=nu;exact ZpO 15 E P hs J A N O I Q F f U V R C S B D;exact ZkN 2 j W J A N O P hs I Q m B E D F S;obtain E|E:=nu;exact ZpO 16 E P hs J A N O I Q F f U V R C S B D;exact ZkN 3 j W J A N O P hs I Q m B E D F S;obtain E|E:=nu
  exact ZpO 13 P lmu xmu E o f hs K A U V N I Q h.q.hr C B D;exact Znd 8 F h.q.hs hs n rv h.q.hr A J N I C B K D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZpO 17 F P hs lmu y xmu hX A Q s f U V R C B D K;exact ZkN 0 lmu A xmu y hs F rv n o W s K C B D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain M|⟨M,n⟩|⟨M,n⟩|⟨M,n⟩:=h.bucket hg
  specialize one M;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨J,K,S,YD⟩|⟨J,K,S⟩|⟨J,K,S⟩|⟨J,K⟩|⟨J,K,S,YD⟩|⟨J,K,S⟩|⟨J,K,S,_⟩|⟨J,K⟩:=one;exact Zaa 9 B YM J A m YG hw V hg;exact Zaa 16 B YM J A m YG hw V hg;exact ZiB 26 la s m av J A hw K D F S E R V hg B;obtain Q|Q:=ubS h.q.hp (by decide) (115);exact ZrC 14 s la J A Q I D F K E R av yn ya V B hg;exact ZiB 23 av J A m o I D F K E V s M Q C N;obtain Q|Q:=ubS h.q.hp (by decide) (102);obtain O|O:=step53 i (0)
  exact ZrC 10 J la A Q K F S YD E R av yn ya O V B hg;exact ZrC 16 av J o m A K F S YD E V yn ya hg s B O;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrC 19 av o K F S YD E J A O ay s Q C M N;exact ZrC 17 av J o m A K F S YD E B V C N O ya hg;obtain Q|Q:=ubS h.q.hp (by decide) (89);obtain O|O:=step53 i (0);exact Zar 7 YL J la A Q YM V B hg O;exact ZrC 18 av J o m A I F K S E V yn ya hg s B O;obtain ⟨O,f⟩|O|⟨O,f,d,x⟩|⟨O,f,d,x⟩:=h.ueM high
  exact ZiB 11 J m av A M I F K S E B V O Q C N;obtain U|U:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZiB 25 av o I F K S E J A O s Q C M N;exact Zac 4 ya U O;obtain U|U:=ubS h.q.hp (by decide) (90);obtain W|W:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay W f;obtain YE|YE:=step53 e (0);exact Zam 9 B J m s V A f hg U YE;exact ZrC 27 O o m J A hg I F K S E V W ya Q N YE;exact Znd 4 J O m o I F K S E V s M U C N;exact ZiB 14 A O o h.pay.floor d J m I K S E s V YL B hg
  obtain ⟨Q,g⟩|⟨Q,g,YK,YC⟩|⟨Q,g,YK,YC⟩|⟨Q,g,YK,YC,YS⟩|⟨Q,g,YK,YC,YS⟩:=h.ubv high;exact ZrC 24 P g h.pay.floor av J s l A K yn ya D S E C M;obtain O|O:=ubS h.q.hp (by decide) (85);exact ZrC 13 l Q o YC J P A O K D S yn ya E M B;exact ZiB 18 A Q YK o YC J g s O K D S E N M;obtain ⟨O,f⟩|O|⟨O,f,d,x⟩|⟨O,f,d,x⟩:=h.ueM high;exact yk 8 Q O;exact ZkN 7 Q g o YC J P l A K D S E O N M;exact ZiB 22 s A Q o x J d g K D S E f N M;exact ZkN 4 P Q g o x l J high.w5 s K D S E N M;exact ZkN 12 Q g o YC J A l K D S E s C B M
  exact ZkN 12 Q g o YC J A l K D S E s C B M;obtain ⟨Q,g⟩|Q:=se M J;simp only at g;obtain ⟨O,f⟩|⟨O,f,d,x⟩|⟨O,f,d,x⟩|⟨O,f,d,x,YR⟩|⟨O,f,d,x,YR⟩:=h.ubv high;exact ZrC 25 P f h.pay.floor av J s l A I yn ya D K E C M;obtain U|U:=ubS h.q.hp (by decide) (85);obtain W|W:=step53 p (2114);obtain YE|YE:=step53 i (0);exact Zaq 24 B x W J d U YM YE;exact ZrC 12 A O o x J f I D K E YL yn ya YG M YE;exact ZrC 11 A J d l U I D K W E o av yn ya hg un;obtain ⟨W,YJ⟩|W|⟨W,YJ,YP,YI⟩|⟨W,YJ,YP,YI⟩:=h.ueM high
  exact yk 8 O W;exact ZkN 9 O o I x D K E J s A W U C N M;exact ZiB 16 A O d o YI J f s U I D K E N M;exact ZiB 17 A O d o YI J f s U I D K E N M;obtain U|U:=ubS h.q.hp (by decide) (85);obtain W|W:=step53 e (0);exact Zap 1 N l d P f hg U W;exact ZkN 11 O o I x D J P A l N K E U W M;obtain W|⟨W,YJ,YP,YI,YV,YU⟩:=h.vCases;exact ZkN 10 O o I x D K E A J high.w5 U f N M W;exact ZaB 2 N P d W A U M YJ;obtain U|U:=ubS h.q.hp (by decide) (85);exact Zak 24 B A f l U s YG hg
  exact ZkN 8 O o I D K x E J A l s B U C M;exact ZkN 13 O f o x J A l I D K E s C B M;obtain O|O:=ubS h.q.hp (by decide) (84);exact Zaj 7 YL l O YG B YM hg;obtain ⟨U,YB⟩|⟨U,YB,YN,YF⟩|⟨U,YB,YN,YF⟩|⟨U,YB,YN,YF,YQ⟩|⟨U,YB,YN,YF,YQ⟩:=h.ubv high;exact ZrC 26 P YB h.pay.floor av Q s l A I yn ya D K E C M;exact ZkN 6 U YB o YF Q A P I D K E C N B M;exact ZkN 5 P U YB o YF l Q high.w5 s I D K E N M;exact ZkN 14 U YB o YF Q A l I D K E s C B M;exact ZkN 14 U YB o YF Q A l I D K E s C B M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain j|⟨j,YA⟩|j:=hb2 M;exact ZiB 20 m j la A av I D F y n N B R C V M;obtain Q|Q:=ubS h.q.hp (by decide) (179);exact ZrC 15 s la j A Q YA D F y n R av yn ya V B M;exact ZiB 24 av j A m o YA D F y n V s M Q C N;exact ZrC 22 P h.pay.floor av j s l A I yn ya D y n R C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain j|⟨j,YA,YH⟩|j:=hb3 M;exact ZiB 21 m j la A av I D F y cm N B R C V M;exact ZiB 12 j m av l P YA F y YH V cm M R C B N;exact ZrC 23 P h.pay.floor av j s l A I yn ya D y cm R C M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨j,YA⟩|⟨j,YA,YH,YO⟩|⟨j,YA,YH,YO⟩|⟨j,YA,YH,YO,YT⟩|⟨j,YA,YH,YO,YT⟩:=h.ubv high;exact ZiB 19 l m av A P I cm D F y n V j C N B;exact Zne 0 j o I la P l cm D F y B n yn ya V C N;exact ZiB 13 A la P l av YA I D F cm y n V o un N;exact ZiB 15 A j o m YA l I cm D F y n s N V C;exact ZiB 15 A j o m YA l I cm D F y n s N V C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qyx (z:wb9) (pay:∀ (d:Line53),ub6 .p 256 d -> 0<=T0 256 z d):qLe z:=by
 have h:=pay ⟨77516202,77516202,-45158492,11518135,40719131,-52237126,-12522572,0,4285768,80433652,1409826,14098249,-19163273,0,691828,1603941,1930710⟩ ⟨by decide,by decide,by decide,zOi⟩
 dsimp only [qLe,holds,coords,qOU,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qaB:Rules53 .a 1024 ⟨12708951,8472801,-42635254,10625501,10692251,-21317612,-2082997,0,4000000010,45368128,0,4304596,-10087821,3159238,568357,0,520967⟩:=by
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
  obtain ⟨B,C,W,N⟩|⟨B,C,W,N,l⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C⟩|⟨B,C,W⟩|⟨B,C,W⟩|⟨B,C⟩:=cost
  obtain R|⟨R,YA,YF,YE,YD,YC⟩:=h.vCases;obtain ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩:=h.ucJ;exact Zsp 27 h.so D B M n P C N J F K o A;obtain V|V:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain s|s:=ubS h.q.hp (by decide) (0);obtain g|g:=step53 i (0);exact ZcJ 2 I K f B M re N C F D g R A;exact ZcJ 11 hz.hw h.so B P n G N C F S I g A;exact ZdX 5 K O f B N C F D s j x V ay R A;obtain s|s:=step53 i (0);exact ZdX 6 h.limit K V ya f B M re N C F D s R A
  exact ZcJ 7 h.q.hK K h.so B f N C F n G I s A;exact Zco 26 B K f O U M N C F D n Q R A;exact Zco 26 B K f O U M N C F D n Q R A;exact Zco 26 B K f O U M N C F D n Q R A;exact Zco 26 B K f O U M N C F D n Q R A;exact Zco 26 B K f O U M N C F D n Q R A;exact ZcJ 3 N C B F D S P n kz x o R A;exact ZcJ 0 h.so re B M P n D C l S N o A;obtain R|⟨R,YA⟩|R:=h.noGPay;exact Zae 11 j B R az h.so hz.hw h.b0 G J;exact ZcJ 6 C E B D M n P j I F o R A
  obtain ⟨K,O⟩|⟨K,O⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩|⟨K,O,U,m⟩:=h.ucJ;exact ZcJ 6 C E B D M n P j I F o K A;exact Zco 27 B O C E F D f h.limit P n x uv o A;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A;obtain V|V|V|⟨V,YB⟩|V|V|V:=h.zero67;exact yk 8 K V;exact gk 0 O V;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A
  exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 1 I B M P C E F D G J f o A;exact ZcJ 4 W E B D M n P j I C S o A;exact ZcJ 5 C E B D M n P j I F S o A;exact ZcJ 10 uk f W E B d kz n Q F D x A;exact ZcJ 9 uk f W E B d kz n Q C D x A;exact ZcJ 8 uk f C E B d kz n Q F D x A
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
  obtain ⟨C,B⟩|⟨C,B,E⟩|⟨C,B,E⟩|⟨C,B⟩:=ucN cost hp
  obtain D|D:=hf;exact ZkC 18 B J h.so N K h.q.he.2 h.bi O h.q.hK A D F M I;exact Zpw 7 C h.so D J B h.b0 S K F O A P Q h.q.he.1 M I;obtain D|D:=hf;exact ZkC 20 h.b0 h.so C E J K N R A O D F M I;exact Zpw 8 B h.so D J E h.b0 S K F O A P Q h.q.he.1 M I;exact ZkC 19 N C ef R E B h.bi O K her gr F M I;exact ZkC 21 B J C N hw her K h.q.hv.2 O h.bi A F M I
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨D,I⟩|⟨D,I,Q,O⟩|⟨D,I,Q,O⟩|⟨D,I,Q⟩:=eqn;obtain C|C:=nu;exact ZjZ 12 C hk K hL I R D U P B N A V W S J E;exact Zqm 14 R K hk I P f j A hL N C D B S E;obtain C|C:=nu;exact ZjZ 13 C hk K I O R D U P B N A V W S J E;exact Zqm 15 R K hk O P f j A I N C D B S E;obtain C|C:=nu;exact ZjZ 14 C hk K I O R D U P B N A V W S J E;exact Zqm 16 R K hk O P f j A I N C D B S E;obtain C|C:=nu;exact Zpw 2 hk lmu C K Q R U m P J N A F h.q.hr B E
  exact ZkC 23 h.q.hs K hk o P D Q h.bi N n A F B E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain D|D:=nu;exact ZjZ 15 lmu y K R D hs m U N P B A V W J s F;exact Zqm 19 h.q.hs K hk y lmu D o P n h.bi N A B s F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,j⟩|⟨F,j⟩|⟨F,j⟩:=h.bucket x
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,D,J,s⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,s⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩:=one;exact Zaa 11 P h.q.ha B A f h.q.hv.2 hw V x;exact Zaa 18 P h.q.ha B A f h.q.hv.2 hw V x;exact Zqm 7 A B f hw U D J N I V W x P d C;exact Zqm 10 K B f A W U D R V N I x E d C;obtain M|M:=ubS h.q.hp (by decide) (409);exact Zqm 5 B f U A M s D N V I W P d x C;exact Zqm 17 V W A f B m D s N M U E F K C;obtain M|M:=ubS h.q.hp (by decide) (358);obtain O|O:=step53 i (0)
  exact Zqm 6 B la A M J R N I W P V d x O C;exact Zpw 4 W B m A la R J yn ya N x V U P O C;obtain O|O:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zpw 6 W m R J B n N A U M E O ay F K C;exact Zpw 5 W B m f A R J V N x U E K O ya C;obtain ⟨M,S⟩|⟨M,S,o,l⟩|⟨M,S,o,l⟩|⟨M,S,o,l,YB⟩|⟨M,S,o,l,YB⟩:=h.ubv high;exact Zqm 18 E Q B W A g U D J n N M K F C;obtain O|O:=ubS h.q.hp (by decide) (341);exact Zpw 3 g M m B n Q U O J D N F yn ya P C;exact Zqm 20 M S o m B A O U J D N n F K C
  exact ZkC 22 high.w5 M S m B Q U D J n N K F C;obtain O|O:=ubS h.q.hp (by decide) (341);exact Zak 26 P A S g O U h.q.hv.2 x;exact Zqm 22 M o m B A g O U J D N n F K C;obtain O|⟨O,YA,YF,YE,YD,YC⟩:=h.vCases;exact Zqm 21 M S m B A g D J n N U E F O C;exact Zad 0 U Q S YA O;obtain ⟨M,S⟩|M:=se F B;simp only at S;exact Zqm 8 W g m B A Q R D n U K N E F C;exact Zqm 9 W g m M A Q R D n U K N E F C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zqm 11 K Q f A W U R y V N I d E j F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zqm 12 K Q f A W U R y V N I d E cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zqm 13 K Q f A W U R y V F N I d E j
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDJ (z:wb9) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0<=T0 1024 z d):zNy z:=by
 have h:=pay ⟨12708951,8472801,-42635254,10625501,10692251,-21317612,-2082997,0,4000000010,45368128,0,4304596,-10087821,3159238,568357,0,520967⟩ ⟨by decide,by decide,by decide,qaB⟩
 dsimp only [zNy,holds,coords,zPG,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXk:Rules53 .a 2048 ⟨26683805,500,-90203523,21088639,24013248,-45101747,-5594714,0,20019184,72414683,0,9209236,-20019054,6139338,1189904,0,1017303⟩:=by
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
  obtain ⟨B,C,S,K⟩|⟨B,C,S,K,d⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C⟩|⟨B,C,S⟩|⟨B,C,S⟩|⟨B,C⟩:=cost
  obtain R|⟨R,YA,YE,YD,YC,YB⟩:=h.vCases;obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩:=h.ucJ;exact ZkT 27 N B W D U Q K C E G A I m;obtain x|x:=step53 i (0);exact Zoz 2 h.q.hK G f B N re K C E A D x R;obtain s|s:=step53 k (-1);exact Zoz 1 K C E O A W g U j B n I s;exact Zoz 3 G f K C E B A n D s U j x;exact ZbM 18 W B G f J P N D U K C E R A;exact ZbM 18 W B G f J P N D U K C E R A;exact ZbM 18 W B G f J P N D U K C E R A;exact ZbM 18 W B G f J P N D U K C E R A
  exact ZbM 18 W B G f J P N D U K C E R A;exact Zoz 0 h.q.hi B D Q U l K C E O A m R;exact Zhq 1 re N B W Q U D d K lev C O A m;obtain R|⟨R,YA⟩|R:=h.noGPay;exact Zam 11 M B R az lev W hz.hw h.b0 j I;exact ZbM 19 N B hz.hw Q U j D C F lev E R A m;obtain ⟨G,J⟩|⟨G,J⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩|⟨G,J,P,V⟩:=h.ucJ;exact ZbM 20 N B hz.hw D U Q C F lev E M G A m;exact ZdX 25 h.q.hi B J D h.limit U Q C F lev E f A uv m;exact ZbM 23 n B N Q C F lev E f A D j I m;exact ZbM 26 C F B lev E f A D N U Q M I m
  exact ZbM 26 C F B lev E f A D N U Q M I m;exact ZbM 21 N B hz.hw D U Q C F lev E M f A m;exact ZbM 21 N B hz.hw D U Q C F lev E M f A m;exact ZbM 24 S F B C lev Q D N U I n O A M;exact ZbM 25 C F B lev Q D N U I E n O A M;exact ZbM 27 h.q.he.2 W g f B o l U D S F lev E A;exact ZbM 22 h.q.hi W g f B o l U D S F C lev A;exact Zhq 0 h.q.he.2 g f B D o l U C F lev I E A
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact Zlm 22 A O h.so h.cz S I h.pay.pole.1 E K lev D h.bi F P N;exact ZgU 21 B h.so E O A h.bi F P U h.q.hv.1 K lev h.cz h.pay.pole.1 Q R D;exact Zlm 25 D J gr B lev h.so I M C O her F h.cz h.bi N;exact Zlm 24 D J ef B h.so I M her F C A lev h.cz h.bi N;exact Zlm 23 D J I M A O B hw her lev h.cz h.bi F P N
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=m;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step R
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨C,I⟩|⟨C,I,Q,O⟩|⟨C,I,Q,O⟩|⟨C,I,Q⟩:=eqn;obtain B|B:=nu;exact ZoP 13 B hk J hL I N P E S s C K A U V R lev D;exact ZgT 3 hk J I hL K B N P E f W A C R lev D;obtain B|B:=nu;exact ZoP 14 B hk J I O N P E S s C K A U V R lev D;exact ZgT 4 hk J O I K B N P E f W A C R lev D;obtain B|B:=nu;exact ZoP 15 B hk J lmu O N P E S s C K A U V R lev D;exact ZgT 5 hk J O lmu B C R lev K N P E f W A D;obtain B|B:=nu
  exact ZgU 15 hk lmu B J Q S j F lev N P h.q.he.1 rv m K A D;exact Zlm 26 lev hk J Q C F j N P h.q.he.1 rv m K A D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain C|C:=nu;exact ZoP 16 lmu y C J hs S N P rv n m K A U V o F lev;exact ZgT 12 n hk J lmu y C N P j rv o F lev W K A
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
  have hw:r+1<=w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩:=h.bucket j
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,D,J,m⟩|⟨B,D,J⟩|⟨B,D,J⟩|⟨B,D⟩|⟨B,D,J,m⟩|⟨B,D,J⟩|⟨B,D,J,_⟩|⟨B,D⟩:=one;exact Zay 1 lev h.q.ha B A j S hw h.b0 l E;exact Zan 16 E h.q.ha B A j lev S l hw h.b0;exact ZgU 16 S hw la B A R D J j lev V s x M C I E;exact ZgU 17 la B S A O R P D V E j lev M C s x I;exact ZgU 18 la B S A O R D m V E j lev M C s x I;obtain K|K:=ubS h.q.hp (by omega) (716);exact ZgU 20 la S B A K P J M C V I j lev l E s x;exact ZgU 19 la B K P J j A S O R V E M C s x I
  obtain ⟨K,Q⟩|⟨K,Q,W,n⟩|⟨K,Q,W,n⟩|⟨K,Q,W,n,g⟩|⟨K,Q,W,n,g⟩:=h.ubv high;exact ZgT 8 lev A B N f V uv R J F D O h.q.hi M K I;exact ZgT 9 lev A K o Q B N J F D O R h.q.he.1 M I E;exact ZgT 10 lev high.w5 f K Q o B A N R O J F D M I;exact ZgT 11 lev K Q W o B A f J F R D O h.q.hi M I;exact ZgT 11 lev K Q W o B A f J F R D O h.q.hi M I;obtain ⟨K,Q⟩|K:=se F B;simp only at Q;exact ZgT 6 V f o B A N P D F lev O R h.q.he.1 E M I;exact ZgT 7 V f o K A N P D O R h.q.he.1 F lev E M I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgT 13 N la S A f O R V P y M C U F lev d
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgT 14 N la S A f O R V P y M C cm F lev d
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZgT 15 N la S A f O R V P y F M C U d lev
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zDi (z:wb9) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0<=T0 2048 z d):zRb z:=by
 have h:=pay ⟨26683805,500,-90203523,21088639,24013248,-45101747,-5594714,0,20019184,72414683,0,9209236,-20019054,6139338,1189904,0,1017303⟩ ⟨by decide,by decide,by decide,zXk⟩
 dsimp only [zRb,holds,coords,zQO,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qbI:uAos .skip 64 ⟨106637159,38560772,-131187718,35799245,39287155,-75086260,-22041210,0,24143609,107828490,0,6748395,-21681530,5165019,3483532,0,0⟩ 0 2582507:=by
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
  obtain ⟨A,I,d,x⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩|⟨A,I⟩:=cost
  ·have N:0<=yJ+2*z:=by clear*-jet A h;have:=h.cz;omega
   obtain S|⟨S,s,YD,YC,YB,YA⟩:=h.vCases
   ·obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩:=h.ucJ
    ·exact ZfR 9 j D N A K O R F I E B C n
    ·obtain m|m:=step53 i (0)
     ·exact ZfR 12 h.q.hs D N A K re V E I S B F m
     ·exact ZfR 10 D A N j V E I R C B U F m
    ·exact ZaQ 22 j D A N J M K R F V E C I B
    ·exact ZaQ 22 j D A N J M K R F V E C I B
    ·exact ZaQ 22 j D A N J M K R F V E C I B
    ·exact ZaQ 22 j D A N J M K R F V E C I B
    ·exact ZaQ 22 j D A N J M K R F V E C I B
   ·exact ZfR 11 D N I P B A O n R kz F h.q.hi S
  ·have N:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   obtain S|⟨S,s⟩|S:=h.noGPay
   ·exact ZaQ 23 az S A hz.hw G V l N D B F R C f
   ·exact ZfR 14 hz.hw O A K R F f G N D S U B
   ·obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩|⟨E,J,M,Q⟩:=h.ucJ
    ·exact ZfR 14 hz.hw O A K R F f G N D E U B
    ·exact ZaQ 21 A J G N D V B h.limit O R F h.q.hi g n
    ·exact ZfR 13 hz.hw A K O G N D V B F W n C
    ·exact ZfR 7 A K R F W V E G C N D B U
    ·exact ZfR 7 A K R F W V E G C N D B U
    ·exact ZfR 13 hz.hw A K O G N D V B F W n C
    ·exact ZfR 13 hz.hw A K O G N D V B F W n C
  ·have N:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZfR 15 hz.hw O A K R F f G N D P U B
  ·have N:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZfR 16 hz.hw O A K R F f G N D P U B
  ·have N:-128<=yJ:=by clear*-jet A h;have:=h.cz;omega
   exact ZfR 8 R j A o uk V G N D P B F h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 E J hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,R,S,N,I,m,U,Q,V,O,P,j,K,f⟩:=h.basics
  have C:=h.q.hi
  have D:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  obtain ⟨cost,more⟩:=cost
  have F:-128<=yJ:=by norm_num[urn,urj] at jet;exact jet
  obtain ⟨A,B⟩|⟨A,B⟩|⟨A,B,M⟩|⟨A,B,M⟩|⟨A,B⟩:=cost
  exact ZfI 27 A h.so F D h.cz N I J her gr K E h.bi C;exact ZfI 22 A h.so F D h.cz N I J her gr K E h.bi C;exact ZfI 26 A ef D N I F h.cz J her gr K E h.bi C;exact ZfI 24 D K E F h.cz h.pay.pole.1 A I hw her J h.q.hv.2 h.bi C;exact ZfI 25 D K E F h.cz h.pay.pole.1 A I hw her J h.q.hv.2 h.bi C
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=o;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain F|F:=h.step S
  specialize eqn F;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn3 F;simp only[urn,urj] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨B,J⟩,K⟩|⟨⟨B,J,U,n⟩,K⟩|⟨⟨B,J,U,n⟩,K⟩|⟨⟨B,J,U⟩,K⟩:=wms eqn lo eqn3 ud (by decide);obtain C|C:=nu;exact ZmF 12 C hk N K m Q P E O hL B A R V W S I;exact ZnR 16 hk N f Q x C P E K O hL A B I S;obtain C|C:=nu;exact ZmF 13 C hk N K m Q P E O B J A R V W S I;exact ZnR 17 hk N f Q x C P E K O J A B I S;obtain C|C:=nu;exact ZmF 14 C hk N K m Q P E O B J A R V W S I;exact ZnR 18 hk N f Q x C P E K O J A B I S
  exact ZfI 23 hk N K j P Q rv o O B A F I R
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have K:=rest3 (by omega);norm_num[urn,urj] at K;obtain B|B:=nu;exact ZmF 15 lmu B N hs Q rv j o K O A P E V W s F;exact ZnR 19 hk N K O lmu B j Q rv o A P E s F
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
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain D|⟨D,V⟩|⟨D,V⟩|⟨D,V⟩:=h.bucket d
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm D
   simp only[Main,urn,urj] at jm
   obtain ⟨B,I,j,YC⟩|⟨B,I,j⟩|⟨B,I,j⟩|⟨B,I⟩|⟨B,I,j,YC⟩|⟨B,I,j⟩|⟨B,I,j,_⟩|⟨B,I⟩:=one
   ·have N:-128<=yJ:=by clear*-jm B;omega
    exact Zaa 7 U h.q.ha B A R h.q.hv.2 hw h.b0 d
   ·have N:-128<=yJ:=by clear*-jm B;omega
    exact Zaa 14 U h.q.ha B A R h.q.hv.2 hw h.b0 d
   ·have N:-128<=yJ:=by clear*-jm B;omega
    exact ZcC 19 A la R f B hw N J n yn ya I C E d U
   ·have N:-128<=yJ:=by clear*-jm B;omega
    exact ZnR 24 R B la A n f K O N J C un E F d
   ·have N:-64<=yJ:=by clear*-jm B;omega
    obtain M|M:=ubS h.q.hp (by decide) (25)
    ·exact ZcC 21 R la B f A M N J n yn ya I C E U d
    ·exact ZnR 13 B m n A R I N J E f M F D K S
   ·have N:64<=yJ:=by clear*-jm B;omega
    obtain M|⟨M,o,YG,YF,YE,YB⟩:=h.vCases
    ·obtain P|P:=ubS h.q.hp (by decide) (22)
     ·exact ZcC 22 R la B f A P m n N O J yn ya E U d
     ·exact ZnR 15 B m n A R K f O N J E D M P F
    ·exact ZnR 14 B R A O N J C f M E K S d o YB
   ·have N:-128<=yJ:=by clear*-jm B;omega
    obtain M|⟨M,o,YG,YF,YE,YB⟩:=h.vCases
    ·obtain ⟨P,W⟩|⟨P,W,YA,l⟩|⟨P,W,YA,l⟩|⟨P,W,YA,l,YD⟩|⟨P,W,YA,l,YD⟩:=h.ubv high
     ·exact Zfs 3 Q n B A x N J I P E K f F D M
     ·obtain g|g:=ubS h.q.hp (by decide) (21)
      ·exact ZcC 20 A W B g Q K m P I N J yn ya E U D
      ·exact ZnR 20 A B W m P I N J E g F K S D M
     ·exact ZcC 23 I N m P J B A x W K S yn ya E D M
     ·exact Zfs 2 W B A x N m P J I E K f F D M
     ·exact Zfs 2 W B A x N m P J I E K f F D M
    ·exact ZnR 21 A B Q N J I C o YB E f K S D M
   ·have N:-128<=yJ:=by clear*-jm B;omega
    obtain ⟨M,o⟩|M:=se D B
    ·simp only at o
     exact ZnR 27 high.w5 x B A Q m uv f N O J E K S D
    ·exact Zfs 0 high.w5 x M A Q m uv f N O J E K S D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   obtain s|⟨s,YH⟩|s:=hb2 D
   ·exact ZnR 26 R s la A n f K O N J C un F V D
   ·exact ZnR 25 R s la A n f K N YH J C un F V D
   ·exact Zfs 1 high.w5 x s A Q m uv f N O J K S V D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   exact ZnR 22 A R Q x n f K N O J C F un cm D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have N:=jr (by omega)
   norm_num[urn,urj] at N
   exact ZnR 23 A R Q x n f K cm N O J C F un V
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem zCI (z:wb9) (J:ℚ) (b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E -> 0<=T0 64 z d+C*z.mix+E*J):jva z:=by
 have h:=pay ⟨106637159,38560772,-131187718,35799245,39287155,-75086260,-22041210,0,24143609,107828490,0,6748395,-21681530,5165019,3483532,0,0⟩ (0) (2582507) ⟨by decide,by decide,by decide,qbI⟩
 dsimp only [jva,holds,coords,qKm,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/1*h + (2582507:ℚ)/1*b
end uga.Frame
section
namespace ube.ubf
theorem qa3:JRulesB72 .e .psi 256 ⟨100000500,97895237,-95070155,19699874,57493224,-77192957,-14348107,0,2919696,10,1409826,12456364,-31329219,96377,3044482,0,1765830⟩ 0 814734:=by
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
  obtain ⟨E,G,YJ,x⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩|⟨E,G⟩:=cost
  ·have U:0<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YC,j,YH,YI⟩|⟨YC,j,YH,YI,YK⟩:=uqn (mix) E (by decide)
   ·obtain ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩:=h.ucJ
    ·exact ZcC 5 YE E Q n g N U V x C I G un P A F
    ·obtain M|M:=step53 i (0)
     ·exact ZcC 4 h.so E Q n N U V x C G W A B I h.b0 un
     ·obtain R|⟨R,d⟩|R:=h.noGPay
      ·exact ZcC 3 E h.so h.q.hs N U V x C G l YD W P A K M
      ·exact yk 8 P R
      ·exact ZcC 3 E h.so h.q.hs N U V x C G l YD W P A K M
    ·exact Zkm 23 E f s Q N U V x C I G l S W P A F
    ·exact Zkm 23 E f s Q N U V x C I G l S W P A F
    ·exact Zkm 23 E f s Q N U V x C I G l S W P A F
    ·exact Zds 0 s o f E Q N U B x C I G W P S F A
    ·obtain M|M:=ubS h.q.hp (by decide) (0)
     ·exact Zab 21 S s M E f
     ·exact Zkm 27 h.so az o f E Q M N h.b0 U x C G F W P A
   ·exact ZcC 6 YE E Q n g YI U V x C I G h.pay.pole.1 un A F
  ·have U:-512<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YC,j⟩|⟨YC,j,YH⟩:=uhz (mix) E (by decide)
   ·obtain ⟨P,f⟩|⟨P,f⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩|⟨P,f,s,o⟩:=h.ucJ
    ·exact Zgj 16 N f h.pay.floor U G C D I yn ya E n Q K l A O B
    ·exact Zkm 25 E rb f N U G C D I J n l uv W P F A
    ·exact Zds 15 N U o G C D E Q O I J F K W P A B
    ·obtain M|M|M|M|⟨M,m⟩|M|M|M:=h.ucM
     ·exact yk 8 P M
     ·exact gk 0 f M
     ·obtain R|R|R|⟨R,d⟩|R|R|R:=h.zero67
      ·exact yk 8 P R
      ·exact gk 0 f R
      ·exact Zds 14 N U R G C D I M E W P Q F K A O B
      ·exact Zds 11 N U d E Q B G C D I g W P M F A K
      ·exact ZgM 1 o R E Q N U I G C D h.q.ha F B W P K A
      ·exact Zds 16 N R U E Q B G C D I g W P M F K A
      ·exact Zds 3 R N E Q g U G C D I M F B W P K A
     ·exact Zds 10 N U M G C D I J E Q F K W P A O B
     ·exact Zds 9 N U m E Q B G C D I J g F W P K A
     ·exact Zgj 21 az M I E Q s N U G C D yn ya W P O A B
     ·obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·exact Zgj 18 N M U E Q B G C D I g R ay W P F K A
      ·exact Zgj 13 g M I E Q re J N U B G C D R ya W P A
     ·exact Zds 1 M N E Q g U G C D I J F B W P K A
    ·exact Zgj 14 yn ya o I E s Q g re N U G C D W P B A
    ·obtain M|M|M|⟨M,m⟩|M|M|M:=h.zero67
     ·exact yk 8 P M
     ·exact gk 0 f M
     ·exact Zds 13 N U M G C D I J E Q F K W P A O B
     ·exact Zds 12 N U m E Q B G C D I J g F W P K A
     ·exact Zds 25 o M N U G C D E Q O I F B W P K A
     ·exact Zds 17 N M U E Q B G C D I J g F W P K A
     ·exact Zds 2 M N E Q g U G C D I J F B W P K A
    ·obtain M|M|M|⟨M,m⟩|M|M|M:=h.zero67
     ·exact yk 8 P M
     ·exact gk 0 f M
     ·exact Zds 13 N U M G C D I J E Q F K W P A O B
     ·exact Zds 12 N U m E Q B G C D I J g F W P K A
     ·exact Zds 27 o M N U C D I G E Q O F W P B A K
     ·exact Zds 17 N M U E Q B G C D I J g F W P K A
     ·exact Zds 2 M N E Q g U G C D I J F B W P K A
   ·obtain P|⟨P,f⟩|P:=h.noGPay
    ·exact Zae 9 O E P az h.so hz.hw h.b0 YD B
    ·exact Zgj 19 j f h.pay.floor U G C D I yn ya E n Q K l A O B
    ·obtain ⟨M,m⟩|⟨M,m⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩|⟨M,m,YG,YB⟩:=h.ucJ
     ·exact Zgj 20 j m P U I E Q n av G C D yn ya YD A O B
     ·exact Zkm 24 E P m j U G C D I J n l S W A F un
     ·exact Zds 21 j U YB G C D E Q O I J F K W M A B
     ·exact Zds 22 j U YB G C D I E J Q n S W F B A un
     ·exact Zgj 15 yn ya YB I E YG Q g re j U G C D W M B A
     ·obtain R|R|R|⟨R,d⟩|R|R|R:=h.zero67
      ·exact yk 8 M R
      ·exact gk 0 m R
      ·exact Zds 20 j U R G C D I J E Q F K W M A O B
      ·exact Zds 19 j U d E Q B G C D I J g F W M K A
      ·exact Zds 26 YB R j U G C D E Q O I F B W M K A
      ·exact Zds 23 j R U E Q B G C D I J g F W M K A
      ·exact Zds 4 R j E Q g U G C D I J F B W M K A
     ·obtain R|R|R|⟨R,d⟩|R|R|R:=h.zero67
      ·exact yk 8 M R
      ·exact gk 0 m R
      ·exact Zds 20 j U R G C D I J E Q F K W M A O B
      ·exact Zds 19 j U d E Q B G C D I J g F W M K A
      ·exact ZgM 0 YB R j U C D I G E Q O F W M B A K
      ·exact Zds 23 j R U E Q B G C D I J g F W M K A
      ·exact Zds 4 R j E Q g U G C D I J F B W M K A
  ·have U:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YC,j⟩:=ugc (mix) E (by decide)
   obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (255)
   ·obtain M|⟨M,m⟩|M:=h.noGPay
    ·exact ZbE 1 O ay P M az E hz.hw YD B
    ·exact Zds 5 N m h.pay.floor U G C D I h.q.ha E n Q K l A O B
    ·obtain ⟨R,d⟩|⟨R,d⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩|⟨R,d,YF,YA⟩:=h.ucJ
     ·exact Zds 6 N d M U I E Q n av G C D h.q.ha l A O B
     ·exact Zkm 26 E M d N U G C D I J n l S W A F un
     ·exact ZgM 2 re YA J E Q hz.hw N U G C D I B F W R A
     ·exact Zds 8 N U YA G C D I E J Q n S W F B A un
     ·exact Zds 18 h.q.ha YA I E YF Q g re N U G C D W R B A
     ·exact Zds 24 M YA E N U I G C D J n l S W A un F
     ·exact Zds 7 N U YA G C D I E Q J n l S W A F un
   ·exact Zgj 17 N U h.pay.floor G C D I E Q J l S W B um P ya A
  ·have U:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YC,j⟩:=ugT (mix) E (by decide)
   exact ZcC 9 N rb U W G C D I E Q n um A l O B
  ·have U:-1024<=yJ:=by clear*-jet E h;have:=h.cz;omega
   obtain ⟨YC,j,YH⟩|⟨YC,j,YH⟩|⟨YC,j⟩:=uqo (mix) E (by decide)
   ·exact ZcC 7 N U V G C D I W E uk YE kz l S A F
   ·exact ZcC 10 j U V G C D I W E uk YE kz l S A F
   ·exact ZcC 8 N U V G C D I W YC uk YE kz l S A F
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
  have R:-1024<=yJ:=by norm_num[urn,eSpec] at jet;exact jet
  obtain ⟨C,F⟩|⟨C,F⟩|⟨C,F,P⟩|⟨C,F,P⟩|⟨C,F⟩:=cost
  obtain ⟨N,O⟩|⟨N,O,s⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;obtain Q|Q:=ubV hb0 (by decide) (-49);exact Zqd 9 M lf R F Q E S K U I h.bi l h.q.hK A g D B;exact Zmd 8 M h.pay.floor F Q R V I h.bi S E l un A K g D U B;exact Zkn 27 C F n K M R J I S V f E A D o x d U B;obtain K|K:=hf;exact Zqd 8 N F n M R J I S o m j g A K D B U;exact Zkn 27 C F n K M R J I S V f E A D o x d U B
  obtain ⟨N,O,s⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact Zqd 6 C n M R J F I S o m j g A K D B U;obtain Q|Q:=h.far1 U more C;exact Zkn 21 C n K M R J F I S V f E A D o x d U B;exact Zkn 22 C n K M R J F I S V f E A D o x d Q B;obtain ⟨N,O,s⟩|⟨N,O⟩:=umh (ucN mix hp) C (by decide);exact Zqd 13 C P n M R J S O o m j W gr her A B D;exact Zmd 11 M R h.pay.floor V P I h.bi S m j N gr hw her A B W D
  obtain ⟨N,O⟩:=uqh (ucN mix hp) C (by decide);exact Zmd 10 M R h.pay.floor V P I h.bi S C m j gr hw her A B W D
  obtain ⟨N,O⟩:=uqi (ucN mix hp) C (by decide);exact Zmd 9 M R h.pay.floor V F I h.bi S C m j gr hw her A B W D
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;specialize eqn3 I;simp only[urn,eSpec] at eqn3
  obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩:=wfv eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide);obtain J|J:=nu;exact Zqe 14 J O hs N Q C wx1 K hL d S P wx0 B A F g l W E;exact Zmd 18 N Q C O hs wx1 K hL P o s J F B wx0 A E W;obtain J|J:=nu;exact Zqe 15 J O hs N Q C wx3 K wx1 d S P wx0 B A F g l W E
  exact Zmd 19 N Q C O hs wx3 K wx1 P o s J F B wx0 A E W;obtain J|J:=nu;exact Zqe 16 J O hs N Q C wx3 K wx1 d S P wx0 B A F g l W E;exact Zmd 20 N Q C O hs wx3 K wx1 P o s J F B wx0 A E W;obtain J|J:=nu;exact Zkn 26 N Q C wx2 K lmu J O hs P d rv I ut A ue F s E;obtain V|V:=step53 k (0);obtain U|U:=step53 i (0);exact Zqd 12 N Q C wx2 K wx0 B re hk O P I A S uk U V;exact Zqd 11 N Q C wx2 K O ut uk hk hs wx0 re E I A h.q.hv.2 U;obtain U|⟨U,YG⟩:=uca nuq
  exact Zmd 21 N Q C O hs wx2 K wx0 P o s J F B U I A E;obtain j|⟨j,YF,YE,YD,YC,YA⟩:=h.vCases;exact Zqd 7 hk ue N Q C wx2 K h.bi wx0 B I A E F V j;obtain f|f:=ubS h.q.hp (by decide) (0);exact gk 12 E f rv j;exact Zqd 10 N Q C O hs wx2 K wx0 P B f E I A h.q.hv.2 YA F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-512+2*U67<=yW:=Zaf 9 y2 ur67
  have Q:=rest3 (by omega);norm_num[urn,eSpec] at Q;obtain n|n:=nu;exact Zqe 13 S ut d O hs n N y71 lmu hL Q C x P g l A F I E;obtain J|⟨J,m⟩:=uca nuq;exact Zmd 15 N Q C O hs y71 x lmu P o ie n J I B F A E;obtain V|⟨V,YK,YJ,YI,YH,YB⟩:=h.vCases;obtain U|U:=step53 k (0);exact Zmd 13 N Q C y71 x J ut ue O hk re E m I S P A U;exact Zmd 4 hk ue N Q C y71 h.bi x J m I B A E F U V;exact Zmd 14 N Q C O hs y71 x J P m I B A F rv V YB E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,YD⟩|⟨I,YD⟩|⟨I,YD⟩:=h.bucket hg
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   obtain ⟨D,P,W,YC⟩|⟨D,P,W⟩|⟨D,P,W⟩|⟨D,P⟩|⟨D,P,W,YC⟩|⟨D,P,W⟩|⟨D,P,W,_⟩|⟨D,P⟩:=one
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ,YW⟩:=wcn (extra) D (by decide)
    exact Zaa 9 E YA D B g F hw U hg
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ⟩:=wco (extra) D (by decide)
    exact Zaa 16 E YA D B g F hw U hg
   ·have f:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ⟩:=uqj (extra) D (by decide)
    exact Zmd 7 hw la D B N f K W J P av d M E A C U hg
   ·have f:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF⟩:=uqk (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (114)
    ·exact Zah 15 C D g U B R F YA E hg
    ·obtain Q|⟨Q,m,YB,o,YK,YU⟩:=h.vCases
     ·exact Zko 24 D g B av d N f K P J O U R C I A s Q
     ·exact Zko 25 D g B N f K J O P F M U A s hg m YU C
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ,YW⟩:=uql (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (101)
    ·exact Zah 20 C D g U B R F YA E hg
    ·obtain Q|Q:=step53 i (0)
     ·exact Zmd 0 D la B N f K J P YC av E d M V A U hg C
     ·obtain ⟨j,YN⟩|j|⟨j,YN,YS,YT⟩|⟨j,YN,YS,YT⟩:=h.ueM high
      ·exact Zko 27 D av B g N f K YC J I P U j F A R C Q
      ·exact Zmd 12 N f K la YC J P d av D B R ie A F j I Q
      ·exact Zko 26 D g B N f K J P YC F d j U A hg Q YN C
      ·exact Zmd 5 B h.pay.floor YS D g N f YC J P Q d j A U E C hg
   ·have f:0<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ⟩:=uqm (extra) D (by decide)
    obtain R|R:=ubS h.q.hp (by decide) (88)
    ·exact Zah 24 C D g U B R F YA E hg
    ·obtain Q|Q:=step53 i (0)
     ·obtain j|j:=ubS h.q.hp (by decide) (89)
      ·exact Zar 7 C D la B j YA U E hg Q
      ·obtain x|⟨x,YI,YR,YQ,YP,YM⟩:=h.vCases
       ·exact Zmd 1 D g B av d N f K W J O j C I A V x U
       ·exact Zmd 16 N f K W J O D M A B ie j C YI YM I V U
     ·obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
      ·obtain x|x:=step53 k (165)
       ·exact Zak 13 E D g R ie F U x
       ·exact Zmd 17 N f K W J O V d av B D I R A C x F Q
      ·exact Zkn 25 E d av g D B N f K J O W U j ya A hg Q C
   ·have f:-512<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF,YJ,_⟩:=uiO (extra) D (by decide)
    obtain ⟨R,n⟩|⟨R,n,YH,YE⟩|⟨R,n,YH,YE⟩|⟨R,n,YH,YE,YV⟩|⟨R,n,YH,YE,YV⟩:=h.ubv high
    ·exact ZnH 1 S n h.pay.floor V D B lm av uv ie N f J P W A C I
    ·obtain Q|Q:=ubS h.q.hp (by decide) (84)
     ·exact Zaj 7 C lm Q F E YA hg
     ·obtain j|j:=step53 p (834)
      ·obtain x|⟨x,YI,YR,YQ,YP,YM⟩:=h.vCases
       ·exact Zkn 24 lm YE V D YH Q B N f W J P d R yn ya A x I
       ·exact Zam 4 F YE j D S B YI I x
      ·exact ZnH 4 S YE V D YH B av N j f W J C P d A un I
    ·obtain Q|Q:=ubS h.q.hp (by decide) (84)
     ·exact Zaj 26 C F n lm Q YA hg
     ·obtain j|j:=step53 i (0)
      ·obtain x|⟨x,YI,YR,YQ,YP,YM⟩:=h.vCases
       ·obtain YL|YL:=step53 k (213)
        ·exact Zae 0 B lm D n x I j YL
        ·exact Zkn 23 B YE D N f W J I P yn ya d R A C V U x YL
       ·exact Zag 9 C YH S s YI x
      ·exact gk 9 C n F j
    ·exact Zmd 26 n YE D B lm N f V W J P ie F E d R A I
    ·exact Zmd 26 n YE D B lm N f V W J P ie F E d R A I
   ·have f:-1024<=yJ:=by clear*-jm D;omega
    obtain ⟨YG,YF⟩:=ued (extra) D (by decide)
    obtain ⟨R,n⟩|R:=se I D
    ·simp only at n
     obtain ⟨Q,m⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o,YK⟩|⟨Q,m,YB,o,YK⟩:=h.ubv high
     ·exact ZnH 2 S m h.pay.floor V D B lm av uv ie N f J O n A C I
     ·exact ZnI 0 YB o V D S B N f n J O d Q yn ya A C E I
     ·exact Zmd 24 high.w5 o B D S N f V n J O uv d Q s A C I
     ·exact Zmd 27 m o D B lm N f V n J O ie F E d Q A I
     ·exact Zmd 27 m o D B lm N f V n J O ie F E d Q A I
    ·obtain ⟨Q,m⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o⟩|⟨Q,m,YB,o,YK⟩|⟨Q,m,YB,o,YK⟩:=h.ubv high
     ·exact ZnH 3 S m h.pay.floor V R B lm av uv ie N f J O P A C I
     ·exact ZnI 1 YB o V R S B N f P J O d Q yn ya A C E I
     ·exact Zmd 25 high.w5 o B R S N f V P J O uv d Q s A C I
     ·exact ZnH 0 m o R B lm N f V P J O ie F E d Q A I
     ·exact ZnH 0 m o R B lm N f V P J O ie F E d Q A I
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   obtain l|⟨l,YO⟩|l:=hb2 I
   ·exact Zmd 22 l la B N f K O YD y av E d M s A U I C
   ·exact Zmd 2 l la B N f K YD y YO av E d M s A U I C
   ·exact ZnH 5 S V h.pay.floor l B lm av ie N f y O YD d M A I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   obtain l|⟨l,YO,Yf⟩|l:=hb3 I
   ·exact Zmd 23 l la B N f K O cm y av E d M s A U I C
   ·exact Zmd 3 l la B N f K cm y YO av E d M s A U I C
   ·exact ZnH 6 S V h.pay.floor l B lm av ie N f y O cm d M A I C
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have f:=jr (by omega)
   norm_num[urn,eSpec] at f
   exact Zmd 6 B la S lm av N I f K y O YD d M U A s C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem qBB (z:wb9) (J:ℚ) (b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E -> 0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):jyF z:=by
 have h:=pay ⟨100000500,97895237,-95070155,19699874,57493224,-77192957,-14348107,0,2919696,10,1409826,12456364,-31329219,96377,3044482,0,1765830⟩ (0) (814734) ⟨by decide,by decide,by decide,qa3⟩
 dsimp only [jyF,holds,coords,qMf,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (3258936:ℚ)/2*b
end uga.Frame
section
namespace ube.ubf
theorem zYz:Rules53 .a 512 ⟨4583640,4583640,-7919914,651485,3443079,-4094424,651438,0,3147885,-43500458,175886,1189083,-3107142,1080879,124700,0,180145⟩:=by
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
  obtain ⟨B,C,U,K⟩|⟨B,C,U,K,YC⟩|⟨B,C⟩|⟨B,C,U⟩|⟨B,C⟩|⟨B,C,U⟩|⟨B,C,U⟩|⟨B,C⟩:=cost
  obtain M|⟨M,YA,YF,YE,YD,YB⟩:=h.vCases;obtain ⟨F,S⟩|⟨F,S⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩|⟨F,S,f,s⟩:=h.ucJ;exact Zrc 12 h.q.hs ur l B ue C D K I G F A M;obtain O|O:=ubS h.q.hp (by decide) (0);obtain x|x:=step53 i (0);exact Zrc 4 n R B re C D K j F G A h.bi h.b0 M;exact Zrc 13 hz.hw B C D K Q o N n G P A x;exact Zrc 6 E h.b0 h.so B O C D K G j F A I M;exact Zer 0 R f B S C D K j F G A h.q.he.2 I M;exact Zer 0 R f B S C D K j F G A h.q.he.2 I M;exact Zer 0 R f B S C D K j F G A h.q.he.2 I M
  exact Zhw 26 f s S B R C K o I j F G A M;exact Zhw 27 f s S B R o D C K G j F M A;obtain F|F:=step53 k (3);exact Zrc 7 E kz B Q C D K M G P A un I;obtain O|⟨O,m⟩|O:=h.noGPay;exact Zer 2 C D K B O YA G P A o YB F N M;exact yk 8 YD O;exact Zer 3 O C K B Q G P YA A o N YB F I;exact Zrc 11 ur kz B Q ue C D YC P K A un I;obtain M|⟨M,YA⟩:=h.cash67;obtain F|⟨F,S⟩|F:=h.noGPay;exact Zae 10 E B F az h.so hz.hw h.b0 N V;exact yk 8 M F
  obtain ⟨O,m⟩|⟨O,m⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩|⟨O,m,d,W⟩:=h.ucJ;exact yk 8 M O;exact Zhw 24 B F m J g o Q n C G j E un A;exact Zer 1 J W C g B R n j M E N G A V;exact Zer 6 F W B J g o Q n C E G j A un;obtain x|x:=step53 p (2810);exact Zhw 25 o Q W R N B d J C j M n G A;exact Zrc 5 n R B Q J C x V G j A I un;exact Zer 4 F W B J C g Q o N uv G j A un;exact Zer 5 F W B J C G g Q o N uv j A un;exact Zbb 5 J C YA ur B R az M yn ya I G A E V;exact Zer 7 rb h.pay.floor az J U B R Q C A um o E V
  exact Zer 8 rb h.pay.floor az J C B G R Q A um o E V;exact Zrc 9 kz B l J D U G j uv A o E I;exact Zrc 8 kz B l J D U j uv C A o E I;exact Zrc 10 kz B l J D C G j uv A o E I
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
  obtain ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩:=ucN cost hp
  obtain E|E:=hf;exact ZtG 11 h.pay.floor D M Q A h.q.hK R P E O I U N K C;exact ZtG 25 B h.so E M D A h.b0 U J Q S N O I K C;obtain E|E:=hf;exact Zrq 21 h.b0 h.so B M D F E I U J P S N K C;exact ZtG 26 A h.so E M D F h.b0 U J Q S N O I K C;exact Zrq 17 h.b0 h.so B N K A D F U R P her O I C;exact Zoe 3 N K M h.pay.floor Q A B U R P hw her O I C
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step W
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,P⟩|⟨F,P,S,R⟩|⟨F,P,S,R⟩|⟨F,P,S⟩:=eqn;obtain E|E:=nu;exact ZsN 14 hs K E B hL P O F N A J j U W f D C;exact ZtG 18 O K hk hL B P E D N A F J V U W C;obtain E|E:=nu;exact ZsN 15 hs K E B P R O F N A J j U W f D C;exact ZtG 19 O K hk P B R E D N A F J V U W C;obtain E|E:=nu;exact ZsN 16 hs K E B P R O F N A J j U W f D C;exact ZtG 20 O K hk P B R E D N A F J V U W C;obtain E|E:=nu;exact ZsN 12 K lmu E hk j o V rv f O B S N I J D C
  obtain Q|⟨Q,x⟩:=uca nuq;exact ZtG 21 O K hk F B S E D N A Q J V U I C;exact Zrq 22 O s K hk o V rv F B S N J D I C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain F|F:=nu;exact ZsN 17 lmu B y K O F hs rv N A j U f n I D C;obtain E|⟨E,m⟩:=uca nuq;exact ZtG 24 O K hk lmu B y F D N A E n I V U C;obtain Q|Q:=ubS h.q.hp (by decide) (0);exact ZtG 22 O K hk E B y s D m N A n I rv Q C;exact ZtG 23 O K hk E B y m N o V n I Q f D C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,m⟩|⟨I,m⟩|⟨I,m⟩:=h.bucket hg
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨E,J,O,YA⟩|⟨E,J,O⟩|⟨E,J,O⟩|⟨E,J⟩|⟨E,J,O,YA⟩|⟨E,J,O⟩|⟨E,J,O,_⟩|⟨E,J⟩:=one;exact Zaa 10 M h.q.ha E C W D hw f hg;exact Zaa 17 M h.q.ha E C W D hw f hg;exact ZtG 13 hw la W E C s J F O N f B K un hg A;obtain V|V:=ubS h.q.hp (by decide) (230);exact ZtG 12 W la E s C Q F J N B K f V un hg A;exact Zrq 18 f W E Q F J N d uv K I V ie U A;exact ZtG 7 E W C F J YA f N B K s D un hg U A;obtain V|V:=ubS h.q.hp (by decide) (179)
  obtain S|⟨S,R,n,j,l,YG⟩:=h.vCases;obtain g|g:=ubS h.q.hp (by decide) (178);exact Zah 25 A E W f C g D h.q.ha M hg;obtain YB|⟨YB,YF⟩:=h.cash67;exact Zrq 20 f W E Q F O N d YB K U I g S A;exact ZtG 8 E W s C Q F O f I N g YB K U S A;exact Zal 3 A E j C V R hg;exact Zrq 19 f W E Q F O N d uv K I V ie U A;obtain V|⟨V,x,YI,YH,YD,YC⟩:=h.vCases;obtain ⟨S,R⟩|⟨S,R,n,j⟩|⟨S,R,n,j⟩|⟨S,R,n,j,l⟩|⟨S,R,n,j,l⟩:=h.ubv high;exact Zoe 5 P R h.pay.floor s E C lm J O D M N K I A
  exact ZtG 17 R j C E P J O N d S D K M I A;exact ZsN 13 J j E C lm yn ya O N d S R K I V A;exact Zoe 2 R j E C lm J O d S N K D M I A;exact Zoe 2 R j E C lm J O d S N K D M I A;obtain ⟨S,R⟩|⟨S,R,n,j⟩|⟨S,R,n,j⟩|⟨S,R,n,j,l⟩|⟨S,R,n,j,l⟩:=h.ubv high;exact yk 8 YD S;exact ZtG 10 C j E P J x O N B D K I V YC A;exact Zag 9 A n P U x V;exact Zad 0 ie P R x V;exact Zad 0 ie P R x V;obtain ⟨V,x⟩|V:=se I E;simp only at x;exact ZtG 14 Q h.pay.floor E P lm J s d B N I K D M A
  exact ZtG 15 Q h.pay.floor V P lm J s d B N I K D M A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain o|⟨o,YE⟩|o:=hb2 I;exact ZtG 27 o W C Q F y f N B s D un m U I A;exact ZtG 9 o W C F y YE f N B s D un m U I A;exact ZtG 16 Q h.pay.floor o P lm y s d B N m I D M A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zoe 4 P W C Q f F y N B s un D U cm I A
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain o|o:=ubV hb0 (by decide) (21);exact Zoe 0 o W C Q F y f N B s un ie I m U A;exact Zoe 1 o W C P Q f F y s un N B ie m U A
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xUa (z:wb9) (pay:∀ (d:Line53),ub6 .a 512 d -> 0<=T0 512 z d):xAB z:=by
 have h:=pay ⟨4583640,4583640,-7919914,651485,3443079,-4094424,651438,0,3147885,-43500458,175886,1189083,-3107142,1080879,124700,0,180145⟩ ⟨by decide,by decide,by decide,zYz⟩
 dsimp only [xAB,holds,coords,xLF,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zV1:Rules53 .p 128 ⟨31061123,23928725,-30254924,6193317,18267524,-24460701,-6200844,0,1991075,30254954,611012,6033309,-8554760,4000000002,312042,698351,868610⟩:=by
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
  obtain ⟨C,D,U,j⟩|⟨C,D,U,j,YF⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩:=cost
  obtain S|⟨S,YE⟩:=h.cash67;obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩:=h.ucJ;exact yk 8 S O;obtain f|f:=step53 i (0);exact Zlr 24 YA C P d D K U j A m I h.b0 B un J;exact Zlr 22 C S YA m D K U j A I o B V f J;exact Zdo 5 S n m W C P D K U j A o R I Q J;obtain f|f|f|⟨f,l⟩|f|f|f:=h.zero67;exact yk 8 S f;exact gk 0 W f;exact Zdo 5 S n m W C P D K U j A o R I Q J;exact Zdo 5 S n m W C P D K U j A o R I Q J;exact Zdo 5 S n m W C P D K U j A o R I Q J
  exact Zdo 5 S n m W C P D K U j A o R I Q J;exact Zdo 5 S n m W C P D K U j A o R I Q J;obtain f|f:=ubS h.q.hp (by decide) (0);exact Zab 21 R n f C W;exact Zoa 1 YA S m C kz o f D K U j A I Q J;exact Zdo 6 S n x m W C P o I K D U j A B J;exact ZsB 21 YA S n m x W C P I o D U j A B J;exact Zlr 25 YA C P d D K U j A I S Q un B J;exact Zlr 23 YA C P d ue D K U YF A I Q un h.pay.pole.1 j;obtain S|⟨S,YE⟩|S:=h.noGPay;exact Zae 8 F C S az YA hz.hw h.b0 s B;exact ZsB 26 E YE h.pay.floor G D A av d C P V I F s B J
  obtain O|⟨O,W⟩:=h.cash67;obtain ⟨f,l⟩|⟨f,l⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩|⟨f,l,YB,g⟩:=h.ucJ;exact yk 8 O f;exact ZsB 18 C S l E G I M d o Q uv D A m un J;obtain N|N|N|N|⟨N,YD⟩|N|N|N:=h.ucM;exact yk 8 O N;exact gk 0 l N;exact Zdo 10 O m E g I P F G D A C YB B N V J;exact ZsB 20 h.pay.floor O m N M C P E G D A I o F B J;exact ZsB 23 P N C hz.hw M d E G D A I s B m un J;exact ZsB 22 P N C YB hz.hw d I s E G F D A m un J;exact Zdo 11 O m N E G D A M C P V I o F B J
  exact Zdo 13 O m N E G M D A C P V I o F B J;exact Zdo 3 g I C P M o d R E G D A m B un J;exact Zdo 9 O m E g G D A C YB P V I o F B J;obtain N|N|N|⟨N,YD⟩|N|N|N:=h.zero67;exact yk 8 O N;exact gk 0 l N;exact ZsB 24 P O g m N M C hz.hw I o E G D A F J;exact Zdo 7 O m E YD G D A M C P V I o F B J;exact Zdo 15 O g N m E G D A C P V I o F B J;exact Zdo 12 O m N E G D A M C P V I o F B J;exact Zdo 14 O m N E G M D A C P V I o F B J;obtain N|N|N|⟨N,YD⟩|N|N|N:=h.zero67;exact yk 8 O N;exact gk 0 l N
  exact Zdo 17 O g m N M C P E G D A I o F B J;exact Zdo 7 O m E YD G D A M C P V I o F B J;exact Zdo 16 O g N m E G D A C P V I o F B J;exact Zdo 12 O m N E G D A M C P V I o F B J;exact Zdo 14 O m N E G M D A C P V I o F B J;exact Zrw 14 W C P az E G av yn ya D A O I Q F B J;exact ZsB 19 h.pay.floor az rb C P F E G m U A I um s B D;obtain S|⟨S,YE⟩|S:=h.noGPay;exact Zaq 9 F C S az YA hz.hw h.b0 s B;exact ZsB 25 E YE h.pay.floor G D A av d C P V I F s B J
  obtain ⟨O,W⟩|⟨O,W⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩|⟨O,W,n,x⟩:=h.ucJ;exact Zrw 13 W S C P az av yn ya E G D A I o F B J;exact ZsB 27 C S W E G I M d o Q uv D A m un J;exact Zdo 1 S O m x M C P hz.hw E G D A I s B J;exact Zdo 4 x I C P M o d R E G D A m B un J;exact Zdo 8 O m E x G D A C n P V I o F B J;exact Zdo 0 S x C E G M d o uv D A I Q m un J;exact Zdo 2 x C P E G D A M d o uv I Q m un J;exact Zlr 26 YA uk m C YC E K D U A I o R Q J;exact Zlr 27 YA uk m C YC E G K U A I o R Q D
  obtain S|S:=ubS h.q.hp (by decide) (31);exact Zai 8 B C YC o S;obtain O|O:=ubV hb0 (by decide) (-3);exact Zoa 0 YA uk m D O YC E G K A I o R Q J;exact Zoa 2 uv C m D YA kz o S E G K A I Q J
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain I|I:=hf;exact Zsu 23 Q F D A K h.so V N M h.q.hv.2 h.bi E I P J h.cz;exact Ziz 14 B A h.so I h.b0 Q F D K R h.q.hv.1 h.q.he.1 E S U P J h.cz;exact Zsu 22 N A h.so O Q F D C K M her gr J h.bi P h.cz;exact Zsu 20 N B h.so O A F D C K M her gr J h.bi P h.cz;exact ZoN 17 Q F h.pay.floor R O E A K B gr hw her M h.q.hv.2 h.bi h.b0 h.cz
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step U
  specialize eqn K;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨E,J⟩|⟨E,J,N,R⟩|⟨E,J,N,R⟩|⟨E,J,N⟩:=eqn;obtain D|D:=nu;exact ZpF 0 hs O D hL B hX J I W S Q E F C A j m U P;exact ZoN 18 hL B O hs hX J I o n V Q A D C E U P;obtain D|D:=nu;exact ZpF 1 hs O D J B N R I W S Q E F C A j m U P;exact ZoN 19 J B O hs N R I o n V Q A D C E U P;obtain D|D:=nu;exact ZpF 2 hs O D J B N R I W S Q E F C A j m U P;exact ZoN 20 J B O hs N R I o n V Q A D C E U P;obtain D|D:=nu
  exact Ziz 15 lmu B xmu D K N I O hs W rv Q s C F A x P;obtain f|⟨f,g⟩:=uca nuq;exact ZoN 23 E B O hs J N I o n V Q A D C f K P;exact Zsu 24 E B O hs J N I Q F rv s C A x K P
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain E|E:=nu;exact Znp 27 hs O E y xmu hX hL B d W S Q F C A j m K P;exact ZoN 1 hk O lmu B xmu y d Q E rv s V A F C K P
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨I,K,S,YE⟩|⟨I,K,S⟩|⟨I,K,S⟩|⟨I,K⟩|⟨I,K,S,YE⟩|⟨I,K,S⟩|⟨I,K,S,_⟩|⟨I,K⟩:=one;exact Zaa 8 B YG I A x V hw d hg;exact Zaa 15 B YG I A x V hw d hg;exact ZoN 12 av g s la x I A hw K D C S F d hg B N;exact Zrx 25 I A la M D C Q av B K F s W E d hg N;obtain U|U:=ubS h.q.hp (by decide) (51);obtain R|R:=step53 i (0);obtain m|m:=ubS h.q.hp (by decide) (50);exact Zar 3 YF I la A m YG d B hg R;obtain YC|⟨YC,YM⟩:=h.cash67
  obtain YJ|YJ:=step53 e (0);exact Zan 10 B la I A YG d hg U R YJ;exact ZoN 13 av la I A K C S YE m F O s un d hg YJ N;exact Zrx 26 I la U A K C S YE F YC d av un R B hg N;obtain m|m:=ubS h.q.hp (by decide) (50);exact Zah 19 YF I x d A m V YG B hg;exact ZoN 9 av I A x s K C S YE F O m g B J R N;exact ZoN 8 av I A x s K C S YE F O g U E J Q N;obtain U|U:=ubS h.q.hp (by decide) (44);exact ZoN 14 la x I A U M C K S F d W av B un hg N;obtain R|⟨R,f⟩:=h.cash67;obtain m|m:=step53 e (0)
  obtain YC|YC:=step53 k (83);exact Zak 12 B I x g d U m YC;exact Zsu 25 R s M C K S F I O J U g m YC Q N;obtain YC|⟨YC,YM,YT,YS,YR,YN⟩:=h.vCases;exact Zsu 19 I R x s M C K S F O Q J U YC m N;exact ZoN 16 M C K S F I O W A YM YN V J Q U m N;obtain m|⟨m,YW,YO,YV,YU⟩:=h.uCases;exact Zsu 18 I x M C K S F O g U E R J m Q N;exact Zrx 27 I x A M d C K S F E R Q uv B hg YO N;obtain ⟨U,l⟩|⟨U,l,YH,YD⟩|⟨U,l,YH,YD⟩|⟨U,l,YH,YD,YP⟩|⟨U,l,YH,YD,YP⟩:=h.ubv high;obtain R|⟨R,f⟩:=h.cash67;exact yk 6 U R
  exact ZoN 25 P l f av I A lm K D S F g E O Q J N;obtain R|R:=ubS h.q.hp (by decide) (42);exact ZiF 6 U YH s YD A I R P K D S F O V J B N;exact ZiF 1 U l YH s YD I A R g K D S F O Q J N;obtain ⟨R,f⟩|R|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩:=h.ueM high;exact yk 8 U R;exact ZiF 2 U l s YD O P lm I A K D S F YF R J N;exact ZoN 3 A U l s n I YB g K D S F O Q f J N;exact ZoN 26 P n A I high.w5 K D S F O g V uv s un J N;exact ZiF 3 U l s YD I A lm K D S F O g E B J N;exact ZiF 3 U l s YD I A lm K D S F O g E B J N
  obtain ⟨U,l⟩|U:=se J I;simp only at l;obtain ⟨R,f⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n,YK⟩|⟨R,f,YB,n,YK⟩:=h.ubv high;exact Ziz 13 V P f h.pay.floor av O g lm I A M yn ya D K F J N;exact ZoN 5 A R s n I f P O g M D E K F B J N;obtain m|m:=ubS h.q.hp (by decide) (42);exact ZaB 16 YF A P f lm m YG hg;exact ZoN 27 P n A I high.w5 M D K F O g V uv s un J N;exact ZiF 4 R f s n I A lm M D K F O g E B J N;exact ZiF 4 R f s n I A lm M D K F O g E B J N
  obtain ⟨R,f⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n⟩|⟨R,f,YB,n,YK⟩|⟨R,f,YB,n,YK⟩:=h.ubv high;exact ZoN 24 P f h.pay.floor av U A lm M D K F O g V B J N;exact ZoN 6 A R s n U f P O g M D E K F B J N;exact ZiF 0 P n A U high.w5 M D K F O g V uv s un J N;exact ZiF 5 R f s n U A lm M D K F O g E B J N;exact ZiF 5 R f s n U A lm M D K F O g E B J N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain j|⟨j,YA⟩|j:=hb2 J;exact ZoN 21 j A la M D C Q av B y s o W E d J N;obtain U|U:=ubS h.q.hp (by decide) (90);exact ZoN 0 j A la YA D C Q av B y s o W E d J N;exact Zsu 21 uv j x s YA D C y o O g U E J Q N;exact ZoN 10 av lm s h.pay.floor j A P M D y o O g YF J B N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain j|⟨j,YA,YI⟩|j:=hb3 J;exact ZoN 22 j A la M D C Q av B y s cm W E d J N;exact ZoN 7 x la j av P A lm YA C y YI cm W J E Q N;exact ZoN 11 av lm s h.pay.floor j A P M D y cm O g V J B N
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain ⟨j,YA⟩|⟨j,YA,YI,YL⟩|⟨j,YA,YI,YL⟩|⟨j,YA,YI,YL,YQ⟩|⟨j,YA,YI,YL,YQ⟩:=h.ubv high;exact ZoN 15 la x P lm av M D C cm y o O un E Q j N;exact Ziz 16 j s M D C la P A lm cm O y yn ya o E Q N;exact ZoN 2 A la P lm av YA M D O C cm y o s un Q N;exact ZoN 4 A j s x YA lm M D C cm y O g Q o E N;exact ZoN 4 A j s x YA lm M D C cm y O g Q o E N
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xSC (z:wb9) (pay:∀ (d:Line53),ub6 .p 128 d -> 0<=T0 128 z d):xxj z:=by
 have h:=pay ⟨31061123,23928725,-30254924,6193317,18267524,-24460701,-6200844,0,1991075,30254954,611012,6033309,-8554760,4000000002,312042,698351,868610⟩ ⟨by decide,by decide,by decide,zV1⟩
 dsimp only [xxj,holds,coords,xC0,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qgq:EvenRules53 512 ⟨30665822,27088107,-2441471,10844800,8099600,-13493336,-10824995,1192461,2706588,8995584,0,-2384914,120,0,0,0,0⟩:=by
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
  obtain G|G|G:=cost
  obtain R|⟨R,V⟩:=h.neg hz;obtain ⟨F,C⟩|⟨F,C⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩|⟨F,C,M,L⟩:=h.ucJ;exact ZcI 25 f F S E G I K J B D A;exact ZcI 24 h.q.hs O S E G I K J B D A;exact ZcI 20 I O E G C P K J D Q B A;exact ZcI 22 I P O C G E J K W Q B A;exact ZcI 21 I O E C P K J m W Q B A;exact ZcI 20 I O E G C P K J D Q B A;exact ZcI 20 I O E G C P K J D Q B A;exact ZcI 23 N S B j G V A J D K R;exact ZcI 19 I N P G E K Q B J h.q.he.1 D A;exact ZcI 18 I N S G U K B h.b0 D W A
 ·intro k r e w a H G c b v i p T u h lev hb0 D P hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨N,C,L,J,I,S,M,K,E,B,F,R,Q,O⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact ZnU 2 hw A h.pay.pole.1 D B h.so E h.q.hc h.b0 h.q.hi C h.q.hv.1;exact Zoz 27 h.so h.pay.pole.1 D B A hw C h.bi h.q.hc h.q.he.2 h.q.hi h.q.hv.1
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
  have hw:r+1<=w:=high.hw
  obtain ⟨L,la,lb⟩:=h.peak high.toHigh53
  obtain N|N:=ubV hb0 (by decide) (2)
  obtain B|B:=ubS h.q.hp (by decide) (204);exact Zoz 26 h.so A K la D N J M B F h.b0 O C;exact ZnU 0 h.q.he.1 N A K h.so B J h.b0 M O I C;obtain B|⟨B,E⟩|⟨B,E⟩|⟨B,E⟩:=h.bucket O;exact ZnU 1 h.q.he.1 high.w5 A N D L P J Q h.q.hc h.bi I B;exact Zoz 23 L A K D la h.so J F E B h.b0 I C;exact Zoz 24 L A K D la h.so J F M B h.b0 I C;exact Zoz 25 L A K D la h.so J F M E h.b0 I C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VaI (z:wb9) (pay:∀ (d:Line53),ub6 .even 512 d -> 0<=T0 512 z d):xYa z:=by
 have h:=pay ⟨30665822,27088107,-2441471,10844800,8099600,-13493336,-10824995,1192461,2706588,8995584,0,-2384914,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qgq⟩⟩
 dsimp only [xYa,holds,coords,jr5,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zCh:EvenRules53 1024 ⟨66852068,18043588,-47341797,13540876,10130147,-5627796,-13523802,324739,20305580,43141599,0,-649470,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨L,E,m,f,W,d,n,j,o,F,V,N,x,s⟩:=h.basics
  have A:=h.pay.pole.1
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨G,O,D,K,I,M,g⟩:=h.noG hz
  obtain C|C|C:=cost
  obtain B|⟨B,U,S,R,Q,P⟩:=h.vCases;exact Zcf 16 D hz.hw A F L C h.so h.bi E B J;exact Zcf 18 h.q.hi A F C h.so G K h.bi E B J;exact Zcf 15 h.so hz.hw A M C D G h.bi N E h.q.he.1 J;exact Zcf 17 h.q.hi I A F C h.so G K h.bi E J
 ·intro k r e w a H G c b v i p T u h lev hb0 E D hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨O,C,L,J,I,S,M,K,N,B,F,R,Q,P⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain A|A:=ubV hb0 (by decide) (0)
  exact ZtB 20 A h.pay.pole.1 E B h.so C h.q.hr h.q.hc D h.bi h.q.hi h.q.he.1;exact ZtB 18 h.so h.pay.pole.1 E B A hw D h.q.he.1 C h.q.hc h.bi h.q.hi
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨R,B,O,M,L,U,P,N,Q,F,K,J,E,S⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have D:=high.hi
  have C:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨I,la,lb⟩:=h.peak high.toHigh53
  obtain A|A:=ubV hb0 (by decide) (2)
  exact ZtB 17 high.eq h.pay.pole.1 F la A h.so B C h.bi h.q.hi E h.q.he.1 D;exact ZtB 19 h.q.he.1 D high.w5 h.pay.pole.1 A high.eq I E C J B h.bi h.q.hi
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Fp5 (z:wb9) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0<=T0 1024 z d):jr9 z:=by
 have h:=pay ⟨66852068,18043588,-47341797,13540876,10130147,-5627796,-13523802,324739,20305580,43141599,0,-649470,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zCh⟩⟩
 dsimp only [jr9,holds,coords,jxK,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zYD:EvenRules53 64 ⟨111838556,73643864,-113613805,32570423,24236604,-56806887,-32864217,10571819,8921527,61458585,0,-10461227,120,0,0,0,0⟩:=by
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
  obtain L|L|L:=cost
  obtain F|⟨F,x,s,o,n,W⟩:=h.vCases;obtain ⟨K,D⟩|⟨K,D⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩|⟨K,D,E,M⟩:=h.ucJ;exact Zbr 16 f F V I L S R G A P B K;obtain J|J:=ubS h.q.hp (by decide) (0);exact Zbr 15 h.q.hs R L I J G A B O Q h.q.hv.1;exact Zbr 10 L D h.so B O Q P J C G A F;exact Zbr 11 D E L I C F B O Q P G A;obtain J|J:=ubS h.q.hp (by decide) (0);exact Zab 21 C E J L D;exact Zbr 9 L S h.so B O Q P J C G A F;exact Zbr 11 D E L I C F B O Q P G A;exact Zbr 11 D E L I C F B O Q P G A
  exact Zbr 11 D E L I C F B O Q P G A;exact Zbr 13 R B L h.so N W G j m F A;exact Zbr 14 h.q.he.1 hz.hw I L S G A O N R P B;exact Zbr 12 U R L h.so f B N j C G A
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
  obtain M|M:=ubV hb0 (by decide) (0)
  obtain K|K:=step53 k (0);obtain D|D:=ubV hb0 (by decide) (-1);exact ZsH 22 J I N B D Q A L W S F E;exact ZtQ 3 L J I Q D h.q.he.1 B R S h.q.hr h.q.hv.1 K;obtain D|D:=step53 k (1);obtain C|⟨C,n,P,m,j,O⟩:=h.vCases;exact ZsH 24 J I h.q.he.1 R A B M Q L E K C;exact ZsH 21 J I Q L N B E A O D C P;obtain C|C:=ubS h.q.hp (by decide) (0);exact ZsH 23 J I f M C h.q.he.2 B A L D F E;exact ZsH 25 M J Q V C N F I U B A L E;exact ZsH 15 Q J M hw V I U N B A L F E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  obtain U|⟨U,s,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain F|F:=ubV hb0 (by decide) (2);obtain M|M:=ubS h.q.hp (by decide) (25);exact ZsH 14 Q la F B M f O K W A h.b0 d o;obtain C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩:=h.bucket o;obtain I|I:=ubV hb0 (by decide) (1);exact ZsH 5 B n Q I hw h.b0 W A L f O o K;obtain P|P:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsH 26 W A L I N B P g M E D U C;exact ZsH 7 B F Q E W A L P ya N D o U;exact ZsH 6 B n Q F hw h.b0 W A f S O C K;exact Zaa 21 K O Q B J F hw h.b0 C;exact Zaa 22 K O Q B J F hw h.b0 C
  obtain M|M:=ubS h.q.hp (by decide) (21);obtain C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩:=h.bucket o;obtain I|I:=step53 e (0);exact Zad 20 K n m O o M I;obtain P|P:=step53 k (53);obtain R|R:=step53 i (0);exact Zak 2 B m F I C P R;exact ZtQ 2 F B m f g L W un N I C J R;exact ZsH 16 f B m M I L W un C P N D U;exact Zal 22 j m M J K O C;exact Zal 23 j m M J K O C;exact Zal 24 j m M J K O C;obtain C|⟨C,S⟩|⟨C,S⟩|⟨C,S⟩:=h.bucket o;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0)
  exact ZsH 27 W A L F N B I g M E D U C;obtain P|P|P:=high.step66 (0) D E A;obtain R|R:=step53 i (0);obtain l|l:=step53 k (53);exact Zap 4 E m B F C R l;exact ZtQ 1 W P B m I g L E C l N h.b0 U;exact ZsH 20 L W un g B F high.w5 M N n J C R;exact Zac 5 ya I P;obtain R|R:=ubS h.q.hp (by decide) (22);exact ZsH 13 m F high.w5 R n N W A L g C P U;exact ZtQ 0 W A L g B F high.w5 N D R E C U;exact ZsH 11 m f B V Q W A S C E N U D;obtain I|I:=ubV hb0 (by decide) (7);exact ZsH 9 B I Q E W A f O d N D U C
  exact ZsH 12 m f B V Q W A d C E N U D;exact ZsH 17 f Q B m av W d S A E N D U;obtain F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩:=h.bucket o;obtain M|M:=ubV hb0 (by decide) (2);obtain C|C:=ubS h.q.hp (by decide) (25);exact Zag 4 j Z3 M B C s o;obtain I|I:=ubV hb0 (by decide) (1);exact Zab 9 o Z3 B s I hw;exact ZsH 18 L A f I B C n U Z5 N s F D;obtain C|C:=ubS h.q.hp (by decide) (21);exact Zch 9 j J V B s C o U;exact ZsH 19 L A f M B C n U Z5 N s F D;exact ZsH 3 B Q V n f s x F A U N Z5 D
  obtain M|M:=ubV hb0 (by decide) (7);exact ZsH 8 B M Q n J A f d s Z5 N F D;exact ZsH 10 B M V n A f d Z5 N D s F U;exact ZsH 4 B Q V n f s d x A U N Z5 D
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vwv (z:wb9) (pay:∀ (d:Line53),ub6 .even 64 d -> 0<=T0 64 z d):joo z:=by
 have h:=pay ⟨111838556,73643864,-113613805,32570423,24236604,-56806887,-32864217,10571819,8921527,61458585,0,-10461227,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zYD⟩⟩
 dsimp only [joo,holds,coords,jxJ,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zPM:EvenRules53 32 ⟨22309619,10869045,-37917310,11450834,7507947,-12257733,-10858332,0,2758005,19612422,0,2696710,120,0,0,0,0⟩:=by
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
  obtain I|I|I:=cost
  obtain E|E:=ubS h.q.hp (by decide) (0);obtain M|⟨M,W⟩:=h.neg hz;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain ⟨D,G⟩|⟨D,G⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩|⟨D,G,L,S⟩:=h.ucJ;exact ZbO 20 V I P R s Q F B D O;obtain K|K:=step53 i (0);exact ZbO 26 B o I R J E h.q.hr F O K;obtain U|U:=step53 k (-1);exact ZbO 21 P Q K I B A O h.q.hr U J;exact ZbO 24 B A O I E F Q n U K;exact Zab 21 C L E I G;exact Zab 21 C L E I G;exact Zab 21 C L E I G;exact Zab 21 C L E I G
  exact Zab 21 C L E I G;obtain D|D:=step53 i (0);exact ZtZ 5 B A I R E h.limit O N f J F D;obtain K|K:=step53 k (-1);exact ZbO 21 P Q D I B A O h.q.hr K J;exact ZbO 24 B A O I E F Q n K D;exact ZbO 23 B V E I j F h.q.hi A M O;obtain M|⟨M,W,YB,YA,l,g⟩:=h.vCases;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZtZ 4 I P x F Q E B A D d O M;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2)
  exact ZbO 19 I P B A F Q E C O M;exact ZbO 19 I P B A F Q E C O M;exact ZtZ 3 I P B A h.limit N f F Q M O C;obtain N|N:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZbO 22 B I P F Q m h.q.hi A O M;exact Zac 3 f N W;exact ZbO 27 hz.hw R I P B A O F n J;exact ZbO 25 B I P F m Q C A O J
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
  obtain P|P:=ubV hb0 (by decide) (-1)
  exact Ztx 17 M B P N A K O V E J L;obtain I|⟨I,j,R,Q,f,W⟩:=h.vCases;obtain C|C:=ubV hb0 (by decide) (0);obtain F|F:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain D|D:=step53 k (0);exact Ztx 23 h.q.hs C M N S K O B A L I;exact Ztx 18 M B C N K J A L h.q.he.1 D I;obtain D|D:=step53 e (0);exact ZgG 15 C M N O D B h.limit K J A F U L;exact Ztx 19 C M N B A K E S L I D;exact Ztx 13 N M C hw K O E B A L I;obtain C|C:=ubV hb0 (by decide) (0);obtain F|F:=step53 k (1);exact gk 7 P R Q F
  obtain D|D:=ubS h.q.hp (by decide) (0);exact Ztx 15 M B A L C D O K F E J;exact Ztx 20 C M N B A K L D O I J;exact Ztx 12 N M C hw B A L K O E J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨n,la,lb⟩:=h.peak high.toHigh53
  obtain U|⟨U,d,Z2,Z3,Z4,Z5⟩:=h.vCases
  obtain K|K:=ubV hb0 (by decide) (2);obtain D|D:=ubS h.q.hp (by decide) (12);exact ZgG 13 la Q K W D B yn s A O m F o;obtain L|L:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);obtain P|P:=step53 e (0);obtain M|M:=step53 k (19);exact Ztx 14 Q E D W I A O m o M F;exact ZgG 19 m B K Q L ay A O E W P M I;exact ZgG 16 K m B Q L ay A E N O U D P;exact ZgG 9 B K Q E W F C A O L s m o;obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket o;obtain L|L:=ubS h.q.hp (by decide) (10);exact Ztx 16 o J A O K E S N L x F
  obtain P|P:=ubS h.q.hp (by decide) (12);obtain M|M|M:=high.step66 (1) I C A;obtain V|V:=ubS h.q.hp (by decide) (11);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZrI 19 M K B n V E W J A O D U;exact ZgG 11 n K R V J ut D O f s E N U;obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (3);obtain l|l:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZgG 17 M E I J O K B l ay V C U D;obtain g|g:=step53 i (0);exact ZgG 18 R M K B P J O D E l s U g
  exact ZgG 14 J ut K B V W F E O f ay D g;exact ZbE 23 x R B P N F f s o;obtain V|V:=ubS h.q.hp (by decide) (11);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact ZrI 16 C K B n V E W J A O D U;exact ZgG 10 n K B V J ut D E O f s N U;exact ZrI 17 J A O K E I B M V C U D;exact Zch 20 x R B P N F o M;obtain M|M|M:=high.step66 (2) I C A;exact Ztx 22 M K R P E W C J O U D;exact ZrI 18 J A O K E I B M P C U D;exact ZrI 8 B K R M J A O E W C U D;exact ZrI 15 n B S Q E W F j D C A O
  obtain L|L:=ubV hb0 (by decide) (8);obtain P|P:=ubS h.q.hp (by decide) (31);exact Zal 25 x n P N F h.q.ha D;exact Ztx 21 L S Q E W C A O m D F;exact ZrI 14 n B L R A m E W C O D U;obtain L|L:=ubV hb0 (by decide) (13);exact ZrI 13 n B L la Q E W C A O j U;exact ZgG 12 n m B L Q yn s E W C A O U;obtain K|K:=ubV hb0 (by decide) (2);obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZrI 6 B K Q E W I A O m U d o;exact Zac 3 s D d;obtain D|⟨D,j⟩|⟨D,j⟩|⟨D,j⟩:=h.bucket o
  exact ZrI 9 B K S J A W E I O d D U;exact ZrI 11 B S Q d j D E W I A O U;obtain L|L:=ubV hb0 (by decide) (7);exact ZrI 7 B L Q E W I A O m U d D;exact ZrI 10 B L S A m W E I O d D U;exact ZrI 12 B S Q d m j E W I A O U
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vou (z:wb9) (pay:∀ (d:Line53),ub6 .even 32 d -> 0<=T0 32 z d):jhw z:=by
 have h:=pay ⟨22309619,10869045,-37917310,11450834,7507947,-12257733,-10858332,0,2758005,19612422,0,2696710,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,zPM⟩⟩
 dsimp only [jhw,holds,coords,xXL,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zOB:MixRules62 .aux 256 ⟨25198570,500,-82582761,19260983,22030523,-41291366,-5937134,0,4000000010,123874182,0,8399360,-17563904,5213226,1082186,0,65756⟩ 842897:=by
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
  obtain ⟨B,C,YD,P⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩|⟨B,C⟩:=cost
  obtain ⟨W,I,s,V⟩|⟨W,I,s,V,YC⟩:=uqn (mix) B (by decide);obtain U|⟨U,YB,YH,YG,YF,YE⟩:=h.vCases;obtain ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩:=h.ucJ;exact ZfA 13 O B f E j R P C V G Q K o A;obtain YA|YA:=step53 i (0);exact ZfA 22 h.q.hK B O re P n o V C G E U YA A;obtain l|l:=step53 k (-1);exact ZfA 19 P V C G D uk f j J W M l K A;exact ZfA 20 P n o V C G B M E l j J YA A;exact Zes 3 f B N S O E j P n o V C G U A;exact Zes 3 f B N S O E j P n o V C G U A
  exact Zes 3 f B N S O E j P n o V C G U A;exact Zes 3 f B N S O E j P n o V C G U A;exact Zes 3 f B N S O E j P n o V C G U A;exact ZfA 14 d B R E j kz P V C G D o U A;exact ZfA 23 re O B f R j E P C YC V D o A;obtain ⟨W,I⟩|⟨W,I,s⟩:=uhz (mix) B (by decide);obtain U|⟨U,YB⟩|U:=h.noGPay;exact Zae 9 x B U az f hz.hw h.b0 J K;exact ZfA 25 hz.hw R B E O j C I F M G x U A;obtain ⟨Q,N⟩|⟨Q,N⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩|⟨Q,N,S,m⟩:=h.ucJ;exact ZfA 21 C I F R B O M G j E J K Q A
  exact Zes 4 d B N h.limit R E j C I F G n uv o A;exact ZfA 18 M B O R C I F G n E J K o A;exact ZfA 18 M B O R C I F G n E J K o A;exact ZfA 18 M B O R C I F G n E J K o A;exact ZfA 18 M B O R C I F G n E J K o A;exact ZfA 18 M B O R C I F G n E J K o A;exact ZfA 24 hz.hw R B E O j C s F M I x D A
  obtain ⟨W,I⟩:=ugc (mix) B (by decide);exact ZfA 26 hz.hw R B E O j C I F M G x D A
  obtain ⟨W,I⟩:=ugT (mix) B (by decide);exact ZfA 27 hz.hw R B E O j C I F M G x D A;obtain ⟨W,I,s⟩|⟨W,I,s⟩|⟨W,I⟩:=uqo (mix) B (by decide);exact ZfA 16 d f C B g kz j E n D s F G A;exact ZfA 15 d f C B g kz j E n D s F I A;exact ZfA 17 d f C W g kz j E n D I F G A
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
  obtain ⟨B,D⟩|⟨B,D⟩|⟨B,D,K⟩|⟨B,D,K⟩|⟨B,D⟩:=cost
  obtain ⟨F,E⟩|⟨F,E,M⟩:=ulh (ucN mix hp) B (by decide);obtain U|U:=hf;exact ZsU 8 D E J h.so f S Q A O C R U I P N;exact Ztq 24 B D h.so U J E j R O h.q.hv.1 Q A V W C P N;exact ZsU 9 F D h.so S A J M Q R O C I gr P N
  obtain ⟨F,E,M⟩:=uet (ucN mix hp) B (by decide);exact ZsU 4 B h.so D S A J M Q R O C I gr P N;obtain ⟨F,E,M⟩|⟨F,E⟩:=umh (ucN mix hp) B (by decide);exact ZsU 13 B K h.so S A E M Q R O C I gr P N;exact ZsU 12 C O K S A E J Q F hw gr R I P N
  obtain ⟨F,E⟩:=uqh (ucN mix hp) B (by decide);exact ZsU 11 C O K S A E J Q B hw gr R I P N
  obtain ⟨F,E⟩:=uqi (ucN mix hp) B (by decide);exact ZsU 10 C O D S A E J Q B hw gr R I P N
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain E|E:=h.step Q
  specialize eqn E;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 E;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;obtain N|N:=ubS h.q.hp (by decide) (134);exact Ztp 24 I J hk D P N wx1 hL wx3 F A j wx0 U V O Q C;exact ZsU 6 hk J wx1 W A hL wx3 F I E P K N B C;exact ZfD 16 hk J wx1 W A hL wx3 F I D P K wx0 B Q C;obtain D|D:=nu
  exact Ztp 22 D hk J wx3 wx1 wx7 j I P O F wx0 A U V Q B C;exact ZfD 17 hk J wx3 W A wx1 wx7 F I D P K wx0 B Q C;obtain D|D:=nu;exact Ztp 23 D hk J wx3 wx1 wx7 j I P O F wx0 A U V Q B C;obtain N|N:=step53 k (42);exact Zoj 4 I J hk D P wx3 W A wx7 wx1 F wx0 Q N O C;exact ZfD 27 B P wx3 W A wx7 wx1 F hk D wx0 Q I N K C;obtain D|D:=nu;exact Ztp 20 hk lmu D J wx2 wx5 F f U V I P K h.q.hr A E B C;exact ZsU 7 hk J wx2 wx0 wx5 F A f h.q.hr I E P B K C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-768+3*U67<=yT:=Zaf 7 y um67
  have w71:-1024+2*U67<=yW:=Zaf 5 y2 ur67;obtain S|S:=nu;exact Ztp 21 y71 w71 lmu S J hs f j I P O F A U V B m E;exact ZfD 15 hk J y71 lmu w71 F S I f P K A n B m E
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩:=h.bucket d
  specialize one I;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY I;simp only[Main,ubq,auxSpec] at extra;obtain ⟨B,J,F,YB⟩|⟨B,J,F⟩|⟨B,J,F⟩|⟨B,J⟩|⟨B,J,F,YB⟩|⟨B,J,F⟩|⟨B,J,F,_⟩|⟨B,J⟩:=one
  obtain ⟨s,f,O,YF⟩:=wcn (extra) B (by decide);exact Zaa 9 K h.q.ha B A R h.q.hv.2 hw h.b0 d
  obtain ⟨s,f,O⟩:=wco (extra) B (by decide);exact Zaa 16 K h.q.ha B A R h.q.hv.2 hw h.b0 d
  obtain ⟨s,f,O⟩:=uqj (extra) B (by decide);exact ZfD 23 R la av B A hw j F J O M C h.b0 d K D
  obtain ⟨s,f⟩:=uqk (extra) B (by decide);exact ZfD 22 R B la A av J N f Q j K M C d E D
  obtain ⟨s,f,O,YF⟩:=uql (extra) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (102);exact ZfD 24 la R B j A P YB YF J M C av d K o D;exact ZsU 5 B R YB x C J YF M Q I j n P E D
  obtain ⟨s,f,O⟩:=uqm (extra) B (by decide);obtain P|P:=ubS h.q.hp (by decide) (89);exact ZfD 25 la R B j A P F O N M C av d K o D;obtain ⟨V,U⟩|V|⟨V,U,m,YA⟩|⟨V,U,m,YA⟩:=h.ueM high;exact ZfD 14 B av A R F N O M I V Q j n P E D;exact Zoj 1 F x C O N M B Q A V P j E n I D;exact ZfD 13 B R A F x o N O Q j n M d U E D;obtain ⟨S,l⟩|⟨S,l,YE,YD⟩|⟨S,l,YE,YD⟩|⟨S,l,YE,YD,YG⟩|⟨S,l,YE,YD,YG⟩:=h.ubv high;exact yk 8 V S;exact ZfD 21 A m B R Q F x o O N M h.b0 h.q.he.2 K d D
  exact ZfD 21 A m B R Q F x o O N M h.b0 h.q.he.2 K d D;exact Zoj 3 m l A B R j F x o O N M h.b0 d K D;exact Zoj 3 m l A B R j F x o O N M h.b0 d K D
  obtain ⟨s,f,O,_⟩:=uiO (extra) B (by decide);obtain P|⟨P,YC,YL,YK,YJ,YI⟩:=h.vCases;obtain ⟨V,U⟩|⟨V,U,m,YA⟩|⟨V,U,m,YA⟩|⟨V,U,m,YA,YH⟩|⟨V,U,m,YA,YH⟩:=h.ubv high;exact Zoj 8 W av B A lm F J O M V Q j I P E D;obtain S|S:=ubS h.q.hp (by decide) (85);exact Ztq 22 A lm Q B U S F x o J O M d yn ya P D;exact ZfD 26 n A B U Q F x o O J M S I E P D;exact Ztq 23 F x o O J M B A lm yn ya Q U n I P D;obtain S|S:=ubS h.q.hp (by decide) (85);exact Zak 24 K A U lm S j h.q.hv.2 d
  exact Zoj 0 F x o J O M B A lm S Q j I E P D;exact Zoj 2 U B A lm F x o J O M Q I j P E D;exact ZfD 18 A B W F J O M YC C YI Q I j n P D
  obtain ⟨s,f⟩:=ued (extra) B (by decide);obtain ⟨P,YC⟩|P:=se I B;simp only at YC;exact ZfD 19 A B W lm av Q j YC N f x C M I E D;exact ZfD 20 A P W lm av Q j J N f x C M I E D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoj 5 W R A lm Q av j y y2 N M C o E g I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoj 6 W R A lm Q av j y y2 N M C o E cm I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;exact Zoj 7 W R A lm Q av j y y2 N I M C o E g
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem VtB (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=T0 256 z d+C*z.mix):jEM z:=by
 have h:=pay ⟨25198570,500,-82582761,19260983,22030523,-41291366,-5937134,0,4000000010,123874182,0,8399360,-17563904,5213226,1082186,0,65756⟩ (842897) ⟨by decide,by decide,by decide,zOB⟩
 dsimp only [jEM,holds,coords,jh1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zOb:Rules53 .p 32 ⟨125608619,92852946,-149337126,44818924,48173981,-88375561,-31036480,-1154299,7916151,116216591,0,9723021,-22698010,36074,1437841,2478775,1591086⟩:=by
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
  obtain ⟨B,A,G,Q⟩|⟨B,A,G,Q,s⟩|⟨B,A⟩|⟨B,A,G⟩|⟨B,A⟩|⟨B,A,G⟩|⟨B,A,G⟩|⟨B,A⟩:=cost
  obtain M|⟨M,j,YD,YC,YB,YA⟩:=h.vCases;obtain o|o:=ubS h.q.hp (by decide) (0);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqO 0 U f O P B V S A Q G D E K F I;exact ZcS 20 S A Q O B P U C f R G D E K F I;exact ZcS 27 l B m h.so S C R A G Q D K F o W M;exact ZcS 21 S R A Q j G D E K B O g x kz F M;exact ZcS 19 h.so C O B P U Q R A s G D E I K F;obtain M|⟨M,j⟩|M:=h.noGPay;exact ZcS 14 O M m C B P hz.hw K S U h.q.he.1 R J A N D;exact ZcS 23 n C O B P U S J R A N D M K F I
  exact ZcS 22 n C O B P U S J R A N D E K F I;obtain M|⟨M,j⟩|M:=h.noGPay;exact ZcS 15 O M m C B P hz.hw K A U h.q.he.1 R J G N D;exact ZcS 25 n C O B P U A J R G N D M K F I;exact ZcS 24 n C O B P U A J R G N D E K F I;exact ZcS 26 n C O B P U S J R A N D E K F I;exact ZcS 16 h.so d m C B V S R J A G D K x W F;exact ZcS 17 h.so d m C B V A R J N G D K x W F;exact ZcS 18 h.so d m C A B V S R J N D K x W F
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
  obtain ⟨B,A⟩|⟨B,A,C⟩|⟨B,A,C⟩|⟨B,A⟩:=ucN cost hp
  obtain F|F:=hf;exact Zmb 27 h.cz P K A h.so S I E h.bi D J M N h.q.hv.2 F h.q.hi O;exact Zop 5 B A F h.so h.cz P h.b0 I E U h.q.ha D J h.q.hi h.q.he.1 R O;exact Zmb 22 M A Q h.so h.cz K I P E C J N her gr O h.bi h.b0;exact Zmb 25 M ef B Q h.so K J gr her N h.cz I A C E h.bi h.b0;exact Zop 4 h.cz K J gr B hw her P I A E D M N h.q.hv.2 h.bi h.b0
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨B,E⟩|⟨B,E,J,P⟩|⟨B,E,J,P⟩|⟨B,E,J⟩:=eqn;obtain D|D:=nu;exact Ztb 4 D hk N O h.b0 R hL E hX B F W j A C K S U;exact Ztb 0 hk N O Q R hL hX E V f S F h.bi A D B C U;obtain D|D:=nu;exact Ztb 5 D hk N O h.b0 R E P J B F W j A C K S U;exact Ztb 1 hk N O Q R E J P V f S F h.bi A D B C U;obtain D|D:=nu;exact Ztb 6 D hk N O h.b0 R E P J B F W j A C K S U;exact Ztb 2 hk N O Q R E J P V f S F h.bi A D B C U
  exact Zmb 16 hk N O Q R B E J F n rv h.q.hr h.bi A K C I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;obtain B|B:=nu;exact Ztb 7 B hk N O h.b0 lmu y xmu hX R A W m V K C j I;exact Ztb 3 hk N O Q R lmu xmu y B V o h.q.hr S h.bi A m I C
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
  have hw:r+1<=w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩:=h.bucket hg
  specialize one E;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨B,C,F,x⟩|⟨B,C,F⟩|⟨B,C,F⟩|⟨B,C⟩|⟨B,C,F,x⟩|⟨B,C,F⟩|⟨B,C,F,_⟩|⟨B,C⟩:=one;exact Zaa 6 V P B A f h.q.hv.2 hw h.b0 hg;exact Zaa 13 V P B A f h.q.hv.2 hw h.b0 hg;exact Zmb 26 hw ie f B A O j J C F l D I h.b0 P V hg;exact Zmb 15 B A f O U h.b0 j C J D l P I M K un hg;obtain N|N:=ubS h.q.hp (by decide) (12);exact Zop 3 O j C F x l D f h.b0 I B A N h.q.he.2 V P hg;exact Zmb 19 l B d A f O j C F x D S N ie K E M
  obtain N|N:=ubS h.q.hp (by decide) (11);obtain R|⟨R,W,s,o,YB,YD⟩:=h.vCases;obtain m|m:=step53 e (0);exact Zam 17 V B f ie h.b0 A P hg N m;exact Zmb 20 l B A la f M d O U j F C D h.b0 R hg m;exact Zal 1 h.q.he.2 B o A N W hg;exact Zmb 21 l B d A f O j U C F D S N ie K E M;obtain N|⟨N,YA,YG,YF,YE,YC⟩:=h.vCases;obtain ⟨R,W⟩|⟨R,W,s,o⟩|⟨R,W,s,o⟩|⟨R,W,s,o,YB⟩|⟨R,W,s,o,YB⟩:=h.ubv high;exact Zop 6 Q l B A g O j J C F D S M R K E N;obtain m|m:=ubS h.q.hp (by decide) (10)
  exact Zop 9 R s d B S Q g m O j C J F D P E V;exact Zmb 18 A R d B W O j C F J D S m K M E N;exact Zop 7 R d O j C F J B A g P D W S M E N;exact Zop 8 R W d B A g O j J C F D S ie K E N;exact Zop 8 R W d B A g O j J C F D S ie K E N;exact Zmb 17 A B Q O j J C F D I YA YC S ie M E N;obtain ⟨N,YA⟩|N:=se E B;simp only at YA;exact Zmb 23 uv high.w5 g d A B Q ie O j U J C D S M E;exact Zmb 24 uv high.w5 g d A N Q ie O j U J C D S M E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zop 0 O j U J l f Q A g y P S I n E K M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zop 1 O j U J l f Q A g y P S I cm E K M
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zop 2 O j U J l f Q A g cm y P S I n K M
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem Vge (z:wb9) (pay:∀ (d:Line53),ub6 .p 32 d -> 0<=T0 32 z d):jDV z:=by
 have h:=pay ⟨125608619,92852946,-149337126,44818924,48173981,-88375561,-31036480,-1154299,7916151,116216591,0,9723021,-22698010,36074,1437841,2478775,1591086⟩ ⟨by decide,by decide,by decide,zOb⟩
 dsimp only [jDV,holds,coords,jfn,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem qgg:EvenRules53 256 ⟨49832273,49832273,-52962933,24863159,18698389,-43561408,-24968661,4786871,4000000010,83930063,0,-9573734,120,0,0,0,0⟩:=by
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
  obtain P|P|P:=cost
  obtain F|⟨F,s⟩:=h.cash67;obtain ⟨E,J⟩|⟨E,J⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩|⟨E,J,O,W⟩:=h.ucJ;exact yk 8 F E;obtain D|D:=step53 i (0);obtain M|M:=ubS h.q.hp (by decide) (0);exact Zhh 27 f G h.bi U P L M j F A B;exact Zhh 19 P J N j F A h.bi R M C G B;obtain M|M:=step53 k (-1);exact Zda 1 h.pay.pole.1 x R J N M G f n A D B;exact Zda 2 j P J U F R n S M D B;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D P J;exact Zhh 21 K V N L j F A R G D C B
  obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D P J;exact Zhh 21 K V N L j F A R G D C B;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D P J;exact Zhh 21 K V N L j F A R G D C B;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D P J;exact Zhh 21 K V N L j F A R G D C B;obtain D|D:=ubS h.q.hp (by decide) (0);exact Zab 21 C O D P J;exact Zhh 21 K V N L j F A R G D C B;obtain E|⟨E,J,O,W,l⟩:=h.uCases;obtain D|D:=ubS h.modT (by decide) (0);exact Zac 2 F D E
  obtain M|M:=ubS h.modT (by decide) (1);obtain Q|Q:=step53 i (0);obtain I|I:=ubS h.q.hp (by decide) (0);obtain o|o:=step53 e (0);exact Zda 4 D U m g hz.hw Q d I o B;exact Zhh 24 G o D h.bi U P L I E A B;exact Zda 8 h.bi N D G V P L I E R A B;obtain I|I:=step53 k (-1);exact Zda 5 D U E f N G n Q I A B;exact Zda 3 D P V U R E n S I Q B;obtain Q|Q:=step53 i (0);obtain I|I:=ubS h.q.hp (by decide) (0);exact Zhh 26 f G M h.bi U P L I E A B;exact Zda 9 h.bi M V N L A E R G I C B
  obtain I|I:=step53 k (-1);exact Zda 7 M U E f N G n Q I A B;exact Zda 6 M P V U R E n S I Q B;obtain D|D:=ubS (show (a-a%2)%2=0 by omega) (by decide) (1);exact Zhh 25 f K F V P m D R A E B;exact Zhh 20 K F D P N x G uv C E B;obtain F|⟨F,s⟩|F:=h.noGPay;exact Zae 26 h.q.he.1 N F V P hz.hw G S A;exact Zhh 22 K hz.hw F m P L V U R A B;exact Zhh 23 K hz.hw j m P L V U R A B;exact Zda 0 h.pay.pole.1 U P N G n C x K d B
 ·intro k r e w a H G c b v i p T u h lev hb0 F M hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,W,f,O,L,s,P,V,j,K,U,N,o,n⟩:=h.basics
  have B:=h.q.he.1
  have I:=h.q.hi
  have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain D|⟨D,x⟩:=h.cash67
  exact ZtR 16 F K O D h.so M hw I h.q.hr h.b0 B J;obtain A|⟨A,S,E,R,Q⟩:=h.uCases;exact ZtR 13 D F K h.so M hw I A h.q.hr h.b0 B J;obtain C|C:=ubV hb0 (by decide) (0);exact ZtR 7 I D F C h.so P h.b0 N E L B A J;exact ZtR 1 h.so D F C hw I h.b0 N E L A B J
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
  have hw:r+1<=w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  obtain ⟨O,W⟩|⟨O,W,l,Z3⟩|⟨O,W,l,Z3⟩|⟨O,W,l,Z3,Z4⟩|⟨O,W,l,Z3,Z4⟩:=h.ubv high.toHigh53
  obtain J|J:=ubV hb0 (by decide) (2);obtain F|⟨F,YF,YE,YM,YL⟩:=h.uCases;obtain E|E:=ubS h.q.hp (by decide) (102);obtain I|I:=ubS h.modT (by decide) (0);exact Zac 2 O I F;obtain K|K:=step53 i (0);exact ZtR 5 la I J A E F yn YC S B K N M;exact Zfk 19 A I yn la J f F S P K B N M;obtain I|I:=ubS h.modT (by decide) (0);exact Zac 2 O I F;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtR 24 I f P F A K D S Q E C N M;exact ZtR 8 D I f J K F E B S C N M
  exact Zfk 16 A O J f uv Q P YE S C B N M;obtain F|F:=ubS h.q.hp (by decide) (85);obtain E|⟨E,YA⟩:=h.cash67;exact yk 6 O E;exact ZtR 3 av high.w2 O yn P x J A F un N M;obtain E|⟨E,YA,YD,YK,YJ⟩:=h.uCases;obtain I|I:=ubS h.modT (by decide) (0);exact Zac 2 O I E;obtain K|⟨K,YH⟩:=h.cash67;exact yk 6 O K;obtain R|R:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtR 26 I E J A R Q P F C D N M;obtain m|m:=ubS h.q.hp (by decide) (86);obtain g|⟨g,d,YG⟩:=h.fix;exact yk 6 K g
  obtain o|o:=step53 k (213);exact Zie 1 L I A J F P E Q B o N M;obtain V|V:=ubV hb0 (by decide) (3);exact ZtR 25 I R E V m C D d o N M;exact ZtR 9 D I R x V A E m C d N M;obtain g|⟨g,d,YG⟩:=h.fix;exact yk 6 K g;obtain o|o:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZtR 27 I E J D A o Q d m C N M;obtain V|V:=step53 k (213);exact Zie 0 I E Q A N L J m P YB B V;exact Zfk 20 A I L o Q E D V C d N M;obtain I|I:=ubS h.q.hp (by decide) (86);obtain K|⟨K,YH⟩:=h.cash67;exact yk 6 YA K
  obtain R|R:=step53 i (0);obtain m|m:=step53 e (0);exact Zab 11 M x YD R I m;exact ZtR 11 O A J L h.bi S Q F uv E m N M;exact ZtR 15 O um Q A J L F P B R N M;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (2);exact ZtR 14 O J D uv A K Q E I C N M;obtain R|R:=step53 k (213);exact ZtR 12 O uv Q A N L J I P YB B R;exact Zfk 17 A O L K Q D R C uv E N M;obtain J|J:=ubV hb0 (by decide) (2);obtain F|F:=ubS h.q.hp (by decide) (102);obtain E|E:=step53 i (0)
  exact ZtR 4 la J A F U O yn YC S B E N M;exact Zfk 18 A J f U O yn YC S P E B N M;obtain E|E:=ubV hb0 (by decide) (1);exact ZtR 0 f A E hw P U O yn YC S B N M;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZtR 18 U O E A I Q P F C D N M;exact ZtR 6 D f J I U O F B S C N M;obtain F|F:=ubS h.q.hp (by decide) (85);exact ZtR 2 av x yn A J high.w2 F U O B N M;obtain E|E:=step53 p (839);exact Zfk 26 A l J W F P U O Q D N M;exact Zfk 26 A l J W F P U O Q D N M
  obtain J|J:=ubV hb0 (by decide) (2);exact Zfk 25 A l J f U O D Q S s B N M;obtain F|⟨F,YF,YE,YM,YL,YS⟩:=h.vCases;obtain E|E:=ubS h.q.hp (by decide) (85);exact ZtR 10 W J x A E U O yn YC F N M;exact ZtR 21 U O Q A J L E W D F N M;exact Zag 9 s l high.w2 D YF F;obtain J|J|J:=n (0) D C j;obtain F|F:=ubV hb0 (by decide) (2);exact Zfk 23 A W F f U O Q P YB S B N M;obtain E|E:=ubS h.q.hp (by decide) (86);obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zaa 3 B P x A W I Q
  obtain K|K:=step53 i (0);exact Zae 17 B A P W J E M O K;exact ZtR 19 U O F A x I P B Q K N M;exact Zie 2 l A F J E P U Q O D N M;exact Zap 23 B P x A W J;obtain F|F:=ubV hb0 (by decide) (2);exact Zfk 24 A W F f U O Q P s S B N M;obtain E|E:=ubS h.q.hp (by decide) (86);obtain I|⟨I,YI,YQ,YP,YO,YN⟩:=h.vCases;exact Zfk 27 x F L P E U O Q J I N M;exact yk 0 J YI;obtain I|I|I:=n (1) D C j;exact Zie 2 l A F I E P U Q O D N M;exact ZtR 22 U O Q F P D N A W I E C;exact Zfk 22 A F L U O Q I P C D N M
  obtain J|J|J:=n (0) D C j;obtain F|F:=ubV hb0 (by decide) (2);exact Zfk 24 A W F f U O Q P s S B N M;obtain E|E:=ubS h.q.hp (by decide) (85);exact Zak 24 B A W x E P YB M;obtain I|I:=ubS h.q.hp (by decide) (86);obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zaa 3 B P x A W K Q;obtain R|R:=step53 i (0);exact Zae 17 B A P W J I M O R;exact ZtR 20 U O Q A F L E P B R N M;exact Zie 2 l A F J I P U Q O D N M;exact Zap 23 B P x A W J;obtain F|F:=ubV hb0 (by decide) (2)
  exact Zfk 24 A W F f U O Q P s S B N M;obtain E|⟨E,YA,YD,YK,YJ,YR⟩:=h.vCases;obtain I|I:=ubS h.q.hp (by decide) (86);exact Zfk 27 x F L P I U O Q J E N M;obtain K|K|K:=n (1) D C j;exact ZtR 17 U Q A F K P I O C E N M;exact ZtR 23 U O Q F D E N A W K I C;exact Zfk 21 A F L U O P Q K C E N M;exact yk 0 J YA
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xP6 (z:wb9) (pay:∀ (d:Line53),ub6 .even 256 d -> 0<=T0 256 z d):xwg z:=by
 have h:=pay ⟨49832273,49832273,-52962933,24863159,18698389,-43561408,-24968661,4786871,4000000010,83930063,0,-9573734,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,qgg⟩⟩
 dsimp only [xwg,holds,coords,xEo,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem zXe:MixRules62 .psi 1024 ⟨97895237,97895237,-95070155,18984494,58208603,-77192957,-14721417,0,4000000010,177697877,1409826,21743562,-31009624,97187,3002411,0,1532856⟩ 867397:=by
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
  obtain ⟨C,E,YG,j⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩|⟨C,E⟩:=cost
  obtain ⟨g,M,l,o⟩|⟨g,M,l,o,YF⟩:=uqn (mix) C (by decide);obtain ⟨S,m⟩|⟨S,m⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩|⟨S,m,d,YB⟩:=h.ucJ;exact ZqA 26 YA C N U ue G o P j E x S F B;obtain R|⟨R,V⟩|R:=h.noGPay;obtain K|K:=step53 i (0);obtain YC|YC:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZqA 25 h.so C N U G o P j E f A h.bi h.b0 x B;exact Zen 18 I YC ya C N U G o P j E f A h.bi h.b0 x B;exact ZqA 24 C S h.q.hs f G o P j E ez n O K B;exact yk 8 S R
  exact Zsz 0 YA C N U G o P j E f F A x B;exact Zdn 19 S d f m C N G o P j E ez Q F B;exact Zdn 19 S d f m C N G o P j E ez Q F B;exact Zdn 19 S d f m C N G o P j E ez Q F B;obtain R|R:=ubS h.q.hp (by decide) (0);exact Zab 21 Q d R C m;exact Zdn 8 h.so S f YB m C N G h.b0 o j R J E F B;exact Zdn 20 S d f YB m C N G o j E F A Q B;exact ZqA 27 YA C N U ue o YF P j E x YE F B;obtain ⟨g,M⟩|⟨g,M,l⟩:=uhz (mix) C (by decide);obtain S|⟨S,m⟩|S:=h.noGPay;exact Zae 11 J C S az h.so hz.hw h.b0 n A
  exact Zdn 11 G m h.pay.floor M E D av U C N n O J A B;obtain ⟨R,V⟩|⟨R,V⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩:=h.ucJ;exact Zdn 6 ez V S av U C N hz.hw G M E D O A B;exact Zdn 4 C S V G M E D I U ez Q f F x B;exact Zdn 24 R f G M W E D C N J I F O A B;obtain K|K|K|⟨K,YD⟩|K|K|K:=h.zero67;exact yk 8 R K;exact gk 0 V K;exact Zdn 23 R f G M K E D I C N F O J A B;exact Zdn 12 G YD C N A M E D I ue F f x O B;exact Zen 17 R W f K C N G M E D yn ya F A O B;exact Zdn 13 G K C N A M E D I ue F f x O B
  exact Zdn 21 R f K G M C N re E D I F A O B;exact Zen 15 yn ya W C s N ue U G M E D A f x B;obtain K|K|K|⟨K,YD⟩|K|K|K:=h.zero67;exact yk 8 R K;exact gk 0 V K;exact Zdn 23 R f G M K E D I C N F O J A B;exact Zdn 12 G YD C N A M E D I ue F f x O B;obtain YC|YC:=step53 i (0);exact Zdn 18 W K G M E D C N h.bi h.b0 U J f x A B;exact Zdn 25 R W K f G M E D C N J A YC O B;exact Zdn 13 G K C N A M E D I ue F f x O B;exact Zdn 9 K G M E D I C N F U J f x A B;obtain K|K|K|⟨K,YD⟩|K|K|K:=h.zero67;exact yk 8 R K
  exact gk 0 V K;exact Zdn 16 G M K E D I C N F U f x J A B;exact Zdn 12 G YD C N A M E D I ue F f x O B;exact Zdn 26 R W K f G E M D C N J F A O B;exact Zdn 13 G K C N A M E D I ue F f x O B;exact Zdn 9 K G M E D I C N F U J f x A B;exact Zsz 1 J rb C N U M l f YE E D n A B
  obtain ⟨g,M⟩:=ugc (mix) C (by decide);obtain S|⟨S,m⟩|S:=h.noGPay;exact Zae 16 J C S az h.so hz.hw h.b0 n A;exact Zdn 10 G m h.pay.floor M E D av U C N n O J A B;obtain ⟨R,V⟩|⟨R,V⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩|⟨R,V,s,W⟩:=h.ucJ;exact Zdn 7 ez V S av U C N hz.hw G M E D O A B;exact Zdn 5 C S V G M E D I U ez Q f F x B;exact Zdn 22 R f G M W E D C N J I F O A B;exact Zdn 15 G M W E D C I N U Q F A f x B;exact Zen 16 yn ya W C s N ue U G M E D A f x B;exact Zdn 17 S W C G M E D I U ez Q f F x B
  exact Zdn 14 G M W E D C N I U ez Q f F x B
  obtain ⟨g,M⟩:=ugT (mix) C (by decide);exact Zsz 2 J rb C N U G M f YE E D n A B;obtain ⟨g,M,l⟩|⟨g,M,l⟩|⟨g,M⟩:=uqo (mix) C (by decide);exact Zsz 4 uk f G l P E D C YA kz ez Q F B;exact Zsz 5 uk f M l P E D C YA kz ez Q F B;exact Zsz 3 uk f G M P E D g YA kz ez Q F B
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
  obtain ⟨C,D⟩|⟨C,D⟩|⟨C,D,R⟩|⟨C,D,R⟩|⟨C,D⟩:=cost
  obtain ⟨O,J⟩|⟨O,J,N⟩:=ulh (ucN mix hp) C (by decide);obtain K|K:=hf;obtain P|P:=ubV hb0 (by decide) (-49);exact ZqB 21 M lf J D P F U B x h.q.hK A K E S Q;obtain f|f:=ubS h.q.hp (by decide) (1023);exact Zhy 23 M J h.pay.floor D P j m F x g A U K f h.q.he.2 S Q;exact Zhy 24 M J h.pay.floor D P j m F x g A f U B E S Q;exact Zhy 27 C J D d K M I F W V E o A j m B S Q;obtain K|K:=hf;exact ZqB 19 s O D d n M N I F o U B K E S Q;exact Zhy 26 C D d K M N I F W V E o A j m B S Q
  obtain ⟨O,J,N⟩:=uet (ucN mix hp) C (by decide);obtain K|K:=hf;exact ZqB 18 s C d n M N I D F o U B K E S Q;obtain P|P:=h.far1 Q more C;exact Zhy 10 C d K M N I D F W V E o A j m B S Q;exact Zhy 11 C d K M N I D F W V E o A j m B S P;obtain ⟨O,J,N⟩|⟨O,J⟩:=umh (ucN mix hp) C (by decide);exact ZqB 20 s C R ef n M N I J o U B gr E S Q;exact ZtF 23 M J h.pay.floor W R F n A U B O hw gr E S Q
  obtain ⟨O,J⟩:=uqh (ucN mix hp) C (by decide);exact ZtF 22 M J h.pay.floor W R F n A U B C hw gr E S Q
  obtain ⟨O,J⟩:=uqi (ucN mix hp) C (by decide);exact ZtF 21 M J h.pay.floor W D F n A U B C hw gr E S Q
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step O
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,psiSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=uz3 eqn eqn2 um67 ur67 (by decide);obtain E|E:=nu;exact ZnB 27 E K hs J wx3 B wx1 hL U P wx0 N D A W f O C F;obtain V|V:=step53 k (514);exact ZtF 24 x hk K j J wx3 B wx1 hL N E wx0 S C D O F;exact Zhy 25 J wx3 h.pay.floor U wx1 j A hL S C hk E wx0 O V D F
  obtain E|E:=nu;exact ZmN 0 E K hs J wx7 B wx3 wx1 U P wx0 N D A W f O C F;exact ZtF 18 n j J wx7 B K hs wx3 wx1 N E wx0 S C D O F;obtain E|E:=nu;exact ZmN 1 E K hs J wx7 B wx3 wx1 U P wx0 N D A W f O C F;exact ZtF 19 n j J wx7 B K hs wx3 wx1 N E wx0 S C D O F;obtain E|E:=nu;exact Zhy 17 K h.q.hs lmu E U m hs rv J wx5 N B wx2 I A D C F;exact ZqB 22 J wx5 B K hs wx2 wx0 N A I S C m D o F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,psiSpec] at y2
  have y71:-3072+3*U67<=yT:=Zaf 1 y um67
  have w71:-2048+2*U67<=yW:=Zaf 3 y2 ur67;obtain Q|Q:=nu;exact ZnB 26 Q K hs J w71 B y71 lmu hL U P N D A W f C s I;exact ZtF 20 J w71 B K hs y71 lmu N Q A m o S C D s I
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,YE⟩|⟨F,YE⟩|⟨F,YE⟩:=h.bucket hg
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY F;simp only[Main,ubq,psiSpec] at extra;obtain ⟨B,O,R,YH⟩|⟨B,O,R⟩|⟨B,O,R⟩|⟨B,O⟩|⟨B,O,R,YH⟩|⟨B,O,R⟩|⟨B,O,R,_⟩|⟨B,O⟩:=one
  obtain ⟨YD,f,V,YN⟩:=wcn (extra) B (by decide);exact Zaa 11 D h.q.ha B A s d hw m hg
  obtain ⟨YD,f,V⟩:=wco (extra) B (by decide);exact Zaa 18 D h.q.ha B A s d hw m hg
  obtain ⟨YD,f,V⟩:=uqj (extra) B (by decide);exact Zhy 14 A o s B hw M V N R O P l yn ya m hg D C
  obtain ⟨YD,f⟩:=uqk (extra) B (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (460);exact Zhy 18 o s B A Q M f N O K P l m yn ya D hg C;obtain I|I:=step53 k (563);exact ZtF 15 l B A x s Q o M f N O K F m I D C;exact ZtF 6 B A M f N O K hg l o E P un I J C
  obtain ⟨YD,f,V,YN⟩:=uql (extra) B (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (409);exact Zhy 19 o s B A Q M YN N YH O P l m yn ya D hg C;exact ZtF 16 l B A s x M YN N YH O m o F Q E J C
  obtain ⟨YD,f,V⟩:=uqm (extra) B (by decide);obtain Q|Q:=ubS h.q.hp (by decide) (358);obtain I|I:=step53 i (0);obtain S|S:=step53 p (54102);exact Zhy 12 B la A Q M V N R K P l yn ya D m I hg C;exact Zhy 13 B la A Q M V R S K P l yn ya D m I hg C;obtain S|S:=ubS h.q.hp (by decide) (357);exact Zah 26 YI B s m A S d h.q.ha D hg;obtain ⟨YA,YK⟩|YA|⟨YA,YK,YO,YP⟩|⟨YA,YK,YO,YP⟩:=h.ueM high;exact ZtF 7 B l A s M V N R K F m YA S o D I C;exact ZtF 17 l x M V N R K B A YA S o D F I C
  exact Zay 25 YI B s m A Q d YK D hg;exact Zay 26 YI B Q s YO A m D hg;obtain I|I:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zhy 22 l x M V N R K B A I ay o Q E F J C;exact Zhy 21 l B x s A M V N R K o m I ya hg J E C
  obtain ⟨YD,f,V,_⟩:=uiO (extra) B (by decide);obtain ⟨Q,W⟩|⟨Q,W,YF,g⟩|⟨Q,W,YF,g⟩|⟨Q,W,YF,g,YS⟩|⟨Q,W,YF,g,YS⟩:=h.ubv high;exact ZtF 25 U W h.pay.floor l B A lm M V R O o J E F C;obtain I|I:=ubS h.q.hp (by decide) (341);obtain S|S:=step53 i (0);exact Zhy 16 A Q x g B YF I M V R O D yn ya hg S C;exact ZtF 11 A Q x g B W U M V R O F o S D C;obtain ⟨S,YC⟩|S|⟨S,YC,YL,YG⟩|⟨S,YC,YL,YG⟩:=h.ueM high;exact yk 8 Q S;exact ZhW 4 Q x M V g R O B A S o I E J F C
  obtain YA|YA:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zac 13 ay YA YC;obtain YJ|YJ:=step53 p (3389);exact ZhW 2 Q W YG x B A I o M R V O YJ J F C;exact Zhy 15 A Q x B W I o M V R YJ O YA ya F J C;exact ZtF 13 A Q YF x YG B W I o M V R O F J C;obtain I|I:=ubS h.q.hp (by decide) (341);exact ZhW 0 U W g B l lm A I M V R O x F un C;obtain S|⟨S,YC,YL,YG,YR,YQ⟩:=h.vCases;exact ZhW 5 Q x M V g R O A B high.w5 I W J F S C;exact ZaB 3 J U YF S A I F YC;obtain I|I:=ubS h.q.hp (by decide) (341)
  exact Zak 26 D A W lm I o d hg;exact ZhW 3 Q x M V R g O B A lm I o J E F C;obtain I|I:=ubS h.q.hp (by decide) (341);exact Zak 26 D A W lm I o d hg;obtain S|S:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zad 15 E A W I S ay F;exact ZhW 3 Q x M V R g O B A lm I o J E F C
  obtain ⟨YD,f⟩:=ued (extra) B (by decide);obtain ⟨Q,W⟩|Q:=se F B;simp only at W;obtain ⟨I,j⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n,YM⟩|⟨I,j,YB,n,YM⟩:=h.ubv high;exact ZtF 26 U j h.pay.floor l B A lm M f W K o J E F C;obtain S|S:=ubS h.q.hp (by decide) (341);exact Zhy 20 o I x n B U A S M F f W K yn ya D C;exact ZhW 1 I j x n B A M f W K S o E F J C;obtain S|⟨S,YC,YL,YG,YR,YQ⟩:=h.vCases;exact Zss 0 I x M f n W K B A lm yn ya j J F S C;exact Zag 9 YI YB U J YC S;exact ZhW 6 I j x n B A lm M f W K o D F E C
  exact ZhW 6 I j x n B A lm M f W K o D F E C;obtain ⟨I,j⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n⟩|⟨I,j,YB,n,YM⟩|⟨I,j,YB,n,YM⟩:=h.ubv high;exact ZtF 27 U j h.pay.floor l Q A lm M f O K o J E F C;exact ZtF 12 A I x n Q j U M f O K J D F E C;exact ZtF 14 o high.w5 I x n lm Q U j M f O K F J C;exact ZhW 7 I j x n Q A lm M f O K o D F E C;exact ZhW 7 I j x n Q A lm M f O K o D F E C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZtF 8 A s U lm l M N y y2 K m P un J E YE F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZtF 9 A s U lm l M N y y2 K m P un J E cm F
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,psiSpec] at y2;exact ZtF 10 A s U lm l M N F y y2 K m P un J E YE
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xWH (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=T0 1024 z d+C*z.mix):xDn z:=by
 have h:=pay ⟨97895237,97895237,-95070155,18984494,58208603,-77192957,-14721417,0,4000000010,177697877,1409826,21743562,-31009624,97187,3002411,0,1532856⟩ (867397) ⟨by decide,by decide,by decide,zXe⟩
 dsimp only [xDn,holds,coords,xIE,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
section
namespace ube.ubf
theorem zN4:Rules53 .f 32 ⟨36710869,36710869,20,45,70,25,-2,0,10,-23559394,0,0,736351,0,0,0,0⟩:=by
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
  obtain ⟨A,B,I,G⟩|⟨A,B⟩|⟨tn71,B⟩:=cost
  exact Zuc 1 A h.q.hc F M K J h.q.hr h.q.hi;exact Zuc 3 h.q.hc A D E h.q.hr K J h.q.hi
  have tf:4*(k-r+w)<= -32:=(by omega);exact Zuc 2 h.q.hc K J tf C F N h.q.hi
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 C R hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨P,N,D,K,J,V,E,M,O,F,I,U,S,Q⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside C hw hf
  obtain ⟨cost,more⟩:=cost
  obtain ⟨A,B⟩|⟨A,B⟩:=cost
  exact ZbO 5 h.so h.b0 h.q.hc h.q.hv.1 E D her C h.q.he.2 h.q.hi;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,D,C,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain C|C:=h.step K
  specialize eqn C;simp only[Mode53.spec,ubL,ubM] at eqn;obtain ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩:=eqn;exact ZbO 6 P hk hs J I A K B D;exact ZbO 6 P hk hs J I A K B D;exact ZbO 6 P hk hs J I A K B D;exact ZbO 6 P hk hs J I A K B D
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact ZbO 7 Q hk hs J I A C B D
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
  have hw:r+1<=w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩:=h.bucket O
  specialize one F;simp only[Main,Mode53.spec,ubL,ubM] at one;obtain ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩:=one;exact Zaa 6 A h.q.ha C B f h.q.hv.2 hw N O;exact Zaa 13 A h.q.ha C B f h.q.hv.2 hw N O;exact Zel 5 f J P la B C hw O D N A;exact Zel 2 f C la B P J N A O D E;exact Zel 3 f C la B P J N A O D E;exact Zel 4 f C la B P J N A O D E;exact Zhh 16 J C P B S Q R A O D E;obtain ⟨U,W⟩|U:=se F C;simp only at W;exact Zhh 17 J C P B S Q R A O D E;exact Zhh 18 J U P B S Q R A O D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zhh 13 Q R la B S P M N A F D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zhh 15 Q R la B S P j N A F D E
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y;exact Zhh 14 Q R la B S P M N A F D E
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xlb (z:wb9) (pay:∀ (d:Line53),ub6 .f 32 d -> 0<=T0 32 z d):qZN z:=by
 have h:=pay ⟨36710869,36710869,20,45,70,25,-2,0,10,-23559394,0,0,736351,0,0,0,0⟩ ⟨by decide,by decide,by decide,zN4⟩
 dsimp only [qZN,holds,coords,xap,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end uga.Frame
section
namespace ube.ubf
theorem qcX:MixRules62 .aux 32 ⟨36466569,27827216,-31504186,8657726,17024787,-25682373,-3428529,0,2880989,51364807,581900,6596385,-12530868,1519699,1231793,148904,413590⟩ 228985:=by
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
  obtain ⟨F,G,o,n⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩|⟨F,G⟩:=cost
  obtain ⟨YD,R,YA,l⟩|⟨YD,R,YA,l,YG⟩:=uqn (mix) F (by decide);obtain V|⟨V,YB⟩:=h.cash67;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;exact yk 8 V O;obtain Q|Q:=step53 i (0);obtain f|f:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact Zkh 20 h.q.hK F S g o l n M P G B j J h.b0 A un;exact ZpN 23 K f ya F S g o l n M P G B j J h.b0 A un;obtain f|f:=step53 k (-1);exact Zkh 17 o l n M P G B h.pay.pole.1 YF YD uk x A I Q f
  exact Zkh 18 o l j V n M P G B F x N I J f Q;exact Zcn 13 s U F S o l j V n M P G B x m J d;exact Zcn 13 s U F S o l j V n M P G B x m J d;exact Zcn 13 s U F S o l j V n M P G B x m J d;exact Zcn 15 s W U F S o l j V n P G B J x m A;exact Zcn 10 YF s W U F S J x o l j V n P G B A;exact Zkh 15 C F S g ue o l n M P G B un J d V;obtain ⟨V,YB⟩|⟨V,YB⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩|⟨V,YB,YE,YH⟩:=h.ucJ;exact Zkh 16 C F S g ue o YG n M G l B un J d V;obtain O|O:=step53 i (0)
  exact Zkh 10 YF F S g o YG n M G l B j J h.b0 A un;exact Zkh 8 F YF o YG j V M n G l B J x A I O;exact Zcn 14 YE YB F S o YG j V n M G l B x m J d;exact Zcn 14 YE YB F S o YG j V n M G l B x m J d;exact Zcn 14 YE YB F S o YG j V n M G l B x m J d;exact Zcn 16 YE YH YB F S o YG j V n G l B J x m A;exact Zcn 11 YF YE YH YB F S J x o YG j V n G l B A;obtain ⟨YD,R⟩|⟨YD,R,YA⟩:=uhz (mix) F (by decide);obtain V|⟨V,YB⟩|V:=h.noGPay;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ
  exact Zdx 1 E U M R G D P av g B F S I J N C A;exact Zcn 3 F V YF U K E R j O G M D P B x C A;exact Zdx 13 E R j O G W D K F S I P B C J N A;exact Zcn 8 V W J K F S x g re E R G D P B j un;exact Zdx 12 E R j O G W D F s J S x C P B I A;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q;obtain f|f|f|f|⟨f,YJ⟩|f|f|f:=h.ucM;exact yk 8 O f;exact gk 0 U f;exact Zcn 5 V W F S J E R G D P B g re j f I un;exact Zdx 8 E R j O G f D K F S I P B J N C A;exact Zdx 6 E R j O G YJ D P B K F J S x C I A
  exact Zdx 14 W f E R j O G D P B F S I J x C A;exact Zcn 20 f E R j O G D P K B F J S x C A I;exact Zcn 24 f E R j O G D K P B F J S x C I A;exact Zcn 17 Q YC F S E j O G R D P B K J N A I;exact Zdx 16 W Q E R j O G D P B F S C J N I A;exact Zcn 21 Q E R j O G D F S C P K B J N A I;exact Zcn 25 Q E R j O G D K P B F S C J N I A;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q;exact Zdx 10 E R j O G Q D K F S I P B J x C A;exact Zdx 9 E R j O G YC D P B K F J S x C I A
  exact Zdx 18 W Q E R j O G D P B F S C J N I A;exact Zcn 21 Q E R j O G D F S C P K B J N A I;exact Zcn 25 Q E R j O G D K P B F S C J N I A;exact Zdx 0 E YB M R G D P av g B F S I J x C A;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;exact Zcn 12 U V E R G av g D F S I P B J x C A;exact Zcn 4 F V U E R G D K g x m P B J d j un;exact Zdx 13 E R j O G W D K F S I P B C J N A;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q
  exact Zdx 11 E R j O G Q D K F S I P B J N C A;exact Zdx 20 W YC K F S x J E R j O G D P B A I;exact Zdx 19 W Q E R j O G D P B F J S x C A I;exact Zcn 22 Q E R j O G D P K B F J S x C A I;exact Zcn 25 Q E R j O G D K P B F S C J N I A;exact Zdx 12 E R j O G W D F s J S x C P B I A;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q;exact Zdx 11 E R j O G Q D K F S I P B J N C A;exact Zcn 18 Q YC K F S x J E R j O C G D P B I;exact Zdx 16 W Q E R j O G D P B F S C J N I A
  obtain f|f|f|f|⟨f,YJ⟩|f|f|f:=h.ucM;exact yk 8 O f;exact gk 0 U f;exact Zdx 17 W Q F J S E R G g D P re j un B f I;exact Zdx 7 E R j O G f D K F S I P B J x C A;exact Zdx 5 E R j O G YJ F S C D P B K J N I A;exact Zdx 15 W f E R j O G D P B F S C J N I A;exact Zcn 19 f E R j O G D F S C P K B J N A I;exact Zcn 23 f E R j O G D K P B F S C J N I A;exact Zcn 25 Q E R j O G D K P B F S C J N I A;obtain Q|Q|Q|⟨Q,YC⟩|Q|Q|Q:=h.zero67;exact yk 8 O Q;exact gk 0 U Q;exact Zdx 11 E R j O G Q D K F S I P B J N C A
  exact Zdx 9 E R j O G YC D P B K F J S x C I A;exact Zdx 18 W Q E R j O G D P B F S C J N I A;exact Zcn 21 Q E R j O G D F S C P K B J N A I;exact Zcn 25 Q E R j O G D K P B F S C J N I A;obtain V|⟨V,YB⟩|V:=h.noGPay;obtain ⟨O,U⟩|⟨O,U⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩|⟨O,U,s,W⟩:=h.ucJ;exact Zcn 27 E U M YA G D av g R B F S I J N C A;exact Zcn 2 F V YF U K E YA j O G M D R B x C A;exact Zdx 3 E YA j O G W D K F S I R B C J N A;exact Zcn 7 V W J K F S x g re E YA G D R B j un
  exact Zdx 2 E YA j O G W D F s J S x C R B I A;exact Zcn 6 V W F E YA G D J K x g C I R B j un;exact Zdx 21 re V W F S K g x J E YA G D R B j un;exact Zcn 26 E YB M YA G D av g R B F S I J x C A;exact Zdx 4 E YA V G D F S I av j R B h.pay.pole.1 J x C A
  obtain ⟨YD,R⟩:=ugc (mix) F (by decide);exact Zcn 9 h.pay.floor S rb az j g F hz.hw J x E R G D C P B
  obtain ⟨YD,R⟩:=ugT (mix) F (by decide);exact Zkh 13 S rb F hz.hw g J x E R G D P j B C um;obtain ⟨YD,R,YA⟩|⟨YD,R,YA⟩|⟨YD,R⟩:=uqo (mix) F (by decide);obtain V|V:=ubS h.q.hp (by decide) (3);exact Zai 3 A F YI x V;obtain O|O:=step53 k (0);exact Zkh 9 x j uk G YF YD V R YA M D P B h.b0 A O;obtain Q|⟨Q,YC⟩:=h.neg hz;exact Zkh 14 R YA j uv G M D x YF P B F J Q O d;exact Zkh 19 F j uv G V x YC R YA M D P B J Q d;exact Zkh 11 YF j uk G F YI E YA M D R B J x m d;exact Zkh 12 YF j uk G YD YI E R M D P B J x m d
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
  obtain ⟨B,F⟩|⟨B,F⟩|⟨B,F,f⟩|⟨B,F,f⟩|⟨B,F⟩:=cost
  obtain ⟨S,O⟩|⟨S,O,N⟩:=ulh (ucN mix hp) B (by decide);obtain I|I:=hf;exact ZgZ 5 J F h.pay.floor A O m U R D K j V h.q.hv.2 h.q.hK M I n C;exact ZsO 4 B F Q I J U m O A D M K V j x d n E C;obtain I|I:=hf;exact Zpn 20 S F Q J N A U l D K M j V E I C n;exact ZsO 5 B F Q I J U m N A D M K V j x d n E C
  obtain ⟨S,O,N⟩:=uet (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zpn 13 B Q J N A U l F D K M j V E I C n;obtain W|W:=h.far1 n more B;obtain s|s:=ubS h.q.hp (by decide) (17);obtain P|P:=step53 i (0);exact Zah 0 h.q.he.2 B Q h.b0 I s h.q.ha P h.q.hv.1 n;exact ZiS 24 B Q I U m W F N A D M K j x d n V h.q.hv.1 P;obtain P|⟨P,o⟩|⟨P,o⟩|⟨P,o⟩:=h.bucket n;obtain g|g:=step53 k (14);exact Zpn 14 B Q s V N W U um F A D K h.q.hc P h.b0 g h.q.hv.1;exact ZgZ 12 U m N I W F A B D K h.q.hc s V E M P g C
  exact ZiS 21 B Q I U m W F N A D M K V o x d P E C;exact ZiS 23 B Q I U m W F N A D M K V j x d P E C;exact ZiS 22 B Q I U m W F N A D M K V o x d P E C;exact ZiS 20 B Q I J U m F N A D M K V j x d W E C;obtain ⟨S,O,N⟩|⟨S,O⟩:=umh (ucN mix hp) B (by decide);obtain I|I:=hf;exact Zpn 21 B f Q J N A U l O K M j V E I C n;exact ZiS 25 S f Q I J U m N A M K V O j x d n E C;exact ZgZ 11 J O f h.pay.floor m U R D K j S gr hw her V h.q.hv.2 M C
  obtain ⟨S,O⟩:=uqh (ucN mix hp) B (by decide);exact ZgZ 7 J O f h.pay.floor m U R D K j B gr hw her V h.q.he.2 M C
  obtain ⟨S,O⟩:=uqi (ucN mix hp) B (by decide);exact ZgZ 6 J O F h.pay.floor m U R D K j B gr hw her V h.q.he.2 M C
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
  have rv:2*v<=r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain I|I:=h.step U
  specialize eqn I;simp only[Mode53.spec,ubL,ubM] at eqn;specialize eqn2 I;simp only[ubq,auxSpec] at eqn2;obtain ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩:=u1e eqn eqn2 um67 ur67 (by decide);obtain D|D:=nu;exact Zsr 7 D hk F S f hX wx1 wx3 A N J P hL E wx0 j W U B C;exact ZnL 11 hk F hX wx3 A S s wx1 hL J E N P B D wx0 C U;obtain D|D:=nu;exact Zsr 8 D hk F S f wx2 wx3 wx7 A N J P wx1 E wx0 j W U B C
  obtain K|K:=step53 k (9);exact ZbE 5 h.q.hv.1 wx0 D hk F h.q.hv.2 h.b0 U K;exact ZnL 12 hk F wx2 wx7 A S l wx3 wx1 J E N P B D wx0 C U;obtain D|D:=nu;exact Zsr 9 D hk F S f wx2 wx3 wx7 A N J P wx1 E wx0 j W U B C;obtain K|⟨K,d⟩:=h.cash67;obtain Q|Q:=step53 k (4);exact ZnL 26 F hk D P wx2 wx7 S K wx3 A J wx1 E h.b0 wx0 Q h.q.hv.1 U;exact ZnL 14 hk F wx2 wx7 S K A wx3 wx1 J E N P B D wx0 C U;exact ZnL 13 hk F wx2 wx7 A wx3 wx1 J E N P B D wx0 K C s U;obtain D|D:=nu
  exact ZsO 6 xmu wx5 wx2 A J lmu D F hs I E f P N O n C B o;obtain K|⟨K,d⟩:=uca nuq;exact ZnL 15 hk F wx1 wx5 A S s wx2 wx0 J E N P B D K C I;exact Zpn 19 hk F wx1 wx5 A wx2 wx0 J E N P B O n C o I
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=rest2 (by omega);simp only[ubq,auxSpec] at y2
  have y71:-96+3*U67<=yT:=Zaf 16 y um67
  have w71:-128+2*U67<=yW:=Zaf 14 y2 ur67;obtain V|V:=nu;exact Zsr 6 hs V F hX y71 w71 lmu hL A J f h.q.hv.1 m N O j W C I B;obtain D|⟨D,g⟩:=uca nuq;exact ZnL 17 hk F xmu w71 A S l y71 lmu J m V D I N P B C;obtain K|K:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZnL 16 hk F xmu w71 A y71 D J V m I N P B O n C o;obtain Q|⟨Q,x,YD,YC,YB,YA⟩:=h.vCases;exact Zsr 5 hk F uk S xmu w71 A y71 D J g m I N h.limit C K W Q B;exact Zac 3 W K x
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  obtain J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩:=h.bucket hg
  specialize one J;simp only[Main,Mode53.spec,ubL,ubM] at one
  have extra:=mainY J;simp only[Main,ubq,auxSpec] at extra;obtain ⟨I,N,R,YO⟩|⟨I,N,R⟩|⟨I,N,R⟩|⟨I,N⟩|⟨I,N,R,YO⟩|⟨I,N,R⟩|⟨I,N,R,_⟩|⟨I,N⟩:=one
  obtain ⟨YG,s,V,Yf⟩:=wcn (extra) I (by decide);exact Zaa 6 B YS I A o YJ hw g hg
  obtain ⟨YG,s,V⟩:=wco (extra) I (by decide);exact Zaa 13 B YS I A o YJ hw g hg
  obtain ⟨YG,s,V⟩:=uqj (extra) I (by decide);exact ZgZ 2 la d av l o I A hw F V D R N M E hg g B
  obtain ⟨YG,s⟩:=uqk (extra) I (by decide);obtain S|⟨S,m⟩:=h.cash67;obtain P|P:=ubS h.q.hp (by decide) (14);exact ZsO 2 l o I A P F s d S N D K M E g B yn ya hg;exact Zpn 15 I o F s d S D N K M E Q l J P C O;obtain P|P:=ubS h.q.hp (by decide) (14);exact ZiS 26 I la l A P F s N D K M E av yn ya S g B hg;exact ZnL 5 I o av A F s N D K M E Q J l S P C O
  obtain ⟨YG,s,V,Yf⟩:=uql (extra) I (by decide);obtain S|S:=ubS h.q.hp (by decide) (12);exact ZnL 7 I la l A S R Yf YO D M N E W g av un B hg;exact ZnL 6 I o A av d R Yf D YO N M E Q l J S C O
  obtain ⟨YG,s,V⟩:=uqm (extra) I (by decide);obtain S|S:=ubS h.q.hp (by decide) (10);exact Zah 22 YR I o g A S YJ YS B hg;obtain P|⟨P,n⟩:=h.cash67;obtain f|f:=ubS h.q.hp (by decide) (11);obtain j|j:=step53 i (0);obtain YA|YA:=step53 e (0);exact Zan 11 B la I A YS g hg f j YA;obtain YE|⟨YE,YH,YT,YK,Yd,Yx⟩:=h.vCases;exact ZnL 8 I la A N V d P J R D K M E S YE Q g YA;exact Zal 1 YR I YK A f YH hg;exact Zpn 17 I o N V d P D R K M E Q J S l B j
  obtain j|j:=ubS (show (a-a%2)%2=0 by omega) (by decide) (0);exact ZsO 3 N V d P R D K M E I Q A j ay l f C O J;obtain YA|YA:=step53 k (21);exact Zpn 18 I o f l N V d P R D K M E J g YA B;obtain YE|⟨YE,YH,YT,YK,Yd,Yx⟩:=h.vCases;exact ZiS 27 I A N V d P R D K M hg E j ya Q C O YA YE;exact Zac 3 ya j YH;obtain f|f:=ubS h.q.hp (by decide) (11);obtain j|j:=ubS h.modT (by decide) (0);exact Zue 0 YR I o g A f YJ av hg j P B;exact ZgZ 0 l o I A f N V R D K M E g j av B hg un
  obtain j|⟨j,YP,YU,Ys,Yo⟩:=h.uCases;exact Zpn 16 I o N V D R K M E Q P l J f j C O;obtain YA|YA:=ubS h.q.hp (by decide) (12);exact ZgZ 1 l o I A YA N V R D K M E g P uv B YU hg;exact ZnL 9 I n A o N V R K M E P g uv O J B YA C
  obtain ⟨YG,s,V,_⟩:=uiO (extra) I (by decide);obtain ⟨S,m⟩|⟨S,m,YM,YF⟩|⟨S,m,YM,YF⟩|⟨S,m,YM,YF,Yg⟩|⟨S,m,YM,YF,Yg⟩:=h.ubv high;obtain P|⟨P,n⟩:=h.cash67;exact yk 6 S P;exact ZgZ 26 U m n av I A lm F V R M N E Q l C O J;obtain P|P:=step53 p (53);exact ZgZ 20 YM YF I m A F d S R V M N E Q P YJ B J;obtain f|f:=ubS h.q.hp (by decide) (10);exact ZsO 1 l I Q U lm f F V d S R P M N E yn ya hg B;obtain j|⟨j,YP,YU,Ys,Yo,Yn⟩:=h.vCases;obtain YA|YA:=step53 p (79)
  obtain ⟨YE,YH⟩|YE|⟨YE,YH,YT,YK⟩|⟨YE,YH,YT,YK⟩:=h.ueM high;exact yk 8 S YE;exact ZgZ 23 YF Q I l A f F V d S R M N E YA B YE J;exact ZgZ 21 YK Q l I m A F d S V R M N YA E YH J j;exact ZgZ 22 YK Q I YM m A F V d S R YA M N E YH j J;exact ZnL 18 A I m F V d S R YA M N E Q O J f j C;exact ZgZ 8 F V R YF M N E W I Q Yn A YP J f l j O;obtain P|P:=ubS h.q.hp (by decide) (10);exact ZaB 15 YR A U m lm P YS hg;obtain ⟨f,YL⟩|f|⟨f,YL,YV,YQ⟩|⟨f,YL,YV,YQ⟩:=h.ueM high;exact yk 8 S f;exact ZaC 23 O U m YM A P J f
  exact ZnL 20 A m YQ I YV l F V d S R N M E Q YL O J;obtain j|⟨j,YP,YU,Ys,Yo,Yn⟩:=h.vCases;exact ZgZ 10 F V d S YQ R N M I A lm P E Q m O J j;exact yk 5 YL YP;obtain P|P:=ubS h.q.hp (by decide) (11);obtain f|⟨f,YL,YV,YQ,Z54,Yq⟩:=h.vCases;exact ZgZ 17 m YF I Q A lm P l F V d S R M N E J B;exact Zad 0 l U m YL f;exact ZgZ 9 F V d S R YF M N E A I Q Ym l O P C J;obtain P|P:=ubS h.q.hp (by decide) (11);exact ZgZ 17 m YF I Q A lm P l F V d S R M N E J B;exact ZgZ 9 F V d S R YF M N E A I Q Ym l O P C J
  obtain ⟨YG,s⟩:=ued (extra) I (by decide);obtain ⟨S,m⟩|S:=se J I;simp only at m;obtain ⟨P,n⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC,YW⟩|⟨P,n,YI,YC,YW⟩:=h.ubv high;exact ZgZ 24 U n h.pay.floor av I A lm Q l B F s m K M E C J;exact ZgZ 3 n YC I A U F s d P m K M E Q O C B J;exact ZgZ 15 Ym n YC lm I U l F s d P m K M E Q O J;exact ZgZ 18 n YC I A lm F s d P m K M E Q l B C J;exact ZgZ 18 n YC I A lm F s d P m K M E Q l B C J;obtain ⟨P,n⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC⟩|⟨P,n,YI,YC,YW⟩|⟨P,n,YI,YC,YW⟩:=h.ubv high
  exact ZgZ 25 U n h.pay.floor av S A lm Q l B F s N K M E C J;exact ZgZ 4 n YC S A U F s d P N K M E Q O C B J;exact ZgZ 16 Ym n YC lm S U l F s d P N K M E Q O J;exact ZgZ 19 n YC S A lm F s d P N K M E Q l B C J;exact ZgZ 19 n YC S A lm F s d P N K M E Q l B C J
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain x|⟨x,YD⟩|x:=hb2 J;exact ZgZ 13 x A la F y y2 D K M av B d YB O g W J C;exact ZnL 10 x A la F y y2 D M YD av B d YB O g W J C;exact ZnL 21 A x U lm av F y2 D y K M d YB W Q O J C
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain x|⟨x,YD,YN⟩|x:=hb3 J;exact ZgZ 14 x A la F y y2 D K M av B d cm O g W J C;exact ZnL 25 o x la av U lm YN y2 D y YD M cm J Q W O C;exact ZnL 24 lm d av h.pay.floor x A U F y2 y K M cm Q l C J B
  have y:=rest (by omega);simp only[Mode53.spec,ubL,ubM] at y
  have y2:=restY (by omega);simp only[ubq,auxSpec] at y2;obtain ⟨x,YD⟩|⟨x,YD,YN,Yj⟩|⟨x,YD,YN,Yj⟩|⟨x,YD,YN,Yj,Yl⟩|⟨x,YD,YN,Yj,Yl⟩:=h.ubv high;exact ZnL 27 o av la U A lm J F y2 D y K Q M YB x O C;exact ZsO 0 o U A lm J F y2 d x D y K M Q YB yn ya O C;exact ZnL 23 A YN la U av YD g J F y2 D y K M d un YB O;obtain YG|YG:=ubV hb0 (by decide) (26);exact ZnL 19 A o YD lm J F y2 d x D y K Q l B M YB C;exact ZnL 22 A YG o YD lm cm F y2 d x y D K M Q l O C;exact ZnL 19 A o YD lm J F y2 d x D y K Q l B M YB C
end ube.ubf
end
namespace uga.Frame
open FQ RationalRows ube.ubf
theorem xUL (z:wb9) (pay:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=T0 32 z d+C*z.mix):xIb z:=by
 have h:=pay ⟨36466569,27827216,-31504186,8657726,17024787,-25682373,-3428529,0,2880989,51364807,581900,6596385,-12530868,1519699,1231793,148904,413590⟩ (228985) ⟨by decide,by decide,by decide,qcX⟩
 dsimp only [xIb,holds,coords,xD1,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end uga.Frame
