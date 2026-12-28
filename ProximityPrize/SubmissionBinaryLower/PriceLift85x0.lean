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
theorem give0 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 16 d E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F276 z:=by
 exact (le_refl (0:ℚ))
theorem give1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F277 z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,uDCu⟩
 change 45880746002784+((-10439262)*z.cr+(283087288*z.db+((-21174624)*z.dt+(165478166*z.du+(63408*z.joint+((-761934)*z.sr+((-39280416)*z.x10+((-39048290)*z.x14+(78497424*z.x15+((-86917334)*z.x17+(43755233*z.x18+((-287667415)*z.x19+(31704*z.x27+((-200000000)*z.x4+((-117609122)*z.x5+(200000000*z.x6+((-31704)*z.x8+((-4268416)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give2 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .p 16 d E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F278 z:=by
 exact (le_refl (0:ℚ))
theorem give3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F352 z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,uBSa⟩
 change 71303472+((-50)*z.cr+(384*z.db+(768*z.dt+(224*z.du+((-608)*z.joint+((-4)*z.sr+((-61)*z.x10+((-38)*z.x14+(122*z.x15+((-102)*z.x17+(56*z.x18+((-402)*z.x19+(80*z.x27+((-160)*z.x4+(448*z.x6+((-80)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F353 z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩
 change 74448896+((-36)*z.cr+(520*z.db+(544*z.dt+(248*z.du+((-224)*z.joint+((-65)*z.x10+((-142)*z.x14+(130*z.x15+((-118)*z.x17+(71*z.x18+((-449)*z.x19+(24*z.x27+((-272)*z.x4+((-272)*z.x5+(496*z.x6+((-24)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F354 z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,uB7t⟩
 change 277872640+((-110)*z.cr+(1696*z.db+(1888*z.dt+(896*z.du+((-992)*z.joint+((-216)*z.x10+((-368)*z.x14+(432*z.x15+((-464)*z.x17+(265*z.x18+((-1593)*z.x19+((-800)*z.x4+((-800)*z.x5+(1792*z.x6+((-54)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give6 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F355 z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,uBQ4⟩
 change 2941261440+((-656)*z.cr+(17984*z.db+(21184*z.dt+(9792*z.du+((-19584)*z.joint+((-207)*z.sr+((-2404)*z.x10+((-3384)*z.x14+(4808*z.x15+((-4984)*z.x17+(2805*z.x18+((-17405)*z.x19+((-8192)*z.x4+((-8192)*z.x5+(19584*z.x6+((-268)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F356 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,uBSd⟩
 change 3281005760+((-818)*z.cr+(19392*z.db+(22912*z.dt+(11456*z.du+((-53)*z.sr+((-2758)*z.x10+((-2420)*z.x14+(5516*z.x15+((-5940)*z.x17+(3129*z.x18+((-20101)*z.x19+((-7936)*z.x4+((-7936)*z.x5+(22912*z.x6+((-272)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F357 z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,uBQj⟩
 change 12277909696+((-12625)*z.cr+(66656*z.db+(82880*z.dt+(41440*z.du+((-25216)*z.joint+((-1010)*z.sr+((-10557)*z.x10+((-4102)*z.x14+(21114*z.x15+((-20326)*z.x17+(8679*z.x18+((-71233)*z.x19+((-25216)*z.x4+(82880*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give9 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F358 z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,uBQ6⟩
 change 20260659968+((-2492)*z.cr+(124672*z.db+(150528*z.dt+(68800*z.du+((-1733)*z.sr+((-17026)*z.x10+((-21820)*z.x14+(34052*z.x15+((-34748)*z.x17+(19322*z.x18+((-122174)*z.x19+((-68800)*z.x4+((-68800)*z.x5+(137600*z.x6+((-1366)*z.xr)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give10 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F359 z:=by
 have h:=pay ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩ ⟨by decide,by decide,by decide,uBSZ⟩
 change 25846625280+((-26975)*z.cr+(137728*z.db+(172544*z.dt+(86272*z.du+((-121088)*z.joint+((-2158)*z.sr+((-21568)*z.x10+((-8320)*z.x14+(43136*z.x15+((-43136)*z.x17+(18175*z.x18+((-147583)*z.x19+((-51456)*z.x4+((-51456)*z.x5+(172544*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give11 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F360 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,uBRn⟩
 change 34108284032+((-9187)*z.cr+(203904*z.db+(227328*z.dt+(113664*z.du+((-137088)*z.joint+((-929)*z.mix+((-33208)*z.x10+((-23824)*z.x14+(66416*z.x15+((-47248)*z.x17+(29203*z.x18+((-209283)*z.x19+((-180480)*z.x4+((-90240)*z.x5+(137088*z.x6+((-4851)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give12 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F361 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,uBRz⟩
 change 39186787712+((-3632)*z.cr+(227008*z.db+(296512*z.dt+(130880*z.du+((-261760)*z.joint+((-2626)*z.sr+((-29604)*z.x10+((-36920)*z.x14+(59208*z.x15+((-71672)*z.x17+(37371*z.x18+((-227459)*z.x19+((-96128)*z.x4+(261760*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give13 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F362 z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,uBRx⟩
 change 40394802880+((-3295)*z.cr+(230784*z.db+(307840*z.dt+(134656*z.du+((-269312)*z.joint+((-2726)*z.sr+((-29771)*z.x10+((-36586)*z.x14+(59542*z.x15+((-75114)*z.x17+(38523*z.x18+((-232721)*z.x19+((-96128)*z.x4+((-96128)*z.x5+(269312*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give14 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F363 z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,uBcA⟩
 change 45312157408+((-6438)*z.cr+(269508*z.db+(52*z.dt+(154706*z.du+((-8)*z.joint+((-1486)*z.sr+((-31592)*z.x10+((-51618)*z.x14+(63164*z.x15+((-91522)*z.x17+(43209*z.x18+((-261059)*z.x19+(2714*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187478*z.x6+((-2714)*z.x8+((-3590)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give15 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F364 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,uBb6⟩
 change 45406586656+((-1988)*z.cr+(258936*z.db+(60*z.dt+(155174*z.du+((-8)*z.joint+((-518)*z.mix+((-1998)*z.sr+((-31649)*z.x10+((-40464)*z.x14+(63276*z.x15+((-91876)*z.x17+(43299*z.x18+((-261727)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187736*z.x6+((-8)*z.x8+((-8)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give16 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F365 z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,uBSY⟩
 change 51755166720+((-52475)*z.cr+(274816*z.db+(343808*z.dt+(171904*z.du+((-343808)*z.joint+((-4198)*z.sr+((-42976)*z.x10+((-16960)*z.x14+(85952*z.x15+((-85952)*z.x17+(36763*z.x18+((-294619)*z.x19+((-102912)*z.x4+((-102912)*z.x5+(343808*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give17 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F366 z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,uBb9⟩
 change 77303120000+((-1728)*z.back+((-32492)*z.cr+(445288*z.db+(535864*z.dt+(245288*z.du+((-8)*z.joint+((-3832)*z.sr+((-52009)*z.x10+((-95982)*z.x14+((-186550)*z.x15+((-141270)*z.x17+(73718*z.x18+(158112*z.x19+(5168*z.x27+((-200008)*z.x4+((-200008)*z.x5+(490540*z.x6+((-5168)*z.x8+((-5652)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give18 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F367 z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,uBR0⟩
 change 78043175040+((-8688)*z.cr+(452608*z.db+(588800*z.dt+(260352*z.du+((-520704)*z.joint+((-5342)*z.sr+((-58382)*z.x10+((-75492)*z.x14+(116764*z.x15+((-143588)*z.x17+(74427*z.x18+((-451543)*z.x19+((-192256)*z.x4+(520704*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give19 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F368 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,uBb7⟩
 change 80780298016+((-22204)*z.cr+(458054*z.db+(58*z.dt+(258054*z.du+((-316086)*z.joint+((-5388)*z.mix+((-1220)*z.sr+((-58625)*z.x10+((-82750)*z.x14+(117228*z.x15+((-140804)*z.x17+(77034*z.x18+((-452294)*z.x19+(8*z.x27+((-200008)*z.x4+((-329252)*z.x5+(516072*z.x6+((-8)*z.x8+((-998)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give20 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F369 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,uBb8⟩
 change 81584555808+((-22714)*z.cr+(460466*z.db+(54*z.dt+(260466*z.du+((-320912)*z.joint+((-5998)*z.mix+((-1194)*z.sr+((-58072)*z.x10+((-83856)*z.x14+(116124*z.x15+((-144322)*z.x17+(77801*z.x18+((-454371)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(411122*z.x6+((-8)*z.x8))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give21 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F370 z:=by
 exact (le_refl (0:ℚ))
theorem give22 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F371 z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,uBR1⟩
 change 269642451328+((-187225)*z.cr+(1470720*z.db+(1786880*z.dt+(893440*z.du+((-1786880)*z.joint+((-16302)*z.mix+((-5166)*z.sr+((-230630)*z.x10+((-116020)*z.x14+(461260*z.x15+((-432180)*z.x17+(208242*z.x18+((-1562942)*z.x19+((-577280)*z.x4+((-577280)*z.x5+(1786880*z.x6+((-2104)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give23 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F372 z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,uBR2⟩
 change 273750630016+((-160995)*z.cr+(1544000*z.db+(1851520*z.dt+(925760*z.du+((-14654)*z.mix+((-6102)*z.sr+((-245290)*z.x10+((-127660)*z.x14+(490580*z.x15+((-435180)*z.x17+(217104*z.x18+((-1633444)*z.x19+((-618240)*z.x4+((-618240)*z.x5+(1851520*z.x6+((-7748)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give24 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F373 z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,uBQi⟩
 change 284711856704+((-287475)*z.cr+(1559024*z.db+((-12042612196)*z.dt+(955248*z.du+((-1251776)*z.joint+((-22998)*z.sr+((-248246)*z.x10+((-107284)*z.x14+(496492*z.x15+((-458756)*z.x17+(202527*z.x18+((-1654267)*z.x19+((-603776)*z.x4+(1910496*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give25 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F374 z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,uBR4⟩
 change 322143966720+((-24290)*z.cr+(1850368*z.db+(2458624*z.dt+(1077248*z.du+((-2154496)*z.joint+((-21707)*z.sr+((-239896)*z.x10+((-293328)*z.x14+(479792*z.x15+((-597456)*z.x17+(307213*z.x18+((-1864253)*z.x19+((-773120)*z.x4+((-773120)*z.x5+(2154496*z.x6+((-1349)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give26 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F375 z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,uBQ7⟩
 change 326435902208+((-58188)*z.cr+(1982976*z.db+(2383360*z.dt+(1091584*z.du+((-1291776)*z.joint+((-26180)*z.sr+((-267206)*z.x10+((-356980)*z.x14+(534412*z.x15+((-557172)*z.x17+(311311*z.x18+((-1937307)*z.x19+((-891392)*z.x4+((-891392)*z.x5+(2183168*z.x6+((-22338)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give27 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F376 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,uBR5⟩
 change 646996444160+((-49390)*z.cr+(3710464*z.db+(4946432*z.dt+(2164224*z.du+((-2782208)*z.joint+((-43741)*z.sr+((-476748)*z.x10+((-592744)*z.x14+(953496*z.x15+((-1210728)*z.x17+(617009*z.x18+((-3734729)*z.x19+((-1546240)*z.x4+((-1546240)*z.x5+(4328448*z.x6+((-1207)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give28 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F377 z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,uBQ5⟩
 change 796561124096+((-132188)*z.cr+(4935424*z.db+(5381504*z.dt+(2690752*z.du+((-2031616)*z.joint+((-65533)*z.sr+((-670770)*z.x10+((-903132)*z.x14+(1341540*z.x15+((-1349212)*z.x17+(759658*z.x18+((-4791950)*z.x19+((-2244672)*z.x4+((-213056)*z.x5+(5381504*z.x6+((-53734)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give29 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give30 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give31 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give32 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give33 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F379 z:=by
 have h:=pay ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ (0) ⟨by decide,by decide,by decide,uCXa⟩
 change 4201647388544+((-247563)*z.back+((-1096271)*z.cr+(21352511*z.db+(28822035*z.dt+(13607501*z.du+((-50)*z.joint+((-296353)*z.sr+((-1818050)*z.x10+((-4108910)*z.x14+(3635500*z.x15+((-9971401)*z.x17+(4006989*z.x18+((-21249390)*z.x19+((-18490982)*z.x4+((-17534051)*z.x5+(16468080*z.x6+((-366767)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give34 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F380 z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,uBWx⟩
 change 4264955066880+((-250064)*z.back+((-886355)*z.cr+(21589938*z.db+(30032520*z.dt+(13745056*z.du+((-50)*z.joint+((-464750)*z.sr+((-2130528)*z.x10+((-3583826)*z.x14+(4260456*z.x15+((-9484000)*z.x17+(3510016*z.x18+((-21514928)*z.x19+((-17961176)*z.x4+((-17710747)*z.x5+(16635241*z.x6+((-345476)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give35 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F381 z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,uBYf⟩
 change 4512770799072+((-2145535)*z.cr+(25620804*z.db+((-9964352780)*z.dt+(15317006*z.du+((-10779273)*z.joint+((-119194)*z.sr+((-3593358)*z.x10+((-3117082)*z.x14+(7186116*z.x15+((-8130290)*z.x17+(4303689*z.x18+((-26806211)*z.x19+((-34911842)*z.x4+((-2456046)*z.x5+(30632811*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give36 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F382 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,uCrL⟩
 change 4529229247968+((-4133687)*z.cr+(25191969*z.db+((-9963923945)*z.dt+(15317006*z.du+((-50)*z.joint+((-330691)*z.sr+((-4055522)*z.x10+((-1763919)*z.x14+((-1711952)*z.x15+((-7205962)*z.x17+(3327312*z.x18+((-7109370)*z.x19+((-35266273)*z.x4+((-2633261)*z.x5+(30632811*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give37 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F383 z:=by
 have h:=pay ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrR⟩⟩
 change 4532444594176+((-2033175)*z.cr+(32647564*z.db+((-9971564228)*z.dt+(15270834*z.du+((-13132240)*z.joint+((-4352460)*z.x10+((-8671810)*z.x14+(8704320*z.x15+((-6565914)*z.x17+(4322476*z.x18+((-28297030)*z.x19+(1053123*z.x27+((-35060363)*z.x4+((-2529007)*z.x5+(30540468*z.x6+((-1053123)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give38 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F384 z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,uBYZ⟩
 change 4544683823040+((-391555)*z.cr+(26717727*z.db+((-9965449703)*z.dt+(15317006*z.du+((-17865810)*z.joint+((-310904)*z.sr+((-3461212)*z.x10+((-4478297)*z.x14+(6921824*z.x15+((-8394582)*z.x17+(4334117*z.x18+((-26572347)*z.x19+((-11400971)*z.x4+((-2506679)*z.x5+(30632811*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give39 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F385 z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,uC9K⟩
 change 4546268448640+((-595210)*z.cr+(28470068*z.db+((-19966257268)*z.dt+(15553200*z.du+((-11637336)*z.joint+((-441608)*z.sr+((-3846751)*z.x10+((-5223366)*z.x14+(7692302*z.x15+((-7859698)*z.x17+(4335634*z.x18+((-27579936)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18817840*z.x6+((-153628)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give40 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F386 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=128) (by decide))⟩
 change 4602531862784+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give41 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F387 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=256) (by decide))⟩
 change 4602585788928+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give42 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F388 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=512) (by decide))⟩
 change 4602693641216+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give43 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F389 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=1024) (by decide))⟩
 change 4602909345792+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give44 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F390 z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,uBYe⟩
 change 4700600404992+((-2142696)*z.cr+(26664928*z.db+((-19964258032)*z.dt+(15601724*z.du+((-20401364)*z.joint+((-119034)*z.sr+((-3809261)*z.x10+((-3444682)*z.x14+(7617322*z.x15+((-7983202)*z.x17+(4482807*z.x18+((-27700653)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give45 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F391 z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,uC9D⟩
 change 4758563613408+((-1054845)*z.cr+(27141148*z.db+((-9966286620)*z.dt+(15213632*z.du+((-35141889)*z.joint+((-237155)*z.sr+((-3665995)*z.x10+((-4595526)*z.x14+(7331390*z.x15+((-7881642)*z.x17+(4538092*z.x18+((-27082514)*z.x19+(2357837*z.x27+((-34805262)*z.x4+((-2399847)*z.x5+(30426064*z.x6+((-2357837)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give46 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F392 z:=by
 have h:=pay ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBSi (P:=2048) (by decide))⟩⟩
 change 5218554085376+((-2451858)*z.cr+(37475682*z.db+(32537206*z.dt+(17509222*z.du+((-4000)*z.joint+((-5000429)*z.x10+((-9965602)*z.x14+(5050386*z.x15+((-7508364)*z.x17+(4976801*z.x18+((-22585937)*z.x19+((-28430884)*z.x4+((-22214694)*z.x5+(21368604*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give47 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F393 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩
 change 7222835710976+((-301796)*z.cr+(41896912*z.db+((-19943612408)*z.dt+(24571126*z.du+((-100)*z.joint+((-506998)*z.sr+((-5365409)*z.x10+((-6594968)*z.x14+(10729616*z.x15+((-13840308)*z.x17+(6888133*z.x18+((-42187673)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give48 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F394 z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩
 change 7231644761600+((-4250494)*z.cr+(39781538*z.db+((-19941497042)*z.dt+(24571124*z.du+((-100)*z.joint+((-236134)*z.sr+((-5493721)*z.x10+((-4222972)*z.x14+(10986242*z.x15+((-13583682)*z.x17+(6896538*z.x18+((-42452704)*z.x19+((-62507042)*z.x4+((-31253772)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give49 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F395 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩
 change 7252630487296+((-7692558)*z.cr+(39020166*z.db+((-19940735670)*z.dt+(24571124*z.du+((-100)*z.joint+((-615396)*z.sr+((-6142706)*z.x10+((-2163630)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5070363*z.x18+((-41924499)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give50 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F396 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,(uDdu (P:=128) (by decide))⟩
 change 7288834355200+((-4311094)*z.cr+(39910818*z.db+((-19941626322)*z.dt+(24571124*z.du+((-100)*z.joint+((-239500)*z.sr+((-5558361)*z.x10+((-4222972)*z.x14+((-5173732)*z.x15+((-13454402)*z.x17+(6951078*z.x18+((-10058016)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give51 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F397 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,uDdv⟩
 change 7301407107264+((-276360)*z.cr+(41945602*z.db+((-19943661098)*z.dt+(24571126*z.du+((-15962538)*z.joint+((-488322)*z.sr+((-5465953)*z.x10+((-6442570)*z.x14+(10930704*z.x15+((-13639220)*z.x17+(6963121*z.x18+((-42463749)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6+((-5888)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give52 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F398 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=512) (by decide))⟩
 change 7320089211904+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give53 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F399 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩
 change 7320447903744+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give54 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F400 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩
 change 7321165287424+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases h.ucJ with ⟨Z40,Z41⟩|⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,re,ezr,erz,kwz,z0x0,z0x1,Z13,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hr,h.b0,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,Z13,Z20,Z40]
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,ez,ezr,hz.hw,z0x0,z0x1,Z13,Z50]
      ·linarith only[h.q.he.2,z0x0,Z30,Z41,Z42]
      ·linarith only[h.q.he.2,z0x0,Z30,Z41,Z42]
      ·linarith only[h.q.he.2,z0x0,Z30,Z41,Z42]
      ·linarith only[h.q.he.2,z0x0,Z30,Z41,Z42]
      ·linarith only[h.q.he.2,z0x0,Z30,Z41,Z42]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,um,ut,uk,erz,z0x1,Z13,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z13,Z20]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,Z14,Z20]
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,un,ut,ezr,erz,z0x0,z0x1,Z14]
     ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.q.hs,h.pay.pos,ut,ez,z0x0,z0x1,Z14,Z20,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ut,ez,erz,z0x0,z0x1,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,ut,ez,erz,z0x0,z0x1,Z14,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.pay.pos,ut,ez,erz,z0x0,z0x1,Z14,Z20,Z21,Z22,Z23]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.pos,yn,ya,ezr,erz,z0x0,Z11,Z20,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.pay.pos,h.limit,ut,ez,z0x0,Z11,Z20,Z30,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z32,Z33,Z40]
      ·rcases ubS h.q.hp (by decide) (2) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,ut,erz,az,z0x0,Z11,Z20,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z30,Z60]
        ·linarith only[Z31,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,Z11,Z20,Z30,Z33,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z30,Z60]
        ·linarith only[Z31,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,Z11,Z20,Z30,Z40,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·linarith only[h.q.he.1,h.q.hv.2,erz,z0x0,Z20,Z32,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,Z11,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,un,ut,ezr,z0x0,Z11,Z20,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,un,ut,ezr,z0x0,Z11,Z20,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,hz.hw,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,hz.hw,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z30,Z60]
        ·linarith only[Z31,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,Z11,Z20,Z30,Z33,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
       ·rcases h.ucM with Z60|Z60|Z60|Z60|⟨Z60,Z61⟩|Z60|Z60|Z60
        ·linarith only[Z30,Z60]
        ·linarith only[Z31,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,re,ut,erz,z0x0,Z11,Z20,Z30,Z33,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z61]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·linarith only[h.q.he.1,h.q.hv.2,erz,z0x0,Z20,Z32,Z40,Z41]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.floor,yn,ya,ezr,erz,z0x0,Z11,Z31]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,av,ez,ezr,erz,az,z0x0,Z11,Z20,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.limit,un,ut,ue,ez,ezr,z0x0,Z11,Z20,Z31]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z32,Z33,Z40]
      ·rcases ubS h.q.hp (by decide) (2) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z40]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.pay.pos,h.pay.floor,ut,erz,az,z0x0,Z11,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
     ·rcases h.ucM with Z40|Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z40,Z50,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,ut,ezr,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,ez,erz,z0x0,Z11,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z40,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z50,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,hz.hw,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z40]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.pay.pos,h.pay.pole.1,h.pay.floor,un,yn,ya,ezr,erz,z0x0,Z12]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.pay.pos,um,ut,ez,erz,az,z0x0,Z11,Z20]
   ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
    ·linarith only[Z20,Z30]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,Z11,Z31]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,av,ez,ezr,erz,az,z0x0,Z11,Z20,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,Z11,Z20,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,erz,z0x0,Z11,Z30,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,Z11,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,ut,ez,erz,z0x0,Z11,Z30,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.limit,un,ut,ue,ez,ezr,z0x0,Z11,Z20,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,Z11,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,av,rb,ez,ezr,erz,z0x0,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,Z12]
   ·rcases ubS h.q.hp (by decide) (3) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,z0x0,Z12,Z20]
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,Z10,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases ubV hb0 (by decide) (-3) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.pay.pos,ut,kwz,Z11,Z30,Z40,Z50]
       ·rcases step53 k (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,Z11,Z20,Z30,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,ut,Z10,Z11,Z20,Z30,Z40,Z60]
      ·rcases h.neg hz with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,h.pay.pole.1,ez,kz,Z10,Z11,Z40,Z45,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,h.pay.pole.1,ez,kz,Z10,Z11,Z40,Z45,Z51]
     ·rcases h.fix with Z40|⟨Z40,Z41,Z42⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,av,uk,Z10,Z11,Z20,Z31,Z41,Z42]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,ie,Z11,Z20]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,z0x0,Z12,Z20]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,z0x0,Z12,Z20]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,Z12,Z20]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,her,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx3,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wx0,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx7,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wx0,wx1,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx7,Z20]
    ·rcases ubS h.q.hp (by decide) (7) with Z30|Z30
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,hg,hs,wx0,wx1,wx7,Z20,Z30,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z50|Z50
       ·rcases step53 b (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,uv,hg,ie,hs,wx0,wx1,wx7,Z20,Z30,Z40]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,um,av,hg,hk,wx0,wx1,wx7,Z20,Z41,Z60]
       ·rcases step53 b (0) with Z60|Z60
        ·rcases step53 a (6) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,uv,hg,hs,wx0,wx1,wx7,Z20,Z30,Z40]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,hs,wx0,wx1,wx7,Z20,Z30,Z41,Z70]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,um,ya,hg,hk,wx0,wx1,wx7,Z20,Z41,Z50,Z60]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,hs,g0x0,wx1,wx7,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,hs,g0x0,wx1,wx7,Z30,Z45]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wx5,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hs,g0x0,wx0,wx5,Z20,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases step53 e (0) with Z60|Z60
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.pay.pos,ut,uk,ie,hs,g0x0,wx0,wx5,Z40,Z60]
         ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.limit,ut,ya,ie,hs,g0x0,wx0,wx5,Z40,Z60,Z70]
        ·rcases step53 k (0) with Z70|Z70
         ·rcases step53 i (0) with Z80|Z80
          ·linarith only[h.q.hv.1,h.b0,h.so,re,hk,Z60,Z70,Z80]
          ·rcases step53 k (-1) with Z90|Z90
           ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,re,ie,hk,Z90]
           ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pos,re,ut,hk,g0x0,wx0,wx5,Z40,Z80,Z90]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,re,ut,hk,g0x0,wx0,wx5,Z40,Z50,Z70]
       ·rcases ubS h.q.hp (by decide) (0) with Z60|Z60
        ·linarith only[h.q.he.2,rv,Z50,Z60]
        ·rcases step53 k (2) with Z70|Z70
         ·linarith only[h.q.hi,ie,hk,Z50,Z53,Z60,Z70]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.pay.pos,h.pay.pole.1,hk,g0x0,wx0,wx5,Z55,Z60,Z70]
      ·rcases h.fix with Z50|⟨Z50,Z51,Z52⟩
       ·linarith only[Z40,Z50]
       ·rcases h.uCases with Z60|⟨Z60,Z61,Z62,Z63,Z64⟩
        ·rcases ubS h.modT (by decide) (0) with Z70|Z70
         ·linarith only[Z40,Z60,Z70]
         ·rcases step53 k (0) with Z80|Z80
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,re,ue,hk,g0x0,wx0,wx5,Z60,Z70,Z80]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,ue,yn,ya,hk,g0x0,wx0,wx5,Z41,Z51,Z60,Z80]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pos,uk,ur,hk,g0x0,wx0,wx5,Z41,Z51,Z60,Z62]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,w71,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,g0x0,w71,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,hw,high.eq,la,wax0,wax1,Z22]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (14) with Z30|Z30
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases step53 i (0) with Z50|Z50
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.bi,h.pay.pos,h.pay.pole.1,av,hg,high.eq,la,wax0,Z21,Z30]
      ·rcases ubS h.q.hp (by decide) (13) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
       ·rcases h.cash67 with Z70|⟨Z70,Z71⟩
        ·rcases h.ueM high with ⟨Z80,Z81⟩|Z80|⟨Z80,Z81,Z82,Z83⟩|⟨Z80,Z81,Z82,Z83⟩
         ·linarith only[Z70,Z80]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.pay.pos,ut,ie,high.eq,g0x0,wax0,Z21,Z50,Z60,Z70,Z80]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,Z30,Z81]
         ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,Z30,Z82]
        ·rcases h.uCases with Z80|⟨Z80,Z81,Z82,Z83,Z84⟩
         ·rcases ubS h.modT (by decide) (0) with Z90|Z90
          ·linarith only[Z70,Z80,Z90]
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z100|Z100
           ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.pay.pos,ay,ie,high.eq,g0x0,wax0,Z21,Z50,Z60,Z80,Z90,Z100]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,Z30,Z100]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,Z30,Z82]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z30,Z41,Z43]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,g0x0,wax0,Z21,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,Z21,Z30,Z41,Z45]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (12) with Z30|Z30
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1,Z23,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,hg,high.eq,la,wax0,wax1,Z23,Z30]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
      ·rcases step53 e (0) with Z60|Z60
       ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z50,Z60]
       ·rcases ubS h.q.hp (by decide) (10) with Z70|Z70
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z70]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,g0x0,wax0,Z22,Z30,Z40,Z70]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,g0x0,wax0,Z22,Z30,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (11) with Z50|Z50
      ·rcases ubS h.q.hp (by decide) (10) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
       ·rcases h.uCases with Z70|⟨Z70,Z71,Z72,Z73,Z74⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,g0x0,wax0,Z22,Z30,Z40,Z60,Z70]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,Z50,Z72]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,high.eq,g0x0,wax0,Z22,Z41,Z50]
    ·rcases ubS h.q.hp (by decide) (11) with Z40|Z40
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z31,Z33,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,Z22,Z31,Z35,Z40]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[Z40,Z50]
      ·rcases step53 p (53) with Z60|Z60
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,ut,high.eq,g0x0,wax0,wax1,Z22,Z40,Z51,Z52,Z53,Z60]
       ·rcases ubS h.q.hp (by decide) (10) with Z70|Z70
        ·linarith only[h.q.hc,h.q.he.2,ut,yn,ya,hg,high.eq,wax0,wax1,Z22,Z30,Z40,Z52,Z60,Z70]
        ·linarith only[h.q.hc,h.q.hi,ut,high.eq,g0x0,wax0,wax1,Z22,Z30,Z40,Z51,Z52,Z53,Z70]
      ·linarith only[h.q.hc,h.q.he.2,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z40,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z22,Z40,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z22,Z40,Z51,Z53]
     ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.floor,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,Z22,Z30,Z41]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[Z34,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,Z22,Z30,Z31,Z35,Z43]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[ie,high.w2,Z30,Z31,Z41]
     ·linarith only[ie,high.w2,Z30,Z31,Z41]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·rcases h.cash67 with Z60|⟨Z60,Z61⟩
       ·linarith only[Z50,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,Z21,Z40,Z61]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,high.eq,high.w2,g0x0,wax0,Z21,Z50,Z52,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,ut,yn,ya,high.eq,lm,g0x0,wax0,Z21,Z40,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z50,Z51,Z53]
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[Z44,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,Z21,Z40,Z41,Z45,Z53]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z40,Z41,Z52]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.pay.floor,av,high.eq,high.w2,lm,g0x0,Z21,Z30,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,ut,high.eq,high.w2,g0x0,Z21,Z30,Z40,Z42,Z43]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,Z21,Z30,Z40,Z43]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,ut,ie,high.eq,lm,g0x0,Z21,Z30,Z40,Z41,Z43]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,Z21,Z30,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y2,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,high.eq,la,g0x0,g0x1,y2,Z10,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.pay.pos,av,yn,ya,high.eq,lm,g0x0,g0x1,y2,Z10,Z20,Z41]
     ·rcases ubS h.q.hp (by decide) (20) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[h.q.hL,ut,yn,ya,high.eq,lm,g0x0,g0x1,y2,Z10,Z20,Z30,Z32,Z33,Z50]
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.pay.pos,ut,high.eq,g0x0,g0x1,y2,Z10,Z30,Z31,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (20) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,lm,g0x0,Z31,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
        ·linarith only[Z30,Z60]
        ·rcases ubS h.q.hp (by decide) (21) with Z70|Z70
         ·rcases step53 k (45) with Z80|Z80
          ·linarith only[high.eq,high.w2,lm,g0x0,Z10,Z31,Z50,Z70,Z80]
          ·linarith only[h.q.hL,h.q.he.2,h.b0,h.bi,ut,high.eq,lm,g0x0,g0x1,y2,Z20,Z30,Z33,Z40,Z80]
         ·linarith only[h.q.hi,high.eq,g0x0,Z20,Z31,Z32,Z60,Z70]
        ·linarith only[h.q.hL,ut,high.eq,g0x0,g0x1,y2,Z10,Z20,Z30,Z31,Z50,Z61,Z62,Z63]
        ·rcases ubS h.q.hp (by decide) (21) with Z70|Z70
         ·linarith only[h.q.he.2,lm,g0x0,Z50,Z61,Z70]
         ·linarith only[h.q.hL,h.q.he.2,h.b0,h.bi,h.pay.pos,ut,high.w5,g0x0,g0x1,y2,Z10,Z20,Z30,Z70]
       ·linarith only[h.q.he.2,Z20,Z31,Z50]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,g0x1,y2,Z10,Z30,Z31,Z33]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,ut,ie,high.eq,lm,g0x0,g0x1,y2,Z10,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,Z20,Z21,Z40]
      ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.pay.pole.1,ie,high.eq,g0x0,g0x1,y2,Z10,Z21,Z25,Z33,Z40]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,cm,high.eq,la,g0x0,y2,Z10]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,cm,high.eq,lm,la,g0x0,y2,Z10,Z11]
    ·linarith only[h.q.he.2,h.q.hi,h.pay.pos,h.pay.pole.1,cm,high.eq,high.w2,g0x0,y2,Z10,Z11,Z20,Z21,Z25]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.pay.pos,h.pay.floor,ut,av,cm,high.eq,high.w2,lm,g0x0,y2,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5014 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5014 z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,cast75xh325k6⟩
 change (7390945022592+((-745378)*z.back+((-311606)*z.cr+(33847642*z.db+(61585038*z.dt+(24382928*z.du+((-20)*z.joint+((-966686)*z.mix+((-2775433)*z.x10+((-3913848)*z.x14+(5550584*z.x15+((-18832062)*z.x17+(7048521*z.x18+((-36981751)*z.x19+((-31310146)*z.x4+((-31310146)*z.x5+29712572*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh297k7:MixRules62 .psi 256 ⟨33629437,24820921,-31456890,4670103,20749964,-25419928,-4138460,0,682002,10,635985,4464301,-11066869,0,1084399,0,470747⟩ 415443:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z13,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ut,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.limit,re,un,ut,ya,ezr,erz,z0x0,z0x1,z0x3,Z13,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,un,ut,uv,ez,erz,kz,z0x1,z0x3,Z13,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z13,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z13,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x3,Z13,Z20,Z21,Z22,Z23]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z14,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ezr,erz,kwz,z0x0,z0x1,z0x3,Z14]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,ut,ez,erz,z0x0,z0x1,z0x3,Z14,Z20,Z21,Z22,Z23]
  ·rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·rcases h.ucM with Z50|Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[Z30,Z50]
       ·linarith only[Z31,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z51]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z33,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.limit,un,ut,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.limit,un,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z11,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z40]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z12,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z12,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z12,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z12,Z30,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z12,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z12,Z30,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z12,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z12,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,av,ez,ezr,erz,hz.hw,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z11,Z30,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z11,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,z0x1,Z11,Z30,Z32,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z20,Z33]
  ·obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,um,rb,ez,ezr,az,hz.hw,z0x0,z0x1,Z11]
  ·rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z12]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,Z12]
   ·rcases ubS h.q.hp (by decide) (63) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,Z11,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·rcases ubV hb0 (by decide) (-9) with Z30|Z30
     ·rcases ubV hb0 (by decide) (-49) with Z40|Z40
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.pay.floor,ut,av,uk,cm,lf,z0x1,Z11,Z20,Z40]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.bi,h.pay.floor,ut,av,uk,cm,hg,z0x1,Z11,Z20,Z40]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.pay.pos,ut,uv,cm,hg,z0x1,Z11,Z20,Z30]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z11,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x1,Z10,Z12,Z20]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,Z12,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z12,Z20]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,un,ut,av,yn,ya,cm,z0x0,z0x1,Z12,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x0,z0x2,Z11,Z12]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,hw,gr,her,z0x2,Z10,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,hw,gr,her,z0x0,z0x2,Z11]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.pay.floor,ut,uv,av,cm,hw,gr,her,z0x0,z0x1,Z11]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,wx3,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hg,hs,hL,wx0,wx1,wx3,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hg,hs,wx0,wx1,wx3,wx7,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,Z20]
    ·rcases ubS h.q.hp (by decide) (63) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,hg,hk,wx0,wx1,wx3,wx7,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,ut,uv,hs,g0x0,wx1,wx3,wx7,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wx2,wx5,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,hs,g0x0,wx0,wx2,wx5,Z20,Z30]
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases step53 k (0) with Z60|Z60
        ·rcases step53 i (0) with Z70|Z70
         ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wx0,wx2,wx5,Z60,Z70]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pos,re,ut,hk,g0x0,wx0,wx2,wx5,Z40,Z70]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,ue,hk,g0x0,wx0,wx2,wx5,Z50,Z60]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.limit,ut,ya,hk,g0x0,wx0,wx2,wx5,Z40,Z50,Z60,Z70]
       ·rcases ubS h.q.hp (by decide) (0) with Z60|Z60
        ·linarith only[h.q.he.2,rv,Z50,Z60]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,hs,g0x0,wx0,wx2,wx5,Z55,Z60]
      ·rcases h.fix with Z50|⟨Z50,Z51,Z52⟩
       ·linarith only[Z40,Z50]
       ·rcases ubS h.modT (by decide) (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,uk,ue,hk,g0x0,wx0,wx2,wx5,Z40,Z41,Z51,Z60]
        ·rcases step53 k (0) with Z70|Z70
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.pay.pos,re,ue,hk,g0x0,wx0,wx2,wx5,Z60,Z70]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,ue,yn,ya,hk,g0x0,wx0,wx2,wx5,Z41,Z51,Z60,Z70]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,cm,ie,hs,lmu,g0x0,y71,w71,Z10,Z20]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,g0x0,y71,w71,Z20,Z21]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY g0x0
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,hg,hw,high.eq,la,wax0,wax1,wax2,Z22]
   ·obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases ubS h.q.hp (by decide) (114) with Z50|Z50
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z50]
      ·rcases ubS h.q.hp (by decide) (115) with Z60|Z60
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,g0x0,wax0,wax1,Z21,Z40,Z50,Z70]
        ·linarith only[h.q.he.2,hg,high.eq,wax0,Z60,Z71,Z73]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.floor,un,ut,uv,ay,ie,high.eq,g0x0,wax0,wax1,Z21,Z30,Z60]
     ·rcases h.fix with Z50|⟨Z50,Z51,Z52⟩
      ·linarith only[Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,av,ay,hg,high.eq,la,wax0,wax1,Z21,Z30,Z40]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,ya,hg,high.eq,wax0,wax1,Z21,Z30]
   ·obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1,wax3,Z23]
   ·obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (89) with Z30|Z30
    ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
     ·rcases step53 i (0) with Z50|Z50
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z30,Z50]
      ·rcases ubS h.q.hp (by decide) (88) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.so,h.pay.pos,ut,high.eq,la,g0x0,wax0,wax2,Z22,Z40,Z50,Z60]
     ·rcases ubS h.modT (by decide) (0) with Z50|Z50
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.pay.pos,av,yn,ya,hg,high.eq,la,wax0,wax2,Z22,Z30,Z50]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax2,Z22,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,Z22,Z30,Z41,Z45]
   ·obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,Z41]
     ·rcases ubS h.q.hp (by decide) (84) with Z50|Z50
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z50]
      ·rcases step53 p (798) with Z60|Z60
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z40,Z41,Z42,Z43,Z60]
       ·linarith only[h.q.hc,h.bi,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z41,Z42,Z43,Z50]
     ·rcases ubS h.q.hp (by decide) (84) with Z50|Z50
      ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z41,Z50]
      ·rcases step53 k (213) with Z60|Z60
       ·linarith only[h.q.he.2,high.eq,lm,g0x0,wax0,Z30,Z41,Z60]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z22,Z30,Z40,Z43,Z50,Z60]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ie,high.eq,high.w5,lm,g0x0,wax0,wax1,wax2,Z22,Z40,Z43,Z50]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,ut,ie,high.eq,high.w5,lm,g0x0,wax0,wax1,wax2,Z22,Z40,Z43,Z50]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[Z34,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z22,Z30,Z31,Z35,Z43]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
     ·linarith only[ie,high.w2,Z30,Z31,Z41]
     ·linarith only[ie,high.w2,Z30,Z31,Z41]
   ·obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,Z51]
      ·rcases ubS h.q.hp (by decide) (84) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.bi,ut,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z50,Z51,Z52,Z53,Z60]
      ·rcases ubS h.q.hp (by decide) (84) with Z60|Z60
       ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,hg,lm,Z51,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,ut,high.eq,lm,g0x0,wax0,Z21,Z31,Z40,Z50,Z51,Z53,Z60]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,Z50,Z51,Z53]
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[Z44,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,Z21,Z31,Z40,Z41,Z45,Z53]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z40,Z41,Z52]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,Z51]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax1,Z21,Z30,Z40,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z50,Z51,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,Z50,Z51,Z53]
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[Z44,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax1,Z21,Z30,Z40,Z41,Z45,Z53]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z40,Z41,Z52]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
      ·linarith only[ie,high.w2,Z40,Z41,Z51]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y,y2,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,y,y2,Z10,Z11]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,ut,high.eq,high.w2,g0x0,g0x1,y,y2,Z10,Z20,Z32,Z33]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,ut,high.eq,high.w2,high.w5,lm,g0x0,g0x1,y,y2,Z10,Z20,Z33]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z31,Z33]
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,Z10,Z20,Z31,Z33]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,uv,av,high.eq,high.w2,lm,g0x0,g0x1,y,y2,Z10,Z20,Z21]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y,y2,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,la,g0x0,y,y2,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ut,av,cm,high.eq,high.w2,lm,g0x0,y,y2,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,un,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,y2]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,y2,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5194 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F5194 z:=by
 have h:=pay ⟨33629437,24820921,-31456890,4670103,20749964,-25419928,-4138460,0,682002,10,635985,4464301,-11066869,0,1084399,0,470747⟩ (415443) ⟨by decide,by decide,by decide,cast75xh297k7⟩
 change (15944498273792+((-1271970)*z.back+((-1364004)*z.cr+(68457260*z.db+(117046072*z.dt+(50840134*z.du+((-20)*z.joint+((-830886)*z.mix+((-941494)*z.sr+((-4670103)*z.x10+((-8276920)*z.x14+(9339928*z.x15+((-41499928)*z.x17+(15205329*z.x18+((-75385113)*z.x19+((-67258874)*z.x4+((-49641842)*z.x5+62913780*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,re,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.limit,re,ut,ya,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z30,Z40]
     ·linarith only[h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[h.q.he.2,z0x0,Z20,Z31,Z32]
     ·linarith only[h.q.he.2,z0x0,Z20,Z31,Z32]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10]
    ·linarith only[ya,Z11,Z20]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x4,Z10]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,z0x4]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ya,ezr,erz,z0x0,z0x1,z0x2,z0x4,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,ut,erz,z0x0,z0x1,z0x2,z0x4,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x2,z0x4,Z10,Z11,Z12,Z13]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,um,ut,ez,erz,az,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,z0x0,z0x1,Z10,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,un,ut,ue,ez,z0x0,z0x1,Z10,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,re,un,ut,ue,yn,ya,erz,z0x0,z0x1,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z30,Z40]
      ·linarith only[Z31,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z30,Z40]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z20,Z21,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z20,Z21,Z32,Z33]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,rb,ez,ezr,erz,az,z0x0,z0x2]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,av,ez,ezr,erz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x1,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,ef,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hs,rv,lmu,xmu,g0x0,Z12,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,uk,ur,hs,rv,g0x0,Z10,Z11,Z12]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.limit,ut,ur,ya,ie,hs,rv,g0x0,Z10,Z11,Z12,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uk,cm,hs,rv,lmu,xmu,g0x0,y,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS h.q.hp (by decide) (28) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,ut,av,hg,high.eq,wax0,wax1,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,Z30,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,Z30,Z31,Z35]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30,Z40]
       ·linarith only[ya,Z40,Z50]
      ·rcases ubS h.q.hp (by decide) (26) with Z50|Z50
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
        ·linarith only[ay,Z41,Z60]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,ya,hg,high.eq,wax0,wax1,wax2,wax3,Z40,Z50,Z60]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,g0x0,wax0,wax1,wax2,wax3,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.floor,ut,hg,high.eq,wax0,wax1,wax2,wax3,Z40,Z42]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20,Z30,Z31,Z35]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases ubS h.q.hp (by decide) (22) with Z30|Z30
     ·rcases step53 i (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,av,ay,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,wax2,Z40]
    ·rcases ubS h.q.hp (by decide) (22) with Z30|Z30
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z21,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z25,Z30]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z31]
     ·rcases ubS h.q.hp (by decide) (21) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,ut,yn,ya,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z30,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z30,Z41]
      ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
       ·rcases step53 i (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,ut,yn,ya,hg,high.eq,wax0,wax1,Z40,Z42,Z43,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,ut,yn,ya,high.eq,g0x0,wax0,wax1,Z40,Z41,Z43,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,Z30,Z40,Z41,Z43,Z50]
      ·rcases ubS h.q.hp (by decide) (21) with Z50|Z50
       ·rcases step53 e (0) with Z60|Z60
        ·linarith only[h.q.hi,hg,high.w2,lm,Z41,Z42,Z50,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,ut,high.eq,lm,g0x0,wax0,wax1,Z30,Z40,Z41,Z43,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,high.eq,high.w5,g0x0,wax0,wax1,Z30,Z40,Z41,Z43,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z40,Z41,Z43]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z40,Z41,Z43]
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[Z34,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z31,Z35,Z43]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,high.eq,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5154 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5154 z:=by
 have h:=pay ⟨100000500,97895237,-95070155,24030841,53162256,-77192957,-22269633,0,6751082,108085548,1409826,15446281,-23959546,0,791976,1843478,2543555⟩ ⟨by decide,by decide,by decide,cast75xp495k1⟩
 change (48474908972032+((-2819652)*z.back+((-13502164)*z.cr+(246987142*z.db+(308772510*z.dt+(154386194*z.du+((-216171096)*z.joint+((-5087110)*z.sr+((-24030841)*z.x10+((-44539266)*z.x14+(48061402*z.x15+((-106324512)*z.x17+(46229179*z.x18+((-248676495)*z.x19+((-200001000)*z.x4+((-195790474)*z.x5+(190140310*z.x6+(-3686956)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj468k0:Rules53 .p 256 ⟨36063247,23917946,-30602642,6190315,18526799,-24716974,-5992254,0,1868848,33910101,623205,4815863,-8906218,85483,363845,727689,877982⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z10]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,ut,ezr,kwz,z0x0,z0x1,z0x2,z0x3,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.limit,re,un,ut,ya,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,ez,erz,kz,z0x1,z0x2,z0x3,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z12,Z13]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,av,ez,ezr,erz,az,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.zero67 with Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z10,Z23]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,av,ez,ezr,erz,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,z0x2,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x1,z0x2,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,ef,z0x0,z0x1,z0x2,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,yn,ya,ie,hs,lmu,xmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,hs,rv,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,un,ut,ur,cm,hs,rv,lmu,xmu,g0x0,y,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (102) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases ubS h.q.hp (by decide) (89) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z20,Z30]
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z40]
      ·rcases ubS h.q.hp (by decide) (90) with Z50|Z50
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z60|Z60
        ·linarith only[ay,Z41,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ya,hg,high.eq,wax0,wax1,wax2,Z20,Z50,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax1,wax2,Z20,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax1,wax2,Z20,Z42]
    ·rcases ubS h.q.hp (by decide) (89) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31,Z33]
    ·rcases ubS h.q.hp (by decide) (85) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,av,yn,ya,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z30]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z30,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,g0x1,y,Z10,Z21]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,Z10,Z20,Z21,Z23]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,un,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,Z10,Z23]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z20,Z21,Z23]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.eq,la,g0x0,y,Z10]
   ·rcases ubS h.q.hp (by decide) (255) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.w2,lm,la,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,yn,ya,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,high.w2,lm,g0x1,y,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,high.w2,lm,la,y,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5143 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5143 z:=by
 have h:=pay ⟨36063247,23917946,-30602642,6190315,18526799,-24716974,-5992254,0,1868848,33910101,623205,4815863,-8906218,85483,363845,727689,877982⟩ ⟨by decide,by decide,by decide,cast75xj468k0⟩
 change (15622366464512+((-1246410)*z.back+((-3737696)*z.cr+(73799366*z.db+(104674094*z.dt+(49434228*z.du+((-67820202)*z.joint+((-1755964)*z.sr+((-6190315)*z.x10+((-11984508)*z.x14+(12380350*z.x15+((-37053598)*z.x17+(14812989*z.x18+((-76627287)*z.x19+((-72126494)*z.x4+((-47835892)*z.x5+(61205284*z.x6+(-1455378)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,urj] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ+2*z:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,yj,Z10]
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,re,ut,ezr,erz,z0x0,z0x1,yj,Z10]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,erz,z0x0,z0x1,yj,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,yj,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,yj,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,yj,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,yj,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,yj,Z10,Z11,Z12,Z13]
  ·have yj:-128≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,yj,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,z0x0,yj,Z10,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,yj,Z10,Z13]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,yj,Z13]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,yj,Z10,Z12,Z13]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,ez,hz.hw,z0x0,yj,Z10,Z13,Z20]
    ·linarith only[Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,yj,Z13,Z20]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,yj,Z13]
  ·have yj:-128≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,yj,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,re,ut,ez,ezr,erz,az,hz.hw,z0x0,yj,Z10]
  ·have yj:-128≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,yj]
  ·have yj:-128≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases ubS h.q.hp (by decide) (7) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,uk,ez,z0x0,yj,Z10,Z20,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.b0,h.bi,h.so,h.cz,h.pay.pos,ut,ez,kz,z0x0,yj,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,yj,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,ez,z0x0,yj,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ez,z0x0,yj,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,ez,z0x0,yj,Z20,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ez,z0x0,yj,Z20,Z21,Z22,Z23]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  have yj:-128≤yJ:=by norm_num[urn,urj] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,her,z0x0,yj]
  ·linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,her,z0x0,yj]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,ef,her,yj]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,ie,hw,her,z0x0,yj]
  ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hg,ie,hw,her,z0x0,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn3 g0x0
   simp only[urn,urj] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75t0 eqn lo eqn3 ud (by decide) with ⟨⟨Z10,Z11⟩,yj⟩|⟨⟨Z10,Z11,Z12,Z13⟩,yj⟩|⟨⟨Z10,Z11,Z12,Z13⟩,yj⟩|⟨⟨Z10,Z11,Z12⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,hL,Z10,yj,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,Z10,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,yj,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,Z10,Z11,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hk,Z10,Z11,yj,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,Z10,Z11,yj,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,re,ut,ur,ue,hk,rv,g0x0,Z10,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have yj:=rest3 (by omega)
   norm_num[urn,urj] at yj
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,yn,ya,cm,hs,lmu,g0x0,yj,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,lmu,g0x0,yj,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   specialize jm g0x0
   simp only[Main,urn,urj] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hw,high.eq,la,wax0,wax1,yj]
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,yj]
   ·have yj:-64≤yJ:=by clear * - jm wax0;omega
    rcases ubS h.q.hp (by decide) (25) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,high.eq,la,wax0,wax1,yj,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,g0x0,wax0,wax1,yj,Z20]
   ·have yj:64≤yJ:=by clear * - jm wax0;omega
    rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,yn,ya,hg,high.eq,la,wax0,yj,Z30]
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,av,yn,ya,hg,high.eq,la,wax0,yj,Z40]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,g0x0,wax0,yj,Z20]
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,yj,Z21]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,yj,Z20,Z21,Z22,Z23]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,yj,Z23,Z30,Z31,Z35]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,high.eq,high.w2,high.w5,g0x0,wax0,wax1,yj,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,yj,Z20,Z21,Z23]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,yj,Z20,Z21,Z23]
   ·have yj:-128≤yJ:=by clear * - jm wax0;omega
    rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,lm,g0x0,wax0,yj]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,lm,g0x0,Z20,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have yj:=jr (by omega)
   norm_num[urn,urj] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,yj,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,la,g0x0,g0x1,yj,Z10,Z11]
   ·linarith only[h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,high.eq,high.w2,lm,g0x0,g0x1,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have yj:=jr (by omega)
   norm_num[urn,urj] at yj
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,la,g0x0,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have yj:=jr (by omega)
   norm_num[urn,urj] at yj
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,la,g0x1,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5128j (z:Site74) (J:ℚ) (b:4*J≤3*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),u9u .skip 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5128 z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,jet75tj394k0⟩
 change (16771207373440+((-1192388)*z.back+((-23642496)*z.cr+(81492390*z.db+(117373626*z.dt+(52937366*z.du+((-32459602)*z.joint+((-8717008)*z.x10+((-11121008)*z.x14+(15538377*z.x15+((-35503350)*z.x17+(9676193*z.x18+((-76256297)*z.x19+((-67179830)*z.x4+((-57674176)*z.x5+64919124*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,un,ue,erz,z0x0,z0x1,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,re,un,ut,erz,z0x0,z0x1,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,z0x0,z0x1,Z10,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,erz,z0x0,z0x1,Z10,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x1,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ezr,erz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,z0x0]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases ubS h.q.hp (by decide) (63) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,tf,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,uv,ez,kz,tf,Z10,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,ez,kz,tf,Z10]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ez,tf,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ez,tf,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ez,tf,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ez,tf,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,ez,tf,Z21,Z22]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,uv,cm,ie,gr,her,z0x0,sB]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,un,uv,cm,ie,hw,ef,gr,her,sB]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,un,av,hg,hk,hs,hL,Z10,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,ut,uv,hg,hk,hs,hL,Z10,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,un,av,hg,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,ut,uv,hg,hk,hs,Z10,Z11,sB,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,un,av,hg,hk,hs,Z10,Z11,sB,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.so,ut,uv,hg,hk,hs,Z10,Z11,sB,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ue,hk,rv,g0x0,Z10,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,cm,hk,lmu,g0x0,sn,sB,Z10]
   ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.pay.pole.1,ut,cm,hk,rv,lmu,g0x0,sn,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT sp sn sB h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,hg,hw,high.eq,la,wax0,wax1,sB]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,hg,high.eq,la,wax0,sB]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pole.1,av,hg,high.eq,la,wax0,wax1,sB]
   ·rcases ubS h.q.hp (by decide) (179) with Z20|Z20
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,ut,av,yn,ya,hg,high.eq,la,wax0,sB,Z20,Z30]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z31,Z33]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,ut,av,high.eq,g0x0,wax0,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,sB,Z20,Z31,Z35]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,av,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (170) with Z40|Z40
      ·linarith only[h.q.hc,h.bi,ut,yn,ya,hg,high.w2,lm,wax0,wax1,sB,Z20,Z30,Z32,Z40]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,sB,Z20,Z30,Z31,Z40]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,sB,Z20,Z30,Z31]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z24,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,sn,Z20,Z21,Z25]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z20,Z21,Z32]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
     ·linarith only[ie,high.w2,Z20,Z21,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ut,high.w2,high.w5,g0x0,wax0,sn]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,ut,av,yn,ya,high.eq,lm,g0x0,Z20,sB,Z30]
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[Z34,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,Z20,sn,Z30,Z31,Z35]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z30,Z31,Z42]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
      ·linarith only[ie,high.w2,Z30,Z31,Z41]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,high.eq,high.w2,la,g0x0,g0x1,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,cm,high.eq,high.w2,la,g0x0,sn]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,av,cm,high.eq,high.w2,g0x1,sn]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5206 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n → 0≤d.p → 0≤d.l → RulesSp73 .f 512 d E → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F5206 z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) cast75xs778k5
 change (717072516661248+((-369487235)*z.cr+(3382765693*z.db+(1222673915*z.dt+(2000000115*z.du+(729947563*z.joint+((-499887819)*z.x10+((-382989940)*z.x14+(999775498*z.x15+((-1000224477)*z.x17+(683732816*z.x18+((-3683508289)*z.x19+((-3798034471)*z.x23+((-4000000500)*z.x4+((-2663311756)*z.x5+3999999980*z.x6)))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pole.1,re,ezr,erz,z0x1,z0x2,z0x3,Z10,Z30]
     ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,h.limit,ya,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z20,Z30]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,ut,uk,ya,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z11]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.q.ha,h.bi,h.pay.pole.1,un,ya,ezr,erz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.limit,un,uv,ya,ezr,erz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,un,ya,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,h.limit,un,uv,ya,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,h.limit,un,ya,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.limit,un,uv,ya,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.limit,ut,uv,ya,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.limit,ut,uv,ya,cm,ie,gr,her,z0x0,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.limit,ut,uv,ya,cm,ie,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.limit,ut,uv,ya,cm,ie,hw,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.limit,ut,uv,ya,cm,ie,hw,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12⟩
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,av,ya,hg,ie,hk,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,un,uv,ya,hg,ie,hk,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,av,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,un,uv,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,av,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,un,uv,ya,hg,ie,hk,Z10,Z11,Z12,Z13,Z20]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.limit,ut,uk,ya,ie,hk,rv,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.q.ha,h.bi,h.so,h.pay.pole.1,av,ya,cm,ie,hs,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,ur,ya,cm,ie,hk,rv,lmu,xmu,g0x0,y,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (15) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,ya,hg,ie,high.eq,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,um,ut,ya,ie,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,av,ya,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,ut,av,ya,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases step53 e (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,un,av,ya,hg,high.eq,la,wax0,wax1,wax2,Z20,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,ut,uv,ya,hg,ie,high.eq,wax0,wax1,wax2,Z30]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,av,ya,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (10) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,ut,ya,hg,high.w2,lm,wax0,wax1,wax2,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ya,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30,Z31,Z40]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,ut,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ya,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,ut,ya,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,ya,ie,high.eq,high.w2,lm,g0x0,wax0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,ya,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,ya,ie,high.w2,lm,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,ya,cm,ie,high.eq,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,ya,cm,ie,lm,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,av,ya,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,ya,cm,ie,high.w2,lm,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5060 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5060 z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,cast75xt1133k0⟩
 change (59466384074560+((-10959866)*z.cr+(331006434*z.db+(388102210*z.dt+(195106214*z.du+((-202127154)*z.joint+((-2366534)*z.sr+((-36931440)*z.x10+((-60982172)*z.x14+((-65203048)*z.x15+((-122298502)*z.x17+(56711345*z.x18+((-48603751)*z.x19+((-1055168)*z.x27+((-351445842)*z.x4+((-198532536)*z.x5+(391267092*z.x6+(1055168*z.x8+(-859146)*z.xr))))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases ubS h.q.hp (by decide) (9) with Z10|Z10
   ·rcases ubS h.q.hp (by decide) (0) with Z20|Z20
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.so,h.pay.pole.1,re,un,erz,hz.hw,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.limit,un,ya,erz,Z0,Z20,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ay,az,Z0,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,Z0,Z10]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,erz,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,h.limit,un,uk,ya,ez,kwz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with Z0|Z0
  ·rcases step53 e (0) with Z10|Z10
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hK,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,hg,ie,hw]
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,h.limit,re,un,ya,hg,Z0,Z10]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,h.limit,un,ya,hg,ie,hw,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·rcases ubV hb0 (by decide) (1) with Z10|Z10
   ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,ie,hw,high.eq,la,Z10]
   ·rcases ubS h.q.hp (by decide) (206) with Z20|Z20
    ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,ie,high.eq,la,Z0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,ya,cm,hg,high.eq,Z0,Z20]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·rcases ubS h.q.hp (by decide) (170) with Z20|Z20
    ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w2,lm,Z0,Z10,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,lm,Z0,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ya,ie,high.eq,lm,la,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,un,ya,cm,ie,high.eq,lm,la,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5171 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5171 z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp635k0⟩⟩
 change (159233154744320+((-75563010)*z.cr+(1140872713*z.db+(837679011*z.dt+(507054584*z.du+((-603120322)*z.joint+((-152611533)*z.x10+((-303761763)*z.x14+((-22804213)*z.x15+((-226664818)*z.x17+(151856570*z.x18+((-332912962)*z.x19+((-24833300)*z.x27+((-658651886)*z.x4+((-544304920)*z.x5+(652786896*z.x6+24833300*z.x8))))))))))))))))≤0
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
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with Z0|Z0|Z0
  ·rcases h.vCases with Z10|⟨Z10,Z11,Z12,Z13,Z14,Z15⟩
   ·linarith only[h.q.hc,h.q.hs,h.b0,h.bi,h.so,un,erz,Z0,Z10]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ez,kz,Z0,Z10]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.limit,un,uv,ez,Z0,Z11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,Z0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,erz,Z0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,erz,Z0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,erz,hz.hw,Z0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,un,erz,hz.hw,Z0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,kz,Z0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,un,ue,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with Z0|Z0
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,un,yn,ya,cm,hg,ie,high.eq,Z0]
  ·linarith only[h.q.he.1,h.q.hi,h.bi,un,cm,hg,ie,high.eq,high.w5,lm,Z0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5162 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5162 z:=by
 have h:=pay ⟨106815327,93414398,-186827777,53446719,39967294,-66612015,-53368155,0,80143848,213367928,0,0,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp582k0⟩⟩
 change (55960440668160+((-160287696)*z.cr+(400457774*z.db+(346854330*z.dt+(186828026*z.du+((-426735856)*z.joint+((-53446719)*z.x10+((-106736310)*z.x14+(53289442*z.x15+((-79934588)*z.x17+(53368035*z.x18+((-239881507)*z.x19+((-213630654)*z.x4+((-186828796)*z.x5+373655554*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
