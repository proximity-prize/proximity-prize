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
theorem give0 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .f 16 d E -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F276 z:=by
 have h:=pay ⟨82951538,82951538,-100000000,37754294,26885924,-19958092,-19956857,3671102,7203420,0,0,100000000,-18240058,0,1076518,503031,417941⟩ (4040050) (by decide) (by decide) (by decide) uDFA
 change 40052402791616+((-14406840)*z.cr+(244702738*z.db+((-127580994)*z.dt+(129280436*z.du+((-835882)*z.sr+((-37754294)*z.x10+((-39913714)*z.x14+((-13855664)*z.x15+((-53771848)*z.x17+(38196915*z.x18+((-64257435)*z.x19+((-8080100)*z.x23+(7342204*z.x27+((-165903076)*z.x4+((-165903076)*z.x5+(200000000*z.x6+((-7342204)*z.x8+((-1006062)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give1 (z:Site74) (pay:∀ (d:Line53),ub6 .f 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F277 z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,uDCu⟩
 change 45880746002784+((-10439262)*z.cr+(283087288*z.db+((-21174624)*z.dt+(165478166*z.du+(63408*z.joint+((-761934)*z.sr+((-39280416)*z.x10+((-39048290)*z.x14+(78497424*z.x15+((-86917334)*z.x17+(43755233*z.x18+((-287667415)*z.x19+(31704*z.x27+((-200000000)*z.x4+((-117609122)*z.x5+(200000000*z.x6+((-31704)*z.x8+((-4268416)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give2 (z:Site74) (pay:∀ (d:Line53) (E:ℤ),0≤d.n -> 0≤d.p -> 0≤d.l -> RulesSp73 .p 16 d E -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23):F278 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,48486108,37671830,-71343393,-14614167,185797,391688,-100000000,0,100000000,-32519138,0,6351209,870843,1046587⟩ (35712444) (by decide) (by decide) (by decide) uDE9
 change 49423055662368+((-783376)*z.cr+(298516426*z.db+((-9252922)*z.dt+(172315876*z.du+(200000000*z.joint+((-2093174)*z.sr+((-48486108)*z.x10+((-29228334)*z.x14+(67343126*z.x15+((-75343660)*z.x17+(47133305*z.x18+((-257163217)*z.x19+((-71424888)*z.x23+(371594*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-371594)*z.x8+((-1741686)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give3 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F352 z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,uBSa⟩
 change 71303472+((-50)*z.cr+(384*z.db+(768*z.dt+(224*z.du+((-608)*z.joint+((-4)*z.sr+((-61)*z.x10+((-38)*z.x14+(122*z.x15+((-102)*z.x17+(56*z.x18+((-402)*z.x19+(80*z.x27+((-160)*z.x4+(448*z.x6+((-80)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give4 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F353 z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBQh⟩⟩
 change 74448896+((-36)*z.cr+(520*z.db+(544*z.dt+(248*z.du+((-224)*z.joint+((-65)*z.x10+((-142)*z.x14+(130*z.x15+((-118)*z.x17+(71*z.x18+((-449)*z.x19+(24*z.x27+((-272)*z.x4+((-272)*z.x5+(496*z.x6+((-24)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give5 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F354 z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,uB7t⟩
 change 277872640+((-110)*z.cr+(1696*z.db+(1888*z.dt+(896*z.du+((-992)*z.joint+((-216)*z.x10+((-368)*z.x14+(432*z.x15+((-464)*z.x17+(265*z.x18+((-1593)*z.x19+((-800)*z.x4+((-800)*z.x5+(1792*z.x6+((-54)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give6 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F355 z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,uBQ4⟩
 change 2941261440+((-656)*z.cr+(17984*z.db+(21184*z.dt+(9792*z.du+((-19584)*z.joint+((-207)*z.sr+((-2404)*z.x10+((-3384)*z.x14+(4808*z.x15+((-4984)*z.x17+(2805*z.x18+((-17405)*z.x19+((-8192)*z.x4+((-8192)*z.x5+(19584*z.x6+((-268)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give7 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F356 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,uBSd⟩
 change 3281005760+((-818)*z.cr+(19392*z.db+(22912*z.dt+(11456*z.du+((-53)*z.sr+((-2758)*z.x10+((-2420)*z.x14+(5516*z.x15+((-5940)*z.x17+(3129*z.x18+((-20101)*z.x19+((-7936)*z.x4+((-7936)*z.x5+(22912*z.x6+((-272)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F357 z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,uBQj⟩
 change 12277909696+((-12625)*z.cr+(66656*z.db+(82880*z.dt+(41440*z.du+((-25216)*z.joint+((-1010)*z.sr+((-10557)*z.x10+((-4102)*z.x14+(21114*z.x15+((-20326)*z.x17+(8679*z.x18+((-71233)*z.x19+((-25216)*z.x4+(82880*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give9 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F358 z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,uBQ6⟩
 change 20260659968+((-2492)*z.cr+(124672*z.db+(150528*z.dt+(68800*z.du+((-1733)*z.sr+((-17026)*z.x10+((-21820)*z.x14+(34052*z.x15+((-34748)*z.x17+(19322*z.x18+((-122174)*z.x19+((-68800)*z.x4+((-68800)*z.x5+(137600*z.x6+((-1366)*z.xr)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give10 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F359 z:=by
 have h:=pay ⟨51456,51456,-172544,43136,43136,-86272,-8320,0,26975,121088,0,17408,-40978,12948,2152,0,2158⟩ ⟨by decide,by decide,by decide,uBSZ⟩
 change 25846625280+((-26975)*z.cr+(137728*z.db+(172544*z.dt+(86272*z.du+((-121088)*z.joint+((-2158)*z.sr+((-21568)*z.x10+((-8320)*z.x14+(43136*z.x15+((-43136)*z.x17+(18175*z.x18+((-147583)*z.x19+((-51456)*z.x4+((-51456)*z.x5+(172544*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give11 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F360 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,uBRn⟩
 change 34108284032+((-9187)*z.cr+(203904*z.db+(227328*z.dt+(113664*z.du+((-137088)*z.joint+((-929)*z.mix+((-33208)*z.x10+((-23824)*z.x14+(66416*z.x15+((-47248)*z.x17+(29203*z.x18+((-209283)*z.x19+((-180480)*z.x4+((-90240)*z.x5+(137088*z.x6+((-4851)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give12 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F361 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,uBRz⟩
 change 39186787712+((-3632)*z.cr+(227008*z.db+(296512*z.dt+(130880*z.du+((-261760)*z.joint+((-2626)*z.sr+((-29604)*z.x10+((-36920)*z.x14+(59208*z.x15+((-71672)*z.x17+(37371*z.x18+((-227459)*z.x19+((-96128)*z.x4+(261760*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give13 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F362 z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,uBRx⟩
 change 40394802880+((-3295)*z.cr+(230784*z.db+(307840*z.dt+(134656*z.du+((-269312)*z.joint+((-2726)*z.sr+((-29771)*z.x10+((-36586)*z.x14+(59542*z.x15+((-75114)*z.x17+(38523*z.x18+((-232721)*z.x19+((-96128)*z.x4+((-96128)*z.x5+(269312*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem give14 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F363 z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,uBcA⟩
 change 45312157408+((-6438)*z.cr+(269508*z.db+(52*z.dt+(154706*z.du+((-8)*z.joint+((-1486)*z.sr+((-31592)*z.x10+((-51618)*z.x14+(63164*z.x15+((-91522)*z.x17+(43209*z.x18+((-261059)*z.x19+(2714*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187478*z.x6+((-2714)*z.x8+((-3590)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give15 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F364 z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,uBb6⟩
 change 45406586656+((-1988)*z.cr+(258936*z.db+(60*z.dt+(155174*z.du+((-8)*z.joint+((-518)*z.mix+((-1998)*z.sr+((-31649)*z.x10+((-40464)*z.x14+(63276*z.x15+((-91876)*z.x17+(43299*z.x18+((-261727)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(187736*z.x6+((-8)*z.x8+((-8)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give16 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F365 z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,uBSY⟩
 change 51755166720+((-52475)*z.cr+(274816*z.db+(343808*z.dt+(171904*z.du+((-343808)*z.joint+((-4198)*z.sr+((-42976)*z.x10+((-16960)*z.x14+(85952*z.x15+((-85952)*z.x17+(36763*z.x18+((-294619)*z.x19+((-102912)*z.x4+((-102912)*z.x5+(343808*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give17 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F366 z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,uBb9⟩
 change 77303120000+((-1728)*z.back+((-32492)*z.cr+(445288*z.db+(535864*z.dt+(245288*z.du+((-8)*z.joint+((-3832)*z.sr+((-52009)*z.x10+((-95982)*z.x14+((-186550)*z.x15+((-141270)*z.x17+(73718*z.x18+(158112*z.x19+(5168*z.x27+((-200008)*z.x4+((-200008)*z.x5+(490540*z.x6+((-5168)*z.x8+((-5652)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give18 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F367 z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,uBR0⟩
 change 78043175040+((-8688)*z.cr+(452608*z.db+(588800*z.dt+(260352*z.du+((-520704)*z.joint+((-5342)*z.sr+((-58382)*z.x10+((-75492)*z.x14+(116764*z.x15+((-143588)*z.x17+(74427*z.x18+((-451543)*z.x19+((-192256)*z.x4+(520704*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give19 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F368 z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,uBb7⟩
 change 80780298016+((-22204)*z.cr+(458054*z.db+(58*z.dt+(258054*z.du+((-316086)*z.joint+((-5388)*z.mix+((-1220)*z.sr+((-58625)*z.x10+((-82750)*z.x14+(117228*z.x15+((-140804)*z.x17+(77034*z.x18+((-452294)*z.x19+(8*z.x27+((-200008)*z.x4+((-329252)*z.x5+(516072*z.x6+((-8)*z.x8+((-998)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give20 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F369 z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,uBb8⟩
 change 81584555808+((-22714)*z.cr+(460466*z.db+(54*z.dt+(260466*z.du+((-320912)*z.joint+((-5998)*z.mix+((-1194)*z.sr+((-58072)*z.x10+((-83856)*z.x14+(116124*z.x15+((-144322)*z.x17+(77801*z.x18+((-454371)*z.x19+(8*z.x27+((-200008)*z.x4+((-200008)*z.x5+(411122*z.x6+((-8)*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give21 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F370 z:=by
 have h:=pay ⟨2341696,592712,3053897,-212930,655596,-173251,-325766,-94756,100000000,100000000,50521,248877,39952,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDEx⟩⟩
 change 149848850432+((-50521)*z.back+((-100000000)*z.cr+(555502*z.db+(527896*z.dt+(347910*z.du+((-100000000)*z.joint+(106465*z.x10+((-325766)*z.x14+((-482345)*z.x15+((-655596)*z.x17+(142907*z.x18+(166187*z.x19+((-94756)*z.x27+((-2341696)*z.x4+((-592712)*z.x5+((-3053897)*z.x6+(94756*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give22 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F371 z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,uBR1⟩
 change 269642451328+((-187225)*z.cr+(1470720*z.db+(1786880*z.dt+(893440*z.du+((-1786880)*z.joint+((-16302)*z.mix+((-5166)*z.sr+((-230630)*z.x10+((-116020)*z.x14+(461260*z.x15+((-432180)*z.x17+(208242*z.x18+((-1562942)*z.x19+((-577280)*z.x4+((-577280)*z.x5+(1786880*z.x6+((-2104)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give23 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F372 z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,uBR2⟩
 change 273750630016+((-160995)*z.cr+(1544000*z.db+(1851520*z.dt+(925760*z.du+((-14654)*z.mix+((-6102)*z.sr+((-245290)*z.x10+((-127660)*z.x14+(490580*z.x15+((-435180)*z.x17+(217104*z.x18+((-1633444)*z.x19+((-618240)*z.x4+((-618240)*z.x5+(1851520*z.x6+((-7748)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give24 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F373 z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,uBQi⟩
 change 284711856704+((-287475)*z.cr+(1559024*z.db+((-12042612196)*z.dt+(955248*z.du+((-1251776)*z.joint+((-22998)*z.sr+((-248246)*z.x10+((-107284)*z.x14+(496492*z.x15+((-458756)*z.x17+(202527*z.x18+((-1654267)*z.x19+((-603776)*z.x4+(1910496*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give25 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F374 z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,uBR4⟩
 change 322143966720+((-24290)*z.cr+(1850368*z.db+(2458624*z.dt+(1077248*z.du+((-2154496)*z.joint+((-21707)*z.sr+((-239896)*z.x10+((-293328)*z.x14+(479792*z.x15+((-597456)*z.x17+(307213*z.x18+((-1864253)*z.x19+((-773120)*z.x4+((-773120)*z.x5+(2154496*z.x6+((-1349)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give26 (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F375 z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,uBQ7⟩
 change 326435902208+((-58188)*z.cr+(1982976*z.db+(2383360*z.dt+(1091584*z.du+((-1291776)*z.joint+((-26180)*z.sr+((-267206)*z.x10+((-356980)*z.x14+(534412*z.x15+((-557172)*z.x17+(311311*z.x18+((-1937307)*z.x19+((-891392)*z.x4+((-891392)*z.x5+(2183168*z.x6+((-22338)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give27 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F376 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,uBR5⟩
 change 646996444160+((-49390)*z.cr+(3710464*z.db+(4946432*z.dt+(2164224*z.du+((-2782208)*z.joint+((-43741)*z.sr+((-476748)*z.x10+((-592744)*z.x14+(953496*z.x15+((-1210728)*z.x17+(617009*z.x18+((-3734729)*z.x19+((-1546240)*z.x4+((-1546240)*z.x5+(4328448*z.x6+((-1207)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give28 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F377 z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,uBQ5⟩
 change 796561124096+((-132188)*z.cr+(4935424*z.db+(5381504*z.dt+(2690752*z.du+((-2031616)*z.joint+((-65533)*z.sr+((-670770)*z.x10+((-903132)*z.x14+(1341540*z.x15+((-1349212)*z.x17+(759658*z.x18+((-4791950)*z.x19+((-2244672)*z.x4+((-213056)*z.x5+(5381504*z.x6+((-53734)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give29 (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=1024) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give30 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=2048) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give31 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=256) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give32 (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F378 z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uASS (P:=512) (by decide))⟩⟩
 change 2477642481664+((-1152523)*z.cr+(17778003*z.db+((-9984548619)*z.dt+(8307346*z.du+((-50)*z.joint+((-2368936)*z.x10+((-4732785)*z.x14+((-2390170)*z.x15+((-3569474)*z.x17+(2362864*z.x18+((-1151998)*z.x19+(888994*z.x27+((-11101732)*z.x4+((-549685)*z.x5+(16613490*z.x6+((-888994)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give33 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F379 z:=by
 have h:=pay ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ (0) ⟨by decide,by decide,by decide,uCXa⟩
 change 4201647388544+((-247563)*z.back+((-1096271)*z.cr+(21352511*z.db+(28822035*z.dt+(13607501*z.du+((-50)*z.joint+((-296353)*z.sr+((-1818050)*z.x10+((-4108910)*z.x14+(3635500*z.x15+((-9971401)*z.x17+(4006989*z.x18+((-21249390)*z.x19+((-18490982)*z.x4+((-17534051)*z.x5+(16468080*z.x6+((-366767)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give34 (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F380 z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,uBWx⟩
 change 4264955066880+((-250064)*z.back+((-886355)*z.cr+(21589938*z.db+(30032520*z.dt+(13745056*z.du+((-50)*z.joint+((-464750)*z.sr+((-2130528)*z.x10+((-3583826)*z.x14+(4260456*z.x15+((-9484000)*z.x17+(3510016*z.x18+((-21514928)*z.x19+((-17961176)*z.x4+((-17710747)*z.x5+(16635241*z.x6+((-345476)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give35 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F381 z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,uBYf⟩
 change 4512770799072+((-2145535)*z.cr+(25620804*z.db+((-9964352780)*z.dt+(15317006*z.du+((-10779273)*z.joint+((-119194)*z.sr+((-3593358)*z.x10+((-3117082)*z.x14+(7186116*z.x15+((-8130290)*z.x17+(4303689*z.x18+((-26806211)*z.x19+((-34911842)*z.x4+((-2456046)*z.x5+(30632811*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give36 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F382 z:=by
 have h:=pay ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,uCrL⟩
 change 4529229247968+((-4133687)*z.cr+(25191969*z.db+((-9963923945)*z.dt+(15317006*z.du+((-50)*z.joint+((-330691)*z.sr+((-4055522)*z.x10+((-1763919)*z.x14+((-1711952)*z.x15+((-7205962)*z.x17+(3327312*z.x18+((-7109370)*z.x19+((-35266273)*z.x4+((-2633261)*z.x5+(30632811*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give37 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F383 z:=by
 have h:=pay ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uCrR⟩⟩
 change 4532444594176+((-2033175)*z.cr+(32647564*z.db+((-9971564228)*z.dt+(15270834*z.du+((-13132240)*z.joint+((-4352460)*z.x10+((-8671810)*z.x14+(8704320*z.x15+((-6565914)*z.x17+(4322476*z.x18+((-28297030)*z.x19+(1053123*z.x27+((-35060363)*z.x4+((-2529007)*z.x5+(30540468*z.x6+((-1053123)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give38 (z:Site74) (pay:∀ (d:Line53),ub6 .g 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F384 z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,uBYZ⟩
 change 4544683823040+((-391555)*z.cr+(26717727*z.db+((-9965449703)*z.dt+(15317006*z.du+((-17865810)*z.joint+((-310904)*z.sr+((-3461212)*z.x10+((-4478297)*z.x14+(6921824*z.x15+((-8394582)*z.x17+(4334117*z.x18+((-26572347)*z.x19+((-11400971)*z.x4+((-2506679)*z.x5+(30632811*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give39 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F385 z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,uC9K⟩
 change 4546268448640+((-595210)*z.cr+(28470068*z.db+((-19966257268)*z.dt+(15553200*z.du+((-11637336)*z.joint+((-441608)*z.sr+((-3846751)*z.x10+((-5223366)*z.x14+(7692302*z.x15+((-7859698)*z.x17+(4335634*z.x18+((-27579936)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18817840*z.x6+((-153628)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give40 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F386 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=128) (by decide))⟩
 change 4602531862784+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give41 (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F387 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=256) (by decide))⟩
 change 4602585788928+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give42 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F388 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=512) (by decide))⟩
 change 4602693641216+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give43 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F389 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(uAQu (P:=1024) (by decide))⟩
 change 4602909345792+((-242152)*z.cr+(26923646*z.db+((-19964516750)*z.dt+(15601724*z.du+((-100)*z.joint+((-311382)*z.sr+((-3510745)*z.x10+((-4300432)*z.x14+((-3094696)*z.x15+((-8580234)*z.x17+(4389245*z.x18+((-6780087)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give44 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F390 z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,uBYe⟩
 change 4700600404992+((-2142696)*z.cr+(26664928*z.db+((-19964258032)*z.dt+(15601724*z.du+((-20401364)*z.joint+((-119034)*z.sr+((-3809261)*z.x10+((-3444682)*z.x14+(7617322*z.x15+((-7983202)*z.x17+(4482807*z.x18+((-27700653)*z.x19+((-20000900)*z.x4+((-700)*z.x5+(18876556*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give45 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F391 z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,uC9D⟩
 change 4758563613408+((-1054845)*z.cr+(27141148*z.db+((-9966286620)*z.dt+(15213632*z.du+((-35141889)*z.joint+((-237155)*z.sr+((-3665995)*z.x10+((-4595526)*z.x14+(7331390*z.x15+((-7881642)*z.x17+(4538092*z.x18+((-27082514)*z.x19+(2357837*z.x27+((-34805262)*z.x4+((-2399847)*z.x5+(30426064*z.x6+((-2357837)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem give46 (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F392 z:=by
 have h:=pay ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(uBSi (P:=2048) (by decide))⟩⟩
 change 5218554085376+((-2451858)*z.cr+(37475682*z.db+(32537206*z.dt+(17509222*z.du+((-4000)*z.joint+((-5000429)*z.x10+((-9965602)*z.x14+(5050386*z.x15+((-7508364)*z.x17+(4976801*z.x18+((-22585937)*z.x19+((-28430884)*z.x4+((-22214694)*z.x5+(21368604*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give47 (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F393 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(uD0U (P:=128) (by decide))⟩
 change 7222835710976+((-301796)*z.cr+(41896912*z.db+((-19943612408)*z.dt+(24571126*z.du+((-100)*z.joint+((-506998)*z.sr+((-5365409)*z.x10+((-6594968)*z.x14+(10729616*z.x15+((-13840308)*z.x17+(6888133*z.x18+((-42187673)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give48 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F394 z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(uBYW (P:=128) (by decide))⟩
 change 7231644761600+((-4250494)*z.cr+(39781538*z.db+((-19941497042)*z.dt+(24571124*z.du+((-100)*z.joint+((-236134)*z.sr+((-5493721)*z.x10+((-4222972)*z.x14+(10986242*z.x15+((-13583682)*z.x17+(6896538*z.x18+((-42452704)*z.x19+((-62507042)*z.x4+((-31253772)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give49 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F395 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(uD0R (P:=128) (by decide))⟩
 change 7252630487296+((-7692558)*z.cr+(39020166*z.db+((-19940735670)*z.dt+(24571124*z.du+((-100)*z.joint+((-615396)*z.sr+((-6142706)*z.x10+((-2163630)*z.x14+(12284212*z.x15+((-12285712)*z.x17+(5070363*z.x18+((-41924499)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give50 (z:Site74) (pay:∀ (d:Line53),ub6 .f 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F396 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5558361,6727201,-4140335,-2111486,0,2155547,50,0,5000000000,-4839612,20,311792,0,119750⟩ ⟨by decide,by decide,by decide,(uDdu (P:=128) (by decide))⟩
 change 7288834355200+((-4311094)*z.cr+(39910818*z.db+((-19941626322)*z.dt+(24571124*z.du+((-100)*z.joint+((-239500)*z.sr+((-5558361)*z.x10+((-4222972)*z.x14+((-5173732)*z.x15+((-13454402)*z.x17+(6951078*z.x18+((-10058016)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give51 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F397 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,uDdv⟩
 change 7301407107264+((-276360)*z.cr+(41945602*z.db+((-19943661098)*z.dt+(24571126*z.du+((-15962538)*z.joint+((-488322)*z.sr+((-5465953)*z.x10+((-6442570)*z.x14+(10930704*z.x15+((-13639220)*z.x17+(6963121*z.x18+((-42463749)*z.x19+((-62703602)*z.x4+((-31352052)*z.x5+(49139850*z.x6+((-5888)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give52 (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F398 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=512) (by decide))⟩
 change 7320089211904+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give53 (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F399 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=1024) (by decide))⟩
 change 7320447903744+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem give54 (z:Site74) (pay:∀ (d:Line53),ub6 .g 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F400 z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(uAYx (P:=2048) (by decide))⟩
 change 7321165287424+((-450468)*z.cr+(42035760*z.db+((-19943751256)*z.dt+(24571126*z.du+((-32326446)*z.joint+((-500408)*z.sr+((-5404605)*z.x10+((-6655424)*z.x14+(10808008*z.x15+((-13761916)*z.x17+(6980619*z.x18+((-42358551)*z.x19+((-62408762)*z.x4+((-31204632)*z.x5+(49139850*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
