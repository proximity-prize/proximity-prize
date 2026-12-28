import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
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
theorem uCKY (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F620 z:=by
 exact (le_refl (0:ℚ))
theorem uCKZ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F621 z:=by
 have h:=pay ⟨79093719,70559115,-82484051,20125319,46883760,-67005235,-13888995,0,3981901,100000000,1563155,-16493538,-26893871,0,2810331,0,557214⟩ (1262421) (770099) ⟨by decide,by decide,by decide,uDFR⟩
 change 42764114360000+((-1540198)*z.JB+((-3126310)*z.back+((-3126310)*z.boost+((-7963802)*z.cr+(202046786*z.db+(399999998*z.dt+(134018158*z.du+((-200000000)*z.joint+((-2524842)*z.mix+((-1114428)*z.sr+((-20125319)*z.x10+((-27777990)*z.x14+(40242950*z.x15+((-93767520)*z.x17+(40782866*z.x18+((-215036286)*z.x19+((-158187438)*z.x4+((-141118230)*z.x5+(164968102*z.x6)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfs (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F622 z:=by
 have h:=pay ⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE6⟩⟩
 change 42970000654336+((-4188402)*z.back+((-28850904)*z.cr+(273526290*z.db+(282102930*z.dt+(138564322*z.du+(200000000*z.joint+((-25758401)*z.x10+((-83445166)*z.x14+(50030408*z.x15+((-87047520)*z.x17+(40979386*z.x18+((-228087722)*z.x19+(3066230*z.x27+((-200000000)*z.x4+((-1486394)*z.x5+(200000000*z.x6+((-3066230)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F623 z:=by
 have h:=pay ⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩ (798146) ⟨by decide,by decide,by decide,uBDN⟩
 change 43313861641728+((-17195780)*z.cr+(239722066*z.db+((-82289586)*z.dt+(139358120*z.du+((-1596292)*z.mix+((-478366)*z.sr+((-37788357)*z.x10+((-24787232)*z.x14+((-14194586)*z.x15+((-63781406)*z.x17+(34869990*z.x18+((-70262224)*z.x19+((-363948)*z.x20+((-200000000)*z.x4+((-179080186)*z.x5+(200000000*z.x6+((-2470460)*z.xr)))))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F624 z:=by
 exact (le_refl (0:ℚ))
theorem uAw5 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F625 z:=by
 have h:=pay ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,uBYa⟩
 change 43537711236608+((-41811146)*z.cr+(228944520*z.db+((-19658712184)*z.dt+(142558084*z.du+((-255316128)*z.joint+((-3344884)*z.sr+((-35639446)*z.x10+((-15107544)*z.x14+(71277690*z.x15+((-71279192)*z.x17+(31485855*z.x18+((-245320427)*z.x19+(28294050*z.x27+((-86386934)*z.x4+((-188794666)*z.x5+(285113764*z.x6+((-28294050)*z.x8)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F626 z:=by
 exact (le_refl (0:ℚ))
theorem uCKb (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F627 z:=by
 exact (le_refl (0:ℚ))
theorem uCKc (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F628 z:=by
 exact (le_refl (0:ℚ))
theorem uAft (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F629 z:=by
 have h:=pay ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,uDd6⟩
 change 45611751943360+((-5398380)*z.cr+(286316438*z.db+((-265677886)*z.dt+(155160138*z.du+((-100)*z.joint+((-4285250)*z.sr+((-40168130)*z.x10+((-50820040)*z.x14+((-37972160)*z.x15+((-74823878)*z.x17+(43498681*z.x18+((-42378239)*z.x19+((-200000720)*z.x4+((-700)*z.x5+(187587076*z.x6+((-330186)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F630 z:=by
 have h:=pay ⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩ (0) ⟨by decide,by decide,by decide,uDDv⟩
 change 45667469657408+((-2624406)*z.back+((-13704390)*z.cr+(230276320*z.db+(290967352*z.dt+(144248734*z.du+((-3157754)*z.sr+((-20540448)*z.x10+((-44946690)*z.x14+((-33351224)*z.x15+((-103167838)*z.x17+(43551839*z.x18+((-80017229)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(174568870*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfu (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F631 z:=by
 have h:=pay ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,uDdz⟩
 change 45732090317312+((-40355984)*z.cr+(258599896*z.db+((-237961344)*z.dt+(155160138*z.du+((-101835748)*z.joint+((-3232480)*z.sr+((-42022439)*z.x10+((-19394880)*z.x14+(84043678*z.x15+((-71115260)*z.x17+(33915932*z.x18+((-273118548)*z.x19+((-200000720)*z.x4+((-700)*z.x5+(187587076*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F632 z:=by
 exact (le_refl (0:ℚ))
theorem uAfv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F633 z:=by
 exact (le_refl (0:ℚ))
theorem uAw9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F634 z:=by
 exact (le_refl (0:ℚ))
theorem uCKd (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 16 d C E → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F635 z:=by
 exact (le_refl (0:ℚ))
theorem uAxA (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F636 z:=by
 have h:=pay ⟨100000000,100000000,-86602616,26636806,47500893,-25862287,-21264025,-639564,6016421,-14,1426157,14210278,-23389106,9453694,2478264,0,2369492⟩ ⟨by decide,by decide,by decide,uDFP⟩
 change 46822280795904+((-2852314)*z.back+((-12032842)*z.cr+(244077060*z.db+(289625164*z.dt+(146996270*z.du+(28*z.joint+((-4738984)*z.sr+((-26636806)*z.x10+((-42528050)*z.x14+((-43277212)*z.x15+((-95001786)*z.x17+(35199437*z.x18+((-43646799)*z.x19+((-1279128)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(173205232*z.x6+(1279128*z.x8))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxB (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F637 z:=by
 have h:=pay ⟨100000000,91261270,-93218092,13954377,59987183,-73888950,-15004896,0,4964278,100000000,2278173,8988877,-29991160,9807940,1870579,1171851,3218159⟩ ⟨by decide,by decide,by decide,uDC0⟩
 change 47182263284480+((-4556346)*z.back+((-9928556)*z.cr+(205801666*z.db+(349775306*z.dt+(147883120*z.du+((-200000000)*z.joint+((-6436318)*z.sr+((-13954377)*z.x10+((-30009792)*z.x14+(27803534*z.x15+((-119974366)*z.x17+(35188116*z.x18+((-210769550)*z.x19+((-200000000)*z.x4+((-182522540)*z.x5+(186436184*z.x6+((-2343702)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxC (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F638 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩
 change 47205129912320+((-2744010)*z.back+((-29462474)*z.cr+(304794258*z.db+((-101112058)*z.dt+(150920550*z.du+((-141178784)*z.joint+((-31855513)*z.x10+((-90162682)*z.x14+(57048460*z.x15+((-87209524)*z.x17+(45018320*z.x18+((-246324764)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F639 z:=by
 exact (le_refl (0:ℚ))
theorem uATq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F640 z:=by
 have h:=pay ⟨100000000,36321,-100000000,39222822,43421807,-24249544,-24515989,0,1206950,0,0,100000000,-21407886,0,2558809,0,1277727⟩ (0) ⟨by decide,by decide,by decide,uDE8⟩
 change 48154836915776+((-2413900)*z.cr+(292766880*z.db+((-31609848)*z.dt+(165289258*z.du+((-2555454)*z.sr+((-39222822)*z.x10+((-49031978)*z.x14+((-38344526)*z.x15+((-86843614)*z.x17+(45923875*z.x18+((-56078437)*z.x19+((-200000000)*z.x4+((-72642)*z.x5+(200000000*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F641 z:=by
 have h:=pay ⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩ (0) ⟨by decide,by decide,by decide,uDFe⟩
 change 48702233193856+((-3698770)*z.back+((-16871782)*z.cr+(232623500*z.db+(370834576*z.dt+(153526398*z.du+((-200000000)*z.joint+((-3580484)*z.sr+((-16082723)*z.x10+((-46931656)*z.x14+(32064280*z.x15+((-121360952)*z.x17+(46446052*z.x18+((-231935564)*z.x19+((-187975824)*z.x4+((-156351572)*z.x5+(189381488*z.x6+((-4360200)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKe (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F642 z:=by
 have h:=pay ⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩ (1195931) (771938) ⟨by decide,by decide,by decide,uDFS⟩
 change 48857166092416+((-1543876)*z.JB+((-3770462)*z.back+((-3770462)*z.boost+((-2488932)*z.cr+(236866884*z.db+(501478768*z.dt+(162537978*z.du+((-2391862)*z.mix+((-1896220)*z.sr+((-22684834)*z.x10+((-28959238)*z.x14+(45362002*z.x15+((-117168310)*z.x17+(46593621*z.x18+((-254485935)*z.x19+((-181100648)*z.x4+((-172104044)*z.x5+(200000000*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F643 z:=by
 exact (le_refl (0:ℚ))
theorem uCKf (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F644 z:=by
 have h:=pay ⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩ (0) (974948) ⟨by decide,by decide,by decide,uDCl⟩
 change 49414349361152+((-1949896)*z.JB+((-3640958)*z.back+((-3640958)*z.boost+((-7198130)*z.cr+(222419612*z.db+(476060408*z.dt+(156393378*z.du+((-200000000)*z.joint+((-3706500)*z.sr+((-18321558)*z.x10+((-29383118)*z.x14+(36635212*z.x15+((-119750262)*z.x17+(47124833*z.x18+((-240145519)*z.x19+((-178805084)*z.x4+((-165007254)*z.x5+(192489230*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKg (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F645 z:=by
 exact (le_refl (0:ℚ))
theorem uCKh (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F646 z:=by
 exact (le_refl (0:ℚ))
theorem uCKi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F647 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,44093359,38759206,-58519236,-14451793,8586676,16119957,100000000,0,-16964145,-32788107,9300712,2206456,1282871,1445515⟩ ⟨by decide,by decide,by decide,uDFk⟩
 change 49534907808768+((-32239914)*z.cr+(282795434*z.db+(447881666*z.dt+(165705130*z.du+((-200000000)*z.joint+((-2891030)*z.sr+((-44093359)*z.x10+((-28903586)*z.x14+(39520060*z.x15+((-77518412)*z.x17+(37939188*z.x18+((-194497720)*z.x19+(17173352*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-17173352)*z.x8+((-2565742)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKj (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F648 z:=by
 exact (le_refl (0:ℚ))
theorem uAxF (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F649 z:=by
 exact (le_refl (0:ℚ))
theorem uAfx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F650 z:=by
 have h:=pay ⟨98390600,9398961,-100000000,-2466063,78692710,-76189888,-12872973,0,100000000,-100000000,3329032,5048770,-34585941,100000000,1850411,1931526,2413395⟩ (0) ⟨by decide,by decide,by decide,uDEI⟩
 change 49766173027328+((-6658064)*z.back+((-200000000)*z.cr+(173267114*z.db+(416350982*z.dt+(152453294*z.du+(200000000*z.joint+((-4826790)*z.sr+(2466063*z.x10+((-25745946)*z.x14+((-5005644)*z.x15+((-157385420)*z.x17+((-52541086)*z.x18+((-94833046)*z.x19+((-196781200)*z.x4+((-18797922)*z.x5+(200000000*z.x6+((-3863052)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKk (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F651 z:=by
 have h:=pay ⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩ (1610211) (975989) ⟨by decide,by decide,by decide,uDCh⟩
 change 49857704505472+((-1951978)*z.JB+((-3774576)*z.back+((-3774576)*z.boost+((-4153402)*z.cr+(231621384*z.db+(491272356*z.dt+(162548638*z.du+((-3220422)*z.mix+((-1596198)*z.sr+((-20074279)*z.x10+((-28924188)*z.x14+(40143070*z.x15+((-122400080)*z.x17+(47547635*z.x18+((-250233855)*z.x19+((-194170020)*z.x4+((-171943564)*z.x5+(200000000*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F652 z:=by
 have h:=pay ⟨100000000,100000000,-99061122,20887467,59545996,-80432067,-15794174,0,2403230,99059726,1469008,100000000,-31988729,681,3102974,0,1648761⟩ (790712) ⟨by decide,by decide,by decide,uDD7⟩
 change 50104799657472+((-2938016)*z.back+((-4806460)*z.cr+(234230208*z.db+(9237496*z.dt+(160866926*z.du+((-198119452)*z.joint+((-1581424)*z.mix+((-3297522)*z.sr+((-20887467)*z.x10+((-31588348)*z.x14+(41772142*z.x15+((-119091992)*z.x17+(47782222*z.x18+((-250418498)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(198122244*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxG (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F653 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,30045186,51701168,-81718148,0,0,28501581,-100000000,1238667,100000000,-48052305,100000000,2814207,702877,2331188⟩ ⟨by decide,by decide,by decide,uDEf⟩
 change 50392257263616+((-2477334)*z.back+((-57003162)*z.cr+(223583080*z.db+(30387752*z.dt+(163492708*z.du+(200000000*z.joint+((-4662376)*z.sr+((-30045186)*z.x10+(60033960*z.x15+((-103402336)*z.x17+((-51947695)*z.x18+((-171522561)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-1405754)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKm (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F654 z:=by
 have h:=pay ⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩ (2562020) (726) ⟨by decide,by decide,by decide,uDD5⟩
 change 50577483446272+((-1452)*z.JB+((-3802778)*z.back+((-3802778)*z.boost+((-3020558)*z.cr+(230034102*z.db+(479467342*z.dt+(162436678*z.du+((-5124040)*z.mix+((-1515514)*z.sr+((-21492168)*z.x10+((-24613088)*z.x14+(42980174*z.x15+((-119452342)*z.x17+(40007239*z.x18+((-245419929)*z.x19+((-192474942)*z.x4+((-170427546)*z.x5+(200000000*z.x6+((-26534)*z.xr)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F655 z:=by
 exact (le_refl (0:ℚ))
theorem uAfy (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F656 z:=by
 have h:=pay ⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩ ⟨by decide,by decide,by decide,uDEq⟩
 change 50689560314880+((-4476548)*z.back+((-92583502)*z.cr+(229924000*z.db+(396185088*z.dt+(159882918*z.du+(780*z.joint+((-6041606)*z.sr+((-17036912)*z.x10+((-35967258)*z.x14+(34006432*z.x15+((-125809094)*z.x17+((-51659899)*z.x18+((-142162059)*z.x19+((-185646320)*z.x4+((-134519452)*z.x5+(200000000*z.x6+((-4857062)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F657 z:=by
 have h:=pay ⟨91206877,79870385,-100000000,28405858,52456001,-80822353,-2051525,0,14280111,100000000,2002763,2968897,-46377856,8178614,3519529,3618501,170256⟩ (1347215) ⟨by decide,by decide,by decide,uDD2⟩
 change 50785490609152+((-4005526)*z.back+((-28560222)*z.cr+(222638484*z.db+(412380800*z.dt+(161723718*z.du+((-200000000)*z.joint+((-2694430)*z.mix+((-340512)*z.sr+((-28405858)*z.x10+((-4103050)*z.x14+(56732704*z.x15+((-104912002)*z.x17+(40250767*z.x18+((-258628177)*z.x19+((-182413754)*z.x4+((-159740770)*z.x5+(200000000*z.x6+((-7237002)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfz (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F658 z:=by
 exact (le_refl (0:ℚ))
theorem uAxJ (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F659 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-94294816)*z.dt+(166959450*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+((-1583910)*z.x27+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6+(1583910*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKn (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F660 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-91126996)*z.dt+(168543360*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+(1583910*z.x20+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6)))))))))))))))≤0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (168543360:ℚ)*hz
theorem uAxK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F661 z:=by
 exact (le_refl (0:ℚ))
theorem uAf0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d → 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F662 z:=by
 have h:=pay ⟨100000000,53730658,-100000000,12511696,66925658,-79348259,12422601,0,38541268,-35757805,2757805,4078690,-60962560,100000000,3521890,54652,3199667⟩ ⟨by decide,by decide,by decide,uDEh⟩
 change 50905048879104+((-5515610)*z.back+((-77082536)*z.cr+(159052898*z.db+(460131174*z.dt+(158874708*z.du+(71515610*z.joint+((-6399334)*z.sr+((-12511696)*z.x10+(24845202*z.x14+(24845202*z.x15+((-133851316)*z.x17+((-51460041)*z.x18+((-132081679)*z.x19+((-200000000)*z.x4+((-107461316)*z.x5+(200000000*z.x6+((-109304)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKo (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F663 z:=by
 have h:=pay ⟨99599660,84814770,-100000000,24014053,57181462,-81184793,-13183858,0,2184775,99989279,1909150,-13462547,-35374244,9264939,3478973,1212551,209192⟩ (2668388) (12064) ⟨by decide,by decide,by decide,uDD6⟩
 change 50917750979840+((-24128)*z.JB+((-3818300)*z.back+((-3818300)*z.boost+((-4369550)*z.cr+(236786852*z.db+(466627456*z.dt+(162391030*z.du+((-199978558)*z.joint+((-5336776)*z.mix+((-418384)*z.sr+((-24014053)*z.x10+((-26367716)*z.x14+(48006662*z.x15+((-114362924)*z.x17+(39293163*z.x18+((-249669411)*z.x19+((-199199320)*z.x4+((-169629540)*z.x5+(200000000*z.x6+((-2425102)*z.xr))))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F664 z:=by
 exact (le_refl (0:ℚ))
theorem uCKp (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F665 z:=by
 have h:=pay ⟨95622417,84315658,-100000000,19416398,61747117,-81154035,-13874250,0,2990407,99990520,1918632,-10173546,-34729399,0,3429239,0,482133⟩ (2022163) (1145732) ⟨by decide,by decide,by decide,uDEH⟩
 change 50965497739008+((-2291464)*z.JB+((-3837264)*z.back+((-3837264)*z.boost+((-5980814)*z.cr+(228908326*z.db+(461093978*z.dt+(162327030*z.du+((-199981040)*z.joint+((-4044326)*z.mix+((-964266)*z.sr+((-19416398)*z.x10+((-27748500)*z.x14+(38813836*z.x15+((-123494234)*z.x17+(48603649*z.x18+((-249725555)*z.x19+((-191244834)*z.x4+((-168631316)*z.x5+(200000000*z.x6)))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxM (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F666 z:=by
 exact (le_refl (0:ℚ))
theorem uCKq (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F667 z:=by
 exact (le_refl (0:ℚ))
theorem uCKr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F668 z:=by
 exact (le_refl (0:ℚ))
theorem uCKs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F669 z:=by
 exact (le_refl (0:ℚ))
theorem uCKt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E → 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F670 z:=by
 exact (le_refl (0:ℚ))
theorem uCKu (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F671 z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+((-3930380)*z.x20+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6)))))))))))))))≤0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F672 z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+(3930380*z.x27+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6+((-3930380)*z.x8))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKw (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F673 z:=by
 exact (le_refl (0:ℚ))
theorem uAxN (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F674 z:=by
 have h:=pay ⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩ (0) ⟨by decide,by decide,by decide,uDC4⟩
 change 51472975364096+((-4544750)*z.back+((-15253980)*z.cr+(236469440*z.db+(404912444*z.dt+(163729500*z.du+(19799466*z.joint+((-3612848)*z.sr+((-13366494)*z.x10+((-46006952)*z.x14+(26629614*z.x15+((-136996512)*z.x17+(49040625*z.x18+((-239296365)*z.x19+((-200000000)*z.x4+((-182888056)*z.x5+(200000000*z.x6+((-6372314)*z.xr)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75ei296k91:JRulesB72 .e .psi 256 ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ 160231 820493:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,re,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,yj,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,h.pay.pos,re,un,ut,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,yj]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,h.limit,re,ya,ezr,erz,z0x0,z0x1,z0x3,Z13,yj,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,z0x3,Z13,yj,Z30]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,z0x3,Z13,yj,Z30]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (16) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,uv,ay,ez,az,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.floor,ut,uv,ya,ez,z0x0,z0x1,z0x3,Z13,yj,Z20,Z30]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,Z14,yj]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.limit,un,ue,ya,ezr,erz,z0x0,z0x1,z0x3,Z13,Z14,yj,Z20]
  ·have yj:-512≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,av,yn,ya,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,yn,ya,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,yn,ya,erz,z0x0,z0x1,Z11,yj,Z30,Z32,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,Z31,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z50]
      ·rcases h.zero67 with Z50|Z50|Z50|⟨Z50,Z51⟩|Z50|Z50|Z50
       ·linarith only[le_max_right (T-2) 0,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,Z31,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,un,ut,ezr,z0x0,z0x1,Z11,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,h.limit,un,ut,ue,ezr,z0x0,z0x1,Z11,yj,Z40,Z51]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,un,ut,yn,ya,ezr,z0x0,z0x1,Z11,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,h.limit,un,ut,ue,ezr,z0x0,z0x1,Z11,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.cz,h.limit,un,ut,ue,ezr,z0x0,z0x1,Z11,yj,Z40,Z50]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.pay.floor,yn,ya,ez,ezr,erz,z0x0,z0x1,Z11,Z12,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,av,yn,ya,ezr,erz,z0x0,z0x1,Z11,Z12,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z12,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,Z12,yj,Z30,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,Z12,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,un,ut,ue,yn,ya,ezr,erz,z0x0,z0x1,Z11,Z12,yj,Z32,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z12,yj,Z20,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,Z12,yj,Z20,Z33]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,Z11,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.cz,un,ut,ue,yn,ya,ezr,erz,z0x0,z0x1,Z11,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z33]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1,Z11,yj]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,Z11,Z12,yj]
   ·rcases ubS h.q.hp (by decide) (63) with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hv.1,ez,kwz,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,z0x1,Z11,yj,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·rcases ubV hb0 (by decide) (-49) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.cz,h.pay.pole.1,h.pay.floor,av,uk,cm,ie,lf,z0x1,Z11,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,z0x1,Z11,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z11,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x1,Z10,Z12,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,z0x1,Z12,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (140) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z12,yj,Z20,Z40]
     ·rcases h.bucket hg with Z50|⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,z0x0,z0x1,Z12,yj,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,z0x0,z0x1,Z12,yj,Z20,Z50,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,z0x0,z0x1,Z12,yj,Z20,Z50,Z51]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,z0x0,z0x1,Z12,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,z0x0,z0x2,Z11,Z12,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x2,Z10,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x2,Z11,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,hw,gr,her,z0x0,z0x1,Z11,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (134) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,hs,hL,wx0,wx1,wx3,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,hs,hL,g0x0,wx0,wx1,wx3,yj,Z20,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,wx7,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,wx7,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ur,hs,rv,lmu,g0x0,wx2,wx5,yj,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wx0,wx2,wx5,yj,Z20,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ie,hs,g0x0,wx0,wx2,wx5,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hs,hL,lmu,g0x0,y71,w71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hs,lmu,g0x0,y71,w71,yj,Z10,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hi,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hs,rv,g0x0,y71,w71,yj,Z10,Z20]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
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
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2,Z22,yj]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (115) with Z30|Z30
    ·rcases step53 e (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (114) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z50]
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,high.eq,g0x0,wax0,wax1,Z21,yj,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,high.eq,wax0,Z30,Z61,Z63]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z21,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ya,hg,high.eq,wax0,wax1,Z21,yj,Z40]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (102) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3,Z23,yj,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax3,Z23,yj,Z40]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·rcases ubS h.q.hp (by decide) (103) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z30,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.floor,ut,av,ay,ie,high.eq,g0x0,wax0,wax1,wax3,Z23,yj,Z50,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax1,wax3,Z23,yj,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ya,hg,high.eq,wax0,wax1,wax3,Z23,yj,Z40]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (89) with Z30|Z30
    ·rcases step53 i (0) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,high.eq,la,wax0,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,wax0,wax2,Z22,yj,Z40]
    ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax2,Z22,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,ya,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (90) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ie,g0x0,wax0,wax2,Z22,yj,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.floor,ut,hg,high.eq,wax0,wax2,Z22,yj,Z40,Z42]
   ·have yj:-512≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z31]
    ·rcases ubS h.q.hp (by decide) (85) with Z40|Z40
     ·rcases step53 p (834) with Z50|Z50
      ·rcases step53 i (0) with Z60|Z60
       ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.ha,wax0,Z32,Z33,Z40,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.2,h.cz,ut,yn,ya,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z33,Z60]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,un,ut,av,yn,ya,hg,high.eq,lm,wax0,wax1,wax2,Z22,yj,Z32,Z40,Z50]
     ·rcases h.ueM high with ⟨Z50,Z51⟩|Z50|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
      ·linarith only[le_max_right (T-2) 0,Z30,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z33,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z40,Z51,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z32,Z40,Z53]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z33,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z33,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z22,yj,Z30,Z31,Z33]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.cz,un,ut,av,high.eq,high.w2,lm,g0x0,wax0,Z21,Z31,yj,Z41,Z43,Z50]
      ·rcases h.ueM high with ⟨Z60,Z61⟩|Z60|⟨Z60,Z61,Z62,Z63⟩|⟨Z60,Z61,Z62,Z63⟩
       ·linarith only[le_max_right (T-2) 0,Z40,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,high.w2,g0x0,Z41,Z42,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z50,Z62,Z63]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z63]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z41,Z43]
     ·rcases ubS h.q.hp (by decide) (85) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,hg,ie,high.eq,lm,Z41,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z21,Z31,yj,Z40,Z43,Z50]
    ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,wax1,Z21,Z30,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z21,Z30,yj,Z40,Z41,Z43]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,g0x0,g0x1,y,y2,yj,Z10,Z11]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,g0x1,y,y2,yj,Z10,Z21]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.hi,h.cz,ut,ie,high.w2,high.w5,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,ut,ie,high.eq,lm,g0x0,g0x1,y,y2,yj,Z10,Z20,Z21,Z23]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,high.eq,g0x0,y,y2,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,high.w2,lm,g0x0,y,y2,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.cz,h.pay.floor,ut,av,yn,ya,cm,ie,high.eq,high.w2,lm,g0x0,y,y2,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases ubV hb0 (by decide) (26) with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,high.eq,high.w2,lm,g0x0,g0x1,y,y2,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,high.eq,high.w2,lm,y,y2,yj,Z10]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5197j (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5197 z:=by
 have h:=pay ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ (160231) (820493) ⟨by decide,by decide,by decide,jet75ei296k91⟩
 change (18717523783424+((-1409826)*z.back+((-1409826)*z.boost+((-3918039)*z.cr+(81256285*z.db+(118617961*z.dt+(59308949*z.du+((-103986151)*z.joint+((-160231)*z.mix+((-1322147)*z.sr+((-6147482)*z.x10+((-9652372)*z.x14+(10653837*z.x15+((-47013985)*z.x17+(14375510*z.x18+((-82697169)*z.x19+((-85117823)*z.x4+((-85117823)*z.x5+59301857*z.x6))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (3281972:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75e355k56:JRulesB72 .e .psi 512 ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ 0 46957403:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have yj:0≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqn (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·rcases ubS h.q.hp (by decide) (3) with Z20|Z20
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,re,ezr,erz,z0x0,z0x1,z0x3,yj,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hK,h.cz,h.pay.pos,re,un,ut,ezr,erz,z0x0,z0x1,z0x3,yj]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,z0x0,Z30,Z51,Z52]
      ·rcases step53 e (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,h.pay.pos,h.pay.pole.1,un,ya,ezr,ar,hz.hw,z0x0,z0x1,z0x3,yj,Z30,Z40,Z50]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z60|Z60
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,re,ezr,erz,z0x0,z0x1,z0x3,yj,Z50]
        ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.limit,ya,ez,Z30,Z60]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,ezr,z0x0,z0x1,z0x3,yj,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ez,z0x0,z0x1,z0x3,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hv.1,h.pay.pos,h.pay.pole.1,re,ezr,erz,kwz,z0x0,z0x1,z0x3,Z13,yj]
  ·have yj:-1024≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uhz (mix) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.pay.floor,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,un,ut,ezr,erz,hz.hw,z0x0,z0x1,yj,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,un,ut,ue,erz,z0x0,z0x1,yj,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,re,un,ut,ue,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,re,un,ut,ue,erz,z0x0,z0x1,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,yj,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,re,un,ut,ue,erz,z0x0,z0x1,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,yj,Z30,Z33,Z40]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,un,ut,ue,ay,erz,z0x0,z0x1,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ya,ez,erz,z0x0,z0x1,yj,Z30,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,yj,Z30,Z40]
   ·rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.pay.floor,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z21]
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z11,yj,Z20,Z31]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,un,ut,ezr,erz,z0x0,z0x1,Z11,yj,Z33]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z32,Z33]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,ut,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z40]
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[le_max_right (T-2) 0,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,Z31,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z41]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,ut,erz,hz.hw,z0x0,z0x1,Z11,yj,Z30,Z33,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.limit,re,un,ut,ue,erz,z0x0,z0x1,Z11,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.limit,ut,erz,z0x0,z0x1,Z11,yj,Z30,Z40]
  ·have yj:-2048≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugc (mix) z0x0 (by decide)
   rcases h.noGPay with Z20|⟨Z20,Z21⟩|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.pay.floor,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z21]
   ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.2,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z31]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,un,ut,ezr,erz,z0x0,z0x1,yj,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,un,ut,ue,erz,z0x0,z0x1,yj,Z32,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,z0x0,z0x1,yj,Z20,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,un,ut,ez,ezr,erz,z0x0,z0x1,yj,Z33]
  ·have yj:-2048≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   obtain ⟨Z10,Z11⟩:=ugT (mix) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,um,ut,rb,ezr,erz,z0x0,z0x1,yj]
  ·have yj:-2048≤yJ:=by clear * - jet z0x0 h;have:=h.cz;omega
   rcases uqo (mix) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,Z11,yj]
   ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x1,Z10,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have yj:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases ulh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,av,uk,cm,hg,ie,lf,z0x1,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x1,Z10,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20]
  ·obtain ⟨Z10,Z11,Z12⟩:=uet (ucN mix hp) z0x0 (by decide)
   rcases hf with Z20|Z20
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,yj,Z20]
   ·rcases h.far1 hg more z0x0 with Z30|Z30
    ·rcases ubS h.q.hp (by decide) (281) with Z40|Z40
     ·rcases step53 i (0) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,Z20,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ya,cm,hg,z0x0,z0x1,yj,Z20,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,cm,z0x0,z0x1,yj,Z20,Z40]
    ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,cm,z0x0,z0x1,yj,Z20,Z30]
  ·rcases umh (ucN mix hp) z0x0 (by decide) with ⟨Z10,Z11,Z12⟩|⟨Z10,Z11⟩
   ·rcases hf with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x2,Z11,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,her,z0x0,z0x2,Z11,yj,Z20]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hw,gr,her,z0x2,Z10,yj]
  ·obtain ⟨Z10,Z11⟩:=uqh (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hw,gr,her,z0x0,z0x2,yj]
  ·obtain ⟨Z10,Z11⟩:=uqi (ucN mix hp) z0x0 (by decide)
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,hw,gr,her,z0x0,z0x1,yj]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 g0x0
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,yj⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,yj⟩
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,hL,wx0,wx1,yj,Z20]
    ·rcases ubS h.q.hp (by decide) (383) with Z30|Z30
     ·rcases step53 k (254) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wx0,Z20,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,wx0,wx1,yj,Z20,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,hL,g0x0,wx1,yj,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,yj,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,hs,wx0,wx1,wx3,yj,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (255) with Z30|Z30
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wx0,wx1,wx3,yj,Z20]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.floor,h.limit,ut,uv,ya,hs,g0x0,wx1,wx3,yj,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wx2,yj,Z20]
    ·rcases uca nuq with Z30|⟨Z30,Z31⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wx0,wx2,yj,Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases step53 k (0) with Z60|Z60
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,un,ut,ue,hk,g0x0,wx0,wx2,yj,Z50]
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,wx0,wx2,yj,Z50,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,rv,g0x0,wx0,wx2,yj,Z50,Z55]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.limit,ut,uk,ya,hs,g0x0,wx0,wx2,yj,Z40,Z50]
       ·linarith only[le_max_right (T-2) 0,ya,Z40,Z51]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have yj:=rest3 (by omega)
   norm_num[urn,eSpec] at yj
   rcases nu with Z10|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,yn,ya,cm,hs,lmu,g0x0,y71,yj,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hs,lmu,g0x0,y71,yj,Z10,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases step53 k (0) with Z40|Z40
      ·linarith only[le_max_right (T-2) 0,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,re,un,ut,uk,cm,hk,g0x0,y71,yj,Z20,Z21,Z30]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ue,cm,hk,g0x0,y71,yj,Z20,Z21,Z30,Z40]
     ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hs,rv,g0x0,y71,yj,Z20,Z21,Z30,Z35]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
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
   specialize jm g0x0
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=compatibleMain67x0 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=compatibleMain67x1 (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqj (extra) wax0 (by decide)
    linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,hw,high.eq,la,wax0,wax1,wax2,yj]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=uqk (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (229) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,yj]
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,Z23⟩:=uql (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (204) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,yn,ya,hg,high.eq,la,wax0,wax1,wax3,yj,Z30]
    ·rcases ubS h.q.hp (by decide) (205) with Z40|Z40
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,wax0,wax1,wax3,yj,Z30]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,g0x0,wax0,wax1,wax3,yj,Z40]
   ·have yj:0≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22⟩:=uqm (extra) wax0 (by decide)
    rcases ubS h.q.hp (by decide) (178) with Z30|Z30
    ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z30]
    ·rcases ubS h.q.hp (by decide) (179) with Z40|Z40
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z50|Z50
      ·rcases h.vCases with Z60|⟨Z60,Z61,Z62,Z63,Z64,Z65⟩
       ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,high.eq,la,g0x0,wax0,wax2,yj,Z30,Z60]
       ·linarith only[le_max_right (T-2) 0,h.q.he.2,hg,high.eq,wax0,Z40,Z61,Z63]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,ya,hg,high.eq,wax0,wax2,yj,Z40,Z50]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,g0x0,wax0,wax2,yj,Z40]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ya,hg,high.eq,wax0,wax2,yj,Z50]
   ·have yj:-1024≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21,Z22,_⟩:=uiO (extra) wax0 (by decide)
    rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,av,yn,ya,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,yj,Z31]
    ·rcases ubS h.q.hp (by decide) (170) with Z40|Z40
     ·rcases step53 p (1653) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z31,Z33,Z40,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.cz,un,ut,av,yn,ya,high.eq,high.w2,g0x0,wax0,wax1,wax2,yj,Z32,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z32,Z33,Z40]
    ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
     ·linarith only[le_max_right (T-2) 0,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (170) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.ha,hg,high.eq,high.w2,lm,Z31,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hi,high.eq,high.w2,g0x0,Z31,Z32,Z40,Z50]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z41,Z42,Z43]
     ·rcases ubS h.q.hp (by decide) (170) with Z50|Z50
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hv.2,hg,lm,Z31,Z41,Z50]
      ·rcases step53 p (1654) with Z60|Z60
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.he.2,h.cz,ut,high.w5,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z43,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,Z41,Z71]
       ·rcases h.vCases with Z70|⟨Z70,Z71,Z72,Z73,Z74,Z75⟩
        ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hi,h.cz,ut,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z43,Z50,Z60,Z70]
        ·linarith only[le_max_right (T-2) 0,Z41,Z71]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
    ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,yj,Z30,Z31,Z33]
   ·have yj:-2048≤yJ:=by clear * - jm wax0;omega
    obtain ⟨Z20,Z21⟩:=ued (extra) wax0 (by decide)
    rcases se g0x0 wax0 with ⟨Z30,Z31⟩|Z30
    ·simp only at Z31
     rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.floor,av,yn,ya,high.eq,high.w2,lm,g0x0,wax0,Z31,yj,Z41]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax0,Z31,yj,Z40,Z42,Z43]
     ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z42,Z50,Z51]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
     ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax0,Z31,yj,Z40,Z41,Z43]
    ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,av,high.eq,high.w2,lm,g0x0,wax1,Z30,yj,Z51]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,yn,ya,high.eq,high.w2,g0x0,wax1,Z30,yj,Z50,Z52,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.cz,ut,yn,ya,high.eq,lm,g0x0,wax1,Z30,yj,Z40,Z50,Z51,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z50,Z51,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,lm,g0x0,wax1,Z30,yj,Z50,Z51,Z53]
     ·rcases h.ubv high with ⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53,Z54⟩|⟨Z50,Z51,Z52,Z53,Z54⟩
      ·linarith only[le_max_right (T-2) 0,Z44,Z50]
      ·linarith only[le_max_right (T-2) 0,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax1,Z30,yj,Z40,Z41,Z45,Z53]
      ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,high.w2,Z40,Z41,Z52]
      ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z40,Z41,Z51]
      ·linarith only[le_max_right (T-2) 0,ie,high.w2,Z40,Z41,Z51]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,high.eq,la,g0x0,g0x1,y,yj,Z10]
   ·linarith only[le_max_right (T-2) 0,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ya,high.eq,la,g0x0,g0x1,y,yj,Z10,Z11]
   ·linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.cz,h.pay.floor,ut,av,yn,ya,ie,high.eq,high.w2,lm,g0x0,g0x1,y,yj,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,lm,la,g0x0,y,yj]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have yj:=jr (by omega)
   norm_num[urn,eSpec] at yj
   linarith only[le_max_right (T-2) 0,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,lm,la,g0x0,g0x1,y,yj]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5063j (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5063 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ (0) (46957403) ⟨by decide,by decide,by decide,jet75e355k56⟩
 change (2184999208145920+((-142020324)*z.back+((-142020324)*z.boost+((-459181784)*z.cr+(9871422322*z.db+(14003250950*z.dt+(7001625414*z.du+((-2465557488)*z.joint+((-159988770)*z.sr+((-824415225)*z.x10+((-1220966458)*z.x14+(1461000560*z.x15+((-5352794964)*z.x17+(1705369881*z.x18+((-9980165965)*z.x19+((-8000001000)*z.x4+((-8000001000)*z.x5+7999999960*z.x6)))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (187829612:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh148k2:Rules53 .f 32 ⟨30794716,28542135,-32180525,7672031,18567036,-26238927,-2225090,0,8288779,41734688,592019,6076946,-13902404,0,1084641,0,318798⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨tn71,z0x1⟩
  ·rcases h.cash67 with Z10|⟨Z10,Z11⟩
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[Z10,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·rcases step53 i (0) with Z40|Z40
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·linarith only[h.q.hc,h.q.hK,h.b0,h.bi,h.pay.pos,re,ut,erz,z0x0,z0x1,z0x3,Z10,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,Z21,Z50,Z51]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.q.hK,h.so,h.pay.pos,ut,ez,z0x0,z0x1,z0x3,Z10,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.limit,un,ut,ya,ezr,erz,z0x0,z0x1,z0x3,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z21,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,ut,ez,erz,z0x0,z0x1,z0x3,Z10,Z21,Z22,Z23]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,un,ue,ezr,erz,z0x0,z0x1,z0x3,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.pay.pos,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.so,h.pay.pos,h.limit,ut,ez,z0x0,z0x1,Z10,Z20,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.bi,h.limit,re,un,ut,ez,ezr,erz,z0x0,z0x1,Z10,Z23]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.he.1,h.q.hv.2,erz,z0x0,Z10,Z22,Z30,Z31]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.he.1,h.q.hv.2,erz,z0x0,Z10,Z22,Z30,Z31]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.pos,av,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,av,ezr,erz,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,un,ut,ez,ezr,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z23]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,erz,z0x0,z0x1,Z20,Z22,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z22,Z23,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,re,ut,ez,erz,z0x0,z0x1,Z20,Z22,Z23]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z23,Z30,Z31]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.zero67 with Z40|Z40|Z40|⟨Z40,Z41⟩|Z40|Z40|Z40
      ·linarith only[Z20,Z40]
      ·linarith only[Z21,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,erz,z0x0,z0x1,Z20,Z23,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,Z20,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,ezr,z0x0,z0x1,Z10,Z23,Z30,Z31]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,tf,Z10]
   ·rcases ubV hb0 (by decide) (-2) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,ez,kwz,z0x1,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·rcases h.ucJ with ⟨Z50,Z51⟩|⟨Z50,Z51⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩|⟨Z50,Z51,Z52,Z53⟩
       ·linarith only[Z40,Z50]
       ·rcases step53 k (0) with Z60|Z60
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,z0x1,Z10,Z20,Z40,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,z0x1,Z10,Z20,Z30,Z40,Z60]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,z0x1,tf,Z30,Z40,Z51,Z52]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,z0x1,tf,Z30,Z40,Z51,Z52]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,z0x1,tf,Z30,Z40,Z51,Z52]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,ut,z0x1,tf,Z30,Z40,Z51,Z52,Z53]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.b0,h.so,ut,ez,z0x1,tf,Z30,Z40,Z51,Z52,Z53]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,av,uk,z0x1,Z10,Z20,Z30,Z40,Z41]
     ·rcases h.neg hz with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ez,kz,z0x1,tf,Z30,Z35,Z40]
      ·rcases ubS h.q.hp (by decide) (4) with Z50|Z50
       ·linarith only[h.q.hi,ez,tf,Z30,Z41,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,z0x1,Z20,Z35,Z40,Z50]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,cm,hg,ie,z0x1,Z10,Z20]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z20]
   ·rcases more (by omega) with Z20|Z20
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,ut,av,yn,ya,cm,hg,z0x0,z0x1,Z20]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z20]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,hw,z0x1,Z10]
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
    ·rcases ubS h.q.hp (by decide) (16) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,hL,Z10,Z11,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,hk,hL,g0x0,Z10,Z11,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,hL,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z13,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,um,ut,uv,hg,ie,hk,Z10,Z11,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hk,Z10,Z11,Z13,Z20]
    ·rcases h.cash67 with Z30|⟨Z30,Z31⟩
     ·rcases ubS h.q.hp (by decide) (7) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,ut,hg,ie,hk,Z10,Z11,Z13,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,ie,hk,g0x0,Z11,Z13,Z30,Z40]
     ·rcases h.fix with Z40|⟨Z40,Z41,Z42⟩
      ·linarith only[Z30,Z40]
      ·rcases step53 k (5) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,ie,hk,Z10,Z11,Z13,Z20,Z30,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,um,av,hk,g0x0,Z10,Z11,Z13,Z20,Z30,Z31,Z41,Z50]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ur,ie,hk,lmu,g0x0,Z12,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,ie,hk,g0x0,Z10,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ur,yn,ya,cm,hs,rv,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,Z10,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ur,ue,cm,ie,hk,g0x0,y,Z10,Z20]
     ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.limit,ut,ur,ue,ya,cm,ie,hk,g0x0,y,Z20,Z21,Z30]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (14) with Z20|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,av,yn,ya,hg,high.eq,la,wax0,wax1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,la,wax0,wax1,Z30]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,hg,ie,high.eq,wax0,wax1,wax3,Z20]
    ·rcases step53 k (19) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax3,Z20,Z30]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases ubS h.q.hp (by decide) (11) with Z30|Z30
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
      ·rcases h.vCases with Z50|⟨Z50,Z51,Z52,Z53,Z54,Z55⟩
       ·rcases ubS h.q.hp (by decide) (10) with Z60|Z60
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z60]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,ut,high.eq,la,g0x0,wax0,wax2,Z20,Z40,Z50,Z60]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,Z30,Z51,Z53]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Z40|Z40
      ·rcases step53 k (21) with Z50|Z50
       ·linarith only[h.q.hv.1,h.b0,h.so,ay,ie,high.eq,g0x0,wax0,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pos,ut,ie,g0x0,wax0,wax2,Z20,Z30,Z50]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,ya,hg,ie,high.eq,wax0,wax2,Z20,Z40]
    ·rcases ubS h.q.hp (by decide) (11) with Z30|Z30
     ·rcases ubS h.modT (by decide) (0) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,Z20,Z30,Z40]
      ·rcases step53 i (0) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,un,av,hg,high.eq,la,wax0,wax2,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.pos,av,yn,ya,hg,ie,high.eq,la,wax0,wax2,Z40,Z50]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,av,ie,high.eq,g0x0,wax0,wax2,Z20,Z30]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·rcases ubS h.q.hp (by decide) (10) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pos,av,ie,high.w2,lm,g0x0,wax0,wax1,wax2,Z21,Z30]
     ·rcases h.fix with Z40|⟨Z40,Z41,Z42⟩
      ·linarith only[Z20,Z40]
      ·rcases h.uCases with Z50|⟨Z50,Z51,Z52,Z53,Z54⟩
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z21,Z30,Z41,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,um,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z21,Z41,Z52]
    ·rcases ubS h.q.hp (by decide) (10) with Z30|Z30
     ·rcases step53 p (53) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,Z21,Z23,Z30,Z40]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,ut,yn,ya,hg,high.w2,lm,wax0,wax1,wax2,Z20,Z30,Z40]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·rcases step53 p (79) with Z50|Z50
       ·linarith only[h.q.hc,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z23,Z30,Z40,Z50]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,wax2,Z20,Z21,Z30,Z40,Z50]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z23,Z30,Z40,Z41,Z45]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases ubS h.q.hp (by decide) (10) with Z40|Z40
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,Z21,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hi,h.bi,ut,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23,Z30,Z40]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,Z22,Z30,Z31]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
     ·linarith only[ie,high.w2,Z21,Z30,Z31]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z21,Z23]
     ·linarith only[ie,high.w2,Z21,Z30,Z31]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,un,ut,av,yn,ya,high.eq,g0x0,g0x1,y,Z10]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,yn,ya,ie,high.eq,g0x0,g0x1,y,Z10,Z11,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,g0x1,y,Z10,Z11,Z20]
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,ut,av,yn,ya,high.w2,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,high.eq,high.w2,lm,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,yn,ya,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5236 (z:Site74) (pay:∀ (d:Line53),ub6 .f 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5236 z:=by
 have h:=pay ⟨30794716,28542135,-32180525,7672031,18567036,-26238927,-2225090,0,8288779,41734688,592019,6076946,-13902404,0,1084641,0,318798⟩ ⟨by decide,by decide,by decide,cast75xh148k2⟩
 change (16910972565568+((-1184038)*z.back+((-16577558)*z.cr+(72272376*z.db+(113332376*z.dt+(52478134*z.du+((-83469376)*z.joint+((-637596)*z.sr+((-7672031)*z.x10+((-4450180)*z.x14+(15343782*z.x15+((-37134072)*z.x17+(16127494*z.x18+((-83949130)*z.x19+((-61589432)*z.x4+((-57084270)*z.x5+64361050*z.x6))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xj478k2:Rules53 .p 32 ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,uk,ue,yn,ezr,erz,z0x0,z0x3,Z10]
   ·rcases h.neg hz with Z20|⟨Z20,Z21⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.cz,h.pay.pos,un,ut,yn,ezr,erz,z0x0,z0x3]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.limit,ut,ya,erz,z0x0,z0x3,Z10,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,un,ut,yn,ezr,kwz,z0x0,z0x3,Z20]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,z0x0,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,z0x0,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,z0x0,z0x3,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,az,z0x0,z0x3,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ut,ay,erz,az,z0x0,z0x3,Z10,Z11,Z12,Z13]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,yn,erz,z0x0,z0x3,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,av,yn,ezr,erz,z0x0,z0x1,Z10,Z21]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.limit,ut,ay,ez,z0x0,z0x1,Z10,Z20,Z21]
    ·rcases h.ucM with Z30|Z30|Z30|Z30|⟨Z30,Z31⟩|Z30|Z30|Z30
     ·linarith only[Z20,Z30]
     ·linarith only[Z21,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,yn,ez,erz,z0x0,z0x1,Z20,Z23,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.cz,h.pay.pos,h.limit,ut,ay,erz,hz.hw,z0x0,z0x1,Z10,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,z0x0,z0x1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,ut,ay,erz,az,z0x0,z0x1,Z20,Z22,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,z0x0,z0x1,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,erz,z0x0,z0x1,Z20,Z30]
    ·linarith only[h.q.hc,h.cz,h.limit,re,un,ut,ay,ez,ezr,erz,z0x0,z0x1,Z10,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ez,erz,az,z0x0,z0x1,Z20,Z22,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.limit,ut,ay,ez,z0x0,z0x1,Z10,Z20,Z23]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ay,ez,z0x0,z0x1,Z10,Z20,Z23]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.floor,av,yn,ezr,erz,z0x0,z0x1,Z11]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ucJ with ⟨Z30,Z31⟩|⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,h.limit,un,ut,ay,ez,ezr,z0x0,z0x1,Z10,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,h.limit,ut,ay,erz,z0x0,z0x1,Z10,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hi,h.cz,h.limit,un,ut,ue,ay,ez,ezr,erz,z0x0,z0x1,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ez,erz,az,z0x0,z0x1,Z20,Z32,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.limit,re,ut,ay,ez,erz,z0x0,z0x1,Z10,Z20,Z33]
     ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.limit,re,ut,ay,ez,erz,z0x0,z0x1,Z10,Z20,Z33]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,ur,yn,erz,az,z0x0,z0x1,Z20,Z21]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,yn,ezr,erz,z0x0,z0x1,z0x2,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.floor,av,yn,ezr,erz,z0x0,z0x1,z0x2,Z11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,ut,av,yn,erz,az,z0x0,z0x1,z0x2,Z10]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.pos,um,ut,ay,ez,erz,az,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,yn,ez,ezr,erz,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.cz,ut,av,yn,ez,erz,az,z0x0,z0x1,Z10]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,yn,ez,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,yn,ez,kwz,z0x0,z0x1,z0x2]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,av,uk,ay,ez,kwz,z0x0,z0x1,Z10,Z11]
   ·rcases ubS h.q.hp (by decide) (7) with Z20|Z20
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z20]
    ·rcases ubV hb0 (by decide) (-3) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,yn,ez,kwz,z0x1,Z10,Z30]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,ez,z0x1,Z10,Z11,Z20,Z30]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,ez,z0x0,z0x1,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,ay,z0x0,z0x1,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,ez,z0x0,z0x1,Z10,Z11,Z12]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ay,ez,z0x0,z0x1,Z10,Z11,Z12,Z13]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,ay,ez,z0x0,z0x1,Z10,Z11,Z12,Z13]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,yn,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hg,z0x0,z0x1,Z10]
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ay,cm,hg,ie,gr,z0x1,z0x2]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,cm,hg,ie,z0x0,z0x2,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,hg,ef,gr,z0x0,z0x2,Z10]
  ·rcases h.bucket hg with Z10|⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,yn,ie,hw,gr,her,z0x0,z0x1,Z10]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ay,ie,hw,ef,gr,z0x1,Z10,Z11]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ay,cm,ie,hw,ef,gr,z0x1,Z10]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ay,ie,hw,ef,gr,z0x1,Z10,Z11]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hs,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hs,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hs,Z10,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hs,Z10,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,hg,hs,Z10,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,av,ay,hg,ie,hs,Z10,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,ie,hs,g0x0,Z12]
    ·rcases step53 k (1) with Z30|Z30
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,ut,ur,yn,ie,hk,g0x0,Z12]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.limit,ut,uk,ya,ie,hs,g0x0,Z12,Z40]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,ie,hk,rv,g0x0,Z12,Z30]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,cm,hs,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ay,cm,ie,hs,g0x0,y,Z10,Z20]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,yn,cm,hs,rv,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,hg,ie,hw,high.eq,la,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,high.eq,la,wax0,wax3,Z20]
    ·rcases step53 e (0) with Z30|Z30
     ·rcases step53 k (19) with Z40|Z40
      ·linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,Z20,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,av,yn,ie,high.eq,g0x0,wax0,wax3,Z20,Z40]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,yn,g0x0,wax0,wax3,Z20,Z30]
   ·rcases ubS h.q.hp (by decide) (10) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z20]
    ·rcases ubS h.q.hp (by decide) (11) with Z30|Z30
     ·rcases step53 e (0) with Z40|Z40
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z30,Z40]
      ·rcases h.cash67 with Z50|⟨Z50,Z51⟩
       ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,yn,hg,high.eq,la,wax0,wax2,Z20,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,yn,hg,high.eq,wax0,wax2,Z20,Z40,Z50]
     ·rcases ubS h.q.hp (by decide) (12) with Z40|Z40
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ay,ie,high.eq,g0x0,wax0,wax2,Z30]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ay,ie,high.eq,g0x0,wax0,wax2,Z40]
   ·rcases h.ubv high with ⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23,Z24⟩|⟨Z20,Z21,Z22,Z23,Z24⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,yn,ie,high.eq,high.w2,lm,g0x0,wax0,wax2,Z21]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax2,Z20,Z21,Z23]
     ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax2,Z20,Z21,Z22,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hi,h.cz,ut,ay,ie,high.eq,g0x0,wax0,wax2,Z20,Z21,Z22,Z31,Z33]
    ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax2,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax2,Z20,Z21,Z23]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax2,Z20,Z21,Z23]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,yn,ie,high.eq,high.w2,lm,g0x0,wax0,wax1,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,Z30,Z31,Z33]
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,yn,ie,high.eq,high.w2,lm,g0x0,wax1,Z20,Z31]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,yn,high.eq,high.w2,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.hi,h.cz,un,ut,uv,ay,ie,high.eq,high.w2,high.w5,g0x0,wax1,Z20,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.cz,ut,ay,ie,high.eq,lm,g0x0,wax1,Z20,Z30,Z31,Z33]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,av,yn,high.eq,high.w2,lm,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,yn,high.w2,lm,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,high.eq,high.w2,lm,la,g0x0,g0x1,y,Z11]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,ie,high.eq,lm,g0x0,g0x1,y,Z10,Z11]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,high.eq,high.w2,lm,la,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,av,yn,cm,high.eq,high.w2,lm,g0x1,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,yn,cm,high.w2,lm,g0x1,y,Z10]
   ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,cm,high.eq,high.w2,lm,la,g0x1,y,Z11]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,cm,ie,high.eq,lm,g0x1,y,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,ay,cm,ie,high.eq,lm,g0x1,y,Z10,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5145 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5145 z:=by
 have h:=pay ⟨2484180,2484180,-1136420,205323,1129094,-1334277,-431085,28950,195023,1970673,62094,266309,-400170,1354225,0,0,66714⟩ ⟨by decide,by decide,by decide,cast75xj478k2⟩
 change (871634042880+((-124188)*z.back+((-390046)*z.cr+(3941650*z.db+(5668450*z.dt+(2668834*z.du+((-3941346)*z.joint+((-133428)*z.sr+((-205323)*z.x10+((-862170)*z.x14+(410366*z.x15+((-2258188)*z.x17+((-522970)*z.x18+((-2555950)*z.x19+(57900*z.x27+((-4968360)*z.x4+((-4968360)*z.x5+(2272840*z.x6+(-57900)*z.x8))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp1142k0:Rules53 .g 32 ⟨76119426,73185740,-113233344,25419568,31197230,-56616657,-15475016,13473442,3261259,130881817,0,3245001,-18430224,0,2684006,376766,729335⟩:=by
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
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,uk,yn,ay,ezr,erz,az,z0x0,z0x1,z0x2,z0x3,Z10,Z20]
    ·rcases ubS h.q.hp (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,re,un,ut,yn,erz,z0x0,z0x1,z0x2,z0x3,Z10]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,un,ut,ay,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z30]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,ay,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[Z14,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z11,Z21]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z15]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ez,ezr,kz,z0x1,z0x2,z0x3,Z10,Z11,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z15]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,ez,ezr,kz,z0x0,z0x1,z0x2,z0x3,Z10,Z15]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,yn,ez,ezr,kz,z0x1,z0x2,z0x3,Z10,Z11,Z22]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ezr,erz,az,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,yn,ay,ezr,erz,az,hz.hw,z0x0,z0x1,Z10]
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,yn,ay,ezr,erz,az,z0x0,z0x1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ay,ez,ezr,z0x0,z0x1,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,yn,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,yn,ezr,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ezr,erz,z0x0,z0x1]
  ·rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,ez,kz,z0x0,z0x1,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,uv,uk,yn,cm,hg,ie,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,cm,hg,ie,z0x0,z0x1,Z10]
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,hg,ie,z0x0,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,cm,hg,ie,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.pay.pole.1,ut,yn,cm,hg,ie,ef,gr,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,uv,yn,cm,ie,hw,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,cm,ie,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,hL,hX,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,hL,hX,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hs,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,av,ur,ue,yn,hg,ie,hs,lmu,xmu,Z12,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,ut,ue,yn,ie,hs,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,hs,hL,hX,lmu,g0x0,y,Z10]
   ·rcases uca nuq with Z20|⟨Z20,Z21⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,hs,lmu,xmu,g0x0,y,Z10,Z20]
    ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,ut,ue,yn,cm,ie,hs,xmu,g0x0,y,Z10,Z20]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pole.1,ut,yn,hg,ie,hw,high.eq,la,wax0,wax1,wax2]
   ·rcases ubS h.q.hp (by decide) (14) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.pay.pole.1,ut,yn,hg,ie,high.eq,la,wax0,wax1,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,ay,ie,high.eq,g0x0,wax0,wax1,Z20]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.pay.pole.1,un,av,yn,hg,ie,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,ie,g0x0,wax0,wax1,wax2,wax3,Z20]
   ·rcases ubS h.q.hp (by decide) (11) with Z20|Z20
    ·rcases step53 e (0) with Z30|Z30
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,Z20,Z30]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,hg,high.eq,la,wax0,wax1,wax2,Z30,Z40]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,Z20,Z41,Z43]
    ·rcases h.ueM high with ⟨Z30,Z31⟩|Z30|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,av,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z40|Z40
      ·linarith only[ay,Z31,Z40]
      ·rcases step53 k (21) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z50]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,ie,g0x0,wax0,wax1,wax2,Z20,Z40,Z50]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,ay,hg,high.eq,wax0,wax1,wax2,Z32]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,av,yn,ay,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z30]
     ·rcases ubS h.q.hp (by decide) (10) with Z40|Z40
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,un,ut,yn,hg,high.eq,high.w2,wax0,wax1,wax2,Z32,Z40]
      ·rcases step53 p (79) with Z50|Z50
       ·linarith only[h.q.hc,h.q.hX,h.bi,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z33,Z40,Z50]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,yn,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z40]
     ·rcases h.ueM high with ⟨Z40,Z41⟩|Z40|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩
      ·linarith only[Z30,Z40]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,un,ut,yn,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,ut,ay,high.eq,g0x0,wax0,wax1,wax2,Z20,Z31,Z41,Z42]
      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,ut,ay,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31,Z41]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z20,Z31]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.ubv high with ⟨Z40,Z41⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43⟩|⟨Z40,Z41,Z42,Z43,Z44⟩|⟨Z40,Z41,Z42,Z43,Z44⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,av,yn,ay,high.eq,lm,g0x0,wax0,Z21,Z30,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,un,ut,yn,high.eq,high.w2,g0x0,wax0,Z21,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,un,ut,yn,high.eq,lm,g0x0,wax0,Z21,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z41]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,un,ut,ay,ie,high.eq,lm,g0x0,wax0,Z21,Z30,Z41]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,Z21,Z30,Z31,Z35]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,ie,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,ie,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ie,high.eq,high.w2,lm,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,ya,cm,high.eq,high.w2,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,lm,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,yn,cm,ie,high.eq,high.w2,la,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5004 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5004 z:=by
 have h:=pay ⟨76119426,73185740,-113233344,25419568,31197230,-56616657,-15475016,13473442,3261259,130881817,0,3245001,-18430224,0,2684006,376766,729335⟩ ⟨by decide,by decide,by decide,cast75xp1142k0⟩
 change (17776196357312+((-3261259)*z.cr+(97511382*z.db+(122465808*z.dt+(56616798*z.du+((-130881817)*z.joint+((-729335)*z.sr+((-12709784)*z.x10+((-15475016)*z.x14+(25419427*z.x15+((-31197230)*z.x17+(16952620*z.x18+((-98988704)*z.x19+(13473442*z.x27+((-76119426)*z.x4+((-73185740)*z.x5+(113233344*z.x6+((-13473442)*z.x8+(-376766)*z.xr))))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh334k8:Rules53 .g 32 ⟨4014845,2259725,-4861140,1425614,1543251,-2968725,-833658,0,98078,2091200,0,737671,-829713,0,93261,83100,24232⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z10|Z10
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,re,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,Z20]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ez,erz,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,ay,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z21,Z22]
   ·rcases step53 i (0) with Z20|Z20
    ·rcases step53 e (0) with Z30|Z30
     ·linarith only[h.q.hc,h.b0,h.bi,h.so,h.pay.pole.1,h.limit,un,ya,ezr,z0x0,z0x1,z0x2,z0x3,Z10,Z30]
     ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ue,ez,erz,z0x0,z0x1,z0x2,z0x3,Z20,Z30]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,z0x2,z0x3,Z20]
  ·rcases h.ucJ with ⟨Z10,Z11⟩|⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ezr,erz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,ut,uv,ez,ezr,z0x0,z0x1,Z11]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
   ·rcases h.zero67 with Z20|Z20|Z20|⟨Z20,Z21⟩|Z20|Z20|Z20
    ·linarith only[Z10,Z20]
    ·linarith only[Z11,Z20]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.pay.pole.1,un,ezr,erz,z0x0,z0x1]
  ·rcases ubS h.q.hp (by decide) (3) with Z10|Z10
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,Z10]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,kz,z0x1,Z10]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with Z10|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,uk,cm,hg,z0x1,Z10]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,yn,ya,cm,hg,z0x0,z0x1,Z10]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,cm,gr,her,z0x0,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,cm,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ut,cm,hw,ef,gr,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ut,cm,hw,ef,gr,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,yn,ya,hg,hk,hL,hX,Z10,Z11,Z20]
    ·rcases ubS h.q.hp (by decide) (23) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,hg,hk,hL,hX,Z10,Z11,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ie,hk,hL,hX,g0x0,Z11,Z30]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,hg,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,yn,ya,hg,hk,Z10,Z11,Z12,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,hg,hk,Z10,Z11,Z12,Z13,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pole.1,re,un,av,ue,hg,hs,rv,lmu,xmu,Z12,Z20]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,re,ut,hk,rv,g0x0,Z10,Z11,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,av,yn,ya,cm,hk,hs,hX,lmu,xmu,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ue,cm,hk,rv,lmu,xmu,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.so,h.pay.pole.1,un,av,hg,hw,high.eq,la,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,uv,av,hg,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (12) with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pole.1,un,av,hg,high.eq,la,wax0,wax1,wax2,wax3,Z20]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3,Z20]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,ya,hg,high.eq,wax0,wax1,wax2,wax3,Z30]
   ·rcases ubS h.q.hp (by decide) (10) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·rcases h.cash67 with Z40|⟨Z40,Z41⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,un,ut,yn,ya,hg,high.eq,la,wax0,wax1,wax2,Z30]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,av,hg,high.eq,la,wax0,wax1,wax2,Z30,Z40]
     ·rcases ubS h.q.hp (by decide) (11) with Z40|Z40
      ·linarith only[h.q.he.2,hg,high.eq,wax0,Z31,Z33,Z40]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,Z31,Z35,Z40]
   ·rcases h.cash67 with Z20|⟨Z20,Z21⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[Z20,Z30]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,ut,high.eq,high.w2,lm,g0x0,wax0,wax1,wax2,Z31,Z32]
     ·rcases h.vCases with Z40|⟨Z40,Z41,Z42,Z43,Z44,Z45⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,un,ut,yn,ya,high.eq,lm,g0x0,wax0,wax1,wax2,Z31,Z40]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,Z32,Z40,Z41]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z31,Z32]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,un,ut,ie,high.eq,lm,g0x0,wax0,wax1,wax2,Z31,Z32]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,uv,high.w2,high.w5,g0x0,wax0,wax1,wax2,Z20]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,uv,high.w2,high.w5,g0x0,wax0,Z21]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,uv,high.w2,high.w5,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,uv,av,high.eq,la,g0x0,g0x1,y,Z10]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,uv,av,high.eq,la,g0x0,g0x1,y,Z10,Z11]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,high.w2,high.w5,g0x0,g0x1,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with Z10|⟨Z10,Z11,Z12⟩|Z10
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.so,h.pay.pole.1,uv,av,cm,high.eq,la,g0x0,y,Z10]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,cm,high.eq,high.w2,la,g0x0,y,Z10,Z11,Z12]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,uv,cm,high.w2,high.w5,g0x0,y,Z10]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,high.eq,high.w2,lm,la,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5016 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5016 z:=by
 have h:=pay ⟨4014845,2259725,-4861140,1425614,1543251,-2968725,-833658,0,98078,2091200,0,737671,-829713,0,93261,83100,24232⟩ ⟨by decide,by decide,by decide,cast75xh334k8⟩
 change (1744176878400+((-196156)*z.cr+(10456274*z.db+(10343962*z.dt+(5937730*z.du+((-4182400)*z.joint+((-48464)*z.sr+((-1425614)*z.x10+((-1667316)*z.x14+(2850948*z.x15+((-3086502)*z.x17+(1663371*z.x18+((-10451769)*z.x19+((-8029690)*z.x4+((-4519450)*z.x5+(9722280*z.x6+(-166200)*z.xr))))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp494k0:Rules53 .p 64 ⟨52579748,52579748,-87970883,29200471,30494186,-59694516,-23378824,0,4389315,104049629,0,3557650,-10395601,0,0,0,1732619⟩:=by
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
   ·rcases h.ucJ with ⟨Z20,Z21⟩|⟨Z20,Z21⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩|⟨Z20,Z21,Z22,Z23⟩
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,re,ue,ezr,erz,z0x0,z0x3,Z20]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,re,un,ut,ue,erz,z0x0,z0x3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x3,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,ut,ez,erz,z0x0,z0x3,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,ut,ez,erz,z0x0,z0x3,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x3,Z20,Z21,Z22]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,ut,erz,z0x0,z0x3,Z20,Z21,Z22]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,ez,ezr,kz,z0x0,z0x3,Z10]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pole.1,re,ue,ezr,erz,z0x0,z0x4]
  ·rcases h.noGPay with Z10|⟨Z10,Z11⟩|Z10
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,um,ut,ez,erz,az,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,un,ue,ezr,erz,z0x0,z0x1,Z10]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,uk,ez,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,uk,ez,kz,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,uk,cm,hg,ie,gr,z0x1]
  ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,um,ut,cm,hg,ie,gr,z0x1,z0x2]
  ·linarith only[h.q.he.1,h.q.hi,h.b0,um,ut,cm,hg,ie,ef,gr,z0x0,z0x2]
  ·linarith only[h.q.hi,h.q.hv.2,ut,uv,cm,ie,hw,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,hg,ie,hk,Z10,Z11,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,um,ut,hg,ie,hk,Z10,Z11,Z20]
   ·rcases nu with Z20|Z20
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,hg,ie,hk,Z10,Z13,Z20]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,um,ut,hg,ie,hk,Z10,Z13,Z20]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,un,ue,ie,hk,g0x0,Z13]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,uk,hk,rv,g0x0,Z12]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with Z10|Z10
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hs,h.b0,h.so,h.pay.pole.1,av,yn,ya,cm,ie,hk,g0x0,y,Z10]
   ·linarith only[h.q.hi,h.q.hs,h.b0,h.so,h.pay.pole.1,un,ue,cm,ie,hk,g0x0,y,Z10]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,ut,av,hg,ie,hw,high.eq,la,wax0,wax2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,ut,av,hg,ie,high.eq,la,wax0,wax1]
   ·rcases ubS h.q.hp (by decide) (24) with Z20|Z20
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,Z20]
    ·rcases h.vCases with Z30|⟨Z30,Z31,Z32,Z33,Z34,Z35⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax3]
     ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pole.1,hg,ie,high.eq,wax0,wax3,Z30,Z31,Z35]
   ·rcases ubS h.q.hp (by decide) (22) with Z20|Z20
    ·rcases step53 i (0) with Z30|Z30
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,ut,av,yn,ya,hg,high.eq,la,wax0,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,hg,ie,high.eq,wax0,wax2,Z30]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,ut,av,ie,high.eq,g0x0,wax0,wax2,Z20]
   ·rcases h.vCases with Z20|⟨Z20,Z21,Z22,Z23,Z24,Z25⟩
    ·rcases h.ubv high with ⟨Z30,Z31⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33⟩|⟨Z30,Z31,Z32,Z33,Z34⟩|⟨Z30,Z31,Z32,Z33,Z34⟩
     ·linarith only[h.q.hc,h.q.he.1,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax2,Z20,Z30]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ut,high.eq,high.w2,g0x0,wax0,wax2,Z30,Z31]
     ·linarith only[h.q.hc,h.q.hi,ut,yn,ya,high.eq,lm,g0x0,wax0,wax2,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,ut,ie,high.eq,lm,g0x0,wax0,wax2,Z20,Z30,Z31]
     ·linarith only[h.q.hc,h.q.he.1,ut,ie,high.eq,lm,g0x0,wax0,wax2,Z20,Z30,Z31]
    ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax2,Z20,Z21,Z25]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,av,ie,high.eq,high.w2,lm,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,ut,av,ie,high.eq,high.w2,lm,g0x0,wax1,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,ie,high.w2,lm,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,av,yn,ya,cm,ie,high.w2,lm,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨Z10,Z11⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13⟩|⟨Z10,Z11,Z12,Z13,Z14⟩|⟨Z10,Z11,Z12,Z13,Z14⟩
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,av,yn,ya,cm,ie,high.eq,high.w2,g0x1,y,Z10]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,ut,yn,ya,cm,ie,high.w2,lm,g0x1,y,Z10]
   ·linarith only[h.q.hi,h.b0,h.so,ut,cm,high.eq,high.w2,lm,la,g0x1,y,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,ut,cm,ie,high.eq,lm,g0x1,y,Z10,Z11]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,ut,cm,ie,high.eq,lm,g0x1,y,Z10,Z11]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5152 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5152 z:=by
 have h:=pay ⟨52579748,52579748,-87970883,29200471,30494186,-59694516,-23378824,0,4389315,104049629,0,3557650,-10395601,0,0,0,1732619⟩ ⟨by decide,by decide,by decide,cast75xp494k0⟩
 change (35415051468800+((-8778630)*z.cr+(224547904*z.db+(238778752*z.dt+(119389314*z.du+((-208099258)*z.joint+((-3465238)*z.sr+((-29200471)*z.x10+((-46757648)*z.x14+(58400660*z.x15+((-60988372)*z.x17+(33774425*z.x18+((-211564117)*z.x19+((-105159496)*z.x4+((-105159496)*z.x5+175941766*z.x6)))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xx307k0:Rules53 .g 32 ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hK,ue,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ue,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,ue,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,ur,erz,z0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,um,uk,kwz,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,uk,hg,her]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,um,hg,her,z0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,um,hg,ef,her,z0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,z0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,um,hg,hw,her,z0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,un,ue,hg,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,un,ue,cm,hk,hs,g0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,av,hg,hw,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,av,hg,high.eq,la,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
   ·rcases se g0x0 wax0 with ⟨Z20,Z21⟩|Z20
    ·simp only at Z21
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,wax0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,av,yn,ya,hg,high.eq,lm,Z20]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,cm,high.eq,lm,la,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,av,yn,ya,high.eq,lm,la,g0x0,g0x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5006 (z:Site74) (pay:∀ (d:Line53),ub6 .g 32 d → 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F5006 z:=by
 have h:=pay ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast75xx307k0⟩
 change ((-791275372544)+((-20)*z.cr+(324*z.db+(596*z.dt+(230*z.du+(48288016*z.joint+((-45)*z.x10+((-4)*z.x14+((-190)*z.x15+((-140)*z.x17+((-754619)*z.x18+(754859*z.x19+((-130292)*z.x4+((-130292)*z.x5+(-40)*z.x6))))))))))))))≤0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
