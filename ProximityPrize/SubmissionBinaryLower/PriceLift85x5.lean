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
theorem uCKY (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F620 z:=by
 have h:=pay ⟨100000000,91193559,-86256564,35783859,35699559,-29036804,-7505870,1549426,21608069,0,0,-2412483,-33136928,10661545,1817193,0,1750734⟩ ⟨by decide,by decide,by decide,uDDE⟩
 change 42617527757056+((-43216138)*z.cr+(229546294*z.db+(351970982*z.dt+(142966836*z.du+((-3501468)*z.sr+((-35783859)*z.x10+((-15011740)*z.x14+((-13325510)*z.x15+((-71399118)*z.x17+(29981253*z.x18+((-74729351)*z.x19+(3098852*z.x27+((-200000000)*z.x4+((-182387118)*z.x5+(172513128*z.x6+((-3098852)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKZ (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F621 z:=by
 have h:=pay ⟨79093719,70559115,-82484051,20125319,46883760,-67005235,-13888995,0,3981901,100000000,1563155,-16493538,-26893871,0,2810331,0,557214⟩ (1262421) (770099) ⟨by decide,by decide,by decide,uDFR⟩
 change 42764114360000+((-1540198)*z.JB+((-3126310)*z.back+((-3126310)*z.boost+((-7963802)*z.cr+(202046786*z.db+(399999998*z.dt+(134018158*z.du+((-200000000)*z.joint+((-2524842)*z.mix+((-1114428)*z.sr+((-20125319)*z.x10+((-27777990)*z.x14+(40242950*z.x15+((-93767520)*z.x17+(40782866*z.x18+((-215036286)*z.x19+((-158187438)*z.x4+((-141118230)*z.x5+(164968102*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfs (z:Site74) (pay:∀ (d:Line53),ub6 .even 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F622 z:=by
 have h:=pay ⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDE6⟩⟩
 change 42970000654336+((-4188402)*z.back+((-28850904)*z.cr+(273526290*z.db+(282102930*z.dt+(138564322*z.du+(200000000*z.joint+((-25758401)*z.x10+((-83445166)*z.x14+(50030408*z.x15+((-87047520)*z.x17+(40979386*z.x18+((-228087722)*z.x19+(3066230*z.x27+((-200000000)*z.x4+((-1486394)*z.x5+(200000000*z.x6+((-3066230)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKa (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix) (ha:z.x20=z.x8-z.x27):F623 z:=by
 have h:=pay ⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩ (798146) ⟨by decide,by decide,by decide,uBDN⟩
 change 43313861641728+((-17195780)*z.cr+(239722066*z.db+((-82289586)*z.dt+(139358120*z.du+((-1596292)*z.mix+((-478366)*z.sr+((-37788357)*z.x10+((-24787232)*z.x14+((-14194586)*z.x15+((-63781406)*z.x17+(34869990*z.x18+((-70262224)*z.x19+((-363948)*z.x20+((-200000000)*z.x4+((-179080186)*z.x5+(200000000*z.x6+((-2470460)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw4 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F624 z:=by
 have h:=pay ⟨100000000,89540093,-100000000,37788357,31890703,-24793410,-12393616,181974,8597890,0,0,100000000,-28913616,6437242,2798128,1235230,239183⟩ (798146) ⟨by decide,by decide,by decide,uBDN⟩
 change 43313861641728+((-17195780)*z.cr+(239722066*z.db+((-82289586)*z.dt+(139358120*z.du+((-1596292)*z.mix+((-478366)*z.sr+((-37788357)*z.x10+((-24787232)*z.x14+((-14194586)*z.x15+((-63781406)*z.x17+(34869990*z.x18+((-70262224)*z.x19+(363948*z.x27+((-200000000)*z.x4+((-179080186)*z.x5+(200000000*z.x6+((-363948)*z.x8+((-2470460)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw5 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F625 z:=by
 have h:=pay ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,uBYa⟩
 change 43537711236608+((-41811146)*z.cr+(228944520*z.db+((-19658712184)*z.dt+(142558084*z.du+((-255316128)*z.joint+((-3344884)*z.sr+((-35639446)*z.x10+((-15107544)*z.x14+(71277690*z.x15+((-71279192)*z.x17+(31485855*z.x18+((-245320427)*z.x19+(28294050*z.x27+((-86386934)*z.x4+((-188794666)*z.x5+(285113764*z.x6+((-28294050)*z.x8)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw6 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F626 z:=by
 have h:=pay ⟨100000000,100000000,-74782469,28784806,41028117,-4566343,-6371817,735362,12041679,-36581653,1852668,12130431,-35497400,7628398,3472375,840054,426395⟩ (1136320) ⟨by decide,by decide,by decide,uDFJ⟩
 change 43903167200992+((-3705336)*z.back+((-24083358)*z.cr+(209939092*z.db+(300042568*z.dt+(139625846*z.du+(73163306*z.joint+((-2272640)*z.mix+((-852790)*z.sr+((-28784806)*z.x10+((-12743634)*z.x14+((-72923548)*z.x15+((-82056234)*z.x17+(34240819*z.x18+(29550043*z.x19+(1470724*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(149564938*z.x6+((-1470724)*z.x8+((-1680108)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKb (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F627 z:=by
 have h:=pay ⟨80481694,72899346,-100000000,17008763,52353909,-69356381,-19931380,0,7596714,100000000,1621126,-16204973,-22632384,0,952537,584330,1899728⟩ (0) (0) ⟨by decide,by decide,by decide,uDCm⟩
 change 44631402362432+((-3242252)*z.back+((-3242252)*z.boost+((-15193428)*z.cr+(212605630*z.db+(407115638*z.dt+(138725344*z.du+((-200000000)*z.joint+((-3799456)*z.sr+((-17008763)*z.x10+((-39862760)*z.x14+(34004944*z.x15+((-104707818)*z.x17+(42563764*z.x18+((-215281470)*z.x19+((-160963388)*z.x4+((-145798692)*z.x5+(200000000*z.x6+((-1168660)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKc (z:Site74) (pay:∀ (d:Line53),ub6 .a 2048 d -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F628 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,40637815,37010600,-77522411,-11010344,46748943,19913514,0,0,-93245876,-32478809,11062013,1937861,135329,1746616⟩ ⟨by decide,by decide,by decide,uDE3⟩
 change 45609619574784+((-39827028)*z.cr+(258593148*z.db+(735577676*z.dt+(155296830*z.du+((-3493232)*z.sr+((-40637815)*z.x10+((-22020688)*z.x14+(81023622*z.x15+((-74021200)*z.x17+(32427140*z.x18+((-268495584)*z.x19+(93497886*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-93497886)*z.x8+((-270658)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAft (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F629 z:=by
 have h:=pay ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,uDd6⟩
 change 45611751943360+((-5398380)*z.cr+(286316438*z.db+((-265677886)*z.dt+(155160138*z.du+((-100)*z.joint+((-4285250)*z.sr+((-40168130)*z.x10+((-50820040)*z.x14+((-37972160)*z.x15+((-74823878)*z.x17+(43498681*z.x18+((-42378239)*z.x19+((-200000720)*z.x4+((-700)*z.x5+(187587076*z.x6+((-330186)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw7 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F630 z:=by
 have h:=pay ⟨100000000,100000000,-87284435,20540448,51583919,-34908307,-22473345,0,6852195,0,1312203,13937816,-21078494,0,1766442,0,1578877⟩ (0) ⟨by decide,by decide,by decide,uDDv⟩
 change 45667469657408+((-2624406)*z.back+((-13704390)*z.cr+(230276320*z.db+(290967352*z.dt+(144248734*z.du+((-3157754)*z.sr+((-20540448)*z.x10+((-44946690)*z.x14+((-33351224)*z.x15+((-103167838)*z.x17+(43551839*z.x18+((-80017229)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(174568870*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfu (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F631 z:=by
 have h:=pay ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,uDdz⟩
 change 45732090317312+((-40355984)*z.cr+(258599896*z.db+((-237961344)*z.dt+(155160138*z.du+((-101835748)*z.joint+((-3232480)*z.sr+((-42022439)*z.x10+((-19394880)*z.x14+(84043678*z.x15+((-71115260)*z.x17+(33915932*z.x18+((-273118548)*z.x19+((-200000720)*z.x4+((-700)*z.x5+(187587076*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw8 (z:Site74) (pay:∀ (d:Line53),ub6 .a 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F632 z:=by
 have h:=pay ⟨100000000,98099355,-45099348,19578967,51039916,-70543125,2380297,0,20955834,91672760,2671011,4800243,-46174641,10969506,3546329,1900645,1790372⟩ ⟨by decide,by decide,by decide,uDFG⟩
 change 45921925019200+((-5342022)*z.back+((-41911668)*z.cr+(175635106*z.db+(370114986*z.dt+(141237766*z.du+((-183345520)*z.joint+((-3580744)*z.sr+((-19578967)*z.x10+(4760594*z.x14+(39006418*z.x15+((-102079832)*z.x17+(32824838*z.x18+((-212917506)*z.x19+((-200000000)*z.x4+((-196198710)*z.x5+(90198696*z.x6+((-3801290)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfv (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F633 z:=by
 have h:=pay ⟨88954212,73964483,-89589506,18429767,54197995,-64746217,-18932102,0,6192422,100000000,1749749,2533170,-25031362,27582,1153703,1019579,2897565⟩ ⟨by decide,by decide,by decide,uDFi⟩
 change 46099180901248+((-3499498)*z.back+((-12384844)*z.cr+(219979262*z.db+(350910154*z.dt+(145255524*z.du+((-200000000)*z.joint+((-5795130)*z.sr+((-18429767)*z.x10+((-37864204)*z.x14+(21096444*z.x15+((-108395990)*z.x17+(43935882*z.x18+((-194524760)*z.x19+((-177908424)*z.x4+((-147928966)*z.x5+(179179012*z.x6+((-2039158)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAw9 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F634 z:=by
 have h:=pay ⟨100000000,100000000,6850737,34206194,41801720,-76001975,-6282206,0,100000000,100000000,609550,2438201,-38081340,9214523,2381408,676752,403511⟩ (1529815) ⟨by decide,by decide,by decide,uDDR⟩
 change 46519768891392+((-1219100)*z.back+((-200000000)*z.cr+(232992628*z.db+(365317880*z.dt+(152015828*z.du+((-200000000)*z.joint+((-3059630)*z.mix+((-807022)*z.sr+((-34206194)*z.x10+((-12564412)*z.x14+(68400510*z.x15+((-83603440)*z.x17+(35149023*z.x18+((-255553483)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+((-13701474)*z.x6+((-1353504)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKd (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),uiA .psi 16 d C E -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F635 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,43166409,33643661,8432186,-16834593,-2003,2609114,-79152525,0,100000000,-27805211,1348032,3940391,1301874,941923⟩ (67790) (10627728) ⟨by decide,by decide,by decide,uDDL⟩
 change 46808353211616+((-5218228)*z.cr+(273622144*z.db+((-59141584)*z.dt+(153620140*z.du+(158305050*z.joint+((-135580)*z.mix+((-1883846)*z.sr+((-43166409)*z.x10+((-33669186)*z.x14+((-84151694)*z.x15+((-67287322)*z.x17+(43291772*z.x18+(57724294*z.x19+(4006*z.x20+((-21255456)*z.x23+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-2603748)*z.xr)))))))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (153620140:ℚ)*hz
theorem uAxA (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F636 z:=by
 have h:=pay ⟨100000000,100000000,-86602616,26636806,47500893,-25862287,-21264025,-639564,6016421,-14,1426157,14210278,-23389106,9453694,2478264,0,2369492⟩ ⟨by decide,by decide,by decide,uDFP⟩
 change 46822280795904+((-2852314)*z.back+((-12032842)*z.cr+(244077060*z.db+(289625164*z.dt+(146996270*z.du+(28*z.joint+((-4738984)*z.sr+((-26636806)*z.x10+((-42528050)*z.x14+((-43277212)*z.x15+((-95001786)*z.x17+(35199437*z.x18+((-43646799)*z.x19+((-1279128)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(173205232*z.x6+(1279128*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxB (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F637 z:=by
 have h:=pay ⟨100000000,91261270,-93218092,13954377,59987183,-73888950,-15004896,0,4964278,100000000,2278173,8988877,-29991160,9807940,1870579,1171851,3218159⟩ ⟨by decide,by decide,by decide,uDC0⟩
 change 47182263284480+((-4556346)*z.back+((-9928556)*z.cr+(205801666*z.db+(349775306*z.dt+(147883120*z.du+((-200000000)*z.joint+((-6436318)*z.sr+((-13954377)*z.x10+((-30009792)*z.x14+(27803534*z.x15+((-119974366)*z.x17+(35188116*z.x18+((-210769550)*z.x19+((-200000000)*z.x4+((-182522540)*z.x5+(186436184*z.x6+((-2343702)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxC (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F638 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,31855513,43604762,-72128992,-45081341,0,14731237,70589392,1372005,100000000,63021,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uDDq⟩⟩
 change 47205129912320+((-2744010)*z.back+((-29462474)*z.cr+(304794258*z.db+((-101112058)*z.dt+(150920550*z.du+((-141178784)*z.joint+((-31855513)*z.x10+((-90162682)*z.x14+(57048460*z.x15+((-87209524)*z.x17+(45018320*z.x18+((-246324764)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6)))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxD (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F639 z:=by
 have h:=pay ⟨100000000,98730777,-92693139,24717120,51839141,-1897401,-20055277,-1082122,4634294,-26169628,1670779,13251502,-25861656,105816,3262737,18835,9330⟩ (2177020) ⟨by decide,by decide,by decide,uDDn⟩
 change 48147498344992+((-3341558)*z.back+((-9268588)*z.cr+(242657316*z.db+(312458276*z.dt+(150948278*z.du+(52339256*z.joint+((-4354040)*z.mix+((-18660)*z.sr+((-24717120)*z.x10+((-40110554)*z.x14+((-99883480)*z.x15+((-103678282)*z.x17+(45811117*z.x18+(50277561*z.x19+((-2164244)*z.x27+((-200000000)*z.x4+((-197461554)*z.x5+(185386278*z.x6+(2164244*z.x8+((-37670)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uATq (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F640 z:=by
 have h:=pay ⟨100000000,36321,-100000000,39222822,43421807,-24249544,-24515989,0,1206950,0,0,100000000,-21407886,0,2558809,0,1277727⟩ (0) ⟨by decide,by decide,by decide,uDE8⟩
 change 48154836915776+((-2413900)*z.cr+(292766880*z.db+((-31609848)*z.dt+(165289258*z.du+((-2555454)*z.sr+((-39222822)*z.x10+((-49031978)*z.x14+((-38344526)*z.x15+((-86843614)*z.x17+(45923875*z.x18+((-56078437)*z.x19+((-200000000)*z.x4+((-72642)*z.x5+(200000000*z.x6))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F641 z:=by
 have h:=pay ⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩ (0) ⟨by decide,by decide,by decide,uDFe⟩
 change 48702233193856+((-3698770)*z.back+((-16871782)*z.cr+(232623500*z.db+(370834576*z.dt+(153526398*z.du+((-200000000)*z.joint+((-3580484)*z.sr+((-16082723)*z.x10+((-46931656)*z.x14+(32064280*z.x15+((-121360952)*z.x17+(46446052*z.x18+((-231935564)*z.x19+((-187975824)*z.x4+((-156351572)*z.x5+(189381488*z.x6+((-4360200)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKe (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F642 z:=by
 have h:=pay ⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩ (1195931) (771938) ⟨by decide,by decide,by decide,uDFS⟩
 change 48857166092416+((-1543876)*z.JB+((-3770462)*z.back+((-3770462)*z.boost+((-2488932)*z.cr+(236866884*z.db+(501478768*z.dt+(162537978*z.du+((-2391862)*z.mix+((-1896220)*z.sr+((-22684834)*z.x10+((-28959238)*z.x14+(45362002*z.x15+((-117168310)*z.x17+(46593621*z.x18+((-254485935)*z.x19+((-181100648)*z.x4+((-172104044)*z.x5+(200000000*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F643 z:=by
 have h:=pay ⟨100000000,79363769,-100000000,39840806,47594460,-87163031,-31728675,0,4671345,-124296,251429,230808,-15190473,56955,195029,5025361,0⟩ (0) ⟨by decide,by decide,by decide,uDD0⟩
 change 49198298774176+((-502858)*z.back+((-9342690)*z.cr+(318009494*z.db+(380549402*z.dt+(174870532*z.du+(248592*z.joint+((-39840806)*z.x10+((-63457350)*z.x14+(79137142*z.x15+((-95188920)*z.x17+(46862193*z.x18+((-300325397)*z.x19+((-200000000)*z.x4+((-158727538)*z.x5+(200000000*z.x6+((-10050722)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKf (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F644 z:=by
 have h:=pay ⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩ (0) (974948) ⟨by decide,by decide,by decide,uDCl⟩
 change 49414349361152+((-1949896)*z.JB+((-3640958)*z.back+((-3640958)*z.boost+((-7198130)*z.cr+(222419612*z.db+(476060408*z.dt+(156393378*z.du+((-200000000)*z.joint+((-3706500)*z.sr+((-18321558)*z.x10+((-29383118)*z.x14+(36635212*z.x15+((-119750262)*z.x17+(47124833*z.x18+((-240145519)*z.x19+((-178805084)*z.x4+((-165007254)*z.x5+(192489230*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKg (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .skip 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F645 z:=by
 have h:=pay ⟨100000000,96190011,-100000000,24683563,57356833,-81909713,-23203444,-30374,4708885,-7205231,1703873,-15493777,-23974506,0,164049,1427059,2050072⟩ (0) (450596) ⟨by decide,by decide,by decide,uDCn⟩
 change 49469676598336+((-901192)*z.JB+((-3407746)*z.back+((-3407746)*z.boost+((-9417770)*z.cr+(259854806*z.db+(458321974*z.dt+(164020044*z.du+(14410462*z.joint+((-4100144)*z.sr+((-24683563)*z.x10+((-46406888)*z.x14+(49105760*z.x15+((-114713666)*z.x17+(47177950*z.x18+((-260103136)*z.x19+((-60748)*z.x27+((-200000000)*z.x4+((-192380022)*z.x5+(200000000*z.x6+(60748*z.x8+((-2854118)*z.xr)))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKh (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F646 z:=by
 have h:=pay ⟨100000000,100000000,-96644915,24091670,54846074,-59381537,-24007992,0,7511905,87305614,1435232,100000000,-23188017,0,475119,1981405,2594120⟩ ⟨by decide,by decide,by decide,uDFh⟩
 change 49488663148416+((-2870464)*z.back+((-15023810)*z.cr+(254074812*z.db+((-22572860)*z.dt+(157875488*z.du+((-174611228)*z.joint+((-5188240)*z.sr+((-24091670)*z.x10+((-48015984)*z.x14+(9070926*z.x15+((-109692148)*z.x17+(47196009*z.x18+((-175030009)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(193289830*z.x6+((-3962810)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKi (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F647 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,44093359,38759206,-58519236,-14451793,8586676,16119957,100000000,0,-16964145,-32788107,9300712,2206456,1282871,1445515⟩ ⟨by decide,by decide,by decide,uDFk⟩
 change 49534907808768+((-32239914)*z.cr+(282795434*z.db+(447881666*z.dt+(165705130*z.du+((-200000000)*z.joint+((-2891030)*z.sr+((-44093359)*z.x10+((-28903586)*z.x14+(39520060*z.x15+((-77518412)*z.x17+(37939188*z.x18+((-194497720)*z.x19+(17173352*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-17173352)*z.x8+((-2565742)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKj (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F648 z:=by
 have h:=pay ⟨96520867,79990604,-100000000,20254855,60692478,-80938562,-14371344,0,1983333,0,1961834,-23138638,-32919187,0,3133583,0,174468⟩ (2515895) (949555) ⟨by decide,by decide,by decide,uDCj⟩
 change 49588116932480+((-1899110)*z.JB+((-3923668)*z.back+((-3923668)*z.boost+((-3966666)*z.cr+(231147064*z.db+(508986152*z.dt+(161894666*z.du+((-5031790)*z.mix+((-348936)*z.sr+((-20254855)*z.x10+((-28742688)*z.x14+(40492168*z.x15+((-121384956)*z.x17+(47290531*z.x18+((-249659823)*z.x19+((-193041734)*z.x4+((-159981208)*z.x5+(200000000*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxF (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d -> 0≤d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F649 z:=by
 have h:=pay ⟨100000000,100000000,-97117569,27517431,51581859,-28126330,-23580264,-454040,6619328,-10,1548201,11358436,-23842682,7809102,2199803,0,2630251⟩ ⟨by decide,by decide,by decide,uDFc⟩
 change 49726633418592+((-3096402)*z.back+((-13238656)*z.cr+(260393970*z.db+(325150446*z.dt+(157290500*z.du+(20*z.joint+((-5260502)*z.sr+((-27517431)*z.x10+((-47160528)*z.x14+((-46911058)*z.x15+((-103163718)*z.x17+(39613844*z.x18+((-48955446)*z.x19+((-908080)*z.x27+((-200000000)*z.x4+((-200000000)*z.x5+(194235138*z.x6+(908080*z.x8))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfx (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F650 z:=by
 have h:=pay ⟨98390600,9398961,-100000000,-2466063,78692710,-76189888,-12872973,0,100000000,-100000000,3329032,5048770,-34585941,100000000,1850411,1931526,2413395⟩ (0) ⟨by decide,by decide,by decide,uDEI⟩
 change 49766173027328+((-6658064)*z.back+((-200000000)*z.cr+(173267114*z.db+(416350982*z.dt+(152453294*z.du+(200000000*z.joint+((-4826790)*z.sr+(2466063*z.x10+((-25745946)*z.x14+((-5005644)*z.x15+((-157385420)*z.x17+((-52541086)*z.x18+((-94833046)*z.x19+((-196781200)*z.x4+((-18797922)*z.x5+(200000000*z.x6+((-3863052)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKk (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E -> 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F651 z:=by
 have h:=pay ⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩ (1610211) (975989) ⟨by decide,by decide,by decide,uDCh⟩
 change 49857704505472+((-1951978)*z.JB+((-3774576)*z.back+((-3774576)*z.boost+((-4153402)*z.cr+(231621384*z.db+(491272356*z.dt+(162548638*z.du+((-3220422)*z.mix+((-1596198)*z.sr+((-20074279)*z.x10+((-28924188)*z.x14+(40143070*z.x15+((-122400080)*z.x17+(47547635*z.x18+((-250233855)*z.x19+((-194170020)*z.x4+((-171943564)*z.x5+(200000000*z.x6))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKl (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F652 z:=by
 have h:=pay ⟨100000000,100000000,-99061122,20887467,59545996,-80432067,-15794174,0,2403230,99059726,1469008,100000000,-31988729,681,3102974,0,1648761⟩ (790712) ⟨by decide,by decide,by decide,uDD7⟩
 change 50104799657472+((-2938016)*z.back+((-4806460)*z.cr+(234230208*z.db+(9237496*z.dt+(160866926*z.du+((-198119452)*z.joint+((-1581424)*z.mix+((-3297522)*z.sr+((-20887467)*z.x10+((-31588348)*z.x14+(41772142*z.x15+((-119091992)*z.x17+(47782222*z.x18+((-250418498)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(198122244*z.x6)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxG (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F653 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,30045186,51701168,-81718148,0,0,28501581,-100000000,1238667,100000000,-48052305,100000000,2814207,702877,2331188⟩ ⟨by decide,by decide,by decide,uDEf⟩
 change 50392257263616+((-2477334)*z.back+((-57003162)*z.cr+(223583080*z.db+(30387752*z.dt+(163492708*z.du+(200000000*z.joint+((-4662376)*z.sr+((-30045186)*z.x10+(60033960*z.x15+((-103402336)*z.x17+((-51947695)*z.x18+((-171522561)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-1405754)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKm (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F654 z:=by
 have h:=pay ⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩ (2562020) (726) ⟨by decide,by decide,by decide,uDD5⟩
 change 50577483446272+((-1452)*z.JB+((-3802778)*z.back+((-3802778)*z.boost+((-3020558)*z.cr+(230034102*z.db+(479467342*z.dt+(162436678*z.du+((-5124040)*z.mix+((-1515514)*z.sr+((-21492168)*z.x10+((-24613088)*z.x14+(42980174*z.x15+((-119452342)*z.x17+(40007239*z.x18+((-245419929)*z.x19+((-192474942)*z.x4+((-170427546)*z.x5+(200000000*z.x6+((-26534)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxH (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0≤d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F655 z:=by
 have h:=pay ⟨100000000,82352644,-100000000,16885776,64160320,-81030031,-13596330,0,48057323,0,1956480,2934672,-34689281,100000000,3489613,127764,0⟩ (3399083) ⟨by decide,by decide,by decide,uDE1⟩
 change 50645426294784+((-3912960)*z.back+((-96114646)*z.cr+(223056404*z.db+(413573676*z.dt+(162092192*z.du+((-6798166)*z.mix+((-16885776)*z.x10+((-27192660)*z.x14+(33739422*z.x15+((-128320640)*z.x17+((-51714389)*z.x18+((-144085095)*z.x19+((-200000000)*z.x4+((-164705288)*z.x5+(200000000*z.x6+((-255528)*z.xr))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfy (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F656 z:=by
 have h:=pay ⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩ ⟨by decide,by decide,by decide,uDEq⟩
 change 50689560314880+((-4476548)*z.back+((-92583502)*z.cr+(229924000*z.db+(396185088*z.dt+(159882918*z.du+(780*z.joint+((-6041606)*z.sr+((-17036912)*z.x10+((-35967258)*z.x14+(34006432*z.x15+((-125809094)*z.x17+((-51659899)*z.x18+((-142162059)*z.x19+((-185646320)*z.x4+((-134519452)*z.x5+(200000000*z.x6+((-4857062)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxI (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0≤d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F657 z:=by
 have h:=pay ⟨91206877,79870385,-100000000,28405858,52456001,-80822353,-2051525,0,14280111,100000000,2002763,2968897,-46377856,8178614,3519529,3618501,170256⟩ (1347215) ⟨by decide,by decide,by decide,uDD2⟩
 change 50785490609152+((-4005526)*z.back+((-28560222)*z.cr+(222638484*z.db+(412380800*z.dt+(161723718*z.du+((-200000000)*z.joint+((-2694430)*z.mix+((-340512)*z.sr+((-28405858)*z.x10+((-4103050)*z.x14+(56732704*z.x15+((-104912002)*z.x17+(40250767*z.x18+((-258628177)*z.x19+((-182413754)*z.x4+((-159740770)*z.x5+(200000000*z.x6+((-7237002)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAfz (z:Site74) (pay:∀ (d:Line53),ub6 .p 256 d -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F658 z:=by
 have h:=pay ⟨93674416,68728609,-100000000,17419649,62630161,-38402416,-18423255,0,6006348,-343,2210903,3280486,-30014411,15047714,1225904,2220077,3076061⟩ ⟨by decide,by decide,by decide,uDDi⟩
 change 50791201726464+((-4421806)*z.back+((-12012696)*z.cr+(231785428*z.db+(395491108*z.dt+(160099620*z.du+(686*z.joint+((-6152122)*z.sr+((-17419649)*z.x10+((-36846510)*z.x14+((-48455490)*z.x15+((-125260322)*z.x17+(33389952*z.x18+((-61739294)*z.x19+((-187348832)*z.x4+((-137457218)*z.x5+(200000000*z.x6+((-4440154)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxJ (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F659 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-94294816)*z.dt+(166959450*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+((-1583910)*z.x27+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6+(1583910*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKn (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d -> 0≤d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27) (hz:2*z.dt+z.du=0):F660 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 change 50819245277184+((-25410558)*z.cr+(365300436*z.db+((-91126996)*z.dt+(168543360*z.du+((-187642608)*z.joint+((-49894753)*z.x10+((-96967570)*z.x14+(16651804*z.x15+((-68753854)*z.x17+(48465009*z.x18+((-150522471)*z.x19+(1583910*z.x20+((-200000000)*z.x4+((-66306410)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 rw[hz] at h
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h + (168543360:ℚ)*hz
theorem uAxK (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F661 z:=by
 have h:=pay ⟨88934857,80049824,-100000000,14536047,66336103,-80872091,-13041863,0,29105635,0,1999272,2985270,-35424171,100000000,3447238,17,1456551⟩ (1421125) ⟨by decide,by decide,by decide,uDEW⟩
 change 50827380011008+((-3998544)*z.back+((-58211270)*z.cr+(216900120*z.db+(418136000*z.dt+(161744300*z.du+((-2842250)*z.mix+((-2913102)*z.sr+((-14536047)*z.x10+((-26083726)*z.x14+(29071976*z.x15+((-132672206)*z.x17+((-51533966)*z.x18+((-139282192)*z.x19+((-177869714)*z.x4+((-160099648)*z.x5+(200000000*z.x6+((-34)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAf0 (z:Site74) (pay:∀ (d:Line53),ub6 .a 1024 d -> 0≤d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F662 z:=by
 have h:=pay ⟨100000000,53730658,-100000000,12511696,66925658,-79348259,12422601,0,38541268,-35757805,2757805,4078690,-60962560,100000000,3521890,54652,3199667⟩ ⟨by decide,by decide,by decide,uDEh⟩
 change 50905048879104+((-5515610)*z.back+((-77082536)*z.cr+(159052898*z.db+(460131174*z.dt+(158874708*z.du+(71515610*z.joint+((-6399334)*z.sr+((-12511696)*z.x10+(24845202*z.x14+(24845202*z.x15+((-133851316)*z.x17+((-51460041)*z.x18+((-132081679)*z.x19+((-200000000)*z.x4+((-107461316)*z.x5+(200000000*z.x6+((-109304)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKo (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F663 z:=by
 have h:=pay ⟨99599660,84814770,-100000000,24014053,57181462,-81184793,-13183858,0,2184775,99989279,1909150,-13462547,-35374244,9264939,3478973,1212551,209192⟩ (2668388) (12064) ⟨by decide,by decide,by decide,uDD6⟩
 change 50917750979840+((-24128)*z.JB+((-3818300)*z.back+((-3818300)*z.boost+((-4369550)*z.cr+(236786852*z.db+(466627456*z.dt+(162391030*z.du+((-199978558)*z.joint+((-5336776)*z.mix+((-418384)*z.sr+((-24014053)*z.x10+((-26367716)*z.x14+(48006662*z.x15+((-114362924)*z.x17+(39293163*z.x18+((-249669411)*z.x19+((-199199320)*z.x4+((-169629540)*z.x5+(200000000*z.x6+((-2425102)*z.xr))))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxL (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F664 z:=by
 have h:=pay ⟨100000000,100000000,-100000000,28172611,53505503,-45212920,304995,0,23958896,0,1485057,100000000,-48866377,12811912,3162187,151809,562717⟩ (2087933) ⟨by decide,by decide,by decide,uDDP⟩
 change 50921918731776+((-2970114)*z.back+((-47917792)*z.cr+(219091460*z.db+(34333452*z.dt+(163356228*z.du+((-4175866)*z.mix+((-1125434)*z.sr+((-28172611)*z.x10+(609990*z.x14+((-16585166)*z.x15+((-107011006)*z.x17+(35749470*z.x18+((-109590144)*z.x19+((-200000000)*z.x4+((-200000000)*z.x5+(200000000*z.x6+((-303618)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKp (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F665 z:=by
 have h:=pay ⟨95622417,84315658,-100000000,19416398,61747117,-81154035,-13874250,0,2990407,99990520,1918632,-10173546,-34729399,0,3429239,0,482133⟩ (2022163) (1145732) ⟨by decide,by decide,by decide,uDEH⟩
 change 50965497739008+((-2291464)*z.JB+((-3837264)*z.back+((-3837264)*z.boost+((-5980814)*z.cr+(228908326*z.db+(461093978*z.dt+(162327030*z.du+((-199981040)*z.joint+((-4044326)*z.mix+((-964266)*z.sr+((-19416398)*z.x10+((-27748500)*z.x14+(38813836*z.x15+((-123494234)*z.x17+(48603649*z.x18+((-249725555)*z.x19+((-191244834)*z.x4+((-168631316)*z.x5+(200000000*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxM (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0≤d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F666 z:=by
 have h:=pay ⟨100000000,68924919,-100000000,20773763,59599984,-49510330,4618404,0,24847140,0,2265669,3457257,-53300919,13493999,3549753,811120,537975⟩ (2183737) ⟨by decide,by decide,by decide,uDDQ⟩
 change 51049134322176+((-4531338)*z.back+((-49694280)*z.cr+(193058212*z.db+(436102736*z.dt+(160747494*z.du+((-4367474)*z.mix+((-1075950)*z.sr+((-20773763)*z.x10+(9236808*z.x14+((-20179308)*z.x15+((-119199968)*z.x17+(35188516*z.x18+((-114029868)*z.x19+((-200000000)*z.x4+((-137849838)*z.x5+(200000000*z.x6+((-1622240)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKq (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F667 z:=by
 have h:=pay ⟨100000000,79478420,-100000000,24675270,56209641,-35765325,-270422,0,14412435,0,2012600,31052107,-48445584,18310891,6368293,1673296,511507⟩ (408507) (0) ⟨by decide,by decide,by decide,uDFT⟩
 change 51082842278208+((-4025200)*z.back+((-4025200)*z.boost+((-28824870)*z.cr+(211661206*z.db+(311209654*z.dt+(161769822*z.du+((-817014)*z.mix+((-1023014)*z.sr+((-24675270)*z.x10+((-540844)*z.x14+((-40888632)*z.x15+((-112419282)*z.x17+(30405115*z.x18+((-61047133)*z.x19+((-200000000)*z.x4+((-158956840)*z.x5+(200000000*z.x6+((-3346592)*z.xr))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKr (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F668 z:=by
 have h:=pay ⟨100000000,79559802,-100000000,22164011,58725257,-34315948,-1524997,0,16098866,0,2010998,30804857,-47191154,18707223,6006468,4095662,127083⟩ (0) (0) ⟨by decide,by decide,by decide,uDEB⟩
 change 51084124406784+((-4021996)*z.back+((-4021996)*z.boost+((-32197732)*z.cr+(209156552*z.db+(314738164*z.dt+(161778536*z.du+((-254166)*z.sr+((-22164011)*z.x10+((-3049994)*z.x14+((-48818618)*z.x15+((-117450514)*z.x17+(30008928*z.x18+((-49822206)*z.x19+((-200000000)*z.x4+((-159119604)*z.x5+(200000000*z.x6+((-8191324)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKs (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F669 z:=by
 have h:=pay ⟨100000000,84553703,-100000000,26986859,54192963,-30622611,-5261576,0,12352561,0,1914179,-9489872,-43505221,10548622,5214489,3067352,438465⟩ (0) (0) ⟨by decide,by decide,by decide,uDCr⟩
 change 51136026658368+((-3828358)*z.back+((-3828358)*z.boost+((-24705122)*z.cr+(226856514*z.db+(460541550*z.dt+(162359644*z.du+((-876930)*z.sr+((-26986859)*z.x10+((-10523152)*z.x14+((-47140704)*z.x15+((-108385926)*z.x17+(38218175*z.x18+((-52322693)*z.x19+((-200000000)*z.x4+((-169107406)*z.x5+(200000000*z.x6+((-6134704)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKt (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 32 d C E -> 0≤d.total 32 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F670 z:=by
 have h:=pay ⟨96064650,85561001,-100000000,25025867,56213915,-81219244,-15948623,0,3282438,91422519,1894739,-20081300,-32861697,0,3324608,16431,1094257⟩ (1641752) (0) ⟨by decide,by decide,by decide,uDFL⟩
 change 51181542879232+((-3789478)*z.back+((-3789478)*z.boost+((-6564876)*z.cr+(244428544*z.db+(485814912*z.dt+(162479564*z.du+((-182845038)*z.joint+((-3283504)*z.mix+((-2188514)*z.sr+((-25025867)*z.x10+((-31897246)*z.x14+(50010658*z.x15+((-112427830)*z.x17+(48810320*z.x18+((-261259466)*z.x19+((-192129300)*z.x4+((-171122002)*z.x5+(200000000*z.x6+((-32862)*z.xr)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKu (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr) (ha:z.x20=z.x8-z.x27):F671 z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+((-3930380)*z.x20+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6)))))))))))))))<=0
 rw[ha]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKv (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d -> 0≤d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):F672 z:=by
 have h:=pay ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBDV⟩⟩
 change 51412896579584+((-27532258)*z.cr+(368658932*z.db+((-93845716)*z.dt+(168703304*z.du+(35962772*z.joint+((-50924470)*z.x10+((-98106688)*z.x14+((-266854364)*z.x15+((-66854364)*z.x17+(49031159*z.x18+(417823205*z.x19+(3930380*z.x27+((-200000000)*z.x4+((-54732632)*z.x5+(200000000*z.x6+((-3930380)*z.x8))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uCKw (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E -> 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F673 z:=by
 have h:=pay ⟨85737078,82376745,-100000000,16990421,64461035,-61030510,-13612817,0,100000000,100000000,2013109,-23740535,-35438766,0,3360333,0,1897772⟩ (48991) (1192062) ⟨by decide,by decide,by decide,uDED⟩
 change 51435172941056+((-2384124)*z.JB+((-4026218)*z.back+((-4026218)*z.boost+((-200000000)*z.cr+(224109388*z.db+(522464400*z.dt+(162902912*z.du+((-200000000)*z.joint+((-97982)*z.mix+((-3795544)*z.sr+((-16990421)*z.x10+((-27225634)*z.x14+((-6861050)*z.x15+((-128922070)*z.x17+(49051583*z.x18+((-164251553)*z.x19+((-171474156)*z.x4+((-164753490)*z.x5+(200000000*z.x6)))))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAxN (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0≤d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):F674 z:=by
 have h:=pay ⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩ (0) ⟨by decide,by decide,by decide,uDC4⟩
 change 51472975364096+((-4544750)*z.back+((-15253980)*z.cr+(236469440*z.db+(404912444*z.dt+(163729500*z.du+(19799466*z.joint+((-3612848)*z.sr+((-13366494)*z.x10+((-46006952)*z.x14+(26629614*z.x15+((-136996512)*z.x17+(49040625*z.x18+((-239296365)*z.x19+((-200000000)*z.x4+((-182888056)*z.x5+(200000000*z.x6+((-6372314)*z.xr)))))))))))))))))<=0
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
