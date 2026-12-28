import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
private theorem LB {a b:Int} (h:a < b->False):b<=a:=Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->f0
private def a8:Int:=-1155612481
private def a7:Int:=4826947988
private def a9:Int:=2316935432
private def ab:Int:=1158467520
private def ai:Int:=2241263863
private def al:Int:=8965055452
private def am:Int:=1004246136
private def ao:Int:=6950806296
private def ap:Int:=1932061788
private def aq:Int:=1737701574
private def aj:Int:=334748712
private def ak:Int:=386155840
private def aD:Int:=3098614180
private def aF:Int:=1288065192
private def aG:Int:=3864195576
private def aw:Int:=644020596
private def aI:Int:=34754031480
private def aJ:Int:=72404219820
private def aK:Int:=14480843964
private def aA:Int:=966048894
private def aB:Int:=251061534
private def aC:Int:=289616880
private def aL:Int:=4813700483
private def aM:Int:=5021230680
private def aN:Int:=9660308940
private def aO:Int:=7809442971
private def aP:Int:=5792337600
private def aQ:Int:=3396876344
private def aS:Int:=10128843824
private def aT:Int:=19320977880
private def aR:Int:=483015447
private def aU:Int:=4758312198
private def aH:Int:=82696772
private def aV:Int:=5095314516
private def aW:Int:=2390947954
private def aX:Int:=1879380069
private def aY:Int:=3620210991
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofA3263x273
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cj:List FQ.C:=[_c [X1,Xdx,Xdy,Yv2,VZC] [4,4,4,1,4],_c [Xw,X7,Y2z,Xxg,Xo,Xrw,V_8] [7,6,8,2,3,3,12]]
private theorem Kn:FQ.YKv 6 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[_c [VSS,X3,X1,Xg,X6,Xe,X4,Xk,X2,X1r,X1z,Xm,X2i,Xj,X18] [6,7240421982,12661614587,1759626018,165393544,4482527726,3475403148,7157511017,1932097788,4702953913,966030894,aL,2311224962,502123068,579233760],_c [VSS,X3,X1,Xg,X6,Xe,Xk,X2,X1r,X1z,Xm,X2i,Xj,Xg0,Xlh] [6,7240421982,12661614587,1759626018,165393544,4482527726,7157511017,1932097788,4702953913,966030894,aL,2311224962,502123068,3475403148,579233760],_c [VSS,X3,X5w,X9,X1,X5,Xg,X6,X4,X2,X1z,Xm,Xf,X9h,X88] [4,a7,aj,5011567142,aS,4340332232,3679037146,aD,a9,aF,aw,aW,al,-1879380069,ak],_c [VSS,X3,X5w,X9,X1,X5,Xg,X6,X2,X1z,Xm,Xf,X9h,Xg0,Xlh] [4,a7,aj,5011567142,aS,4340332232,3679037146,aD,aF,aw,aW,al,-1879380069,a9,ak],_c [VSS,X3,X5w,X9,X1,X5,Xg,X6,X4,X2,X1z,Xm,Xf,V_7,Xlh] [4,a7,aj,5011567142,aS,4340332232,3679037146,aD,a9,aF,aw,aW,al,aX,ak],_c [VSS,X3,X5w,X1,X6,Xe,X4,Xk,X2,X1w,X1z,Xql,X88,Xi,Xrv] [4,a7,aj,10403294988,2824163016,274451164,a9,3359806052,aF,8141701960,aw,293271003,ak,17273869924,6344436264],_c [VSS,X3,X5w,X1,X6,X4,X8,X1z,Xql,X88,X1j,Xel,Xo,X3z,X2o] [4,a7,aj,19093899276,aD,a9,aF,aw,aX,ak,18371674580,7517520276,7358026292,6344436264,13587505376],_c [VSS,X3,X5w,X1,X6,X4,X8,X1z,X4i,Xql,X88,X1j,Xo,X3z,Xhc] [4,a7,aj,aS,aD,a9,aF,aw,al,aX,ak,-5628421424,7358026292,6344436264,6069985100],_c [VSS,X3,X5w,X1,X6,X2,X6z,X1w,X1z,X20,Xl,X4i,X2i,Xql,Xg0,Xlh] [28,33788635916,2343240984,72823064916,21690299260,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,16218548024,2703090880],_c [VSS,X3,X5w,X1,X6,X4,X2,X6z,X1w,X1z,X20,Xl,X4i,X2i,VSv,Yv3] [28,33788635916,2343240984,72823064916,21690299260,16218548024,9016456344,3660919228,22490513672,847224944,3660919228,44411053848,40264874492,42489895700,13155660483,2703090880]]
private theorem Kd:FQ.YKv 15 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[_c [Xl5,Xe5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1w,X1z,Xts,Xg0,Y2x,VW2] [1,83687178,1586104066,4120236654,3105521973,412769751,361883794,579233858,322016298,39861496,1155612481,161005149,1206736997,3182670026,96538960,aX],_c [Xl5,Xe5,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xts,Xg0,Xb3,Y2x,W_A] [60,aM,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,aI,aT,23909479540,aN,aJ,128484657792,aO,aP,81525032256],_c [Xl5,Xe5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1z,Xts,Xg0,Xmo,Xfd,VW2] [12,am,19033248792,17085690380,4909114208,330787088,al,ao,aG,14345687724,ap,aK,47436940160,1155612481,ab,27175010752],_c [Xl5,Xe5,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xts,Xg0,VVK,Xfd,W_A] [60,aM,95166243960,116886837804,36335512888,57615552716,25521075312,72000288012,aI,aT,23909479540,aN,aJ,128484657792,aO,aP,81525032256],_c [Xl5,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xts,Xh,V_9,VVi,Xvf,X18,Xfd] [12,40580267540,330787088,al,ao,3680433592,aG,18026121316,ap,aK,1228680616,6913081344,20261929408,a8,am,ab],_c [Xl5,Xe5,Xc,X1,X6,Xj,Xk,X2,Xr,X1z,Xts,V_9,VVi,X4r,V_Q,Xfd] [4,aj,2578791612,19093899276,aD,a9,13589778672,aF,18371674580,aw,a7,2304360448,3765624652,al,aX,ak],_c [Xl5,X3,X1,Xg,X6k,X6,Xj,Xk,X2,X1r,X1z,Xv,Xly,VYd,Y3t,Xi] [6,7240421982,5676641340,1829617117,ai,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,10696962654,502123068,579233760,27557511870],_c [Xl5,X3,Xc,X1,X6,Xe,Xj,X8,X1z,Xv,Xly,VYd,Y3t,X1j,Xo,X5c] [3,aY,aU,9837896731,aH,ai,aq,aA,aR,a8,5348481327,aB,aC,aL,5518519719,6793752688],_c [Xl5,X3,Xc,X5,X7,Xe,Xj,X2,X6z,X1z,Xg0,X9a,X7k,Xfl,Xvf,X18,Xfd] [84,101365907748,40716710724,145703774184,151954050292,31992886432,48655644072,27049369032,33473271356,13524432516,102221127196,92516030820,59271285088,-125989302176,22787477177,7029722952,8109272640],_c [Xl5,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X20,Xg0,X9a,Xfl,Xuo,VV1] [60,aJ,aM,27890382304,49610976148,36335512888,92796936968,4724426356,aI,aT,23909479540,aN,56080437972,67275861656,-81525032256,aO,aP],_c [Xl5,X3,Xc,X1,X5,X7,Xe,Xj,X2,X6z,X20,Xg0,X9a,Xfl,VTL,X18,Yv4] [60,aJ,27890382304,49610976148,36335512888,92796936968,4724426356,aI,aT,23909479540,aN,56080437972,67275861656,-81525032256,aO,aM,aP],_c [Xl5,X3,Xe5,Xc,X5,X0,X7,Xj,X8,X1z,Xg0,X9a,Xfl,Xgz,Xp3,Xo,VVW] [4,a7,aj,796287900,3820838876,2131201276,7997642548,a9,aF,aw,8227350844,5548128364,-7679329640,894684113,ak,7358026292,3740545816],_c [Xl5,X3,Xe5,Xc,X1,X6,Xe,Xj,X8,X1z,Xly,Xgz,Xp3,Xo,Xzj,Xi] [12,aK,am,19033248792,39351586924,330787088,al,ao,aG,ap,21393925308,a8,ab,22074078876,27175010752,19254801932],_c [Xl5,X3,Xe5,Xc,X1,X7,Xe,Xj,X8,X1z,Xg0,Xfl,Xgz,Xp3,Xo,X1j,Xr4] [20,24134739940,1673743560,31722081320,38962279268,8507025104,24000096004,11584677160,6440325960,3220102980,18693479324,-27175010752,2603147657,1930779200,36790131460,-4142011116,-27175010752],_c [Xl5,X3,Xe5,Xc,X1,X5,X7,Xe,Xj,X17,X20,Xg0,Xfl,Xgz,Xp3,X2d,Xli] [20,24134739940,1673743560,31722081320,38962279268,4142011116,8507025104,24000096004,11584677160,36790131460,3220102980,18693479324,-27175010752,2603147657,1930779200,6440325960,30395113732],_c [Xl5,X3,Xc,X1,X6,Xj,X6z,X20,Xqm,W_B,Xly,Xfe,X18,Xfd,Xi,X2d,Xdn] [60,aJ,21718420772,92960185932,46479212700,aI,68632780368,aN,19657490476,26895166356,135920330060,-28190701035,aM,aP,206942338332,67084951242,47763973362]]
private theorem K9:FQ.YKv 16 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[_c [Xl5,X3,Xc,X5,X0,X6,Xj,X6z,X1z,Xg0,Xqm,Xu,Xfe,X18,Xfd,X52,Y67] [12,aK,8904404968,57247537592,25604635564,9295842540,ao,4781895908,ap,19121449988,aS,26895166356,-5638140207,am,ab,aG,69458274000],_c [Xl5,X3,Xc,X1,X6,Xj,X6z,X1z,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,X52,Y1H] [36,43442531892,25422684112,76813906692,27887527620,20852418888,14345687724,5796185364,31677062264,80685499068,98844525004,-16914420621,3012738408,3475402560,150999383496,11592586728,25938490452],_c [Xl5,X3,Xc,X0,X6,Xj,X2,X1z,Xg0,Xqm,Xfl,Xfe,X18,Xfd,Xi,Xb,VZj] [4,a7,14167485720,aS,aD,a9,3679013146,aw,397113028,6364633092,al,-1879380069,aj,ak,18371674580,aW,14187702548],_c [Xl5,X3,X1,X6,Xj,X2,X1z,X20,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,Xkc,Xzl] [4,a7,19093899276,aD,a9,3679013146,506805014,137215582,4551135517,16233579470,-1879380069,aj,ak,18371674580,aW,4413919935,10758336199],_c [Xl5,X3,X1,X6,Xj,X2,X20,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,X34,Xzl] [36,43442531892,119679509660,27887527620,20852418888,33111118314,5796185364,24963104568,80685499068,125700355788,-16914420621,3012738408,3475402560,176706936160,21518531586,11361864940,66222236628],_c [Xl5,X3,X9,X6,Xj,X2,X20,Xh,Xqm,Xfl,Xly,Xfe,X18,Xfd,Xi,Xb,VUd] [12,aK,14248353032,9295842540,ao,11037039438,ap,11829564492,23037087440,48969245232,27184066012,-5638140207,am,ab,43285459248,7172843862,22074078876],_c [Xl5,X3,Xc,X1,X6,Xj,X8,X1z,Xfl,Xu,Xly,Xfe,X18,Xfd,X1j,Xr4,Xo] [12,aK,19033248792,33281601824,9295842540,ao,aG,ap,2895070352,24000096004,27184066012,-5638140207,am,ab,-40885360276,2895070352,22074078876],_c [Xl5,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,Xzk,Xfd] [60,aJ,aM,66587711396,137829476556,46479212700,aI,aT,437969388,23763489744,aN,28578532564,71632416888,62843414892,135920330060,28190701035,aP],_c [Xl5,X3,Xe5,Xc,X1,X6,Xj,X2,Xr,X6z,X20,Xqm,Xfl,Xu,Xly,Xfd,VVa] [60,aJ,aM,66587711396,137829476556,46479212700,aI,aT,437969388,23763489744,aN,28578532564,71632416888,62843414892,135920330060,aP,28190701035],_c [Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,W_C,VUF,VZG] [12,am,7775880730,16285035750,11288159051,1968559237,ao,aG,4781895908,ap,1949646885,9307721177,-8240676430,1307001544,-17366859056,-14480843964,ab],_c [Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,VST,VSU,VZG] [12,am,7775880730,16285035750,11288159051,1968559237,ao,aG,4781895908,ap,1949646885,9307721177,-8240676430,1307001544,-12539911068,a7,ab],_c [Xl5,Xe5,Xc,X1,X7,Xe,Xj,X2,X6z,X1z,Xqm,X9a,Xfl,Xu,VVL,VUc,VZG] [12,am,7775880730,16285035750,11288159051,1968559237,ao,aG,4781895908,ap,1949646885,9307721177,-8240676430,1307001544,2886015092,aK,ab]]
private theorem Kb:FQ.YKv 16 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[_c [Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,X18,VTf,Xp3,VSA] [15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,aO,1255307670,aV,1448084400,aV],_c [Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,X18,VTf,Xp3,Xxh] [3,aY,aU,3044144043,aH,ai,aq,1227278552,aA,aL,aR,8239024049,a8,aB,aQ,aC,aQ],_c [Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,VTg,V9g,VV1,VSA] [15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,aO,aV,1255307670,1448084400,aV],_c [Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,VTg,V9g,VV1,Xxh] [3,aY,aU,3044144043,aH,ai,aq,1227278552,aA,aL,aR,8239024049,a8,aQ,aB,aC,aQ],_c [Xl5,X3,Xc,X1,X5,X0,X7,Xe,Xj,X2,X6z,X1z,Xg0,Xv,Xye,V9g,Y2y,VSA] [15,18101054955,23791560990,29221709451,9083878222,14403888179,6380268828,18000072003,8688507870,4830244470,5977369885,2415077235,14020109493,aO,aV,1255307670,1448084400,aV],_c [Xl5,X3,Xc,X1,X6,Xe,Xj,Xk,X2,Xr,X1z,Xg0,Xv,Xye,V9g,Y2y,Xxh] [3,aY,aU,3044144043,aH,ai,aq,1227278552,aA,aL,aR,8239024049,a8,aQ,aB,aC,aQ],_c [Xl5,Xc,X1,X5,X0,X7,Xe,Xj,X1e,X2,X6z,X1z,Xts,Xv,VSB,Xw9,VU7,VSA] [3,3499861470,6599412327,810015062,2125707199,1024363620,3348324255,aq,1258450728,aA,1195473977,aR,aY,1058508303,aB,4914092016,aC,830295294],_c [Xl5,Xc,X1,X6,Xe,Xj,X2,X6z,X1r,X1z,X20,Xv,X3o,VSB,Xw9,VU7,Xxh,VUF] [3,1909127472,5328121417,aH,ai,aq,aA,245745735,2849184726,237269712,245745735,a8,2283977374,aB,1592910840,aC,830295294,-3620210991],_c [Xl5,Xc,X1,Xd,X6,Xe,Xj,X2,Xr,X1z,Xv,VSB,VU7,Xxh,VST,VSU,W_D] [3,aU,4271422595,1227278552,aH,ai,aq,aA,3586421931,aR,a8,aB,aC,aQ,-386173843,1206736997,2566581050],_c [Xl5,X1,Xg,X6k,X6,Xj,Xk,X2,X1r,X1z,Xv,VU7,VST,VSU,VX1,VYe,Xi] [6,5676641340,1829617117,ai,4647921270,3475403148,2343780534,1932097788,9516624396,966030894,-2311224962,579233760,-772347686,2413473994,502123068,ab,27557511870],_c [Xl5,Xc,X1,X6,Xe,Xj,X8,X1z,Xv,VU7,VST,VSU,VX1,VYe,X1j,Xo,X5c] [3,aU,9837896731,aH,ai,aq,aA,aR,a8,aC,-386173843,1206736997,aB,579233760,aL,5518519719,6793752688],_c [Xl5,Xc,X1,X6,Xe,Xj,X2,X6z,X1r,X1z,X20,Xts,Xv,X3o,VSB,VU7,Xxh,VUc] [3,1909127472,5328121417,aH,ai,aq,aA,245745735,2849184726,237269712,245745735,2027300151,a8,2283977374,aB,aC,830295294,1592910840]]
private theorem Kc:FQ.YKv 17 Cn=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KeY:Rules53 .a 32 ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,m,o⟩|⟨j,l,m,o,u1⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l⟩|⟨j,l,m⟩|⟨j,l,m⟩|⟨j,l⟩
  ·exact l0 Kd 0 ζ n s h.q.hr h.bi h.so h.cz un ut ue yn ezr kwz l o
  ·exact l0 Kd 1 ζ n s h.q.hr h.bi h.so un ut ue yn ezr kwz l o u1
  ·exact l0 Kd 2 ζ n t h.q.he.1 s d h.q.hr h.bi h.cz ut yn ezr erz j l
  ·exact l0 Kd 3 ζ n t h.q.he.1 s d h.q.hr h.bi ut yn ezr erz j l m
  ·exact l0 Kd 4 ζ n t h.q.he.1 s d h.q.hr h.bi h.cz ut yn ezr erz j l
  ·rcases h.vCases with y|⟨y,u4,u5,u2,u6,u0⟩
   ·obtain x|x:=h.byR74 3;exact FQ.f6 Kn 0 d ez kwz j x;exact l0 Kd 5 ζ n t s h.bi h.so h.cz un ut uk yn j m y x
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
    rcases h.neg hz with x|⟨x,u3⟩;exact l0 Kd 6 ζ n t s h.bi h.cz h.pay.pole.1 yn j m y u2 u0 ve x;exact l0 Kd 7 ζ n t s h.bi h.cz h.pay.pole.1 yn kz j m y u0 ve u3
  ·exact l0 Kd 8 ζ n t s h.bi ut av uk yn ay ez kz kwz j l m
  ·exact l0 Kd 9 ζ n t s h.bi h.cz ut av uk yn ay ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,aZ,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact q0 K9 0 ζ h.q.hL t s h.q.hv.2 h.bi h.so h.cz ut uv uk yn cm hg j m;exact q0 K9 1 ζ h.q.hL t s h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg l j m;rcases hf with m|m;exact q0 K9 2 ζ h.q.hL t s h.q.hv.2 h.bi h.so h.cz ut uv yn cm hg l n m;exact q0 K9 3 ζ h.q.hL t s h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg j n m;exact q0 K9 4 ζ s h.bi h.so h.cz un ut uv yn cm ie gr aZ l j n;exact q0 K9 5 ζ h.q.hL t s h.bi h.cz un ut uv yn cm gr aZ hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have x:=h.q.hc
  have u0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact w0 Kc 0 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk hL wax0 wax1 j;exact w0 Kc 1 ζ x m l h.bi h.so h.cz un ut uv yn hg hk hL wax0 wax1 j
   ·rcases nu with j|j;exact w0 Kc 2 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;exact w0 Kc 3 ζ x m l h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 j
   ·rcases nu with j|j;exact w0 Kc 4 ζ x m l u0 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 j;exact w0 Kc 5 ζ x m l h.bi h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 j
   ·rcases h.vCases with j|⟨j,u4,u5,u6,u7,u2⟩
    ·exact q0 K9 6 ζ x l h.q.hr h.q.hs h.bi h.cz un ut ue yn hk g0x0 wax0 wax2 j
    ·have vr:=hv j
     exact q0 K9 7 ζ x m l h.bi h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax2 j u2 vr
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact w0 Kc 6 ζ m l u0 h.q.ha h.b0 h.so h.cz re ut av yn cm hk lmu g0x0 y j
   ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
    ·exact j0 Y6 0 g0x0 n
    ·exact w0 Kc 7 ζ m l h.bi h.so h.cz ut av ue yn ay hk rv lmu g0x0 y j s
    ·rcases uca nuq with o|⟨o,u1⟩
     ·exact w0 Kc 8 ζ m l h.q.hv.2 h.bi h.so h.cz ut uv yn hk lmu y j n s o
     ·rcases h.vCases with d|⟨d,u8,u9,v0,v1,u3⟩
      ·exact w0 Kc 9 ζ l h.q.hr h.q.hs h.bi h.cz un ut ue yn hk y n s o u1 d
      ·have vr:=hv d
       exact w0 Kc 10 ζ m l h.bi h.so h.cz h.pay.pole.1 yn hk y n s o u1 d u3 vr
    ·exact w0 Kc 11 ζ m l h.bi h.so h.cz ut av ue yn ay cm hk rv lmu y j s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have m:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.q.ha
  have u9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact q0 K9 8 ζ m l u0 h.b0 h.so h.cz ut av yn hg la hw j wax0 wax1 wax2
   ·exact q0 K9 9 ζ m d l x u0 h.b0 h.so h.cz ut av ay hg la j wax0 wax1
   ·exact q0 K9 10 ζ m l x u0 h.b0 h.so h.cz ut av ay hg la j wax0 wax1 wax3
   ·rcases h.uCases with s|⟨s,u4,u8,v0,v1⟩;obtain t|t:=step53 r 22;exact q0 K9 11 ζ m d l u0 u3 h.b0 h.cz u9 yn hg la j wax0 wax2 s t;rcases h.vCases with n|⟨n,v2,v5,v6,v7,v8⟩;exact q0 K9 12 ζ m d l x h.bi h.so h.cz u9 yn g0x0 wax0 wax2 s t n;exact q0 K9 13 ζ m d l x h.b0 h.so h.cz u9 yn hg j wax0 wax2 s n v2;exact q0 K9 14 ζ m d l x u0 h.b0 h.so h.cz um ay hg j wax0 wax2 u4 u8
   ·rcases h.vCases with s|⟨s,u4,u8,v0,v1,v3⟩;rcases h.ubv high with ⟨t,o⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6⟩|⟨t,o,u5,u6,v4⟩|⟨t,o,u5,u6,v4⟩;obtain n|n:=h.byT74 0;exact q0 K9 15 ζ m l x h.bi h.cz av ay lm high.w5 g0x0 wax0 wax1 wax2 s t n;rcases h.cash67 with u1|⟨u1,v9⟩;exact j0 Y6 1 t u1;obtain u7|u7:=step53 r 21;exact q0 Kb 0 ζ m l u0 u3 h.bi h.cz av yn hg lm u2 wax0 wax1 wax2 n u7;exact q0 Kb 1 ζ m l x h.bi h.cz av yn lm j g0x0 wax0 wax1 wax2 s n u7;obtain n|n:=h.byR74 10;exact q0 Kb 2 ζ m l u3 h.bi h.cz ut yn hg lm j wax0 wax1 wax2 s t n;exact q0 Kb 3 ζ m x h.bi h.cz ut yn ay j g0x0 wax0 wax1 wax2 s t o n;obtain n|n:=step53 r 21;exact FQ.f6 Kn 1 l u3 hg lm s o n;obtain u1|u1:=h.byR74 10;exact FQ.f2 Y7 0 l n u1;exact q0 Kb 4 ζ m x h.bi h.cz ut ay lm j g0x0 wax0 wax1 wax2 s t o u1;exact q0 Kb 5 ζ m h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 s t o;exact q0 Kb 5 ζ m h.q.he.1 h.bi h.cz ut ay ie lm j g0x0 wax0 wax1 wax2 s t o;exact q0 Kb 6 ζ m l x h.bi h.cz u9 yn j u2 g0x0 wax0 wax1 wax2 s u4 v3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 Kb 7 ζ m d l x h.bi h.cz ut uv av ay lm j u2 g0x0 wax0 wax1
    ·exact q0 Kb 8 ζ m d l x h.bi h.cz ut uv av ay lm j u2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 9 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 10 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 11 ζ d l x h.b0 h.so h.cz ut av yn lm la j u2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofA3263x273
