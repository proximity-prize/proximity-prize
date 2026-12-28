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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12->l0
private def a7:Int:=1245499678
private def ab:Int:=279134692
private def a9:Int:=2852354742
private def a8:Int:=941800512
private def aj:Int:=139567346
private def ai:Int:=2983390360
private def ak:Int:=642339898
private def al:Int:=3747763439
private def am:Int:=1888054809
private def ap:Int:=6731153799
private def aq:Int:=5354617699
private def aw:Int:=6539110359
private def aA:Int:=1258703206
private def aB:Int:=1284679796
private def ao:Int:=950784646
private def aD:Int:=3135332692
private def aF:Int:=4702999038
private def aC:Int:=963509847
private def aH:Int:=26367622236
private def aG:Int:=629351603
private def aI:Int:=2502263761
private def aJ:Int:=4551190569
private def aK:Int:=1426177371
private def aO:Int:=16597908016
private def aL:Int:=622749839
private def aM:Int:=470900256
private def aN:Int:=642339977
private def aP:Int:=4924746974
private def aQ:Int:=1567666346
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofE6463x120p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[_c [Xp4,VVM,VVE,Xsf,YA6] [2,2,2,-2,1],_c [V_a,YA7,YA8,Xek,YA9,YAa] [2,5,-1,-1,2,2],_c [X6p,X1j,YAb,Xup,YAc,YAd] [2,2,1,4,1,5]]
private theorem Kg:FQ.YKv 5 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[_c [X1,X1y,Y2Y,Xrx,VWP,VX2,V_R,VX3] [6,4,2,2,2,3,3,3],_c [Xw,Xqn,Xne,Xvg,Xvh,Xwc,X1j,X60] [3,1,2,-1,1,3,-5,-1],_c [X1,X8g,Yv8,X2h,Xxi,YtY,Yuo,Xlj] [8,3,9,4,6,1,3,6],_c [X6p,Xsg,X2h,Xup,V_n,Xo,Ywy,Ywz] [12,3,2,36,2,11,12,27]]
private theorem K9:FQ.YKv 7 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[_c [X1,X1y,X5,X1f,X3k,Xkd,X40,Y68,YAe] [28,12,2,4,4,4,-2,10,1],_c [Xp5,Y2Y,VXW,V_S,X4b,VVb,X2h,YAf,YAg] [15,18,-15,3,2,2,11,15,27]]
private theorem Ki:FQ.YKv 8 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,VZk,Xhl,Y2Z,Y2A] [5,7,3,3,1,1,6,-3,5,1],_c [Xw,X7,X22,X1f,Xg,Xd6,VZk,Xhl,V_o,YwA] [5,7,3,3,1,1,6,-3,5,1],_c [Xw,X7,X5,X1f,VZl,Xwd,Xwe,Y2A,V_o,X4b] [4,4,2,2,6,1,-3,1,5,4],_c [X1,X7,Xpq,VZ2,Xwf,Xtu,Yup,Yv9,VUS,Yva] [7,1,1,6,3,-3,1,3,3,8],_c [Xnf,Xod,Xpr,X82,Xzm,YtZ,Y1J,Xi,Yu0,Yuq] [27,24,60,49,288,108,49,1039,3,27]]
private theorem Ka:FQ.YKv 9 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[_c [W_E,X0,X1,X5,X6k,X7,Xe,Xa,X8,Xk,Xf,X2e] [3,4278532113,8400,3383,802,6343334255,1868248715,418702038,1412700768,1868249517,19292111067,-7506789679],_c [W_E,X0,Xc,X1,X7,Xe,Xa,X8,Xk,Xl,X2i,Yu1] [3,4278532113,6430713488,6430701488,12774039548,8298954008,418702038,1412700768,1868249517,12861397579,6430704491,5892661095]]
private theorem Kj:FQ.YKv 11 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[_c [W_E,X0,X9,X7,Xe,X8,W_b,Xk,Xl,Xf,W_c,X16,Yu2] [2,a9,5163986805,4787159422,1803769062,a8,ab,a7,12002786156,5743473335,ab,8234474415,3060533145],_c [Xlk,X0,X9,X1,Xg,X7,Xe,Xa,X8,Xk,X3r,X16,Xi] [2,a9,aP,5600,aI,ap,al,ab,a8,a7,400,aq,15713755318],_c [Xlk,X0,X1,X7,Xe,Xa,X8,Xk,X3r,Xh,X1j,VUh,Y56] [6,8557064226,14774257722,25548079096,aO,837404076,2825401536,3736499034,1200,14774240922,10948554236,12861408982,aq],_c [Xlk,X0,X1,X7,Xa,X8,Xk,Xr,X3r,Xh,Xyh,Xvi,Y56] [2,a9,20277160912,ai,ab,a8,28271061456,27025561778,400,3679247296,aO,a7,aJ],_c [Xlk,X0,X9,X1,X7,Xe,Xa,X8,Xk,X3r,X16,Xyh,Xi] [1,aK,2462373487,2502266561,2114445019,aL,aj,aM,aL,200,3928440730,aI,12861405181],_c [Xlk,X0,X1,X7,Xa,X8,Xk,X3r,Xh,X9y,YAh,X1j,Xel] [1,aK,14689771025,1491695180,aj,aM,aL,200,6390814217,3928440730,aq,8961590320,aJ],_c [Xlk,X0,X1,X7,Xa,X8,Xk,Xr,X3r,Xh,X16,VVN,VTR] [1,aK,5587389887,1491695180,aj,aM,14135530728,13512780889,200,1839623648,aJ,al,aL],_c [Xlk,X0,X1,X7,Xe,Xa,X8,Xk,Xr,X3r,Xh,X16,VVI] [2,a9,7427016335,ap,al,ab,a8,9532244261,8286744583,400,7427010735,aq,aI],_c [Xlk,X0,X7,Xa,X8,Xk,X3r,Xh,Xi,Xng,Y0y,Y30,X5l] [2,a9,ai,ab,a8,a7,400,3679247296,27025561778,aJ,a7,aO,20277160912],_c [Xlk,X0,X9,X5,X7,Xe,Xa,Xk,X3r,Xh,Xt3,X52,Y12] [1,aK,1036199318,8206972638,6042885749,aJ,aj,1564550351,200,5354614899,3928440730,aM,aq],_c [Xlk,X0,X9,X1,X7,Xe,Xa,Xk,X3r,Xi,Xng,X52,Y1q] [1,aK,2462373487,6430707291,2114445019,aL,aj,1564550351,200,12861405181,1964220365,aM,6430704491],_c [Xlk,X0,X9,X5,X7,Xe,Xa,X8,Xk,X3r,Xh,Xt3,Y12] [1,aK,1036199318,8206972638,6042885749,aJ,aj,aM,aL,200,5354614899,3928440730,aq],_c [Xlk,X0,X1,X7,Xe,Xa,X8,Xk,X3r,Xi,Xng,Yvb,YAi] [6,8557064226,16800,25548079096,aO,837404076,2825401536,3736499034,1200,25722795158,aq,27635649904,14774240922],_c [Xlk,X0,X9,X1,X7,Xe,Xa,X8,Xk,X3r,Xi,Xng,YAj] [6,8557064226,27635649904,16800,25548079096,aO,837404076,2825401536,3736499034,1200,25722795158,aq,12861408982]]
private theorem K3:FQ.YKv 12 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[_c [Xlk,X0,Xd,X7,Xh0,Xk,Xr,VTk,X8l,X3r,Xh,X16,Xvi,YwB] [2,a9,14537054192,ai,161409628,16424656428,15165828122,161409628,39241688,400,840517132,20889324832,4245639470,5178235711],_c [Xlk,X0,Xd,X7,Xh0,Xk,Xlz,X5f,Xgh,Xhm,Xi,X3f,Xac,Xhn] [2,a9,3482896984,ai,43684564,3600000958,10009398420,31249130464,16155080598,12467710512,27221912090,22460666848,8631504255,235450128],_c [Xlk,X0,X7,X8,Xk,X5f,Xgh,Xhm,Xi,X3f,Xac,VUs,VTm,VTU] [2,a9,ai,a8,a7,11788137658,10636410402,16992028002,25336766532,23576274916,aw,5024421656,5368042542,aj],_c [Xlk,X0,Xc,X7,X8,Xk,Xlz,X5f,Xgh,Xi,X3f,Xac,X34,YwC] [2,a9,13770197940,ai,a8,a7,8789207412,24971948776,6828193518,38520577650,14787067504,aw,5024421656,aj],_c [Xlk,X0,X9,X5,X7,Xe,Xa,VTk,X3r,Xh,X5f,Xng,X2d,Xdn] [10,14261773710,11762353888,10010,46867268154,31950316354,1395673460,12861408982,25722819964,12861380982,-12861408982,13211499159,27114865228,22405862668],_c [Xlk,X0,X9,X1,X7,Xa,X8,Xk,X5f,Xi,X3f,Xng,VX4,Y1q] [4,5704709484,9849493948,33195827232,5966780720,558269384,1883601024,2490999356,a7,61409618148,2490998556,8479631299,a7,31950316354],_c [Xlk,X0,Xc,X5,Xd,X7,Xe,X8,Xh0,Xk,X3r,X5f,Xng,W_d] [2,a9,23310283218,31005165964,11723651464,19044241864,16060851504,a8,ab,a7,27955895900,-13977947750,11196549297,14257082442],_c [Xlk,X0,X9,X7,Xh0,Xk,Xh,Xlz,X5f,X2u,Xi,X3f,Xac,Xhn] [2,a9,13901306976,ai,43684564,3600000958,3482896984,3863781610,12812280034,3687370086,27221912090,24918913572,8631504255,235450128],_c [Xlk,X0,X9,X1,X7,X8,Xk,X5f,Xcu,Xi,X3f,Xac,VUs,VTU] [2,a9,887900376,10736085084,ai,a8,a7,11788137658,6355617600,30704809074,23576274916,aw,10392464198,aj],_c [Xlk,X0,X1,X7,X8,Xk,X5f,Xcu,Xi,X3f,Xac,X34,VTm,V_T] [2,a9,11328018668,ai,a8,a7,11788137658,6355617600,31000775866,23576274916,aw,10688430990,10392464198,aj],_c [Xlk,X0,X7,X8,Xk,X5f,X2u,Xi,X3f,Xac,X34,Xp6,X25,Yvc] [10,14261773710,14916951800,4709002560,6227498390,-6978367300,aH,181371501566,91513752344,32695551795,13890721596,697836730,22462773368,7773345354],_c [Xlk,X0,Xc,X1,X7,X8,Xk,X5f,Xi,X3f,Xac,Xp6,YwD,Yvd] [2,a9,657946866,16318778924,ai,a8,a7,24971948776,33496155994,49943897152,aw,aj,aH,45907050954],_c [Xlk,X0,X7,X8,Xk,X5f,X2u,Xi,X3f,Xac,Xp6,X25,Y0y,YwE] [14,19966483194,20883732520,6592603584,8718497746,-51441879008,45249104088,234473091958,78112655536,45773772513,976971422,112014067972,85892580114,41672164788],_c [Xlk,X0,X7,X8,Xh0,Xk,X5f,X2u,Xi,X3f,Xac,X25,YwF,X32] [2,a9,ai,a8,ab,a7,-904148010,4170334466,30704809074,14873041444,4864302207,12906934166,1183282702,13544550598],_c [Xlk,X0,X9,X7,X8,Xk,Xh,Xlz,X5f,X2u,Xi,X3f,Xac,W_e] [6,8557064226,20614873660,8950171080,2825401536,3736499034,63642692976,11766083086,39485269638,12110539794,28471734246,80348364908,27991371837,837404076],_c [Xlk,X9,X1,X7,Xe,Xa,X8,Xk,Xlz,X5f,Xu,Xi,Xvj,X1s] [2,5875531620,5600,ap,al,ab,a8,a7,ao,2852353938,aI,5704700274,-950785850,-2852354742]]
private theorem K0:FQ.YKv 13 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[_c [Xlk,X9,X1,X7,Xe,Xa,X8,Xk,Xlz,X5f,Xu,Xi,Xm0,X2n] [2,5875531620,5600,ap,al,ab,a8,a7,ao,2852353938,aI,5704700274,-936,950784914],_c [Xlk,X1,X5,X7,Xe,Xa,X8,Xk,X7j,Xh,Xlz,X5f,Xu,Xqo] [2,5875537220,170831346,ap,al,ab,a8,a7,1901568892,5875531620,ao,2852353938,aI,950785850],_c [Xlk,X0,X1,X7,Xa,X8,Xk,X3r,Xh,X5f,X1j,VSV,YAk,YwG] [2,a9,21522660590,ai,ab,a8,a7,30704817076,aP,-15352408338,25780062100,-15352408338,31950316354,al],_c [Xlk,X0,X1,X7,X8,Xh0,Xk,Xh,X5f,Xcu,X1j,VSV,X3f,Xac] [2,a9,50681630024,ai,a8,ab,a7,42736891860,19947524320,37533010194,-12032082786,19668389628,39895048240,4864302207],_c [Xlk,X1,X7,Xe,Xa,X8,Xk,Xh,X5f,Xu,X1j,VSV,Xvj,X1s] [2,5875537220,ap,al,ab,a8,a7,aP,ao,4403833053,-6826323868,ao,-950785850,-2852354742],_c [Xlk,X1,X7,Xe,Xa,X8,Xk,Xh,X5f,Xu,X1j,VSV,Xm0,X2n] [2,5875537220,ap,al,ab,a8,a7,aP,ao,4403833053,-6826323868,ao,-936,950784914],_c [Xlk,X1,X7,Xe,Xa,X8,Xk,X7j,Xh,X5f,Xu,X1j,VSV,Xqo] [2,5875537220,ap,al,ab,a8,a7,1901568892,aP,ao,4403833053,-6826323868,ao,950785850]]
private theorem K8:FQ.YKv 13 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[_c [Xlk,X0,X1,X7,X8,Xk,Xor,X5f,Xi,X3f,Xac,X34,Xp6,YwH,Yve] [2,a9,46484848316,ai,a8,a7,aH,24971948776,48579190690,49943897152,aw,15083034696,aj,aH,45907050954],_c [Xlk,X0,X1,X7,X8,Xk,Xor,X5f,Xi,X3f,Xac,X34,Xp6,YwI,Xt3] [2,a9,46484848316,ai,a8,a7,aH,24971948776,48579190690,49943897152,aw,15083034696,aj,aH,45907050954],_c [Xlk,X0,Xc,X1,X7,X8,Xk,Xyi,X3r,X5f,Xi,Xac,Xp6,YwJ,Yur] [2,a9,657946866,16318778924,ai,a8,a7,19539428718,41870204756,-20935102178,33496155994,aw,aj,19539428718,45907050954]]
private theorem Kh:FQ.YKv 14 C8=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KbY:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;exact FQ.f11 Kj 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.b0 h.so h.pay.pos l un erz j;exact l0 K3 0 ζ h.q.hc h.q.he.1 h.b0 h.so l h.pay.floor un ez erz az hz.hw j;exact FQ.f11 Kj 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos l un ez kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain y|y:=step53 k 2;rcases h.vCases with l|⟨l,u0,o,u1,u2,u3⟩;exact l0 K3 1 ζ n h.q.he.1 s h.q.hr h.b0 h.so t x un hg hw l;obtain j|j:=ubV hb0 (by decide) 0;exact l0 K3 2 ζ n s h.b0 h.so t x un hg ie l o j;exact FQ.f5 Kg 0 h.q.hv.2 hw y l j;obtain l|l:=h.byR74 0;obtain j|j:=ubV hb0 (by decide) 0;exact l0 K3 3 ζ n s h.b0 t x un uv hg ie y l j;exact q0 K0 0 ζ n h.q.hv.2 h.b0 h.pay.floor un uv av rb hg ie hw l j;obtain j|j:=step53 k 3;rcases h.vCases with m|⟨m,u4,u5,d,u6,u7⟩;exact l0 K3 4 ζ n h.q.he.1 s h.b0 h.so t x un hg hw y m;exact l0 K3 5 ζ n s h.b0 t x un hg ie l j m d;obtain m|m:=h.byR74 1;exact l0 K3 6 ζ n s h.b0 t x un uv hg ie hw j m;exact l0 K3 7 ζ n s h.b0 h.so t x un uv hg ie hw m
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.pay.pole.1
  have o:=h.q.hc
  have u0:=h.q.hi
  have u4:=h.q.hv.1
  have u6:=h.pay.pos
  have u9:=h.q.hv.2
  have v0:=h.q.he.2
  have v2:=h.q.he.1
  have v5:=high.w5
  have v7:=h.q.ha
  have v9:=high.w2
  have y0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  obtain u2|u2:=h.byR74 21
  ·obtain m|m:=step53 r 42;exact FQ.f6 Yb 0 u4 u9 v7 hg ie lm m;rcases h.vCases with n|⟨n,u5,y9,w0,w1,w3⟩;rcases h.bucket hg with l|⟨l,y4⟩|⟨l,y4⟩|⟨l,y4⟩;obtain y|y:=ubV hb0 (by decide) 2;exact FQ.f9 Ka 0 v0 u4 u9 v7 h.b0 h.so hg j u2 y;rcases h.ubv high.toHigh53 with ⟨t,d⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1,y6⟩|⟨t,d,v1,u1,y6⟩;rcases h.cash67 with s|⟨s,y7⟩;exact FQ.f1 Y8 0 t s;exact q0 K0 1 ζ o u9 h.b0 y0 un lm j u2 m n l y y7;exact q0 K0 2 ζ o h.b0 x un j u2 m n l y d v1 u1;exact q0 K0 3 ζ o v0 h.b0 x un lm j u2 n l y d u1;exact FQ.f7 K9 0 u4 u9 hg ie lm j u2 d;exact FQ.f7 K9 0 u4 u9 hg ie lm j u2 d;exact FQ.f6 Yb 1 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 2 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 3 v0 u4 u9 v7 lm u2 l;exact FQ.f7 K9 1 v0 u9 hg j v9 u2 n u5
  ·rcases h.vCases with m|⟨m,v4,w4,y5,w6,w7⟩
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;obtain l|l:=ubV hb0 (by decide) 2;obtain y|y:=h.byR74 25;obtain t|t:=step53 k 37;obtain s|s:=ubV hb0 (by decide) 1;exact FQ.f9 Ka 1 v0 u4 u9 v7 h.b0 h.so hg j y s;exact FQ.f8 Ki 0 u4 u9 v7 h.b0 h.so hg j t s;obtain s|s:=step53 i 0;exact FQ.f9 Ka 2 v0 u4 v7 h.b0 hg la j l y s;exact l0 K3 8 ζ o h.b0 u6 x un hg ie m l y t s;rcases h.ueM high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;obtain s|s:=h.byT74 0;exact q0 K0 4 ζ o v2 u4 h.b0 h.so u6 av hg ie j l t s;obtain u7|u7:=step53 k 38;exact l0 K3 9 ζ o v2 u4 h.b0 h.so u6 un hg ie y s u7;exact l0 K3 10 ζ o v2 u0 h.b0 h.so u6 un hg m l s u7;obtain s|s:=step53 k 38;exact l0 K3 11 ζ o v2 u4 h.b0 h.so u6 x un hg ie y s;exact q0 K0 5 ζ o v2 u0 h.b0 u6 x un j m n l t s;obtain s|s:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y9 0 ay d s;obtain u7|u7:=step53 r 52;exact FQ.f9 Ka 3 u4 h.b0 h.so hg ie j l y d u7;obtain v3|v3:=h.byR74 26;exact l0 K3 12 ζ o u0 h.b0 h.so u6 x un hg m l u7 v3;exact l0 K3 13 ζ o v2 u0 h.b0 h.so u6 x un hg m l v3;exact q0 K0 6 ζ o v0 u4 u9 h.b0 h.so x y0 un hg j l v1;rcases h.ubv high.toHigh53 with ⟨y,u3⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8,y8⟩|⟨y,u3,y1,v8,y8⟩;rcases h.cash67 with t|⟨t,d⟩;exact FQ.f1 Y8 0 y t;exact q0 K0 7 ζ o v2 h.b0 y0 un ie lm j v5 m n l d;exact q0 K0 8 ζ o v2 u0 h.b0 x un j u2 m n l u3 v8;rcases h.ueM high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;exact FQ.f1 Y8 1 y t;exact FQ.f7 K9 2 u0 j u2 m n u3 y1 t;exact q0 K0 9 ζ o u0 h.b0 x un j u2 m n l u3 v1 u1;obtain s|s:=step53 i 0;obtain u7|u7:=step53 a 18;obtain v3|v3:=ubS (ubj a) (by decide) 8;obtain u8|u8:=h.byR74 25;obtain y2|y2:=step53 a 14;obtain y3|y3:=ubS (ubj a) (by decide) 6;obtain v6|v6:=h.byR74 24;exact q0 K0 10 ζ o h.b0 x un j v5 m n l u3 u1 s v6;exact FQ.f14 Kh 0 ζ o u0 h.b0 x un ay j m n l u3 u1 y3 v6;obtain v6|v6:=step53 r 50;exact FQ.f8 Ki 1 ya hg j v5 m u3 s y3 v6;exact q0 K0 11 ζ o v0 u0 h.b0 x un j m n l u1 y2 v6;exact q0 K0 12 ζ o h.b0 x un j v5 m n l u1 s u8 y2;exact FQ.f14 Kh 1 ζ o u0 h.b0 x un ay j m n l u3 u1 v3 u8;obtain u8|u8:=step53 w 93;exact FQ.f14 Kh 2 ζ o v0 u0 h.b0 x un ya hg j m l u1 v3 u8;exact FQ.f7 K9 3 j v5 m n u3 s u7 u8;obtain v3|v3:=step53 p 52;exact FQ.f9 Ka 4 y0 j v5 m n l u3 s u7 v3;obtain u8|u8:=step53 e 0;exact FQ.f3 Ya 0 u0 m u3 u8;exact q0 K0 13 ζ o h.b0 x y0 un j v5 m n l s u7 u8;exact FQ.f3 Ya 1 v0 m u3 s;exact q0 K0 14 ζ o v2 h.b0 x un ie lm j v5 m n l v8;exact q0 K0 14 ζ o v2 h.b0 x un ie lm j v5 m n l v8;exact q0 K0 15 ζ v2 u0 h.b0 h.so u6 x un lm j v9 m n u5;exact q0 K8 0 ζ v2 u0 h.b0 h.so u6 x un lm j v9 m n u5;exact q0 K8 1 ζ u0 u4 h.b0 h.so u6 x un cm ie lm j v9 u5
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;obtain l|l:=ubV hb0 (by decide) 2;obtain y|y:=step53 w 76;obtain t|t:=ubV hb0 (by decide) 1;exact FQ.f5 Kg 1 hg hw j v4 y5 t;exact q0 K8 2 ζ o u0 h.b0 u6 x un hg ie j m v4 y t;exact FQ.f5 Kg 2 j v4 y5 n l y;exact q0 K8 3 ζ o u0 h.b0 x y0 un ie j u2 m v4 n l;exact q0 K8 4 ζ u0 h.b0 h.so u6 x un ie j v9 m v4 n u5;exact q0 K8 5 ζ u0 h.b0 h.so u6 x un ie j v9 m v4 n u5;exact q0 K8 6 ζ u0 h.b0 h.so u6 x un cm ie j v9 m v4 u5
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x120p0r0
section ProofsLocalPay71PriceProofE6463x88y0r5
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ch:List FQ.C:=[_c [X1,YAl,YAm] [1,1,1],_c [Xw,YAn,YAo] [1,1,1]]
private theorem Km:FQ.YKv 2 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1],_c [Xp5,VVO,VXW,YAp,Yvh,YAq,YAr] [2,6,-3,1,2,1,4],_c [Y0O,Y2B,Y2C,Xsf,X60] [1,1,1,-5,1]]
private theorem Kc:FQ.YKv 6 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[_c [X1,X1y,Xba,Xoe,Yvi,Xkt,YAs,Xxk] [10,4,6,2,5,8,2,10]]
private theorem Kf:FQ.YKv 7 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[_c [Xw,Xiz,Xkf,YAt,Xvm,Xxl,X4b,Xxk] [7,2,6,3,4,3,3,6]]
private theorem Kp:FQ.YKv 8 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,Xrz,Xhl,YwK,YwL] [5,7,3,3,1,1,6,-3,1,5]]
private theorem Kq:FQ.YKv 9 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[_c [X1,X7,VYf,Y57,X40,YAu,Xr5,YAv,W_G,YAw,YAx] [111,289,35,289,80,20,240,9,35,9,360]]
private theorem Kn:FQ.YKv 10 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[_c [Xp9,X0,X1,X5,Xg,Xe,Xk,X19,X1r,VTo,X16,X8n] [1,aG,850095953,914917431,282986471,aQ,1284680275,200,aN,200,938522729,616154922],_c [Xp9,X0,Xc,X1,X6,Xe,Xk,X19,VTo,X16,Xi,Xn0] [1,aG,aN,2417762378,925326448,ak,642340298,200,200,1863849177,2786388361,1234497974],_c [Xp9,X0,Xc,X1,X6,Xa,Xk,VTo,VWX,X1j,VUh,Xel] [1,aG,aN,5566291351,aQ,200,ak,200,2493200380,5355747953,1863849177,2506189075],_c [Xp9,X0,Xc,X1,X6,Xe,Xk,X19,Xr,VTo,X16,Xyh] [1,aG,aN,2417762378,925326448,ak,3428728659,200,2786388361,200,1863849177,1234497974],_c [Xp9,X5,X7,Xe,Xk,X19,VYg,VTo,Xh,Xt5,X5l,Yvj] [3,5205550741,322367807,5025366845,1927020894,600,am,1888055409,1171327220,1246600190,7497099776,3098347151],_c [Xp9,X1,X5,X7,Xe,Xk,X19,VYg,VTo,Xt5,YwM,Y32] [3,6325772556,4034223521,322367807,5025366845,1927020894,600,am,1888055409,1246600190,1171327220,1927019931],_c [Xp9,X0,X9,X1,X6,X7x,Xem,Xwi,Xjq,Xi,Xzn,X9z] [2,aA,1284679638,4709183722,aD,aB,705510415,5138718784,642340298,10711495906,ak,3627334710],_c [Xp9,X0,X6,Xk,Xh,X7x,Xem,Xwi,Xi,X5h,V_U,Y69] [7,4405461221,10973664422,4496382086,7570852148,9306978321,8817122195,37227911884,29919383523,1400,6546724655,11357323690],_c [Xp9,X0,X9,X1,X6,Xk,X7x,Xem,Xwi,Xi,X5h,X9z] [2,aA,1284679638,4709183722,aD,1284680596,aB,705510415,5138718784,10711495906,400,3627334710],_c [Xp9,X0,X1,X6,Xa,Xk,X7x,Xem,Xwi,X34,Xi,X9z] [2,aA,5565636814,aD,400,aB,aB,705510415,5138718784,428226546,11139722452,3627334710],_c [Xp9,X0,X6,Xa,Xk,Xh,X7x,Xem,Xwi,Xi,V_U,Y69] [7,4405461221,10973664422,1400,4496379286,7570852148,9306978321,8817122195,37227911884,29919383523,6546724655,11357323690],_c [Xp9,X0,X9,X1,X6,Xa,Xk,X7x,Xem,Xwi,Xi,X9z] [2,aA,1284679638,4709183722,aD,400,aB,aB,705510415,5138718784,10711495906,3627334710]]
private theorem K4:FQ.YKv 11 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[_c [Xp9,X5,X7,Xk,X19,VYg,VTo,VTp,Xhx,Xt5,YAy,W_f,X25] [2,9389971474,6915400998,1284680596,400,aA,11309437296,5025366845,-5025366845,2506189075,2569359750,3740686891,5833551986],_c [X1,X7,VYf,Y57,YAz,W_H,YAA,Xr5,Xjq,YwN,W_G,YAB,YAC] [59,6,15,6,50,180,60,160,3,15,15,3,3],_c [Xp9,X0,X1,X6,Xa,Xk,Xr6,Xhx,Xem,Xwi,YAD,VYh,Xi] [3,am,5401244522,aF,600,1927019694,3740687049,13149080841,3778766655,11335412886,1889235502,37784192,16029459667],_c [Xp9,X0,Xc,X1,X6,Xa,Xk,Xhx,Xu,Xem,Xwi,X1j,VUG] [1,aG,aN,2430160087,aQ,200,ak,1889235581,3136131264,1259588885,3778470962,-7188777103,1889235581],_c [Xp9,X0,X1,X6,Xa,Xk,Xr6,Xhx,Xem,Xwi,X34,Xi,Y58] [3,am,4437734675,aF,600,1927019694,4704196896,15076100535,3778766655,11335412886,925725655,16992969514,aC],_c [Xp9,X0,X1,X6,Xa,Xk,Xhx,Xem,Xwi,X34,Xi,Y6a,VYh] [3,am,9141931571,aF,600,1927019694,5667706743,3778766655,11335412886,5629922551,12288772618,3740687049,9408393792],_c [Xp9,X1,X3,X6,Xe,Xk,X19,Xr6,VTp,Xhx,Xu,YAE,X5r] [24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-5034824024,-15104438472],_c [Xp9,X1,X3,X6,Xe,Xk,X19,Xr6,VTp,Xhx,Xu,YAF,Xs0] [24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-11200,5034812824],_c [Xp9,X1,X5,X6,Xe,Xk,X19,VYg,Xr6,VTp,Xhx,Xu,Xdz] [3,4752705809,1264135693,275398019,3129932291,1927020894,600,1258701806,1278185567,648834364,3185722337,554078233,629353003]]
private theorem K6:FQ.YKv 12 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[_c [Xp9,X0,X6,yRm,Xh,Xr6,Xhx,Xem,Xwi,Xjq,Xi,Xzn,VSC,Xjr] [2,aA,aD,ak,3639271420,4923951374,15414194020,5200907935,11132582144,642340298,7072224486,ak,ak,5363460330],_c [Xp9,X0,X9,X1,X6,yRm,Xr6,Xhx,Xwi,Xjq,Xi,Xzn,VSC,X9z] [3,am,257999195,10143816675,aF,aC,2185019126,7518567225,6297057346,963510447,16067243859,aC,aC,7557533310],_c [Xp9,X0,X6,VT5,Xh,Xr6,X7x,Xem,Xwi,Xjq,Xi,Xzn,VYi,V_U] [4,2517406412,6270665384,3407197107,1243499083,1135732369,4020293476,5038355540,11538243628,1284680596,20179492729,aB,3407197107,5363460330],_c [Xp9,X0,X6,Xk,yRm,Xh,Xr6,Xhx,Xem,Xwi,Xi,X5h,VSC,Xjr] [2,aA,aD,1284680596,ak,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,400,ak,5363460330],_c [Xp9,X0,X9,X1,X6,Xk,yRm,Xr6,Xhx,Xwi,Xi,X5h,VSC,X9z] [3,am,257999195,10143816675,aF,1927020894,aC,2185019126,7518567225,6297057346,16067243859,600,aC,7557533310],_c [Xp9,X0,Xc,X1,X6,Xk,VT5,VTo,Xhx,Xem,Xi,X5h,VYi,YAG] [1,aG,aN,5566291351,aQ,642340298,4383026947,8766054094,-4383026947,1259588885,5355747953,200,4383026947,9408393792],_c [Xp9,X0,X6,Xa,Xk,yRm,Xh,Xr6,Xhx,Xem,Xwi,Xi,VSC,Xjr] [2,aA,aD,400,aB,ak,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,ak,5363460330],_c [Xp9,X0,X9,X1,X6,Xa,Xk,yRm,Xr6,Xhx,Xwi,Xi,VSC,X9z] [3,am,257999195,10143816675,aF,600,1927019694,aC,2185019126,7518567225,6297057346,16067243859,aC,7557533310]]
private theorem K5:FQ.YKv 13 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[_c [Xp9,X0,X6,Xk,yRm,Xh,Xr6,Xhx,Xem,Xwi,Xi,W_I,VSC,Y6b,Xjr] [1,aG,aQ,642340398,321170199,1819637285,2461977012,7707101485,2600455705,5566294722,3536110668,50,321170199,50,2681731640],_c [Xp9,X0,X9,X1,X6,Xk,yRm,Xr6,Xhx,Xwi,Xi,W_I,VSC,Y6b,X9z] [3,am,258000445,10143822375,aF,1927021194,963510597,2185019626,7518570225,6297061346,16067243859,150,963510597,150,7557539310]]
private theorem Ko:FQ.YKv 14 Cq=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KbZ:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain j|j:=step53 k 2;rcases h.vCases with l|⟨l,t,n,s,x,y⟩;obtain m|m:=step53 k 0;exact FQ.f11 K4 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.so un ut ue hg hw m;exact FQ.f11 K4 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw l m;exact FQ.f11 K4 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg j l n s;exact FQ.f11 K4 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=high.eq
  have y:=h.q.hc
  have d:=h.q.hi
  have u3:=high.w5
  have u4:=h.pay.pole.1
  have u5:=h.q.he.1
  have u6:=h.q.hv.1
  have u8:=h.q.hp
  have v3:=high.w2
  have v4:=h.q.he.2
  have v8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  obtain s|s:=ubV hb0 (by decide) 2
  ·obtain l|l:=step53 r 205;obtain o|o:=ubS u8 (by decide) 102;obtain m|m:=step53 i 0;exact l0 K6 0 ζ u6 h.b0 un ut cm hg la x s l o m;obtain n|n:=ubS u8 (by decide) 101;exact FQ.f9 Kq 0 v4 u6 v8 h.q.ha h.b0 h.so hg x s n;exact FQ.f11 K4 4 ζ u6 h.b0 h.so un ut cm hg ie s m n;exact FQ.f2 Km 0 u5 l o;obtain o|o:=ubS u8 (by decide) 102;exact FQ.f2 Km 1 v4 l o;exact FQ.f11 K4 5 ζ d u6 h.b0 h.so un ut cm hg s l o
  ·rcases h.bucket hg with l|⟨l,u9⟩|⟨l,u9⟩|⟨l,u9⟩
   ·rcases h.ubv high.toHigh53 with ⟨o,u2⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1,y2⟩|⟨o,u2,v0,v1,y2⟩
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=h.byT74 0;obtain t|t:=ubS (ubj a) (by decide) 1;obtain j|j:=step53 p 1665;rcases h.cash67 with u0|⟨u0,y3⟩;exact FQ.f1 Y8 0 o u0;exact l0 K6 1 u5 u6 ay ie lm x s l o n t j y3;obtain u0|u0:=step53 k 213;exact q0 K5 0 ζ y h.bi ay ie lm x s l o m n t u0;exact q0 K5 1 ζ y u5 d h.bi ay lm x l o m n t u0;obtain j|j:=ubS u8 (by decide) 86;exact q0 K5 2 ζ y h.bi ya ie lm u3 s l o m n t j;obtain u0|u0:=step53 k 213;exact FQ.f7 Kf 0 u6 v8 ie u3 s l j u0;exact FQ.f11 K4 6 ζ y u5 d h.bi u3 s l o m n u0;rcases h.cash67 with t|⟨t,y0⟩;exact FQ.f1 Y8 0 o t;obtain j|j:=ubS (ubj a) (by decide) 1;obtain u0|u0:=step53 p 1647;obtain u1|u1:=step53 k 213;exact FQ.f14 Ko 0 ζ y h.bi un ay ie lm x s l m y0 j u0 u1;exact FQ.f14 Ko 1 ζ y u5 d h.bi un ay lm x l m y0 j u0 u1;obtain u1|u1:=step53 k 213;exact q0 K5 3 ζ y h.bi un ay ie lm x s l m n j u1;exact q0 K5 4 ζ y u5 d h.bi un ay lm x l m n j u1;obtain u0|u0:=ubS u8 (by decide) 86;obtain u1|u1:=step53 w 343;exact q0 K5 5 ζ y v4 d h.bi un ya hg x s m n j u1;exact FQ.f11 K4 7 ζ y h.bi un ie u3 s l m n u0 u1;obtain u1|u1:=step53 k 213;exact FQ.f7 Kf 0 u6 v8 ie u3 s l u0 u1;exact FQ.f11 K4 8 ζ y u5 d h.bi un u3 s l m n u1;exact FQ.f1 Y8 0 o v2
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;exact l0 K6 2 ζ y d h.bi u4 un lm x s l u2 v0 m;exact l0 K6 3 ζ y v4 d h.bi u4 un x v3 s l m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases h.ueM high.toHigh53 with ⟨n,v9⟩|n|⟨n,v9,y1,y4⟩|⟨n,v9,y1,y4⟩;exact FQ.f1 Y8 1 o n;exact l0 K6 4 ζ y d h.bi u4 un lm x s l u2 m n;exact l0 K6 5 ζ y d h.bi u4 un x s l u2 m v9 y1;obtain t|t:=step53 k 213;exact FQ.f8 Kp 0 v4 lm x s l u2 m t;exact FQ.f11 K4 9 ζ y d h.bi u4 un u3 s l u2 m t;exact FQ.f6 Kc 0 v4 d v3 v0 m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=ubS (ubj a) (by decide) 1;obtain t|t:=step53 p 1666;obtain j|j:=step53 k 213;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact FQ.f10 Kn 0 u5 u6 ay ie x u3 l v1 n t j;obtain j|j:=step53 k 213;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact q0 K5 7 ζ y u5 d h.bi u4 un ay lm x l m n j;obtain t|t:=ubS u8 (by decide) 86;obtain j|j:=step53 w 343;exact FQ.f6 Kc 1 ya hg x u2 n t j;exact FQ.f11 K4 10 ζ y h.bi u4 un ie u3 s l m t j;obtain j|j:=step53 k 213;exact FQ.f7 Kf 0 u6 v8 ie u3 s l t j;exact FQ.f11 K4 11 ζ y u5 d h.bi u4 un u3 s l m j;exact FQ.f6 Kc 2 ie v3 u2 m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;obtain n|n:=ubS (ubj a) (by decide) 1;obtain t|t:=step53 p 1666;obtain j|j:=step53 k 213;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact FQ.f10 Kn 0 u5 u6 ay ie x u3 l v1 n t j;obtain j|j:=step53 k 213;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact q0 K5 7 ζ y u5 d h.bi u4 un ay lm x l m n j;obtain t|t:=ubS u8 (by decide) 86;obtain j|j:=step53 w 343;exact FQ.f6 Kc 1 ya hg x u2 n t j;exact FQ.f11 K4 10 ζ y h.bi u4 un ie u3 s l m t j;obtain j|j:=step53 k 213;exact FQ.f7 Kf 0 u6 v8 ie u3 s l t j;exact FQ.f11 K4 11 ζ y u5 d h.bi u4 un u3 s l m j;exact FQ.f6 Kc 2 ie v3 u2 m u7
   ·exact l0 K6 6 ζ d h.q.ha h.bi h.so un ut lm la x v3 l u9
   ·exact l0 K6 7 ζ d h.q.ha h.bi h.so un ut lm la x v3 l u9
   ·exact l0 K6 8 ζ d u6 h.bi h.so un ut cm lm la x v3 u9
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x88y0r5
