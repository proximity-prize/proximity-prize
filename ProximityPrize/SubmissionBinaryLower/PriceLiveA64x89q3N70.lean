import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → l0
private def qA0:Int:=1245499678
private def qA1:Int:=279134692
private def qA2:Int:=2852354742
private def qA3:Int:=941800512
private def qA4:Int:=139567346
private def qA5:Int:=2983390360
private def qA6:Int:=418702038
private def qA7:Int:=518005977
private def qA8:Int:=642339898
private def qA9:Int:=3747763439
private def qB0:Int:=3124403652
private def qB1:Int:=165105082
private def qB2:Int:=1562201826
private def qB3:Int:=1888054809
private def qB4:Int:=6731153799
private def qB5:Int:=5354617699
private def qB6:Int:=6539110359
private def qB7:Int:=4686605478
private def qB8:Int:=1258703206
private def qB9:Int:=1284679796
private def qC0:Int:=950784646
private def qC1:Int:=172668659
private def qC2:Int:=345337318
private def qC3:Int:=4697488593
private def qC4:Int:=3135332692
private def qC5:Int:=4702999038
private def qC6:Int:=963509847
private def qC7:Int:=26367622236
private def qC8:Int:=82552541
private def qC9:Int:=262784977
private def qD0:Int:=788354931
private def qD1:Int:=247657623
private def qD2:Int:=1337324
private def qD3:Int:=629351603
private def qD4:Int:=2502263761
private def qD5:Int:=4551190569
private def qD6:Int:=1426177371
private def qD7:Int:=16597908016
private def qD8:Int:=16388419250
private def qD9:Int:=622749839
private def qE0:Int:=470900256
private def qE1:Int:=525569954
private def qE3:Int:=495315246
private def qE4:Int:=642339977
private def qE5:Int:=4924746974
private def qE6:Int:=1036012554
private def qE7:Int:=1567666346
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofE6463x120p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xp4,X1jn,X1d2,Xsf,X3i4],[2,2,2,-2,1]⟩,⟨[X1jo,X3i5,X3i6,Xek,X3i7,X3i8],[2,5,-1,-1,2,2]⟩,⟨[X6p,X1j,X3i9,Xup,X3ia,X3ib],[2,2,1,4,1,5]⟩]
private theorem Kg:FQ.allOk 5 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X1,X1y,X1sf,Xrx,X15w,X1ag,X1sg,X1ah],[6,4,2,2,2,3,3,3]⟩,⟨[Xw,Xqn,Xne,Xvg,Xvh,Xwc,X1j,X60],[3,1,2,-1,1,3,-5,-1]⟩,⟨[X1,X8g,X297,X2h,Xxi,X1sh,X1xy,Xlj],[8,3,9,4,6,1,3,6]⟩,⟨[X6p,Xsg,X2h,Xup,X1ne,Xo,X2lo,X2lp],[12,3,2,36,2,11,12,27]⟩]
private theorem K9:FQ.allOk 7 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,Xkd,X40,X2lq,X3ic],[28,12,2,4,4,4,-2,10,1]⟩,⟨[Xp5,X1sf,X1nf,X1si,X4b,X181,X2h,X3id,X3ie],[15,18,-15,3,2,2,11,15,27]⟩]
private theorem Ki:FQ.allOk 8 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1sj,X1ng],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,X182,Xhl,X1nh,X2lr],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[Xw,X7,X5,X1f,X183,Xwd,Xwe,X1ng,X1nh,X4b],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[X1,X7,Xpq,X13z,Xwf,Xtu,X1xz,X298,X10v,X299],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[Xnf,Xod,Xpr,X82,Xzm,X1sk,X1fb,Xi,X1sl,X1y0],[27,24,60,49,288,108,49,1039,3,27]⟩]
private theorem Ka:FQ.allOk 9 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[X29a,X0,X1,X5,X6k,X7,Xe,Xa,X8,Xk,Xf,X2e],[3,4278532113,8400,3383,802,6343334255,1868248715,qA6,1412700768,1868249517,19292111067,-7506789679]⟩,⟨[X29a,X0,Xc,X1,X7,Xe,Xa,X8,Xk,Xl,X2i,X1sm],[3,4278532113,6430713488,6430701488,12774039548,8298954008,qA6,1412700768,1868249517,12861397579,6430704491,5892661095]⟩]
private theorem Kj:FQ.allOk 11 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[X29a,X0,X9,X7,Xe,X8,X1y1,Xk,Xl,Xf,X1y2,X16,X1sn],[2,qA2,5163986805,4787159422,1803769062,qA3,qA1,qA0,12002786156,5743473335,qA1,8234474415,3060533145]⟩,⟨[Xlk,X0,X9,X1,Xg,X7,Xe,Xa,X8,Xk,X3r,X16,Xi],[2,qA2,qE5,5600,qD4,qB4,qA9,qA1,qA3,qA0,400,qB5,15713755318]⟩,⟨[Xlk,X0,X1,X7,Xe,Xa,X8,Xk,X3r,Xh,X1j,X15x,X29b],[6,8557064226,14774257722,25548079096,qD7,837404076,2825401536,3736499034,1200,14774240922,10948554236,12861408982,qB5]⟩,⟨[Xlk,X0,X1,X7,Xa,X8,Xk,Xr,X3r,Xh,Xyh,Xvi,X29b],[2,qA2,20277160912,qA5,qA1,qA3,28271061456,27025561778,400,3679247296,qD7,qA0,qD5]⟩,⟨[Xlk,X0,X9,X1,X7,Xe,Xa,X8,Xk,X3r,X16,Xyh,Xi],[1,qD6,2462373487,2502266561,2114445019,qD9,qA4,qE0,qD9,200,3928440730,qD4,12861405181]⟩,⟨[Xlk,X0,X1,X7,Xa,X8,Xk,X3r,Xh,X9y,X3if,X1j,Xel],[1,qD6,14689771025,1491695180,qA4,qE0,qD9,200,6390814217,3928440730,qB5,8961590320,qD5]⟩,⟨[Xlk,X0,X1,X7,Xa,X8,Xk,Xr,X3r,Xh,X16,X1jp,X1ai],[1,qD6,5587389887,1491695180,qA4,qE0,14135530728,13512780889,200,1839623648,qD5,qA9,qD9]⟩,⟨[Xlk,X0,X1,X7,Xe,Xa,X8,Xk,Xr,X3r,Xh,X16,X1fc],[2,qA2,7427016335,qB4,qA9,qA1,qA3,9532244261,8286744583,400,7427010735,qB5,qD4]⟩,⟨[Xlk,X0,X7,Xa,X8,Xk,X3r,Xh,Xi,Xng,X15y,X1so,X5l],[2,qA2,qA5,qA1,qA3,qA0,400,3679247296,27025561778,qD5,qA0,qD7,20277160912]⟩,⟨[Xlk,X0,X9,X5,X7,Xe,Xa,Xk,X3r,Xh,Xt3,X52,X1aj],[1,qD6,1036199318,8206972638,6042885749,qD5,qA4,1564550351,200,5354614899,3928440730,qE0,qB5]⟩,⟨[Xlk,X0,X9,X1,X7,Xe,Xa,Xk,X3r,Xi,Xng,X52,X1d3],[1,qD6,2462373487,6430707291,2114445019,qD9,qA4,1564550351,200,12861405181,1964220365,qE0,6430704491]⟩,⟨[Xlk,X0,X9,X5,X7,Xe,Xa,X8,Xk,X3r,Xh,Xt3,X1aj],[1,qD6,1036199318,8206972638,6042885749,qD5,qA4,qE0,qD9,200,5354614899,3928440730,qB5]⟩,⟨[Xlk,X0,X1,X7,Xe,Xa,X8,Xk,X3r,Xi,Xng,X29c,X3ig],[6,8557064226,16800,25548079096,qD7,837404076,2825401536,3736499034,1200,25722795158,qB5,27635649904,14774240922]⟩,⟨[Xlk,X0,X9,X1,X7,Xe,Xa,X8,Xk,X3r,Xi,Xng,X3ih],[6,8557064226,27635649904,16800,25548079096,qD7,837404076,2825401536,3736499034,1200,25722795158,qB5,12861408982]⟩]
private theorem K3:FQ.allOk 12 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xlk,X0,Xd,X7,Xh0,Xk,Xr,X15z,X8l,X3r,Xh,X16,Xvi,X2ls],[2,qA2,14537054192,qA5,161409628,16424656428,15165828122,161409628,39241688,400,840517132,20889324832,4245639470,5178235711]⟩,⟨[Xlk,X0,Xd,X7,Xh0,Xk,Xlz,X5f,Xgh,Xhm,Xi,X3f,Xac,Xhn],[2,qA2,3482896984,qA5,43684564,3600000958,10009398420,31249130464,16155080598,12467710512,27221912090,22460666848,8631504255,235450128]⟩,⟨[Xlk,X0,X7,X8,Xk,X5f,Xgh,Xhm,Xi,X3f,Xac,X1ak,X184,X1d4],[2,qA2,qA5,qA3,qA0,11788137658,10636410402,16992028002,25336766532,23576274916,qB6,5024421656,5368042542,qA4]⟩,⟨[Xlk,X0,Xc,X7,X8,Xk,Xlz,X5f,Xgh,Xi,X3f,Xac,X34,X2lt],[2,qA2,13770197940,qA5,qA3,qA0,8789207412,24971948776,6828193518,38520577650,14787067504,qB6,5024421656,qA4]⟩,⟨[Xlk,X0,X9,X5,X7,Xe,Xa,X15z,X3r,Xh,X5f,Xng,X2d,Xdn],[10,14261773710,11762353888,10010,46867268154,31950316354,1395673460,12861408982,25722819964,12861380982,-12861408982,13211499159,27114865228,22405862668]⟩,⟨[Xlk,X0,X9,X1,X7,Xa,X8,Xk,X5f,Xi,X3f,Xng,X1al,X1d3],[4,5704709484,9849493948,33195827232,5966780720,558269384,1883601024,2490999356,qA0,61409618148,2490998556,8479631299,qA0,31950316354]⟩,⟨[Xlk,X0,Xc,X5,Xd,X7,Xe,X8,Xh0,Xk,X3r,X5f,Xng,X1y3],[2,qA2,23310283218,31005165964,11723651464,19044241864,16060851504,qA3,qA1,qA0,27955895900,-13977947750,11196549297,14257082442]⟩,⟨[Xlk,X0,X9,X7,Xh0,Xk,Xh,Xlz,X5f,X2u,Xi,X3f,Xac,Xhn],[2,qA2,13901306976,qA5,43684564,3600000958,3482896984,3863781610,12812280034,3687370086,27221912090,24918913572,8631504255,235450128]⟩,⟨[Xlk,X0,X9,X1,X7,X8,Xk,X5f,Xcu,Xi,X3f,Xac,X1ak,X1d4],[2,qA2,887900376,10736085084,qA5,qA3,qA0,11788137658,6355617600,30704809074,23576274916,qB6,10392464198,qA4]⟩,⟨[Xlk,X0,X1,X7,X8,Xk,X5f,Xcu,Xi,X3f,Xac,X34,X184,X1sp],[2,qA2,11328018668,qA5,qA3,qA0,11788137658,6355617600,31000775866,23576274916,qB6,10688430990,10392464198,qA4]⟩,⟨[Xlk,X0,X7,X8,Xk,X5f,X2u,Xi,X3f,Xac,X34,Xp6,X25,X29d],[10,14261773710,14916951800,4709002560,6227498390,-6978367300,qC7,181371501566,91513752344,32695551795,13890721596,697836730,22462773368,7773345354]⟩,⟨[Xlk,X0,Xc,X1,X7,X8,Xk,X5f,Xi,X3f,Xac,Xp6,X2lu,X29e],[2,qA2,657946866,16318778924,qA5,qA3,qA0,24971948776,33496155994,49943897152,qB6,qA4,qC7,45907050954]⟩,⟨[Xlk,X0,X7,X8,Xk,X5f,X2u,Xi,X3f,Xac,Xp6,X25,X15y,X2lv],[14,19966483194,20883732520,6592603584,8718497746,-51441879008,45249104088,234473091958,78112655536,45773772513,976971422,112014067972,85892580114,41672164788]⟩,⟨[Xlk,X0,X7,X8,Xh0,Xk,X5f,X2u,Xi,X3f,Xac,X25,X2lw,X32],[2,qA2,qA5,qA3,qA1,qA0,-904148010,4170334466,30704809074,14873041444,4864302207,12906934166,1183282702,13544550598]⟩,⟨[Xlk,X0,X9,X7,X8,Xk,Xh,Xlz,X5f,X2u,Xi,X3f,Xac,X1y4],[6,8557064226,20614873660,8950171080,2825401536,3736499034,63642692976,11766083086,39485269638,12110539794,28471734246,80348364908,27991371837,837404076]⟩,⟨[Xlk,X9,X1,X7,Xe,Xa,X8,Xk,Xlz,X5f,Xu,Xi,Xvj,X1s],[2,5875531620,5600,qB4,qA9,qA1,qA3,qA0,qC0,2852353938,qD4,5704700274,-950785850,-2852354742]⟩]
private theorem K0:FQ.allOk 13 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xlk,X9,X1,X7,Xe,Xa,X8,Xk,Xlz,X5f,Xu,Xi,Xm0,X2n],[2,5875531620,5600,qB4,qA9,qA1,qA3,qA0,qC0,2852353938,qD4,5704700274,-936,950784914]⟩,⟨[Xlk,X1,X5,X7,Xe,Xa,X8,Xk,X7j,Xh,Xlz,X5f,Xu,Xqo],[2,5875537220,170831346,qB4,qA9,qA1,qA3,qA0,1901568892,5875531620,qC0,2852353938,qD4,950785850]⟩,⟨[Xlk,X0,X1,X7,Xa,X8,Xk,X3r,Xh,X5f,X1j,X1am,X3ii,X2lx],[2,qA2,21522660590,qA5,qA1,qA3,qA0,30704817076,qE5,-15352408338,25780062100,-15352408338,31950316354,qA9]⟩,⟨[Xlk,X0,X1,X7,X8,Xh0,Xk,Xh,X5f,Xcu,X1j,X1am,X3f,Xac],[2,qA2,50681630024,qA5,qA3,qA1,qA0,42736891860,19947524320,37533010194,-12032082786,19668389628,39895048240,4864302207]⟩,⟨[Xlk,X1,X7,Xe,Xa,X8,Xk,Xh,X5f,Xu,X1j,X1am,Xvj,X1s],[2,5875537220,qB4,qA9,qA1,qA3,qA0,qE5,qC0,4403833053,-6826323868,qC0,-950785850,-2852354742]⟩,⟨[Xlk,X1,X7,Xe,Xa,X8,Xk,Xh,X5f,Xu,X1j,X1am,Xm0,X2n],[2,5875537220,qB4,qA9,qA1,qA3,qA0,qE5,qC0,4403833053,-6826323868,qC0,-936,950784914]⟩,⟨[Xlk,X1,X7,Xe,Xa,X8,Xk,X7j,Xh,X5f,Xu,X1j,X1am,Xqo],[2,5875537220,qB4,qA9,qA1,qA3,qA0,1901568892,qE5,qC0,4403833053,-6826323868,qC0,950785850]⟩]
private theorem K8:FQ.allOk 13 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xlk,X0,X1,X7,X8,Xk,Xor,X5f,Xi,X3f,Xac,X34,Xp6,X2ly,X29f],[2,qA2,46484848316,qA5,qA3,qA0,qC7,24971948776,48579190690,49943897152,qB6,15083034696,qA4,qC7,45907050954]⟩,⟨[Xlk,X0,X1,X7,X8,Xk,Xor,X5f,Xi,X3f,Xac,X34,Xp6,X2lz,Xt3],[2,qA2,46484848316,qA5,qA3,qA0,qC7,24971948776,48579190690,49943897152,qB6,15083034696,qA4,qC7,45907050954]⟩,⟨[Xlk,X0,Xc,X1,X7,X8,Xk,Xyi,X3r,X5f,Xi,Xac,Xp6,X2m0,X1y5],[2,qA2,657946866,16318778924,qA5,qA3,qA0,19539428718,41870204756,-20935102178,33496155994,qB6,qA4,19539428718,45907050954]⟩]
private theorem Kh:FQ.allOk 14 C8=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x120p0r0:EvenRules53 64 ⟨8298956808,9790651988,-15352404537,3747763439,3928440730,-6430703689,-4551190569,0,1426177371,8893077176,139567346,470900256,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with j|j|j;exact FQ.f11 Kj 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.b0 h.so h.pay.pos l un erz j;exact l0 K3 0 ζ h.q.hc h.q.he.1 h.b0 h.so l h.pay.floor un ez erz az hz.hw j;exact FQ.f11 Kj 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos l un ez kwz j
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hi
  have t:=h.pay.pos
  have x:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases step53 k 2 with y|y;rcases h.vCases with l|⟨l,u0,o,u1,u2,u3⟩;exact l0 K3 1 ζ n h.q.he.1 s h.q.hr h.b0 h.so t x un hg hw l;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 K3 2 ζ n s h.b0 h.so t x un hg ie l o j;exact FQ.f5 Kg 0 h.q.hv.2 hw y l j;rcases splitGap53 h.q.hp (by decide) 0 with l|l;rcases splitMultiple53 hb0 (by decide) 0 with j|j;exact l0 K3 3 ζ n s h.b0 t x un uv hg ie y l j;exact q0 K0 0 ζ n h.q.hv.2 h.b0 h.pay.floor un uv av rb hg ie hw l j;rcases step53 k 3 with j|j;rcases h.vCases with m|⟨m,u4,u5,d,u6,u7⟩;exact l0 K3 4 ζ n h.q.he.1 s h.b0 h.so t x un hg hw y m;exact l0 K3 5 ζ n s h.b0 t x un hg ie l j m d;rcases splitGap53 h.q.hp (by decide) 1 with m|m;exact l0 K3 6 ζ n s h.b0 t x un uv hg ie hw j m;exact l0 K3 7 ζ n s h.b0 h.so t x un uv hg ie hw m
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitGap53 h.q.hp (by decide) 21 with u2|u2
  ·rcases step53 r 42 with m|m;exact FQ.f6 Yb 0 u4 u9 v7 hg ie lm m;rcases h.vCases with n|⟨n,u5,y9,w0,w1,w3⟩;rcases h.bucket hg with l|⟨l,y4⟩|⟨l,y4⟩|⟨l,y4⟩;rcases splitMultiple53 hb0 (by decide) 2 with y|y;exact FQ.f9 Ka 0 v0 u4 u9 v7 h.b0 h.so hg j u2 y;rcases h.mains60 high.toHigh53 with ⟨t,d⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩|⟨t,d,v1,u1,y6⟩|⟨t,d,v1,u1,y6⟩;rcases h.cash67 with s|⟨s,y7⟩;exact FQ.f1 Y8 0 t s;exact q0 K0 1 ζ o u9 h.b0 y0 un lm j u2 m n l y y7;exact q0 K0 2 ζ o h.b0 x un j u2 m n l y d v1 u1;exact q0 K0 3 ζ o v0 h.b0 x un lm j u2 n l y d u1;exact FQ.f7 K9 0 u4 u9 hg ie lm j u2 d;exact FQ.f7 K9 0 u4 u9 hg ie lm j u2 d;exact FQ.f6 Yb 1 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 2 v0 u4 u9 v7 lm u2 l;exact FQ.f6 Yb 3 v0 u4 u9 v7 lm u2 l;exact FQ.f7 K9 1 v0 u9 hg j v9 u2 n u5
  ·rcases h.vCases with m|⟨m,v4,w4,y5,w6,w7⟩
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;rcases splitMultiple53 hb0 (by decide) 2 with l|l;rcases splitGap53 h.q.hp (by decide) 25 with y|y;rcases step53 k 37 with t|t;rcases splitMultiple53 hb0 (by decide) 1 with s|s;exact FQ.f9 Ka 1 v0 u4 u9 v7 h.b0 h.so hg j y s;exact FQ.f8 Ki 0 u4 u9 v7 h.b0 h.so hg j t s;rcases step53 i 0 with s|s;exact FQ.f9 Ka 2 v0 u4 v7 h.b0 hg la j l y s;exact l0 K3 8 ζ o h.b0 u6 x un hg ie m l y t s;rcases h.highCash64 high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;rcases splitGap53 h.modT (by decide) 0 with s|s;exact q0 K0 4 ζ o v2 u4 h.b0 h.so u6 av hg ie j l t s;rcases step53 k 38 with u7|u7;exact l0 K3 9 ζ o v2 u4 h.b0 h.so u6 un hg ie y s u7;exact l0 K3 10 ζ o v2 u0 h.b0 h.so u6 un hg m l s u7;rcases step53 k 38 with s|s;exact l0 K3 11 ζ o v2 u4 h.b0 h.so u6 x un hg ie y s;exact q0 K0 5 ζ o v2 u0 h.b0 u6 x un j m n l t s;rcases splitGap53 (remAeps73 a) (by decide) 0 with s|s;exact FQ.f2 Y9 0 ay d s;rcases step53 r 52 with u7|u7;exact FQ.f9 Ka 3 u4 h.b0 h.so hg ie j l y d u7;rcases splitGap53 h.q.hp (by decide) 26 with v3|v3;exact l0 K3 12 ζ o u0 h.b0 h.so u6 x un hg m l u7 v3;exact l0 K3 13 ζ o v2 u0 h.b0 h.so u6 x un hg m l v3;exact q0 K0 6 ζ o v0 u4 u9 h.b0 h.so x y0 un hg j l v1;rcases h.mains60 high.toHigh53 with ⟨y,u3⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8⟩|⟨y,u3,y1,v8,y8⟩|⟨y,u3,y1,v8,y8⟩;rcases h.cash67 with t|⟨t,d⟩;exact FQ.f1 Y8 0 y t;exact q0 K0 7 ζ o v2 h.b0 y0 un ie lm j v5 m n l d;exact q0 K0 8 ζ o v2 u0 h.b0 x un j u2 m n l u3 v8;rcases h.highCash64 high.toHigh53 with ⟨t,d⟩|t|⟨t,d,v1,u1⟩|⟨t,d,v1,u1⟩;exact FQ.f1 Y8 1 y t;exact FQ.f7 K9 2 u0 j u2 m n u3 y1 t;exact q0 K0 9 ζ o u0 h.b0 x un j u2 m n l u3 v1 u1;rcases step53 i 0 with s|s;rcases step53 a 18 with u7|u7;rcases splitGap53 (remAeps73 a) (by decide) 8 with v3|v3;rcases splitGap53 h.q.hp (by decide) 25 with u8|u8;rcases step53 a 14 with y2|y2;rcases splitGap53 (remAeps73 a) (by decide) 6 with y3|y3;rcases splitGap53 h.q.hp (by decide) 24 with v6|v6;exact q0 K0 10 ζ o h.b0 x un j v5 m n l u3 u1 s v6;exact FQ.f14 Kh 0 ζ o u0 h.b0 x un ay j m n l u3 u1 y3 v6;rcases step53 r 50 with v6|v6;exact FQ.f8 Ki 1 ya hg j v5 m u3 s y3 v6;exact q0 K0 11 ζ o v0 u0 h.b0 x un j m n l u1 y2 v6;exact q0 K0 12 ζ o h.b0 x un j v5 m n l u1 s u8 y2;exact FQ.f14 Kh 1 ζ o u0 h.b0 x un ay j m n l u3 u1 v3 u8;rcases step53 w 93 with u8|u8;exact FQ.f14 Kh 2 ζ o v0 u0 h.b0 x un ya hg j m l u1 v3 u8;exact FQ.f7 K9 3 j v5 m n u3 s u7 u8;rcases step53 p 52 with v3|v3;exact FQ.f9 Ka 4 y0 j v5 m n l u3 s u7 v3;rcases step53 e 0 with u8|u8;exact FQ.f3 Ya 0 u0 m u3 u8;exact q0 K0 13 ζ o h.b0 x y0 un j v5 m n l s u7 u8;exact FQ.f3 Ya 1 v0 m u3 s;exact q0 K0 14 ζ o v2 h.b0 x un ie lm j v5 m n l v8;exact q0 K0 14 ζ o v2 h.b0 x un ie lm j v5 m n l v8;exact q0 K0 15 ζ v2 u0 h.b0 h.so u6 x un lm j v9 m n u5;exact q0 K8 0 ζ v2 u0 h.b0 h.so u6 x un lm j v9 m n u5;exact q0 K8 1 ζ u0 u4 h.b0 h.so u6 x un cm ie lm j v9 u5
   ·rcases h.bucket hg with n|⟨n,u5⟩|⟨n,u5⟩|⟨n,u5⟩;rcases splitMultiple53 hb0 (by decide) 2 with l|l;rcases step53 w 76 with y|y;rcases splitMultiple53 hb0 (by decide) 1 with t|t;exact FQ.f5 Kg 1 hg hw j v4 y5 t;exact q0 K8 2 ζ o u0 h.b0 u6 x un hg ie j m v4 y t;exact FQ.f5 Kg 2 j v4 y5 n l y;exact q0 K8 3 ζ o u0 h.b0 x y0 un ie j u2 m v4 n l;exact q0 K8 4 ζ u0 h.b0 h.so u6 x un ie j v9 m v4 n u5;exact q0 K8 5 ζ u0 h.b0 h.so u6 x un ie j v9 m v4 n u5;exact q0 K8 6 ζ u0 h.b0 h.so u6 x un cm ie j v9 m v4 u5
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x120p0r0

section ProofsLocalPay71PriceProofE6463x233p0r15
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xw,X29g,X29h,X3ij],[2,1,3,2]⟩,⟨[Xw,X2m,Xi7,Xhd],[3,1,1,2]⟩]
private theorem Kk:FQ.allOk 3 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X1ni,X1nj,X1nk,X3ik],[1,1,2,1,1]⟩,⟨[X1,X7,Xpq,Xj8,Xi,X8n],[4,1,1,1,3,2]⟩]
private theorem Kd:FQ.allOk 5 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xw,X3il,X3im,X3in,X29i],[8,1,2,2,2]⟩,⟨[Xw,X7,X7y,X7f,X60,X7z],[2,1,1,-3,1,1]⟩,⟨[X185,X1nl,Xsf,X60,X1nm],[1,1,-5,1,1]⟩]
private theorem Ke:FQ.allOk 6 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xwg,X1nn,X1y6,X3io,X3ip],[5,7,3,3,1,1,1,-3,1,5,1]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,Xwg,X1nn,X1y6,X29j,X3iq],[5,21,9,9,3,3,8,-9,3,2,5]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,Xhl,X3ir,X3is,X3it,X3iu],[7,7,3,3,1,1,1,1,1,4,2]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,Xwg,X1nn,X1y6,X3iv,X3iw],[2,14,6,6,2,2,2,-1,1,3,2]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,Xwg,X1nn,X1y6,X1jq,X3ix],[15,21,9,9,3,3,8,-4,3,2,5]⟩]
private theorem Kb:FQ.allOk 10 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[X1d5,X3,X1,X5,X6,Xe,X4,X1z,X20,Xm,Xf,Xi8,X2e,X2d],[2,qB0,4627600696,13289940262,418701624,400,qA1,82552741,262784577,qB1,16223314408,262784577,-6993442304,690675036]⟩,⟨[X1d5,X3,X1,Xg,X6k,X6,X4,X8,X2,X1z,Xf,X4i,X2h],[12,18746421912,27765601776,4842647771,7005434603,2512212144,1674808152,3153419724,990630492,2072023908,44521780742,13938920212,53808736198]⟩,⟨[X1d5,X3,X1,X5,X6,X4,X8,X2,X1z,X20,Xf,X2e,Xp7,X32],[1,qB2,2403916266,6825202367,209351012,qA4,qC9,qC8,qC8,90116118,8284326263,-3586837670,90116118,90116518]⟩,⟨[X1d5,X3,Xc,X1,X5,X7,Xe,X4,X8,X2,X20,Xi8,X2e,X1sq],[3,qB7,16058208926,7569453480,2886069775,7401052027,8029105063,qA6,qD0,qD1,qA7,qA7,14092465779,8524420309]⟩,⟨[X1d5,X3,X1,X5,X6,Xe,X4,X8,X2,X20,Xf,Xi8,X2e,X1sq],[1,qB2,2313800348,6314759567,209350812,200,qA4,qC9,qC8,qC1,8029104463,qC1,-3331615870,165105282]⟩,⟨[X1d5,X3,X1,X5,X6,X4,X8,X2,X20,Xf,Xi8,X2e,Xe8,Xwh],[10,15622018260,17606977233,65624167900,2093510120,1230568378,2627849770,825525410,1726686590,81529334745,2139453295,-31252347175,7016969985,qC8]⟩,⟨[X1d5,X3,X5,X7,Xe,X4,X8,X2,X20,Xl,Xf,X2e,Xe8,Xvk],[47,73423485822,403591453442,26259375502,36098873066,2173784070,12350893919,3879969427,8115426973,31188191419,342974963616,-34475375905,145390414747,2192940596]⟩]
private theorem K7:FQ.allOk 13 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[X1d5,X3,X5,X6,Xe,X8,X8j,X2,X20,X2m1,Xl,Xf,Xi8,X16,X3iy],[1,qB2,3248386959,95321402,114029610,qC9,qA4,qC8,qC1,2192600550,3573566120,4481076279,312236005,4601613414,2192600550]⟩,⟨[X1d5,X3,Xc,X1,X4a,X7,Xe,X4,X8,X2,X1z,X2m1,X2i,X3iz],[4,6248807304,32776838980,1070083425,4267419047,8906046111,9743450159,558269384,1051139908,330210164,690674636,9394977186,9022521215,9394977186]⟩]
private theorem Kl:FQ.allOk 14 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xos,X3,Xc,X1,X4a,X6,X4,X8,X2,X1z,X79,Xxj,X4b,Xi,X2m2],[2,qB0,qD8,4988064768,16388420290,418702024,qA1,qE1,qB1,qC2,4698825917,qD2,360464472,19486900318,qC3]⟩,⟨[Xos,X3,X1,X6,Xe,X4,X8,X1e,X2,X1z,X79,Xxj,X4b,Xi,X2m3],[1,qB2,10688242009,209350752,260,qA4,qC9,8194209625,qC8,qC1,668662,668662,8374441601,9743449119,1748360516]⟩,⟨[Xos,X3,Xc,X1,X6,Xe,X4,X8,Xk,X1w,X1z,X79,Xxj,X1j,X2m2],[2,qB0,qD8,4988064768,58237552,360464472,qA1,690675036,15337281182,15667491346,qC2,4698825917,qD2,18045042430,qC3]⟩,⟨[Xos,X3,Xc,X1,X6,X4,X8,X1z,X79,Xxj,X1j,X15x,Xo,X65,X2m3],[1,qB2,8194209625,10688242529,209351012,qA4,345337518,qC1,668662,668662,9743450159,8194210145,qB1,8374442381,1748360776]⟩,⟨[Xos,X3,X1,X6,X4,X8,X1z,X79,Xxj,Xh,X1y7,X4b,X1j,Xo,X1sq],[2,qB0,21376486098,418702024,qA1,690675036,qC2,qD2,qD2,1040,qC3,16748884762,19486899278,330210164,16388420290]⟩,⟨[Xos,X3,Xc,X1,X6,Xe,X4,X8,X2,X1z,X79,Xxj,X1y7,Xn0,Xi],[2,qB0,qD8,20655556114,58237552,360464472,qA1,qE1,qB1,qC2,qD2,qD2,qC3,15667491346,18045042430]⟩,⟨[Xos,X3,Xc,X7,Xe,X4,X8,X1z,X79,Xxj,X1y7,X92,X25,X1j,Xo],[2,qB0,qD8,7775508121,8194210145,qA1,690675036,qC2,qD2,qD2,qC3,7833745673,2787443353,-13289940262,330210164]⟩,⟨[Xos,X3,Xc,X5,Xd,X7,Xe,X4,X8,X1e,X1w,X1z,X79,Xxj,Xjp],[1,qB2,3496721032,13668107185,3900674028,4668369817,4877720829,qA4,345337518,qC3,qB1,qC1,668662,668662,6423825188]⟩,⟨[Xos,X3,Xc,Xd,X6,Xe,X4,X8,X2,X1z,X79,Xxj,X1y7,X5l,Xj9],[2,qB0,qD8,18045042430,58237552,360464472,qA1,qE1,qB1,qC2,qD2,qD2,qC3,38700598544,15667491346]⟩,⟨[Xos,X3,Xc,X1,X6,Xe,X4,X8,X6z,X1z,X20,X79,Xxj,Xh,X16,X3j0],[3,qB7,51485087438,34384555715,87356328,540696708,qA6,qE6,qB1,352900895,qB1,4706391606,2005986,26902458563,23501237019,4704385620]⟩,⟨[Xos,X3,Xc,X5,X7,Xe,X4,X8,X2,X1z,Xxj,X9a,X1p,X1fd,X3j1,X3j2],[1,qB2,6634315436,3104573789,4264230555,1950430407,qA4,qC9,qC8,qC1,2927290422,1261575580,-1358158889,1463645211,105151991,96583309]⟩,⟨[Xos,X3,X5,X0,X7,X4,Xk,X2,X1z,Xxj,Xh,X9a,X1p,X1fd,X2m4,X3j3],[4,6248807304,139280122960,21963304916,54623670392,558269384,2102279816,1381350072,690674636,27012282924,67331774716,27730537220,-13504804138,2642575117,21727132690,36189037998]⟩,⟨[Xos,X3,Xc,X5,X7,Xe,X4,X8,X2,X1z,Xxj,X9a,X1p,X1fd,X3j4,X3j5],[2,qB0,13689238836,6209147578,8528461110,3900860814,qA1,qE1,qB1,qC2,6064884826,2523151160,-3031773751,3032442413,210303982,298318609]⟩,⟨[Xos,X3,Xc,X5,X7,Xe,X4,X8,X2,X1z,Xxj,X9a,X1p,X1fd,X2m5,X3j6],[2,qB0,12848022908,6209147578,8528461110,3900860814,qA1,qE1,qB1,qC2,6064884826,2523151160,-3031773751,2927290422,210303982,508622591]⟩,⟨[Xos,X3,Xc,X5,X7,Xe,X4,X8,X2,X1z,Xxj,X9a,X1p,X1fd,X3j7,X3j8],[2,qB0,13689238836,6209147578,8528461110,3900860814,qA1,qE1,qB1,qC2,6064884826,2523151160,-3031773751,3032442413,210303982,298318609]⟩,⟨[Xos,X3,Xc,X5,X0,X7,Xe,X4,X8,X2,X1z,Xxj,X9a,X1p,X1fd,X3j9],[1,qB2,7265227382,3525181753,630911946,4053926573,2371038371,qA4,qC9,qC8,qC1,3137594404,946119607,-1568462871,1568797202,8568682]⟩]
private theorem K1:FQ.allOk 15 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xos,X3,Xc,X1,X5,X7,Xe,X4,X8,X2,X1z,X79,Xxj,X1fd,X3ja],[3,qB7,16748883202,7569453480,4267419047,7746389345,8374442381,qA6,qD0,qD1,qA7,1577031553,7835751659,3129360053,7833745673]⟩,⟨[Xos,X3,Xc,Xd,X6,X8j,Xk,X20,X79,X64,X1p,X6f,Xi,X1jr,X1js,X80],[6,9373210956,17574964822,2121938655,1256106072,319397799,4189432278,1036011954,1135046384,19024407992,61018665114,4828227876,56338762299,22127881392,65248597792,518006277]⟩,⟨[Xos,X3,Xc,X5,Xd,X6,X8,X2,X1z,X79,X1p,Xu,X1jr,X1js,Xll,Xp8],[3,qB7,494912341,20209945430,8131872924,628053036,qD0,qD1,qA7,23577196,14137368457,7316141179,9432102708,28272730928,12043858267,209351019]⟩,⟨[Xos,X3,Xc,X6,X8,X2,X1z,X79,X64,X1p,Xi,X1jr,X1js,X34,X10w,Xt4],[3,qB7,26694916007,628053036,qD0,qD1,qA7,23577196,11773509913,37684388283,35254622952,9432102708,28272730928,1837252095,209351019,4457368734]⟩,⟨[Xos,X3,Xc,X6,X8,X2,X20,X79,X1p,Xi,X1jr,X1js,X34,Xry,Xll,Xvl],[6,9373210956,18069302275,1256106072,1576709862,qE3,1036011954,47154392,28274736914,35188716165,18864205416,56545461856,15448014103,15668294312,38719998892,qA6]⟩,⟨[Xos,X3,Xc,X8,X8j,X2,X20,X79,X1p,X6f,Xi,X1jr,X1js,Xax,X2m,X25],[6,9373210956,34459225884,1576709862,4052578,qE3,1036011954,39049236,-3126692958,15684504624,66794215934,18839889948,56480620608,416675749,1256106072,13995943290]⟩,⟨[Xos,X3,Xd,X6,X8,X2,X20,X79,Xh,X64,X1p,X6f,Xi,X1jr,X1js,Xqp],[1,qB2,5029316564,209351012,qC9,qC8,qC1,473083552,3091332925,3241711954,10595641251,1230568378,1622800670,4539707696,13146039536,qA4]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X2,X1z,X79,X64,X9a,X1p,Xi,X2m6,Xke],[3,18317011742,2865067860,6969222102,2892889518,qA6,qD0,qD1,qA7,3132296876,3913424323,2352192810,9388080159,8250021165,-1566148438,-4686605478]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X2,X1z,X1y8,X79,X64,X9a,X1p,Xi,X2m7],[3,18317011742,2865067860,6969222102,2892889518,qA6,qD0,qD1,qA7,qB7,11839836,3913424323,2352192810,9388080159,8250021165,-1566148438]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X2,X1z,X1y8,X79,X64,X9a,X1p,Xi,X2m8],[3,18317011742,2865067860,6969222102,2892889518,qA6,qD0,qD1,qA7,3120457040,3144136712,3913424323,2352192810,9388080159,8250021165,1566148438]⟩,⟨[Xos,X3,Xc,X1,X7,Xe,X4,X8,X1z,X79,Xxj,X1p,X1j,Xr4,Xo,X1fd],[5,7811009130,40971048125,4782010127,15521897466,16568652526,697836730,1726687590,863343295,17137364,15670834656,-7833745673,-17557359309,-7833745673,825525410,7826848646]⟩,⟨[Xos,X3,Xc,X1,X6,X8,X20,X79,X1p,Xu,X1j,Xr4,Xo,X1jr,X1js,Xp8],[3,qB7,24582628875,3911985343,628053036,qE6,qA7,23577196,14137368457,19359999446,-48209647307,11525852290,qE3,9432102708,28272730928,209351019]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X20,X79,X1p,Xu,X1j,Xr4,Xo,X2m6,Xke],[3,24582628875,9130684993,4617029292,5245082328,qA6,qE6,qA7,3132296876,1561231513,7826848646,-23057373419,1043225536,qE3,-1566148438,-4686605478]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X20,X1y8,X79,X1p,Xu,X1j,Xr4,Xo,X2m7],[3,24582628875,9130684993,4617029292,5245082328,qA6,qE6,qA7,qB7,11839836,1561231513,7826848646,-23057373419,1043225536,qE3,-1566148438]⟩,⟨[Xos,Xc,X1,X7,Xe,X4,X8,X1z,X1y8,X79,X1p,Xu,X1j,Xr4,Xo,X2m8],[3,24582628875,9130684993,4617029292,5245082328,qA6,qE6,qA7,3120457040,3144136712,1561231513,7826848646,-23057373419,1561231513,qE3,1566148438]⟩]
private theorem K2:FQ.allOk 15 Cg=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x233p0r15 {P:ℤ} (hp0:2048≤P):EvenRules53 P ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.zeros60 with ⟨s,m⟩|⟨s,m⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩|⟨s,m,t,o⟩;exact q0 K7 0 ζ n d u0 h.bi h.so x yn ay ezr erz az l s;rcases step53 e 0 with j|j;exact q0 K7 1 ζ n d h.q.hr h.q.hs h.bi x y ut yn erz kz j;exact q0 K7 2 ζ n d u0 h.bi x y ut yn ay erz l m j;rcases splitMultiple53 hwke (by decide) 0 with j|j;exact FQ.f5 Kd 0 u1 l m t j;exact q0 K7 3 ζ n u1 d u0 h.b0 h.so x y ut ay az l j;rcases splitMultiple53 hwke (by decide) 0 with j|j;exact FQ.f5 Kd 0 u1 l m t j;exact q0 K7 4 ζ n d u0 h.bi h.so x y ut ay erz az l j;rcases splitMultiple53 hwke (by decide) 0 with j|j;exact FQ.f5 Kd 0 u1 l m t j;exact q0 K7 4 ζ n d u0 h.bi h.so x y ut ay erz az l j;exact q0 K7 5 ζ n d u0 h.bi x y ut ay erz az l m o;exact q0 K7 6 ζ n u0 h.b0 h.so x y ut ay ez erz l m o;exact FQ.f14 Kl 0 ζ n u0 h.bi h.so y h.pay.floor ut ay hmin ez erz az hz.hw l;exact FQ.f14 Kl 1 ζ n u1 d h.q.hK h.b0 h.so x y ut yn hmin kwz l
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have t:=h.pay.pole.1
  have x:=h.q.he.2
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  refine LB fun ζ=>?_
  rcases splitMultiple53 hb0 (by clear ζ;omega) 0 with y|y;rcases step53 w 0 with o|o;rcases h.vCases with l|⟨l,u5,u1,u2,u6,u0⟩;rcases splitMultiple53 hb0 (by clear ζ;omega) (-1) with j|j;exact j0 K1 0 ζ n x d h.q.hK h.bi s t ut yn hmin hg o l j;exact j0 K1 1 ζ n d h.bi h.so s t re ut yn hmin hg o l j;rcases step53 w (-1) with j|j;rcases splitMultiple53 hb0 (by clear ζ;omega) (-1) with m|m;exact j0 K1 2 ζ n x d h.bi h.so s t un uk yn hmin hg l m;exact j0 K1 3 ζ n x d h.bi s t yn hmin hg l u1 u0 j m;rcases splitMultiple53 hwke (by decide) 0 with m|m;exact FQ.f3 Kk 0 x u2 j m;exact j0 K1 4 ζ n d h.bi s t yn hmin hg ie y o l u0 m;rcases step53 i 0 with l|l;rcases step53 k 0 with j|j;exact FQ.f5 Kd 1 h.q.hv.1 h.b0 h.so o l j;rcases h.vCases with m|⟨m,u7,u8,u9,v0,u3⟩;exact j0 K1 5 ζ n x d h.bi h.so s t ut yn hmin hg y j m;exact j0 K1 6 ζ n x h.b0 h.so s t yn hmin hg y o l m u3;rcases step53 k (-1) with j|j;exact j0 K1 7 ζ n x h.q.hv.1 h.q.hv.2 h.b0 h.so s t re uk yn hmin hg j;exact j0 K1 8 ζ n x h.q.hv.2 h.bi h.so s t ut yn hmin hg y l j;exact j0 K1 9 ζ n x d h.bi h.so s t av yn ay hmin hg ie hw y
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.he.2
  have l:=high.eq
  have t:=h.pay.pole.1
  have o:=h.q.hc
  have u0:=h.pay.pos
  have u2:=h.q.hv.1
  have u7:=h.q.hi
  have u8:=h.q.hv.2
  have v0:=high.w2
  have v2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  refine LB fun ζ=>?_
  rcases h.vCases with s|⟨s,u5,y7,y8,y4,v1⟩;rcases splitMultiple53 hb0 (by clear ζ;omega) 2 with m|m;rcases splitMultiple53 hrp (by decide) (-206) with n|n;rcases splitMultiple53 h.hd (by decide) 128 with x|x;exact FQ.f10 Kb 0 j u2 u8 v2 h.b0 h.so hg l m n x;rcases splitMultiple53 htri (by decide) 411 with d|d;exact FQ.f10 Kb 1 j u2 u8 v2 h.b0 h.so hg l m x d;rcases splitMultiple53 hgap (by decide) 207 with u9|u9;exact j0 K1 10 ζ o j u2 h.b0 h.so u0 t ut yn hg la l m d u9;rcases splitMultiple53 h.hd (by decide) 129 with u6|u6;exact FQ.f10 Kb 2 j u2 u8 v2 h.b0 h.so l m d u9 u6;rcases splitMultiple53 hgre (by decide) (-414) with y2|y2;rcases splitMultiple53 hkpe (by decide) 312 with v4|v4;exact j0 K1 11 ζ o u2 v2 h.b0 u0 un ut yn hg ie la l m u6 v4;rcases splitMultiple53 hgap (by decide) 209 with v5|v5;exact j0 K1 12 ζ o j u2 h.b0 h.so u0 t ut yn hg la l m v4 v5;rcases splitMultiple53 h.hd (by decide) 130 with v6|v6;exact FQ.f6 Ke 0 j m v4 v5 v6;rcases splitMultiple53 hgap (by decide) 210 with v7|v7;exact j0 K1 13 ζ o j u2 h.b0 h.so u0 t ut yn hg la l m v6 v7;rcases splitMultiple53 hkpe (by decide) 315 with v8|v8;exact FQ.f10 Kb 3 j u2 u8 v2 h.b0 h.so hg l m v7 v8;rcases splitMultiple53 hgap (by decide) 211 with v9|v9;exact j0 K1 14 ζ o j u2 h.b0 h.so u0 t ut yn hg la l m v8 v9;exact j0 K1 15 ζ o j u2 v2 h.b0 h.so u0 t ut yn hg la l m v9;exact FQ.f10 Kb 4 j u2 u8 v2 h.b0 h.so hg l m u6 y2;exact j0 K2 0 ζ o j u7 u2 h.b0 h.so u0 t ut yn hmin hg m n;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.mains60 high.toHigh53 with ⟨x,y⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1,y0⟩|⟨x,y,u4,u1,y0⟩;rcases h.cash67 with d|⟨d,v3⟩;exact FQ.f1 Y8 0 x d;exact j0 K2 1 ζ o j u8 h.bi h.pay.floor un ay hmin lm l high.w5 s m n v3;exact j0 K2 2 ζ o j u2 u8 h.bi t ut yn hmin l v0 m n u4 u1;rcases h.highCash64 high.toHigh53 with ⟨d,v3⟩|d|⟨d,v3,y3,y1⟩|⟨d,v3,y3,y1⟩;exact FQ.f1 Y8 1 x d;exact j0 K2 3 ζ o j h.bi t ut yn hmin lm l s m n y u1 d;exact j0 K2 4 ζ o j h.bi t ut ay hmin l s m n y v3 y3 y1;rcases step53 b 0 with u9|u9;rcases step53 i 0 with u6|u6;exact j0 K2 5 ζ o j t h.pay.floor ut ay hmin l high.w5 s m n y1 u9 u6;exact FQ.f3 Kk 1 j s y u6;exact FQ.f4 Yc 0 j h.bi s y u9;exact j0 K2 6 ζ o u8 h.bi t ut ay hmin ie lm l high.w5 s m n u1;exact j0 K2 6 ζ o u8 h.bi t ut ay hmin ie lm l high.w5 s m n u1;exact j0 K2 7 ζ j u7 h.b0 h.so u0 t ut yn hmin lm la l s n u3;exact j0 K2 8 ζ j u7 h.b0 h.so u0 t ut yn cm hmin lm la l s n;exact j0 K2 9 ζ j u7 h.b0 h.so u0 t ut yn cm hmin lm la l s u3;rcases splitMultiple53 hb0 (by clear ζ;omega) 2 with m|m;exact j0 K2 10 ζ o j u7 h.b0 h.so u0 t yn hmin hg l s u5 v1 m;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.mains60 high.toHigh53 with ⟨x,y⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1⟩|⟨x,y,u4,u1,y0⟩|⟨x,y,u4,u1,y0⟩;exact FQ.f1 Y8 1 y4 x;exact j0 K2 11 ζ o j u7 h.bi t ay hmin l v0 s u5 v1 m n u1;exact FQ.f6 Ke 1 j u7 v0 s u5 u4;exact FQ.f6 Ke 2 ie v0 s u5 y;exact FQ.f6 Ke 2 ie v0 s u5 y;exact j0 K2 12 ζ j u7 h.b0 h.so u0 t ay hmin l v0 s u5 v1 n u3;exact j0 K2 13 ζ j u7 h.b0 h.so u0 t ay cm hmin l v0 s u5 v1 n;exact j0 K2 14 ζ j u7 h.b0 h.so u0 t yn cm hmin l v0 s u5 v1 u3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x233p0r15

section ProofsLocalPay71PriceProofE6463x88y0r5
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[X1,X3jb,X3jc],[1,1,1]⟩,⟨[Xw,X3jd,X3je],[1,1,1]⟩]
private theorem Km:FQ.allOk 2 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩,⟨[Xp5,X1jt,X1nf,X3jf,X29k,X3jg,X3jh],[2,6,-3,1,2,1,4]⟩,⟨[X185,X1nl,X1nm,Xsf,X60],[1,1,1,-5,1]⟩]
private theorem Kc:FQ.allOk 6 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X1,X1y,Xba,Xoe,X29l,Xkt,X3ji,Xxk],[10,4,6,2,5,8,2,10]⟩]
private theorem Kf:FQ.allOk 7 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xw,Xiz,Xkf,X3jj,Xvm,Xxl,X4b,Xxk],[7,2,6,3,4,3,3,6]⟩]
private theorem Kp:FQ.allOk 8 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xrz,Xhl,X2m9,X2ma],[5,7,3,3,1,1,6,-3,1,5]⟩]
private theorem Kq:FQ.allOk 9 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[X1,X7,X1y9,X29m,X40,X3jk,Xr5,X3jl,X29n,X3jm,X3jn],[111,289,35,289,80,20,240,9,35,9,360]⟩]
private theorem Kn:FQ.allOk 10 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xp9,X0,X1,X5,Xg,Xe,Xk,X19,X1r,X1fe,X16,X8n],[1,qD3,850095953,914917431,282986471,qE7,1284680275,200,qE4,200,938522729,616154922]⟩,⟨[Xp9,X0,Xc,X1,X6,Xe,Xk,X19,X1fe,X16,Xi,Xn0],[1,qD3,qE4,2417762378,925326448,qA8,642340298,200,200,1863849177,2786388361,1234497974]⟩,⟨[Xp9,X0,Xc,X1,X6,Xa,Xk,X1fe,X186,X1j,X15x,Xel],[1,qD3,qE4,5566291351,qE7,200,qA8,200,2493200380,5355747953,1863849177,2506189075]⟩,⟨[Xp9,X0,Xc,X1,X6,Xe,Xk,X19,Xr,X1fe,X16,Xyh],[1,qD3,qE4,2417762378,925326448,qA8,3428728659,200,2786388361,200,1863849177,1234497974]⟩,⟨[Xp9,X5,X7,Xe,Xk,X19,X1ya,X1fe,Xh,Xt5,X5l,X29o],[3,5205550741,322367807,5025366845,1927020894,600,qB3,1888055409,1171327220,1246600190,7497099776,3098347151]⟩,⟨[Xp9,X1,X5,X7,Xe,Xk,X19,X1ya,X1fe,Xt5,X2mb,X1sr],[3,6325772556,4034223521,322367807,5025366845,1927020894,600,qB3,1888055409,1246600190,1171327220,1927019931]⟩,⟨[Xp9,X0,X9,X1,X6,X7x,Xem,Xwi,Xjq,Xi,Xzn,X9z],[2,qB8,1284679638,4709183722,qC4,qB9,705510415,5138718784,642340298,10711495906,qA8,3627334710]⟩,⟨[Xp9,X0,X6,Xk,Xh,X7x,Xem,Xwi,Xi,X5h,X1ss,X2mc],[7,4405461221,10973664422,4496382086,7570852148,9306978321,8817122195,37227911884,29919383523,1400,6546724655,11357323690]⟩,⟨[Xp9,X0,X9,X1,X6,Xk,X7x,Xem,Xwi,Xi,X5h,X9z],[2,qB8,1284679638,4709183722,qC4,1284680596,qB9,705510415,5138718784,10711495906,400,3627334710]⟩,⟨[Xp9,X0,X1,X6,Xa,Xk,X7x,Xem,Xwi,X34,Xi,X9z],[2,qB8,5565636814,qC4,400,qB9,qB9,705510415,5138718784,428226546,11139722452,3627334710]⟩,⟨[Xp9,X0,X6,Xa,Xk,Xh,X7x,Xem,Xwi,Xi,X1ss,X2mc],[7,4405461221,10973664422,1400,4496379286,7570852148,9306978321,8817122195,37227911884,29919383523,6546724655,11357323690]⟩,⟨[Xp9,X0,X9,X1,X6,Xa,Xk,X7x,Xem,Xwi,Xi,X9z],[2,qB8,1284679638,4709183722,qC4,400,qB9,qB9,705510415,5138718784,10711495906,3627334710]⟩]
private theorem K4:FQ.allOk 11 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[Xp9,X5,X7,Xk,X19,X1ya,X1fe,X1ff,Xhx,Xt5,X3jo,X1yb,X25],[2,9389971474,6915400998,1284680596,400,qB8,11309437296,5025366845,-5025366845,2506189075,2569359750,3740686891,5833551986]⟩,⟨[X1,X7,X1y9,X29m,X3jp,X29p,X3jq,Xr5,Xjq,X2md,X29n,X3jr,X3js],[59,6,15,6,50,180,60,160,3,15,15,3,3]⟩,⟨[Xp9,X0,X1,X6,Xa,Xk,Xr6,Xhx,Xem,Xwi,X3jt,X1yc,Xi],[3,qB3,5401244522,qC5,600,1927019694,3740687049,13149080841,3778766655,11335412886,1889235502,37784192,16029459667]⟩,⟨[Xp9,X0,Xc,X1,X6,Xa,Xk,Xhx,Xu,Xem,Xwi,X1j,X1no],[1,qD3,qE4,2430160087,qE7,200,qA8,1889235581,3136131264,1259588885,3778470962,-7188777103,1889235581]⟩,⟨[Xp9,X0,X1,X6,Xa,Xk,Xr6,Xhx,Xem,Xwi,X34,Xi,X29q],[3,qB3,4437734675,qC5,600,1927019694,4704196896,15076100535,3778766655,11335412886,925725655,16992969514,qC6]⟩,⟨[Xp9,X0,X1,X6,Xa,Xk,Xhx,Xem,Xwi,X34,Xi,X2me,X1yc],[3,qB3,9141931571,qC5,600,1927019694,5667706743,3778766655,11335412886,5629922551,12288772618,3740687049,9408393792]⟩,⟨[Xp9,X1,X3,X6,Xe,Xk,X19,Xr6,X1ff,Xhx,Xu,X3ju,X5r],[24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-5034824024,-15104438472]⟩,⟨[Xp9,X1,X3,X6,Xe,Xk,X19,Xr6,X1ff,Xhx,Xu,X3jv,Xs0],[24,36757510779,2528271386,3467319845,26303594021,15416167152,4800,11489620229,3926539219,28014050082,1904354478,-11200,5034812824]⟩,⟨[Xp9,X1,X5,X6,Xe,Xk,X19,X1ya,Xr6,X1ff,Xhx,Xu,Xdz],[3,4752705809,1264135693,275398019,3129932291,1927020894,600,1258701806,1278185567,648834364,3185722337,554078233,629353003]⟩]
private theorem K6:FQ.allOk 12 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xp9,X0,X6,X10x,Xh,Xr6,Xhx,Xem,Xwi,Xjq,Xi,Xzn,X160,Xjr],[2,qB8,qC4,qA8,3639271420,4923951374,15414194020,5200907935,11132582144,642340298,7072224486,qA8,qA8,5363460330]⟩,⟨[Xp9,X0,X9,X1,X6,X10x,Xr6,Xhx,Xwi,Xjq,Xi,Xzn,X160,X9z],[3,qB3,257999195,10143816675,qC5,qC6,2185019126,7518567225,6297057346,963510447,16067243859,qC6,qC6,7557533310]⟩,⟨[Xp9,X0,X6,X1d6,Xh,Xr6,X7x,Xem,Xwi,Xjq,Xi,Xzn,X1yd,X1ss],[4,2517406412,6270665384,3407197107,1243499083,1135732369,4020293476,5038355540,11538243628,1284680596,20179492729,qB9,3407197107,5363460330]⟩,⟨[Xp9,X0,X6,Xk,X10x,Xh,Xr6,Xhx,Xem,Xwi,Xi,X5h,X160,Xjr],[2,qB8,qC4,1284680596,qA8,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,400,qA8,5363460330]⟩,⟨[Xp9,X0,X9,X1,X6,Xk,X10x,Xr6,Xhx,Xwi,Xi,X5h,X160,X9z],[3,qB3,257999195,10143816675,qC5,1927020894,qC6,2185019126,7518567225,6297057346,16067243859,600,qC6,7557533310]⟩,⟨[Xp9,X0,Xc,X1,X6,Xk,X1d6,X1fe,Xhx,Xem,Xi,X5h,X1yd,X3jw],[1,qD3,qE4,5566291351,qE7,642340298,4383026947,8766054094,-4383026947,1259588885,5355747953,200,4383026947,9408393792]⟩,⟨[Xp9,X0,X6,Xa,Xk,X10x,Xh,Xr6,Xhx,Xem,Xwi,Xi,X160,Xjr],[2,qB8,qC4,400,qB9,qA8,3639271420,4923951374,15414194020,5200907935,11132582144,7072224486,qA8,5363460330]⟩,⟨[Xp9,X0,X9,X1,X6,Xa,Xk,X10x,Xr6,Xhx,Xwi,Xi,X160,X9z],[3,qB3,257999195,10143816675,qC5,600,1927019694,qC6,2185019126,7518567225,6297057346,16067243859,qC6,7557533310]⟩]
private theorem K5:FQ.allOk 13 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[⟨[Xp9,X0,X6,Xk,X10x,Xh,Xr6,Xhx,Xem,Xwi,Xi,X29r,X160,X2mf,Xjr],[1,qD3,qE7,642340398,321170199,1819637285,2461977012,7707101485,2600455705,5566294722,3536110668,50,321170199,50,2681731640]⟩,⟨[Xp9,X0,X9,X1,X6,Xk,X10x,Xr6,Xhx,Xwi,Xi,X29r,X160,X2mf,X9z],[3,qB3,258000445,10143822375,qC5,1927021194,963510597,2185019626,7518570225,6297061346,16067243859,150,963510597,150,7557539310]⟩]
private theorem Ko:FQ.allOk 14 Cq=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x88y0r5:EvenRules53 256 ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.bi,h.so,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  rcases step53 k 2 with j|j;rcases h.vCases with l|⟨l,t,n,s,x,y⟩;rcases step53 k 0 with m|m;exact FQ.f11 K4 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.so un ut ue hg hw m;exact FQ.f11 K4 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw l m;exact FQ.f11 K4 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg j l n s;exact FQ.f11 K4 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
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
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases splitMultiple53 hb0 (by decide) 2 with s|s
  ·rcases step53 r 205 with l|l;rcases splitGap53 u8 (by decide) 102 with o|o;rcases step53 i 0 with m|m;exact l0 K6 0 ζ u6 h.b0 un ut cm hg la x s l o m;rcases splitGap53 u8 (by decide) 101 with n|n;exact FQ.f9 Kq 0 v4 u6 v8 h.q.ha h.b0 h.so hg x s n;exact FQ.f11 K4 4 ζ u6 h.b0 h.so un ut cm hg ie s m n;exact FQ.f2 Km 0 u5 l o;rcases splitGap53 u8 (by decide) 102 with o|o;exact FQ.f2 Km 1 v4 l o;exact FQ.f11 K4 5 ζ d u6 h.b0 h.so un ut cm hg s l o
  ·rcases h.bucket hg with l|⟨l,u9⟩|⟨l,u9⟩|⟨l,u9⟩
   ·rcases h.mains60 high.toHigh53 with ⟨o,u2⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1⟩|⟨o,u2,v0,v1,y2⟩|⟨o,u2,v0,v1,y2⟩
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases splitGap53 h.modT (by decide) 0 with n|n;rcases splitGap53 (remAeps73 a) (by decide) 1 with t|t;rcases step53 p 1665 with j|j;rcases h.cash67 with u0|⟨u0,y3⟩;exact FQ.f1 Y8 0 o u0;exact l0 K6 1 u5 u6 ay ie lm x s l o n t j y3;rcases step53 k 213 with u0|u0;exact q0 K5 0 ζ y h.bi ay ie lm x s l o m n t u0;exact q0 K5 1 ζ y u5 d h.bi ay lm x l o m n t u0;rcases splitGap53 u8 (by decide) 86 with j|j;exact q0 K5 2 ζ y h.bi ya ie lm u3 s l o m n t j;rcases step53 k 213 with u0|u0;exact FQ.f7 Kf 0 u6 v8 ie u3 s l j u0;exact FQ.f11 K4 6 ζ y u5 d h.bi u3 s l o m n u0;rcases h.cash67 with t|⟨t,y0⟩;exact FQ.f1 Y8 0 o t;rcases splitGap53 (remAeps73 a) (by decide) 1 with j|j;rcases step53 p 1647 with u0|u0;rcases step53 k 213 with u1|u1;exact FQ.f14 Ko 0 ζ y h.bi un ay ie lm x s l m y0 j u0 u1;exact FQ.f14 Ko 1 ζ y u5 d h.bi un ay lm x l m y0 j u0 u1;rcases step53 k 213 with u1|u1;exact q0 K5 3 ζ y h.bi un ay ie lm x s l m n j u1;exact q0 K5 4 ζ y u5 d h.bi un ay lm x l m n j u1;rcases splitGap53 u8 (by decide) 86 with u0|u0;rcases step53 w 343 with u1|u1;exact q0 K5 5 ζ y v4 d h.bi un ya hg x s m n j u1;exact FQ.f11 K4 7 ζ y h.bi un ie u3 s l m n u0 u1;rcases step53 k 213 with u1|u1;exact FQ.f7 Kf 0 u6 v8 ie u3 s l u0 u1;exact FQ.f11 K4 8 ζ y u5 d h.bi un u3 s l m n u1;exact FQ.f1 Y8 0 o v2
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;exact l0 K6 2 ζ y d h.bi u4 un lm x s l u2 v0 m;exact l0 K6 3 ζ y v4 d h.bi u4 un x v3 s l m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases h.highCash64 high.toHigh53 with ⟨n,v9⟩|n|⟨n,v9,y1,y4⟩|⟨n,v9,y1,y4⟩;exact FQ.f1 Y8 1 o n;exact l0 K6 4 ζ y d h.bi u4 un lm x s l u2 m n;exact l0 K6 5 ζ y d h.bi u4 un x s l u2 m v9 y1;rcases step53 k 213 with t|t;exact FQ.f8 Kp 0 v4 lm x s l u2 m t;exact FQ.f11 K4 9 ζ y d h.bi u4 un u3 s l u2 m t;exact FQ.f6 Kc 0 v4 d v3 v0 m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases splitGap53 (remAeps73 a) (by decide) 1 with n|n;rcases step53 p 1666 with t|t;rcases step53 k 213 with j|j;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact FQ.f10 Kn 0 u5 u6 ay ie x u3 l v1 n t j;rcases step53 k 213 with j|j;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact q0 K5 7 ζ y u5 d h.bi u4 un ay lm x l m n j;rcases splitGap53 u8 (by decide) 86 with t|t;rcases step53 w 343 with j|j;exact FQ.f6 Kc 1 ya hg x u2 n t j;exact FQ.f11 K4 10 ζ y h.bi u4 un ie u3 s l m t j;rcases step53 k 213 with j|j;exact FQ.f7 Kf 0 u6 v8 ie u3 s l t j;exact FQ.f11 K4 11 ζ y u5 d h.bi u4 un u3 s l m j;exact FQ.f6 Kc 2 ie v3 u2 m u7
    ·rcases h.vCases with m|⟨m,u7,v5,v6,v2,v7⟩;rcases splitGap53 (remAeps73 a) (by decide) 1 with n|n;rcases step53 p 1666 with t|t;rcases step53 k 213 with j|j;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact FQ.f10 Kn 0 u5 u6 ay ie x u3 l v1 n t j;rcases step53 k 213 with j|j;exact q0 K5 6 ζ y h.bi u4 un ay ie lm x s l m n j;exact q0 K5 7 ζ y u5 d h.bi u4 un ay lm x l m n j;rcases splitGap53 u8 (by decide) 86 with t|t;rcases step53 w 343 with j|j;exact FQ.f6 Kc 1 ya hg x u2 n t j;exact FQ.f11 K4 10 ζ y h.bi u4 un ie u3 s l m t j;rcases step53 k 213 with j|j;exact FQ.f7 Kf 0 u6 v8 ie u3 s l t j;exact FQ.f11 K4 11 ζ y u5 d h.bi u4 un u3 s l m j;exact FQ.f6 Kc 2 ie v3 u2 m u7
   ·exact l0 K6 6 ζ d h.q.ha h.bi h.so un ut lm la x v3 l u9
   ·exact l0 K6 7 ζ d h.q.ha h.bi h.so un ut lm la x v3 l u9
   ·exact l0 K6 8 ζ d u6 h.bi h.so un ut cm lm la x v3 u9
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x88y0r5
