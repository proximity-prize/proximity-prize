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
private def a7:Int:=4233358294
private def a8:Int:=1254328923
private def ai:Int:=3527798412
private def a9:Int:=548768643
private def aj:Int:=17611908091
private def ab:Int:=195988800
private def ak:Int:=-783955402
private def al:Int:=5017312698
private def am:Int:=5879664419
private def ao:Int:=1097537286
private def aq:Int:=2508656848
private def aw:Int:=8466716588
private def aA:Int:=2508657846
private def ap:Int:=391977600
private def aB:Int:=1175932804
private def aC:Int:=7055596824
private def aH:Int:=23518646276
private def aI:Int:=11759328838
private def aJ:Int:=35223816182
private def aK:Int:=11759325838
private def aL:Int:=4459516599
private def aD:Int:=418109641
private def aF:Int:=182922881
private def aO:Int:=13484026484
private def aP:Int:=38962571365
private def aQ:Int:=11210558695
private def aR:Int:=11759327338
private def aS:Int:=11759328040
private def aT:Int:=66545912862
private def aU:Int:=21950746872
private def aV:Int:=20121522062
private def aM:Int:=195988853
private def aG:Int:=65329600
private def aW:Int:=8074737987
private def aX:Int:=5801267901
private def aY:Int:=4703728654
private def aZ:Int:=5958059437
private def a_:Int:=1829228810
private def b7:Int:=4181096410
private def ba:Int:=23518657676
private def be:Int:=14111194368
private def bf:Int:=18814934422
private def bj:Int:=18814926022
private def aN:Int:=13065972
private def b9:Int:=653296000
private def bl:Int:=4703720254
private def bm:Int:=2351865608
private def bo:Int:=8919033198
private def bq:Int:=1672437566
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cg:List FQ.C:=[_c [X25,Xho,Xtf] [2,1,1],_c [Xhg,VXI,VXJ] [1,1,1]]
private theorem Kb:FQ.YKv 2 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[_c [X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,VTC] [14,6,1,2,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,VTD] [14,6,1,2,2,1,2,5,-1,1]]
private theorem Kc:FQ.YKv 9 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[_c [VSO,X0,X1,X6k,X7,X8,Xk,X19,X1r,Xm,Xf,X2e,X3,X4] [1,aB,1300,80,aL,10,3344874790,aD,1500,2508655428,4233357814,-3083557010,aF,aG]]
private theorem Ke:FQ.YKv 13 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[_c [VSO,X0,Xv0,Xc,X1,X7,Xe,X8,Xga,VSx,VSK,Xi,Xuw,Xo,X5h] [3,ai,a9,8466715388,8400,aj,a7,30,39197916,587966559,ab,aH,aI,al,a8],_c [VSO,X0,Xv0,X4a,X7,X8,Xa,Xga,X2i,VSx,VSK,Xi,Xuw,Xo,X2h] [1,aB,aF,a7,aL,10,aD,aN,2800,aM,aG,aO,2508654048,aq,4233360694],_c [VSO,X0,Xv0,X1,X7,X8,Xa,Xga,X2i,VSx,VSK,Xi,Xuw,Xo,X4b] [1,aB,aF,4233360694,aL,10,aD,aN,400,aM,aG,aO,6742014742,aq,a7],_c [VSO,X0,Xv0,Xc,X5,X7,Xe,X8,Xa,Xga,Xl,VSx,VSK,Xo,X92] [1,aB,aF,862353123,5879665419,7830524170,3371007571,10,aD,aN,5879661619,aM,aG,aq,am],_c [VSO,X0,Xv0,Xc,X1,X7,X8,X1w,Xga,VSx,VSK,Xi,Xuw,X41,Xjq] [1,aB,aF,4233357894,2800,aL,10,a7,aN,aM,aG,aO,aq,1724701446,aD],_c [VSO,X0,Xv0,X1,X7,X8,Xa,Xga,VSx,VSK,X1j,Xel,Xo,X3z,X2o] [1,aB,aF,4233361094,aL,10,aD,aN,aM,aG,aO,3371007571,aq,6742014742,am],_c [VSO,X0,Xv0,X9,X1,X7,X8,Xa,Xga,VSx,VSK,X1j,Xo,X65,Y31] [1,aB,aF,400,4233361094,aL,10,aD,aN,aM,aG,aO,aq,a7,6742015142]]
private theorem K6:FQ.YKv 14 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[_c [VSO,X0,Xv0,Xc,X1,X7,Xe,X8,Xa,Xga,VSx,VSK,Xi,Xo,Xqz,X7v] [6,aC,ao,40452088452,16800,aJ,aw,60,aA,5958060251,7055597537,ap,47037292552,15051941088,47037315352,ba],_c [Xl3,X0,X23,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xu5,VTq,VY6] [6,aC,ao,13484026280,22891472788,aJ,aw,60,aA,10034625396,30966235629,30887839378,be,7055597537,ap,ba],_c [Xl3,X0,X23,Xc,X1,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xu5,VTq,VY6] [6,aC,ao,22891472788,13484026280,aJ,aw,60,aA,10034625396,30966235629,30887839378,37002667156,7055597537,ap,ba],_c [Xl3,X23,Xc,X1,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xxr,VUu,Xmo,VYk] [6,ao,8466694262,37002683956,aJ,aw,60,aA,10034625396,aC,391980416,37002667156,9093879150,14424778526,391977701,ap],_c [Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Xg8,VYl] [3,ai,bf,aj,a7,30,313592444,a8,bl,bj,ak,aW,a9,ab,aI,aX],_c [Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Y6e,Y6f] [3,ai,bf,aj,a7,30,313592444,a8,bl,bj,ak,aW,a9,ab,aI,aX],_c [Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Y6g,Y6h] [3,ai,bf,aj,a7,30,313592444,a8,bl,bj,ak,aW,a9,ab,aI,aX],_c [Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Xzz,W_J] [3,ai,bf,aj,a7,30,313592444,a8,bl,bj,ak,aW,a9,ab,aI,aX],_c [Xl3,X0,X1,X7,Xe,X3,X17,X19,Xr,Xh,Xv,X7e,VSy,Xv1,YI9,YIa] [3,ai,bf,aj,a7,30,313592444,a8,bl,bj,ak,aW,a9,ab,aI,aX],_c [Xl3,X0,X1,X7,Xe,X3,X19,X1w,X30,X9b,Xh,Xv,X3o,X7e,W_h,Y6i] [3,ai,5566097178,16932476129,3553926332,30,a8,2038295886,1489508406,585,7055597184,-104523440,9590388470,aW,a9,ab]]
private theorem K4:FQ.YKv 15 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[_c [VSO,X0,Xv0,X1,X7,X8,Y66,X1e,Xk,X19,W_u,Xga,Xm,Xf,Y6c,Y6d] [2,bm,365845762,4800,bo,20,400,3000,6689744660,836219282,400,103,5017309896,aw,365845865,130659200],_c [VSO,X0,Xv0,X1,X7,X8,Xa,V_t,Xga,VSx,VSK,Xi,Xuw,Xo,Xd0,V_Z,X32] [1,aB,aF,4233361094,aL,10,aD,a7,aN,aM,aG,aO,10975373436,aq,a7,a7,4233358694],_c [Xl3,X0,X23,Xc,X1,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,VTq,Xvv,VXX] [5,5879664020,914614405,5487669082,3919772060,32489001019,10191418024,50,19860199976,2090548205,9407462602,7382248274,13196582679,17246997722,326648000,3919777060,9407462602],_c [Xl3,X0,X23,X1,X1i,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,Xu5,VTq,VXX] [5,5879664020,914614405,13802,18802,33272956431,10975373436,50,26915742278,2090548205,11759310036,5226370891,10060761031,11759328640,979944265,326648000,aI],_c [Xl3,X0,Xd,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xh,Xv,Xws,V_X,Y6j,Xiu] [3,ai,4703723254,aj,a7,30,6742013140,a8,aK,7604367270,15443919689,7055597184,ak,a9,5330895776,ab,am],_c [Xl3,X0,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xh,Xv,W_i,VSy,Xfh,Xiu] [3,ai,6742013140,11445736394,aj,a7,30,a8,al,4390150537,15443919689,7055597184,ak,am,a9,ab,am],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X9b,X7p,Xv,Xws,V9e,Xv1,Xiu,Y35] [3,ai,aY,aH,aj,a7,30,al,a8,aZ,aP,ak,a9,aQ,ab,aR,aK],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,V9e,Xv1,Xiu,VYm,Y6k] [3,ai,aY,aH,aj,a7,30,al,a8,aP,ak,a9,aQ,ab,aR,aZ,aK],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,V9e,Xv1,Xiu,W_K,Y6l] [3,ai,aY,aH,aj,a7,30,al,a8,aP,ak,a9,aQ,ab,aR,aZ,aK],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,V9e,Xv1,Xiu,W_L,Xvt] [3,ai,aY,aH,aj,a7,30,al,a8,aP,ak,a9,aQ,ab,aR,aZ,aK],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,V9e,Xv1,Xiu,W_M,Ywt] [3,ai,aY,aH,aj,a7,30,al,a8,aP,ak,a9,aQ,ab,aR,aZ,aK],_c [Xl3,X0,Xc,Xd,X7,Xe,X3,X17,X19,X7p,Xv,Xws,V9e,Xv1,Xiu,YIb,Ytt] [3,ai,aY,aH,aj,a7,30,al,a8,aP,ak,a9,aQ,ab,aR,aZ,aK],_c [Xl3,X0,X1,Xd,X7,Xe,X3,X19,Xr,X7p,Xh,Xv,Xws,V9e,Xv1,Xiu,Yt0] [3,ai,6898806176,11288943358,aj,a7,30,a8,al,15130333617,7212390220,ak,a9,5252499258,ab,aX,156793036],_c [Xl3,X1,Xd,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xv,Xws,VUy,VTr,Xiu,Y6m] [3,6742013140,11445736394,aj,a7,30,a8,al,ai,2234273915,7055597184,ak,a9,1567910997,ab,am,4350951776],_c [Xl3,X1,X7,Xe,X3,X19,X30,X9b,Xh,Xv,X3o,VUy,VTr,Xiu,Xwt,VUz,X5r] [6,7055602584,aJ,aw,60,aA,al,3919778388,be,-1567910804,16463049092,3135821994,ap,1019147943,ao,940740057,-7055596824],_c [Xl3,X1,X7,Xe,X3,X19,X30,Xbt,X9b,Xh,Xv,X3o,VTr,Xiu,Xwt,VUz,VT2] [6,7055602584,aJ,aw,60,aA,al,aC,3558,be,-1567910804,16463049092,ap,1019147943,ao,940740057,-3135821994]]
private theorem K2:FQ.YKv 16 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[_c [Xl3,X1,X7,Xe,X3,X19,X30,Xbt,X9b,Xh,Xv,X3o,VTr,Xiu,Xwt,VUz,VVX] [6,7055602584,aJ,aw,60,aA,al,3919774830,6271647546,be,-1567910804,16463049092,ap,1019147943,ao,940740057,3135821994],_c [Xl3,X0,X5,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,X7k,X68,Xu6,X4,Y6n] [6,aC,47406,39927553238,13170453644,60,32298966702,aA,14111197366,8153137104,12072918758,be,13802,-14111197366,1959890827,ao,ap],_c [Xl3,X0,X23,X9,X5,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,X36,VSw,VSW] [10,aS,a_,27604,10000,aT,aU,100,53831597368,b7,ba,4919,aV,23518629676,-23518657676,3266480111,b9],_c [Xl3,X0,X9,X5,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,X68,W_j,X4,X51] [10,aS,27604,10000,aT,aU,100,53831597368,b7,ba,5749009618,aV,23518629676,-23518657676,3266480111,a_,b9],_c [Xl3,X0,X23,X1,X1i,X7,Xe,X3,Xk,X19,X10,X9b,X7p,Xh,X36,VSZ,X61] [10,aS,a_,27604,37604,aT,aU,100,53831484556,b7,23518620072,4697,aV,23518657280,-23518657676,3266480111,b9],_c [Xl3,X0,X9,X7,X3,X97,Xf1,Xh,X91,X68,Xu,X5d,X35,X4,Xvw,Xjq,Xi] [6,aC,17560614060,26757099594,60,5017313696,3012,5017296896,aw,20382836068,5017313696,23048281758,-4625335995,ao,ap,aA,50800293528],_c [Xl3,X0,X9,X1,X7,X3,X19,X9b,Xh,X36,Xu,X7e,Xyw,X4,Xb5,X3t,Xa1] [2,bm,1254336164,4599201856,bo,20,aq,1004,2299594328,1149800964,6167114660,7682760586,-1541778665,365845762,130659200,bq,1149800964],_c [Xl3,X0,X1,X18,X7,X3,X19,Xf1,X91,X68,X5d,X35,X4,Xvw,X3t,X34,Xi] [6,aC,9198424792,7525970544,26757099594,60,7525970544,3012,10975373436,25400149764,23048281758,-4625335995,ao,ap,al,8362189268,89266348172],_c [Xl3,X0,X1,X7,X3,X19,X9b,Xh,X4p,X36,X7e,Xyw,X4,Xb5,X3t,Xam,Xso] [2,bm,8623511309,bo,20,aq,1004,24198079679,6167114660,13484030284,7682760586,-1541778665,365845762,130659200,bq,5017313696,2769973289],_c [Xl3,X0,X23,X1,X7,X3,X19,Xr,X10,X9b,Xh,X4p,X36,Xu,X7e,Xbu,Y6r] [2,bm,365845762,5853538020,bo,20,836219282,2578338676,255512152,1567911507,6109044572,1405313116,3960427196,4506289392,7682760586,1541778665,130659200],_c [Xl3,X0,X23,X1,X7,X3,X19,Xr,X10,X9b,Xh,X4p,X36,Xu,X7e,VYk,W_l] [2,bm,365845762,5853538020,bo,20,836219282,2578338676,255512152,2325734972,6109044572,1405313116,3960427196,4506289392,7682760586,130659200,1541778665],_c [Xl3,X23,X9,X7,Xe,X3,X19,X10,X9b,Xh,X4p,X5e,X36,Xu,X6m,X5r,VTd] [3,a9,2613192370,20773861940,1855359847,30,a8,bq,6951072263,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,-3527798412,ab],_c [Xl3,X23,X9,X7,Xe,X3,X19,X10,Xbt,X9b,Xh,X4p,X5e,X36,Xu,VT2,VTd] [3,a9,2613192370,20773861940,1855359847,30,a8,bq,ai,7761160704,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,ab],_c [Xl3,X23,X9,X7,Xe,X3,X19,X10,X9b,Xh,X4p,X5e,X36,Xu,W_m,VVX,VTd] [3,a9,2613192370,20773861940,1855359847,30,a8,bq,15626845969,7212381462,500,2769976148,-4442412214,3266479111,810088441,ai,ab]]
private theorem K3:FQ.YKv 16 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[_c [Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,VTS,VXO,Y6s,VSu] [10,aS,27604,37604,aT,aU,100,53831484556,b7,23518620072,7708897643,aV,23518657280,13065920444,a_,4050435609,b9,am],_c [Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,VXP,W_n,X51,VSu] [10,aS,27604,37604,aT,aU,100,53831484556,b7,23518620072,10714058844,aV,23518657280,13065920444,am,a_,b9,am],_c [Xl3,X0,X1,X18,X7,Xe,X3,Xk,X19,X97,Xf1,Xfr,Xh,Xv,VTS,VXQ,Y6t,VSu] [10,aS,27604,37604,aT,aU,100,53831484556,b7,23518620072,10060762425,aV,23518657280,13065920444,a_,4050435609,b9,am],_c [Xl3,X9,X6k,X7,Xe,X3,Xk,X19,X97,W_o,Xf1,Xh,Xv,X3o,VTS,V_Y,Y6u,VSu] [3,940755012,300,19650191015,6271641218,30,13327239018,a8,6114850572,ai,10113023283,6114842172,3292611646,1567910918,a9,7682761569,ab,1528712643]]
private theorem K8:FQ.YKv 17 Cn=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KbP {P:ℤ} (hp0:128<=P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have bt:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hi
  have o:=h.pay.pole.1
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bu:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -H\/0<=4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f13 Ke 0 ζ m t h.q.hs h.b0 h.cz un ut ue ezr erz t0 l0 y0
  ·exact q0 K2 0 ζ m n t h.b0 h.cz h.oddLimit re un ut yn bt ezr erz t0 y0
  ·have tf:4*(k-r+w)<= -H:=by clear ζ;omega
   rcases h.vCases with l|⟨l,u9,v0,u5,v1,u4⟩
   ·obtain x|x:=ubV bu (by decide) (-1);exact FQ.f5 Yn 0 h.q.hv.1 ez kwz x;rcases h.uCases with j|⟨j,u6,v2,v3,v4⟩;rcases h.ucJ with ⟨d,s⟩|⟨d,s⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩;obtain u1|u1:=h.byT74 0;exact FQ.f2 Kb 0 j d u1;exact FQ.f14 K6 0 ζ m n u2 t h.b0 h.so h.cz bt tf y0 l x j u1;obtain u1|u1:=ubS (ubj a) (by decide) 0;obtain u0|u0:=step53 e 0;exact FQ.f14 K6 1 ζ m n h.q.hK h.b0 h.cz o bt kwz tf y0 l x j u0;exact q0 K2 1 ζ m n t h.b0 h.cz o ay bt tf y0 l x j s u1 u0;obtain u0|u0:=step53 w 0;exact FQ.f14 K6 2 ζ m n t h.b0 h.cz o bt kwz tf y0 l x j u0;exact FQ.f14 K6 3 ζ m n u2 h.q.hv.1 h.b0 h.so h.cz o bt ez tf y0 j u0;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o bt tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o bt tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o bt tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o bt tf y0 l j s y;exact FQ.f15 K4 0 ζ m n u2 t h.b0 h.so h.cz o bt tf y0 l j s y;exact FQ.f14 K6 4 ζ m n u2 t h.b0 h.cz uk bt tf y0 l x j u6
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
    rcases h.neg hz with x|⟨x,u7⟩;exact FQ.f14 K6 5 ζ m n t h.b0 h.cz o bt tf y0 l u5 u4 ve x;obtain j|j:=ubV bu (by decide) 0;exact FQ.f4 Y2b 0 l ve u7 j;exact FQ.f14 K6 6 ζ m n h.q.he.1 t h.b0 h.cz o bt tf y0 l u4 x j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have bt:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bu:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,bx,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;exact q0 K2 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av bt hg ie l n j;exact FQ.f15 K4 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv bt hg ie m l j;rcases more (by clear ζ;omega) with j|j;exact q0 K2 3 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.so h.cz un ut av bt hg ie m l j;exact FQ.f15 K4 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv bt hg ie m l j;exact FQ.f15 K4 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv cm bt ie gr bx m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have bt:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hi
  have x:=h.q.hv.2
  have o:=h.q.hp
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w0 K8 0 ζ l m h.q.ha h.b0 h.so h.cz un ut av bt hg ie hk lmu wax0 wax1 j;exact q0 K2 4 ζ l x h.b0 h.so h.cz un ut uv bt hg ie hk lmu wax0 wax1 j;rcases nu with j|j;exact w0 K8 1 ζ l m h.q.ha h.b0 h.so h.cz un ut av bt hg ie hk wax0 wax1 wax3 j;exact q0 K2 5 ζ l m x h.b0 h.so h.cz ut uv bt hg ie hk wax0 wax1 wax3 j;rcases nu with j|j;exact w0 K8 2 ζ l m h.q.ha h.b0 h.so h.cz un ut av bt hg ie hk lmu wax0 wax3 j;obtain n|n:=ubS o (by decide) 31;exact q0 K2 6 ζ l d x h.b0 h.so h.cz um ut bt hg hk lmu wax0 wax3 j n;obtain s|s:=h.byH74 8;exact FQ.f15 K4 4 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 n s;obtain u1|u1:=ubS o (by decide) 35;exact q0 K2 7 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j s u1;obtain u2|u2:=h.byH74 9;exact FQ.f15 K4 5 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u1 u2;obtain u3|u3:=ubS o (by decide) 39;exact q0 K2 8 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u2 u3;obtain u4|u4:=h.byH74 10;exact FQ.f15 K4 6 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u3 u4;obtain u5|u5:=ubS o (by decide) 43;exact q0 K2 9 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u4 u5;obtain u6|u6:=h.byH74 11;exact FQ.f15 K4 7 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u5 u6;obtain u7|u7:=ubS o (by decide) 47;exact q0 K2 10 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u6 u7;obtain u8|u8:=h.byH74 12;exact FQ.f15 K4 8 ζ l m h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 u7 u8;obtain u9|u9:=ubS o (by decide) 51;exact q0 K2 11 ζ l d x h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 j u8 u9;exact q0 K2 12 ζ l m x h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 j u9;exact FQ.f15 K4 9 ζ l m h.b0 h.so h.cz ut uk ur bt ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact w0 K8 3 ζ h.q.he.1 h.q.hs h.b0 h.so h.cz un ut av cm bt ie hk rv lmu g0x0 y j;rcases uca nuq with n|⟨n,v0⟩;exact q0 K2 13 ζ m x h.b0 h.so h.cz ut uv cm bt ie hk lmu g0x0 y j n;rcases h.bucket hg with s|⟨s,u0⟩|⟨s,u0⟩|⟨s,u0⟩;exact FQ.f2 Kb 1 bt g0x0 s;exact q0 K2 14 ζ m h.b0 h.so h.cz ut ur bt ie hk rv g0x0 y j n v0 u0;exact q0 K2 15 ζ m h.b0 h.so h.cz ut ur cm bt ie hk rv y j n v0 s;exact q0 K3 0 ζ m h.b0 h.so h.cz ut ur cm bt ie hk rv y j n v0 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have bt:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have s:=h.q.hi
  have o:=high.w2
  have d:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bu:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Kc 0 u1 h.q.hv.2 h.q.ha h.b0 h.so bt hg hw j wax0
   ·exact FQ.f9 Kc 1 u1 h.q.hv.2 h.q.ha h.b0 h.so bt hg hw j wax0
   ·exact q0 K3 1 ζ m u1 h.b0 h.so h.cz un ut av bt hg ie hw j wax0 wax1 wax2
   ·exact q0 K3 2 ζ m d u0 u1 h.b0 h.so h.cz un ut av bt hg ie j wax0 wax1
   ·exact q0 K3 3 ζ m u0 u1 h.b0 h.so h.cz un ut av bt hg ie j wax0 wax1 wax3
   ·exact q0 K3 4 ζ m d s h.q.ha h.b0 h.so h.cz un ut av bt hg ie j wax0 wax2
   ·rcases h.ubv high with ⟨l,n⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2,u5⟩|⟨l,n,t,u2,u5⟩;rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;exact q0 K3 5 ζ m u0 h.b0 h.cz av bt ie lm j o g0x0 wax0 wax1 wax2 l x;exact FQ.f1 Yv 0 l u4;exact q0 K3 6 ζ m u0 s h.b0 h.cz ut bt ie j o g0x0 wax0 wax1 wax2 l n;rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;exact q0 K3 7 ζ m s h.q.ha h.b0 h.cz ut bt lm j g0x0 wax0 wax1 wax2 l n x;exact FQ.f6 Yo 0 h.q.he.2 s o t x u3;exact q0 K3 8 ζ m s h.b0 h.cz ut bt ie lm j g0x0 wax0 wax1 wax2 l n t;exact q0 K3 8 ζ m s h.b0 h.cz ut bt ie lm j g0x0 wax0 wax1 wax2 l n t
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact q0 K3 9 ζ m d s h.b0 h.cz ut uv av bt ie lm j o g0x0 wax0 y7
    ·exact q0 K3 10 ζ m d s h.b0 h.cz ut uv av bt ie lm j o g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K3 11 ζ d u0 h.b0 h.so h.cz ut av bt ie lm la j o g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K3 12 ζ d u0 h.b0 h.so h.cz ut av cm bt ie lm la j o g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K3 13 ζ d u0 h.b0 h.so h.cz ut av bt ie lm la j o g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
