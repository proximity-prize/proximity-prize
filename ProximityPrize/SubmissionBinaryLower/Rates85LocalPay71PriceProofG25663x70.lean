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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14->f0
private def a7:Int:=2314245223
private def a8:Int:=642997997
private def ak:Int:=6428775685
private def ai:Int:=299737074
private def aj:Int:=107166333
private def al:Int:=1928993991
private def am:Int:=4628490446
private def a9:Int:=99912358
private def ab:Int:=35722111
private def aq:Int:=3857987982
private def ao:Int:=599474148
private def ap:Int:=214332666
private def aF:Int:=15431951928
private def aB:Int:=2397896592
private def aw:Int:=689222257
private def aA:Int:=493156904
private def aG:Int:=2571991988
private def aH:Int:=4114529262
private def aI:Int:=-856892852
private def aJ:Int:=-421411406
private def aC:Int:=246578452
private def aD:Int:=857330664
private def aM:Int:=8229058524
private def aN:Int:=1371510154
private def aK:Int:=399649432
private def aL:Int:=142888444
private def aO:Int:=-428446426
private def aP:Int:=1285755137
private def aQ:Int:=2099802604
private def aT:Int:=32916243696
private def aU:Int:=-1285755137
private def aR:Int:=112860911
private def aS:Int:=225721822
private def aV:Int:=9302698307
private def aW:Int:=8454780346
private def aX:Int:=1100197716
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF12863x49gen71s0r13
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[_c [Xhg,VXI,VXJ] [1,1,1]]
private theorem Km:FQ.YKv 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[_c [Xw,YAN,YAO,YAP,YAQ] [16,1,4,4,3],_c [Xw,W_g,YAR,YAS,YAT] [16,1,4,4,6],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem Kc:FQ.YKv 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[_c [Xw,X7,X22,X1f,Xgp,V_s,YAU,YAV] [5,3,3,3,1,2,6,2],_c [Xw,X7,Xxq,Yuu,Yvo,VUe,X2h,Y3u] [7,6,8,8,2,3,3,12],_c [Xw,X7,VWL,VX6,VXc,Xyu,Y34] [80,24,7,14,3,12,17]]
private theorem Kd:FQ.YKv 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[_c [Xw,X7,VWL,VX6,VXc,Yt6,Xyu,YAW,YAX] [80,24,7,-3,3,17,12,51,17]]
private theorem Kn:FQ.YKv 8 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[_c [X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,VTC] [14,6,1,2,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,VTD] [14,6,1,2,2,1,2,5,-1,1],_c [Xw,Xiz,Xkf,Xm2,V_W,Xyv,X82,YAY,YAZ] [14,4,12,8,-3,6,6,10,12]]
private theorem Ke:FQ.YKv 9 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,Xwg,Yty,YB0,YB1,YB2] [10,14,6,6,2,2,2,-1,1,5,1]]
private theorem Ko:FQ.YKv 10 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[_c [VYj,X0,X1,Xg,X6k,Xe,X8,X1e,Xk,X19,Xm,X2i,X3,X4] [6,aq,17522781940,4402633964,aC,4135333542,60,2137742121,2198349438,1200,5213703981,856892852,ao,ap]]
private theorem Kp:FQ.YKv 13 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[_c [VYj,X0,Xv0,X9,X1,X5,Xg,X6,X8,X19,X1r,Xga,Xf,Y6c,Y6d] [1,a8,a9,2460513960,1002547121,133700091,400,aw,10,200,1371509754,49,a7,99912407,ab],_c [VYj,X0,Xv0,X1,X4a,X6,X8,X19,X1w,Xga,X2i,VSx,VSK,Xi,Xuw] [4,aG,aK,8911150952,3770941876,2756889028,40,800,5486039016,28687437,585076548,428336869,aL,17979161420,4900964068],_c [VYj,X0,Xv0,X1,X6,X8,Xa,Xga,X4i,X2i,VSx,VSK,X1j,Xo,X3z] [4,aG,aK,4010186884,2756889028,40,800,28687437,9256980892,5486040616,428336869,aL,-534800364,5486040616,4900964068]]
private theorem Kf:FQ.YKv 14 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[_c [Xdj,X0,X23,Xc,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xu5,VTq,VY6] [3,al,ai,3675722691,2873922622,aR,aC,a7,30,600,aH,8464828200,8443613696,1928446573,aj,ak],_c [Xdj,X0,X23,Xc,X1,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xu5,VTq,VY6] [3,al,ai,3675722691,2761061711,aC,a7,30,aR,600,4227390173,8464828200,8443613696,1928446573,aj,ak],_c [Xdj,X0,X23,X1,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xxr,VUu,Xmo,VYk] [6,310496800,ao,18605396614,aA,am,60,1200,aM,3547491182,215211884,aS,5280384166,7577167204,214223213,ap],_c [Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Xg8,VYl] [3,al,2640192083,aV,aC,a7,30,600,aH,aR,aO,4413937674,ai,aj,ak,3171465528],_c [Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Y6e,Y6f] [3,al,2640192083,aV,aC,a7,30,600,aH,aR,aO,4413937674,ai,aj,ak,3171465528],_c [Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Y6g,Y6h] [3,al,2640192083,aV,aC,a7,30,600,aH,aR,aO,4413937674,ai,aj,ak,3171465528],_c [Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,VSy,Xv1,Xzz,W_J] [3,al,2640192083,aV,aC,a7,30,600,aH,aR,aO,4413937674,ai,aj,ak,3171465528],_c [Xdj,X0,X9,X1,Xg,X7,Xe,X3,X19,X1r,X9b,Xv,X3o,X7e,W_h,Y6i] [6,aq,877613142,10150616268,401102673,aA,am,60,1200,aM,1224,aI,4227390173,8827875348,ao,ap]]
private theorem K7:FQ.YKv 15 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[_c [Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,Xk,X19,X10,X9b,X7p,VTq,Xvv,VXX] [5,3214989985,499561790,6126204485,8030946237,4956468227,2125552446,5571663731,50,8573746464,1000,5143765078,4035615941,7214336056,178610555,2141684345,5143765078],_c [Xdj,X0,X23,Xc,X1,X5,X1i,X7,Xe,X3,X19,X10,X9b,X7p,Xu5,VTq,VXX] [4,aG,aK,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2286151641,4400790864,428336869,aL,5143020548],_c [Xdj,X0,Xc,X1,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xv,X4,V_X,Y6j,Xiu] [6,aq,7351445382,5522123422,aA,am,60,aS,1200,aW,8315125047,16887227392,aI,ao,ak,ap,ak],_c [Xdj,X0,Xc,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xv,W_i,VSy,Xfh,Xiu] [6,aq,7351445382,5747845244,aS,aA,am,60,1200,aM,4799958986,16887227392,aI,ak,ao,ap,ak],_c [Xdj,X0,Xc,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xv,Xws,V9e,Xv1,Xiu,Y35] [6,aq,13099290626,aS,aA,am,60,1200,aM,2959767251,28382917880,aI,ao,8703224159,ap,aV,5747845244],_c [Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,V9e,Xv1,Xiu,VYm,Y6k] [6,aq,29783129496,aA,am,60,aM,1200,44841034928,aW,aI,ao,12817753421,ap,13417227569,7074296513,13976903768],_c [Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,V9e,Xv1,Xiu,W_K,Y6l] [6,aq,29783129496,aA,am,60,aM,1200,44841034928,aW,aI,ao,12817753421,ap,13417227569,7074296513,13976903768],_c [Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,V9e,Xv1,Xiu,W_L,Xvt] [6,aq,29783129496,aA,am,60,aM,1200,44841034928,aW,aI,ao,12817753421,ap,13417227569,7074296513,13976903768],_c [Xdj,X0,Xc,X1,X7,Xe,X3,X19,Xr,X7p,Xh,Xv,Xws,V9e,Xv1,Xiu,W_M] [6,aq,7577167204,5747845244,aA,am,60,1200,aM,16887227392,aS,aI,ao,5829301537,ap,ak,85844629],_c [Xdj,Xc,X1,X7,Xe,X3,Xk,X19,Xr,Xbt,X9b,Xv,Xws,VUy,VTr,Xiu,Y6m] [6,7351445382,5522123422,aA,am,60,aS,1200,aW,aq,2443505173,aI,ao,1714662546,ap,ak,4757638207],_c [Xdj,X1,X7,Xe,X3,X19,X1r,X9b,Xh,Xv,X3o,VUy,VTr,Xiu,Xwt,VUz,X5r] [3,5094160083,aC,a7,30,600,aH,1071664548,438806571,aO,1894291801,857331273,aj,209977311,ai,325854354,-1928993991],_c [Xdj,X1,X7,Xe,X3,X19,X1r,Xbt,X9b,Xh,Xv,X3o,VTr,Xiu,Xwt,VUz,VT2] [3,5094160083,aC,a7,30,600,aH,al,1830,438806571,aO,1894291801,aj,209977311,ai,325854354,-857331273],_c [Xdj,X1,X7,Xe,X3,X19,X1r,Xbt,X9b,Xh,Xv,X3o,VTr,Xiu,Xwt,VUz,VVX] [3,5094160083,aC,a7,30,600,aH,1071662718,1714664376,438806571,aO,1894291801,aj,209977311,ai,325854354,857331273],_c [Xdj,X0,Xc,X5,X7,Xe,X3,X19,X97,Xf1,Xfr,VVJ,X7k,X68,Xu6,X4,Y6n] [7,4500985979,1827650970,12928170509,12222357902,3548843083,70,1400,3200189426,5201142856,9599261564,6749035309,4744693880,-9949224735,2199059354,699386506,250054777],_c [Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X5e,X36,X7e,VSw,VSW,Xo,YB3,VYl] [24,aF,aB,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,aD,aT,252407770,173518567],_c [Xdj,X0,X23,X1,X7,Xe,X3,Xa,Xr,X7p,Xh,X36,VSw,VSW,Xo,VYm,YB4] [6,aq,ao,23885780780,aA,am,60,1200,2948674358,4029676022,5506105988,-6428775685,-214223213,ap,5280386566,1286546855,ak]]
private theorem K3:FQ.YKv 16 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[_c [Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X7p,X5e,X36,VSw,VSW,Xo,YB5,Y6o] [24,aF,aB,5242859632,21185616000,8988406908,47988958092,240,4800,29869888434,32265146130,-32590694913,5442231070,aD,aT,6356985121,2305873004],_c [Xdj,X0,X23,X1,X7,Xe,X3,Xa,X10,X7p,X5e,X36,VSw,VSW,Xo,W_K,YB6] [4,aG,aK,8060722232,2555382660,2824831812,40,800,1704954420,3669342134,1243719938,-4777296183,348630251,aL,371177356,366252177,1828621825],_c [Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X5e,X36,X7e,VSw,VSW,Xo,YB7,W_J] [24,aF,aB,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,aD,aT,252407770,173518567],_c [Xdj,X0,X23,Xc,X1,X5,X1i,X7,X3,Xa,X7p,X5e,X36,VSw,VSW,Xo,W_M] [1,a8,a9,25240777,577523875,305210125,85755017,1710777983,10,200,aX,1200000120,aU,178588654,ab,aN,131953],_c [Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X7p,X5e,X36,VSw,VSW,Xo,W_L,YB8] [24,aF,aB,14466351648,21185616000,8988406908,47988958092,240,4800,35645127184,32265146130,-35478314288,6018699321,aD,aT,4045833997,5775238750],_c [Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X9b,X7p,X5e,X36,VSw,VSW,Xo,YB9] [24,aF,aB,14466351648,21185616000,8988406908,47988958092,240,4800,4045833997,35645127184,32265146130,-35478314288,6018699321,aD,aT,5775238750],_c [Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,X17,X9b,X7p,X36,VSw,VSW,Xjq,X6i] [1,a8,a9,1225240897,1777523995,305210125,510777863,1200000120,10,aN,131953,aX,aU,178588654,ab,200,aP],_c [Xdj,X0,Xc,X1,X5,X7,Xe,X3,X19,X97,Xf1,Xfr,VVJ,X68,W_j,X4,X51] [1,a8,396655678,948938776,762380043,1339363082,371414901,10,200,457169918,314398878,aX,828585219,aU,178588654,a9,ab],_c [Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X9b,X7p,X5e,X36,VSZ,X61,Xo,Y6o] [48,30863903856,4795793184,26913441136,15457790864,4520093248,82521195616,480,9600,336566341,53011416584,57801931976,-61817209684,8547014615,1714661328,65832487392,504815540],_c [Xdj,X0,X23,Xc,X1,X7,Xe,X3,Xa,Xk,Xr,X36,X7e,VSZ,X61,YBa,VYl] [24,aF,aB,80835987008,73518699168,1972627616,18513961784,240,4800,902877688,33819121384,-25715102740,-16118704088,5571882833,aD,25715102740,16710598661],_c [Xdj,X0,X23,Xc,X1,X5,X1i,X7,X3,Xa,X7p,X5e,X36,VSZ,X61,Xo,VYm] [1,a8,a9,25240777,577523875,305210125,85755017,1710777983,10,200,aX,1200000120,aU,178588654,ab,aN,175755],_c [Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,X17,X9b,X7p,X36,VSZ,X61,Xjq,X6i] [1,a8,a9,1225240897,1777523995,305210125,510777863,1200000120,10,aN,175755,aX,aU,178588654,ab,200,aP],_c [Xdj,X0,X1,X6,X3,X97,Xf1,X91,X68,X7x,X5d,X35,X4,Xvw,Xjq,Xi,Xzn] [1,a8,1463061001,aw,10,910995874,500,324277709,61837253,450481594,aQ,aJ,a9,ab,680738934,3583794481,680738734],_c [Xdj,X0,Xc,X5,X18,X6,X3,X97,Xf1,Xfr,X91,Xu,X35,X4,Xvw,X5h,Y3u] [3,al,1301665816,15658081365,5750660871,2067666771,30,1371509754,11381699138,5082289826,2374056875,6942735669,-1264234218,ai,aj,600,17072546457],_c [Xdj,X0,Xc,X1,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,Y2h,Y6p] [1,a8,301435850,1916886957,aw,10,457169918,923805047,a7,2404582816,aJ,a9,ab,4037620437,200,457170318,304779712],_c [Xdj,X0,X1,X18,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,VTV,X2h] [1,a8,1688301798,228585159,aw,10,457169918,1000000100,a7,aQ,aJ,a9,ab,4037620437,200,500,225240797]]
private theorem K4:FQ.YKv 16 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[_c [Xdj,X0,X1,X6,X3,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,VTV,Xu7,X32,Xo] [3,al,7122170625,2067666771,30,a7,5571225515,6299407812,-1264234218,ai,aj,13484371065,600,1500,aN,2753052994,aH],_c [Xdj,X0,Xc,X1,X6,X3,X17,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,VTV,YtI] [1,a8,225240797,1688301798,aw,10,1371509754,1000000100,a7,aQ,aJ,a9,ab,4494790355,200,500,685755077],_c [Xdj,X0,Xc,X18,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,VTV,Y5a] [1,a8,3039077127,1916886957,aw,10,457169918,1562767366,3439779755,aQ,aJ,a9,ab,4037620437,200,500,1125534532],_c [Xdj,X0,X1,X6,X3,X97,X91,X68,Xu,X5d,X35,X4,Xvw,Xi,X5h,W_N,Y6q] [1,a8,1916886957,aw,10,457169918,884871430,2197444372,116800851,1986346115,aJ,a9,ab,3570417033,200,113456989,340369467],_c [Xdj,X0,X9,X1,X6,X3,X19,X9b,X36,X7e,Xyw,X4,Xb5,X3t,Xa1,Xi,YBb] [4,aG,585077028,18753208392,2756889028,40,2743020308,3371512354,-428775085,5027700062,-1685645624,aK,aL,2743019508,am,17979161420,5057265531],_c [Xdj,X0,Xc,X5,X18,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,YBc,YBd] [1,a8,2121342863,14258418037,2374056875,aw,10,685755077,1658395972,4688302098,4788104502,-869461639,a9,ab,685754877,2240251915,1792200932],_c [Xdj,X0,X1,X5,X18,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,W_N,YBe] [24,aF,54717318376,123332759384,2260046624,16541334168,240,16458121848,12442844140,57801931976,60197189672,-13789596435,aB,aD,16458117048,12252420970,14702890764],_c [Xdj,X0,Xc,X1,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,W_k,Xi,YBf,YBg] [16,10287967952,23034055032,37984910000,11027556112,160,10972081232,-1715100340,20110800248,-1685316965,1598597728,571553776,10972078032,18513961784,53402683896,20229062124,16857543770],_c [Xdj,X0,X1,X5,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,YBh,VTV,X2h] [1,a8,3002546921,2248230353,aw,10,685755077,314245023,1685755177,aQ,aJ,a9,ab,685754877,314245023,500,1539485920],_c [Xdj,X0,X1,X18,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,W_k,Xi,VTV,X32] [1,a8,688301698,1685755177,aw,10,685755077,314245023,aQ,aJ,a9,ab,685754877,2000000200,2494790155,500,2774759503],_c [Xdj,X0,Xc,X1,X6,X3,Xa,X9b,X36,Xu,X7e,Xyw,X4,Xb5,X1j,X6t,Xo] [1,a8,1225240897,2688301898,aw,10,200,500,314245023,2000000200,aQ,aJ,a9,ab,-3505210445,314245023,aN],_c [Xdj,X0,Xc,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,Xi,Y2h,Y6p] [3,al,1361477468,7122170625,2067666771,30,2057265231,a7,6942735669,9042428120,-1264234218,ai,aj,2057264631,13484371065,4114530462,2743018808],_c [Xdj,X0,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,Xi,VTV,Xu7,X32] [3,al,7122170625,2067666771,30,2057265231,a7,5571225515,6299407812,-1264234218,ai,aj,2057264631,13484371065,1500,aN,2753052994],_c [Xdj,X0,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,X34,Xi,W_N,Y6q] [9,5786981973,26872617863,6203000313,90,6171795693,6942735669,20828207007,14783692974,-3792702654,899211222,321498999,6171793893,2753052994,43206166189,4114534962,12343591386],_c [Xdj,X0,X1,X6,X3,X19,X9b,Xh,X4p,X36,X7e,Xyw,X4,Xb5,X3t,Xam,Xso] [4,aG,8515009925,2756889028,40,2743020308,2000,15316395499,6743020708,14743021508,8399210416,-1685645624,aK,aL,2743019508,5486040616,2662765921],_c [Xdj,X0,X23,Xc,X1,X6,X3,X19,Xr,X10,X9b,X4p,X36,Xu,X7e,Xbu,Y6r] [2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,857331762,1101042049,2830574144,1797916302,4199605208,842822812,71444222]]
private theorem K2:FQ.YKv 16 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[_c [Xdj,X0,X23,Xc,X1,X6,X3,X19,Xr,X10,X9b,X4p,X36,Xu,X7e,VYk,W_l] [2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,1271489242,1101042049,2830574144,1797916302,4199605208,71444222,842822812],_c [Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,X9b,X4p,X5e,X36,Xu,X6m,X5r,VTd] [24,aB,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,30412818224,5144558593,13600929993,-9139332246,3997975134,-18977349400,-15431951928,aD],_c [Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,Xbt,X9b,X4p,X5e,X36,Xu,VT2,VTd] [24,aB,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,aF,33958215696,5144558593,13600929993,-9139332246,3997975134,-18977349400,aD],_c [Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,X9b,X4p,X5e,X36,Xu,W_m,VVX,VTd] [24,aB,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,68367517024,5144558593,13600929993,-9139332246,3997975134,3545397472,aF,aD]]
private theorem Kb:FQ.YKv 16 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[_c [Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,X4,VXO,Y6s,VSu] [4,aG,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,1686151287,4400790864,2857418464,aK,aP,aL,aP],_c [Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,VXP,W_n,X51,VSu] [4,aG,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2342802566,4400790864,2857418464,aP,aK,aL,aP],_c [Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,VTS,VXQ,Y6t,VSu] [4,aG,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2200154981,4400790864,2857418464,aK,886105705,aL,aP],_c [Xdj,Xc,X1,X5,X18,X7,Xe,X3,X1e,X19,X97,W_o,Xf1,Xv,VTS,V_Y,Y6u,VSu] [3,2817405266,5847562440,1600486189,1970765202,1360670104,3428336875,30,858317425,600,1371509754,al,5527483395,1799736878,ai,4199606229,aj,835568739],_c [Xdj,X0,Xc,X1,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,VXY,Xi,Y6v,YBi,YBj] [40,25719919880,103870042040,184789063612,27568890280,400,27430203080,-13715101540,31422299240,16572322145,3996494320,1428884440,27430195080,aN,207221817280,2743020308,188575519700,148002845390],_c [Xdj,X0,Xc,X6,X3,X19,X68,X7x,X5d,X35,X4,Xvw,X3t,X34,VXY,Xi,Y6v,YBk] [130,83589739610,676614993549,89598893410,1300,89148160010,-91717959930,188575519700,762136791480,-146501442710,12988606540,4643874430,89148134010,175870958873,9171795993,943629624883,18343591986,61145371620]]
private theorem Ka:FQ.YKv 17 Cd=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kf0 {P:ℤ} (hp0:128<=P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have aY:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have b9:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -H\/0<=4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f13 Kp 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.so h.cz re un ut ezr kwz l0 y0
  ·exact f0 Kf 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue aY erz t0 y0
  ·have tf:4*(k-r+w)<= -H:=by clear ζ;omega
   rcases h.vCases with j|⟨j,s,t,x,y,m⟩
   ·obtain l|l:=ubV b9 (by decide) (-1);exact FQ.f5 Yn 0 h.q.hv.1 ez kwz l;exact f0 Kf 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz ut uk aY kwz tf y0 j l
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    exact f0 Kf 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 aY kz kwz tf y0 j m ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have aY:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have t:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have b9:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,be,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;exact q0 K3 0 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut av aY hg l n j;exact j0 K7 0 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv aY hg m l j;rcases more (by clear ζ;omega) with j|j;exact q0 K3 1 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av aY hg m l j;exact j0 K7 1 ζ h.q.hc h.q.hL s h.q.hi h.b0 h.so h.cz un ut uv aY hg m l j;exact j0 K7 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz ut uv cm aY ie gr be m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have aY:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.hc
  have n:=h.q.he.2
  have d:=h.q.he.1
  have u7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 Ka 0 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av aY hg hk hL wax0 wax1 j;exact q0 K3 2 ζ m n l h.b0 h.so h.cz un ut uv aY hg hk hL wax0 wax1 j;rcases nu with j|j;exact FQ.f17 Ka 1 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av aY hg hk wax0 wax1 wax3 j;exact q0 K3 3 ζ m n l h.q.hv.2 h.b0 h.so h.cz ut uv aY hg hk wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f17 Ka 2 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av aY hg hk lmu wax0 wax3 j;obtain s|s:=h.byR74 31;exact q0 K3 4 ζ m n h.q.hv.2 h.b0 h.so h.cz ut uv aY hg hk lmu wax0 wax3 j s;obtain x|x:=h.byH74 8;exact j0 K7 3 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 s x;obtain u0|u0:=h.byR74 35;exact q0 K3 5 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j x u0;obtain u1|u1:=h.byH74 9;exact j0 K7 4 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u0 u1;obtain u2|u2:=h.byR74 39;exact q0 K3 6 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j u1 u2;obtain u3|u3:=h.byH74 10;exact j0 K7 5 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u2 u3;obtain u4|u4:=h.byR74 43;exact q0 K3 7 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j u3 u4;obtain u5|u5:=h.byH74 11;exact j0 K7 6 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u4 u5;exact q0 K3 8 ζ m n l h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 j u5;exact j0 K7 7 ζ m d l h.q.hr h.b0 h.so h.cz ut ue aY hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact FQ.f17 Ka 3 ζ n l u7 h.q.ha h.b0 h.so h.cz re ut av cm aY hk lmu g0x0 y j;rcases uca nuq with s|⟨s,u6⟩;exact q0 K3 9 ζ n l h.b0 h.so h.cz un ut uv cm aY hk lmu g0x0 y j s;rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩;exact FQ.f2 Km 0 aY g0x0 x;exact q0 K3 10 ζ l h.b0 h.so h.cz ut ue aY ie hk rv g0x0 y j s u6 o;exact q0 K3 11 ζ l h.b0 h.so h.cz ut ue cm aY ie hk rv y j s u6 x;exact q0 K3 12 ζ l h.b0 h.so h.cz ut ue cm aY ie hk rv y j s u6 o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have aY:128<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have n:=h.q.hi
  have t:=h.q.he.2
  have o:=h.q.ha
  have u0:=h.q.hv.1
  have u2:=h.q.hL
  have u9:=high.w2
  have v1:=h.pay.pole.1
  have v7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have b9:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have b7:4∣w-r-a+2*e:=by have:=h.q.hp;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have a_:4∣k+a+2*e:=by omega
  have aZ:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have ba:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Ke 0 u0 v7 o h.b0 h.so aY hg hw j wax0
   ·exact FQ.f9 Ke 1 u0 v7 o h.b0 h.so aY hg hw j wax0
   ·exact q0 K3 13 ζ l t u0 h.b0 h.so h.cz ut av aY hg la hw j wax0 wax1 wax2
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;obtain s|s:=ubV aZ (by decide) (-44);obtain x|x:=h.byH74 8;exact q0 K3 14 ζ l u2 n u0 o h.b0 h.cz v1 la j g0x0 wax0 wax1 m s x;obtain u5|u5:=ubV b7 (by decide) 7;exact q0 K3 15 ζ l u2 n h.b0 h.so h.cz v1 uv hg ie j wax0 wax1 m x u5;obtain u6|u6:=ubV a_ (by decide) 21;exact q0 K4 0 ζ l u2 t u0 o h.b0 h.cz v1 hg la j wax0 wax1 m u5 u6;obtain u3|u3:=h.byH74 9;exact FQ.f6 Kc 0 t wax0 u5 u6 u3;obtain u4|u4:=ubV b7 (by decide) 8;exact q0 K4 1 ζ l u2 n h.b0 h.so h.cz v1 av hg la j wax0 wax1 m u3 u4;obtain u1|u1:=h.byH74 10;exact FQ.f10 Ko 0 t u0 v7 o h.b0 h.so hg j wax0 u4 u1;obtain u7|u7:=ubV aZ (by decide) (-61);obtain v0|v0:=h.byH74 11;exact q0 K4 2 ζ l u2 n u0 o h.b0 h.cz v1 la j g0x0 wax0 wax1 m u7 v0;exact q0 K4 3 ζ l u2 t n u0 o h.b0 h.cz v1 hg la j wax0 wax1 m v0;exact q0 K4 4 ζ l u2 t u0 o h.b0 h.cz v1 hg la j wax0 wax1 m u1 u7;exact q0 K4 5 ζ l u2 t u0 o h.b0 h.cz v1 aY hg la j wax0 wax1 m s;exact q0 K4 6 ζ l u2 t n u0 h.b0 h.so h.cz um aY hg j wax0 wax1 d u8
   ·exact q0 K4 7 ζ l t n u0 h.b0 h.so h.cz ut av aY hg la j wax0 wax1 wax3
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;obtain s|s:=ubV a_ (by decide) 21;exact q0 K4 8 ζ l u2 n u0 o h.b0 h.cz v1 aY hg la j wax0 wax2 m s;obtain x|x:=h.byH74 8;exact q0 K4 9 ζ l u2 t n h.b0 h.so h.cz v1 un uv j g0x0 wax0 wax2 s x;exact q0 K4 10 ζ l u2 t n u0 o h.b0 h.cz v1 hg la j wax0 wax2 m x;exact q0 K4 11 ζ l u2 t n u0 h.b0 h.so h.cz um aY hg j wax0 wax2 d u8
   ·rcases h.ubv high with ⟨m,d⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2,v4⟩|⟨m,d,u8,v2,v4⟩;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=h.byT74 0;exact q0 K4 12 ζ l n h.bi h.cz av aY lm j high.w5 g0x0 wax0 wax1 wax2 m s x;rcases h.cash67 with u5|⟨u5,y4⟩;exact FQ.f1 Yv 0 m u5;obtain u6|u6:=step53 r 85;exact q0 K4 13 ζ l t u0 o h.bi h.cz av aY hg lm u9 wax0 wax1 wax2 x u6;obtain u3|u3:=h.byH74 8;exact q0 K4 14 ζ l t n h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u6 u3;obtain u4|u4:=ubV ba (by decide) (-25);obtain u1|u1:=h.byH74 9;exact FQ.f7 Kd 0 t u0 v7 o lm g0x0 u4 u1;obtain u7|u7:=ubV aZ (by decide) 1;obtain v0|v0:=step53 e 0;exact q0 K4 15 ζ l n o h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u1 v0;rcases h.uCases with y0|⟨y0,y5,y1,y6,y8⟩;exact q0 K2 0 ζ l n h.bi h.cz lm j g0x0 wax0 wax1 wax2 s x u1 u7 v0 y0;exact q0 K2 1 ζ l t n h.bi h.cz um lm j g0x0 wax0 wax1 wax2 s x u1 y1;exact q0 K2 2 ζ l t o h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u1 u7;exact q0 K2 3 ζ l n h.bi h.cz av lm j u9 g0x0 wax0 wax1 wax2 s x u3 u4;exact FQ.f1 Yv 0 m v5;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=ubV b7 (by decide) 21;exact q0 K2 4 ζ l h.q.he.1 n h.bi h.cz ut aY j g0x0 wax0 wax1 wax2 m d s x;obtain u5|u5:=ubV a_ (by decide) 27;exact q0 K2 5 ζ l t u0 o h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m x u5;obtain u6|u6:=h.byH74 8;exact FQ.f6 Kc 1 t wax0 x u5 u6;obtain u3|u3:=ubV a_ (by decide) 30;exact q0 K2 6 ζ l n u0 o h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m u6 u3;obtain u4|u4:=h.byH74 9;exact q0 K2 7 ζ l t n h.bi h.cz ut j g0x0 wax0 wax1 wax2 m u8 s u3 u4;obtain u1|u1:=step53 e 0;exact q0 K2 8 ζ l n u0 h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m d u4 u1;exact q0 K2 9 ζ l n o h.bi h.cz ut j g0x0 wax0 wax1 wax2 m u8 s u4 u1;exact q0 K2 10 ζ l t n h.bi h.cz v1 aY j u9 g0x0 wax0 wax1 wax2 s v3 v6;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=step53 r 85;exact FQ.f7 Kd 1 t o aY hg lm d s x;obtain u5|u5:=h.byH74 8;exact q0 K2 11 ζ l t n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m s x u5;obtain u6|u6:=ubV ba (by decide) (-25);obtain u3|u3:=h.byH74 9;exact FQ.f8 Kn 0 t o lm j u9 g0x0 d u6 u3;obtain u4|u4:=ubV aZ (by decide) 1;obtain u1|u1:=step53 p 508;obtain u7|u7:=step53 k 133;exact FQ.f9 Ke 2 t lm j g0x0 wax0 d s u3 u7;obtain v0|v0:=h.byH74 10;exact FQ.f17 Ka 4 ζ l t n h.bi h.cz ut j g0x0 wax0 wax1 wax2 m v2 s u1 u7 v0;exact FQ.f17 Ka 5 ζ l t h.bi h.cz ut j high.w5 g0x0 wax0 wax1 wax2 m d v2 s u1 v0;obtain u7|u7:=step53 e 0;exact FQ.f3 Yw 0 n d s u7;exact q0 K2 12 ζ l n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m s u3 u4 u7;exact FQ.f7 Kd 2 t o lm j u9 d u4;exact q0 K2 13 ζ l n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m d s u5 u6;exact FQ.f6 Kc 2 t n u9 u8 s v3;exact q0 K2 14 ζ l n h.bi h.cz ut aY ie lm j g0x0 wax0 wax1 wax2 m d u8;exact q0 K2 14 ζ l n h.bi h.cz ut aY ie lm j g0x0 wax0 wax1 wax2 m d u8
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact q0 K2 15 ζ l u2 t n h.bi h.cz ut uv av aY lm j u9 g0x0 wax0 y7
    ·exact q0 Kb 0 ζ l u2 t n h.bi h.cz ut uv av aY lm j u9 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 1 ζ u2 t n h.b0 h.so h.cz ut av aY lm la j u9 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 2 ζ u2 t n h.b0 h.so h.cz ut av cm aY lm la j u9 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kb 3 ζ u2 t n h.b0 h.so h.cz ut av aY lm la j u9 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofF12863x49gen71s0r13
