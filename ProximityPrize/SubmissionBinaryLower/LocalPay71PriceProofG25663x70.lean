import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → f0
private def qA0:Int:=2314245223
private def qA1:Int:=642997997
private def qA2:Int:=6428775685
private def qA3:Int:=299737074
private def qA4:Int:=107166333
private def qA5:Int:=1928993991
private def qA6:Int:=4628490446
private def qA7:Int:=99912358
private def qA8:Int:=35722111
private def qA9:Int:=3857987982
private def qB0:Int:=599474148
private def qB1:Int:=214332666
private def qB2:Int:=15431951928
private def qB3:Int:=2397896592
private def qB4:Int:=689222257
private def qB5:Int:=493156904
private def qB6:Int:=25254721
private def qB7:Int:=2571991988
private def qB8:Int:=4114529262
private def qB9:Int:=-856892852
private def qC0:Int:=-421411406
private def qC1:Int:=246578452
private def qC2:Int:=857330664
private def qC3:Int:=8229058524
private def qC4:Int:=1371510154
private def qC5:Int:=399649432
private def qC6:Int:=142888444
private def qC7:Int:=1000520
private def qC8:Int:=-428446426
private def qC9:Int:=1285755137
private def qD0:Int:=2099802604
private def qD1:Int:=2049210
private def qD2:Int:=66558660
private def qD3:Int:=500260
private def qD4:Int:=32916243696
private def qD5:Int:=-1285755137
private def qD6:Int:=4098420
private def qD7:Int:=1405096
private def qD8:Int:=112860911
private def qD9:Int:=225721822
private def qE0:Int:=17936255
private def qE1:Int:=37069869
private def qE3:Int:=9302698307
private def qE4:Int:=8454780346
private def qE5:Int:=1100197716
private def qE6:Int:=5695336
private def qE7:Int:=7995685
private def qE8:Int:=4778769
private def qE9:Int:=1053822
private def qF0:Int:=750390
private def qF1:Int:=29854404
private def qF2:Int:=75764163
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF12863x49gen71s0r13
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xhg,X1k2,X1k3],[1,1,1]⟩]
private theorem Km:FQ.allOk 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X3l6,X3l7,X3l8,X3l9],[16,1,4,4,3]⟩,⟨[Xw,X1yx,X3la,X3lb,X3lc],[16,1,4,4,6]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kc:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xgp,X1oa,X3ld,X3le],[5,3,3,3,1,2,6,2]⟩,⟨[Xw,X7,Xxq,X1yk,X29w,X14e,X2h,X1yl],[7,6,8,8,2,3,3,12]⟩,⟨[Xw,X7,X14l,X1ax,X1dn,Xyu,X1t9],[80,24,7,14,3,12,17]⟩]
private theorem Kd:FQ.allOk 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xw,X7,X14l,X1ax,X1dn,X1kk,Xyu,X3lf,X3lg],[80,24,7,-3,3,17,12,51,17]⟩]
private theorem Kn:FQ.allOk 8 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,X8y,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[Xw,Xiz,Xkf,Xm2,X1ta,Xyv,X82,X3lh,X3li],[14,4,12,8,-3,6,6,10,12]⟩]
private theorem Ke:FQ.allOk 9 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xwg,X1nn,X3lj,X3lk,X3ll],[10,14,6,6,2,2,2,-1,1,5,1]⟩]
private theorem Ko:FQ.allOk 10 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[X1yy,X0,X1,Xg,X6k,Xe,X8,X1e,Xk,X19,Xm,X2i,X3,X4],[6,qA9,17522781940,4402633964,qC1,4135333542,60,2137742121,2198349438,1200,5213703981,856892852,qB0,qB1]⟩]
private theorem Kp:FQ.allOk 13 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[X1yy,X0,Xv0,X9,X1,X5,Xg,X6,X8,X19,X1r,Xga,Xf,X2n9,X2na],[1,qA1,qA7,2460513960,1002547121,133700091,400,qB4,10,200,1371509754,49,qA0,99912407,qA8]⟩,⟨[X1yy,X0,Xv0,X1,X4a,X6,X8,X19,X1w,Xga,X2i,X14m,X18s,Xi,Xuw],[4,qB7,qC5,8911150952,3770941876,2756889028,40,800,5486039016,28687437,585076548,428336869,qC6,17979161420,4900964068]⟩,⟨[X1yy,X0,Xv0,X1,X6,X8,Xa,Xga,X4i,X2i,X14m,X18s,X1j,Xo,X3z],[4,qB7,qC5,4010186884,2756889028,40,800,28687437,9256980892,5486040616,428336869,qC6,-534800364,5486040616,4900964068]⟩]
private theorem Kf:FQ.allOk 14 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xdj,X0,X23,Xc,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xu5,X1g0,X1tb],[3,qA5,qA3,3675722691,2873922622,qD8,qC1,qA0,30,600,qB8,8464828200,8443613696,1928446573,qA4,qA2]⟩,⟨[Xdj,X0,X23,Xc,X1,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xu5,X1g0,X1tb],[3,qA5,qA3,3675722691,2761061711,qC1,qA0,30,qD8,600,4227390173,8464828200,8443613696,1928446573,qA4,qA2]⟩,⟨[Xdj,X0,X23,X1,X7,Xe,X3,X19,Xr,Xbt,X9b,Xh,Xxr,X1ay,Xmo,X1yz],[6,310496800,qB0,18605396614,qB5,qA6,60,1200,qC3,3547491182,215211884,qD9,5280384166,7577167204,214223213,qB1]⟩,⟨[Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,X14n,Xv1,Xg8,X1z0],[3,qA5,2640192083,qE3,qC1,qA0,30,600,qB8,qD8,qC8,4413937674,qA3,qA4,qA2,3171465528]⟩,⟨[Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,X14n,Xv1,X2nb,X2nc],[3,qA5,2640192083,qE3,qC1,qA0,30,600,qB8,qD8,qC8,4413937674,qA3,qA4,qA2,3171465528]⟩,⟨[Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,X14n,Xv1,X2nd,X2ne],[3,qA5,2640192083,qE3,qC1,qA0,30,600,qB8,qD8,qC8,4413937674,qA3,qA4,qA2,3171465528]⟩,⟨[Xdj,X0,X9,X1,X7,Xe,X3,X19,Xr,Xh,Xv,X7e,X14n,Xv1,Xzz,X2ah],[3,qA5,2640192083,qE3,qC1,qA0,30,600,qB8,qD8,qC8,4413937674,qA3,qA4,qA2,3171465528]⟩,⟨[Xdj,X0,X9,X1,Xg,X7,Xe,X3,X19,X1r,X9b,Xv,X3o,X7e,X1z1,X2nf],[6,qA9,877613142,10150616268,401102673,qB5,qA6,60,1200,qC3,1224,qB9,4227390173,8827875348,qB0,qB1]⟩]
private theorem K7:FQ.allOk 15 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,Xk,X19,X10,X9b,X7p,X1g0,Xvv,X1ob],[5,3214989985,499561790,6126204485,8030946237,4956468227,2125552446,5571663731,50,8573746464,1000,5143765078,4035615941,7214336056,178610555,2141684345,5143765078]⟩,⟨[Xdj,X0,X23,Xc,X1,X5,X1i,X7,Xe,X3,X19,X10,X9b,X7p,Xu5,X1g0,X1ob],[4,qB7,qC5,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2286151641,4400790864,428336869,qC6,5143020548]⟩,⟨[Xdj,X0,Xc,X1,X7,Xe,X3,Xk,X19,Xr,X9b,X7p,Xv,X4,X1tc,X2ng,Xiu],[6,qA9,7351445382,5522123422,qB5,qA6,60,qD9,1200,qE4,8315125047,16887227392,qB9,qB0,qA2,qB1,qA2]⟩,⟨[Xdj,X0,Xc,X1,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xv,X1z2,X14n,Xfh,Xiu],[6,qA9,7351445382,5747845244,qD9,qB5,qA6,60,1200,qC3,4799958986,16887227392,qB9,qA2,qB0,qB1,qA2]⟩,⟨[Xdj,X0,Xc,Xd,X7,Xe,X3,X19,Xr,X9b,X7p,Xv,Xws,X12q,Xv1,Xiu,X1td],[6,qA9,13099290626,qD9,qB5,qA6,60,1200,qC3,2959767251,28382917880,qB9,qB0,8703224159,qB1,qE3,5747845244]⟩,⟨[Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,X12q,Xv1,Xiu,X1z3,X2nh],[6,qA9,29783129496,qB5,qA6,60,qC3,1200,44841034928,qE4,qB9,qB0,12817753421,qB1,13417227569,7074296513,13976903768]⟩,⟨[Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,X12q,Xv1,Xiu,X2ai,X2ni],[6,qA9,29783129496,qB5,qA6,60,qC3,1200,44841034928,qE4,qB9,qB0,12817753421,qB1,13417227569,7074296513,13976903768]⟩,⟨[Xdj,X0,Xc,X7,Xe,X3,X17,X19,X7p,Xh,Xv,Xws,X12q,Xv1,Xiu,X2aj,Xvt],[6,qA9,29783129496,qB5,qA6,60,qC3,1200,44841034928,qE4,qB9,qB0,12817753421,qB1,13417227569,7074296513,13976903768]⟩,⟨[Xdj,X0,Xc,X1,X7,Xe,X3,X19,Xr,X7p,Xh,Xv,Xws,X12q,Xv1,Xiu,X2ak],[6,qA9,7577167204,5747845244,qB5,qA6,60,1200,qC3,16887227392,qD9,qB9,qB0,5829301537,qB1,qA2,85844629]⟩,⟨[Xdj,Xc,X1,X7,Xe,X3,Xk,X19,Xr,Xbt,X9b,Xv,Xws,X1g1,X1g2,Xiu,X2nj],[6,7351445382,5522123422,qB5,qA6,60,qD9,1200,qE4,qA9,2443505173,qB9,qB0,1714662546,qB1,qA2,4757638207]⟩,⟨[Xdj,X1,X7,Xe,X3,X19,X1r,X9b,Xh,Xv,X3o,X1g1,X1g2,Xiu,Xwt,X1g3,X5r],[3,5094160083,qC1,qA0,30,600,qB8,1071664548,438806571,qC8,1894291801,857331273,qA4,209977311,qA3,325854354,-1928993991]⟩,⟨[Xdj,X1,X7,Xe,X3,X19,X1r,Xbt,X9b,Xh,Xv,X3o,X1g2,Xiu,Xwt,X1g3,X12r],[3,5094160083,qC1,qA0,30,600,qB8,qA5,1830,438806571,qC8,1894291801,qA4,209977311,qA3,325854354,-857331273]⟩,⟨[Xdj,X1,X7,Xe,X3,X19,X1r,Xbt,X9b,Xh,Xv,X3o,X1g2,Xiu,Xwt,X1g3,X1oc],[3,5094160083,qC1,qA0,30,600,qB8,1071662718,1714664376,438806571,qC8,1894291801,qA4,209977311,qA3,325854354,857331273]⟩,⟨[Xdj,X0,Xc,X5,X7,Xe,X3,X19,X97,Xf1,Xfr,X1g4,X7k,X68,Xu6,X4,X2nk],[7,4500985979,1827650970,12928170509,12222357902,3548843083,70,1400,3200189426,5201142856,9599261564,6749035309,4744693880,-9949224735,2199059354,699386506,250054777]⟩,⟨[Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X5e,X36,X7e,X12s,X1az,Xo,X3lm,X1z0],[24,qB2,qB3,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,qC2,qD4,252407770,173518567]⟩,⟨[Xdj,X0,X23,X1,X7,Xe,X3,Xa,Xr,X7p,Xh,X36,X12s,X1az,Xo,X1z3,X3ln],[6,qA9,qB0,23885780780,qB5,qA6,60,1200,2948674358,4029676022,5506105988,-6428775685,-214223213,qB1,5280386566,1286546855,qA2]⟩]
private theorem K3:FQ.allOk 16 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X7p,X5e,X36,X12s,X1az,Xo,X3lo,X2nl],[24,qB2,qB3,5242859632,21185616000,8988406908,47988958092,240,4800,29869888434,32265146130,-32590694913,5442231070,qC2,qD4,6356985121,2305873004]⟩,⟨[Xdj,X0,X23,X1,X7,Xe,X3,Xa,X10,X7p,X5e,X36,X12s,X1az,Xo,X2ai,X3lp],[4,qB7,qC5,8060722232,2555382660,2824831812,40,800,1704954420,3669342134,1243719938,-4777296183,348630251,qC6,371177356,366252177,1828621825]⟩,⟨[Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X5e,X36,X7e,X12s,X1az,Xo,X3lq,X2ah],[24,qB2,qB3,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,qC2,qD4,252407770,173518567]⟩,⟨[Xdj,X0,X23,Xc,X1,X5,X1i,X7,X3,Xa,X7p,X5e,X36,X12s,X1az,Xo,X2ak],[1,qA1,qA7,25240777,577523875,305210125,85755017,1710777983,10,200,qE5,1200000120,qD5,178588654,qA8,qC4,131953]⟩,⟨[Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X7p,X5e,X36,X12s,X1az,Xo,X2aj,X3lr],[24,qB2,qB3,14466351648,21185616000,8988406908,47988958092,240,4800,35645127184,32265146130,-35478314288,6018699321,qC2,qD4,4045833997,5775238750]⟩,⟨[Xdj,X0,X23,Xc,X5,X1i,X7,X3,Xa,X9b,X7p,X5e,X36,X12s,X1az,Xo,X3ls],[24,qB2,qB3,14466351648,21185616000,8988406908,47988958092,240,4800,4045833997,35645127184,32265146130,-35478314288,6018699321,qC2,qD4,5775238750]⟩,⟨[Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,X17,X9b,X7p,X36,X12s,X1az,Xjq,X6i],[1,qA1,qA7,1225240897,1777523995,305210125,510777863,1200000120,10,qC4,131953,qE5,qD5,178588654,qA8,200,qC9]⟩,⟨[Xdj,X0,Xc,X1,X5,X7,Xe,X3,X19,X97,Xf1,Xfr,X1g4,X68,X1z4,X4,X51],[1,qA1,396655678,948938776,762380043,1339363082,371414901,10,200,457169918,314398878,qE5,828585219,qD5,178588654,qA7,qA8]⟩,⟨[Xdj,X0,X23,X1,X5,X1i,X7,X3,Xa,X9b,X7p,X5e,X36,X113,X61,Xo,X2nl],[48,30863903856,4795793184,26913441136,15457790864,4520093248,82521195616,480,9600,336566341,53011416584,57801931976,-61817209684,8547014615,1714661328,65832487392,504815540]⟩,⟨[Xdj,X0,X23,Xc,X1,X7,Xe,X3,Xa,Xk,Xr,X36,X7e,X113,X61,X3lt,X1z0],[24,qB2,qB3,80835987008,73518699168,1972627616,18513961784,240,4800,902877688,33819121384,-25715102740,-16118704088,5571882833,qC2,25715102740,16710598661]⟩,⟨[Xdj,X0,X23,Xc,X1,X5,X1i,X7,X3,Xa,X7p,X5e,X36,X113,X61,Xo,X1z3],[1,qA1,qA7,25240777,577523875,305210125,85755017,1710777983,10,200,qE5,1200000120,qD5,178588654,qA8,qC4,175755]⟩,⟨[Xdj,X0,X23,Xc,X1,X5,X7,Xe,X3,X17,X9b,X7p,X36,X113,X61,Xjq,X6i],[1,qA1,qA7,1225240897,1777523995,305210125,510777863,1200000120,10,qC4,175755,qE5,qD5,178588654,qA8,200,qC9]⟩,⟨[Xdj,X0,X1,X6,X3,X97,Xf1,X91,X68,X7x,X5d,X35,X4,Xvw,Xjq,Xi,Xzn],[1,qA1,1463061001,qB4,10,910995874,500,324277709,61837253,450481594,qD0,qC0,qA7,qA8,680738934,3583794481,680738734]⟩,⟨[Xdj,X0,Xc,X5,X18,X6,X3,X97,Xf1,Xfr,X91,Xu,X35,X4,Xvw,X5h,X1yl],[3,qA5,1301665816,15658081365,5750660871,2067666771,30,1371509754,11381699138,5082289826,2374056875,6942735669,-1264234218,qA3,qA4,600,17072546457]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,X1jw,X2nm],[1,qA1,301435850,1916886957,qB4,10,457169918,923805047,qA0,2404582816,qC0,qA7,qA8,4037620437,200,457170318,304779712]⟩,⟨[Xdj,X0,X1,X18,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,X1kl,X2h],[1,qA1,1688301798,228585159,qB4,10,457169918,1000000100,qA0,qD0,qC0,qA7,qA8,4037620437,200,500,225240797]⟩]
private theorem K4:FQ.allOk 16 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xdj,X0,X1,X6,X3,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,X1kl,Xu7,X32,Xo],[3,qA5,7122170625,2067666771,30,qA0,5571225515,6299407812,-1264234218,qA3,qA4,13484371065,600,1500,qC4,2753052994,qB8]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,X17,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,X1kl,X1od],[1,qA1,225240797,1688301798,qB4,10,1371509754,1000000100,qA0,qD0,qC0,qA7,qA8,4494790355,200,500,685755077]⟩,⟨[Xdj,X0,Xc,X18,X6,X3,X97,X91,X68,X5d,X35,X4,Xvw,Xi,X5h,X1kl,X2al],[1,qA1,3039077127,1916886957,qB4,10,457169918,1562767366,3439779755,qD0,qC0,qA7,qA8,4037620437,200,500,1125534532]⟩,⟨[Xdj,X0,X1,X6,X3,X97,X91,X68,Xu,X5d,X35,X4,Xvw,Xi,X5h,X2am,X2nn],[1,qA1,1916886957,qB4,10,457169918,884871430,2197444372,116800851,1986346115,qC0,qA7,qA8,3570417033,200,113456989,340369467]⟩,⟨[Xdj,X0,X9,X1,X6,X3,X19,X9b,X36,X7e,Xyw,X4,Xb5,X3t,Xa1,Xi,X3lu],[4,qB7,585077028,18753208392,2756889028,40,2743020308,3371512354,-428775085,5027700062,-1685645624,qC5,qC6,2743019508,qA6,17979161420,5057265531]⟩,⟨[Xdj,X0,Xc,X5,X18,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,X3lv,X3lw],[1,qA1,2121342863,14258418037,2374056875,qB4,10,685755077,1658395972,4688302098,4788104502,-869461639,qA7,qA8,685754877,2240251915,1792200932]⟩,⟨[Xdj,X0,X1,X5,X18,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,X2am,X3lx],[24,qB2,54717318376,123332759384,2260046624,16541334168,240,16458121848,12442844140,57801931976,60197189672,-13789596435,qB3,qC2,16458117048,12252420970,14702890764]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,X1z5,Xi,X3ly,X3lz],[16,10287967952,23034055032,37984910000,11027556112,160,10972081232,-1715100340,20110800248,-1685316965,1598597728,571553776,10972078032,18513961784,53402683896,20229062124,16857543770]⟩,⟨[Xdj,X0,X1,X5,X6,X3,X19,X68,Xu,X5d,X35,X4,Xvw,X3t,X3m0,X1kl,X2h],[1,qA1,3002546921,2248230353,qB4,10,685755077,314245023,1685755177,qD0,qC0,qA7,qA8,685754877,314245023,500,1539485920]⟩,⟨[Xdj,X0,X1,X18,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,X1z5,Xi,X1kl,X32],[1,qA1,688301698,1685755177,qB4,10,685755077,314245023,qD0,qC0,qA7,qA8,685754877,2000000200,2494790155,500,2774759503]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,Xa,X9b,X36,Xu,X7e,Xyw,X4,Xb5,X1j,X6t,Xo],[1,qA1,1225240897,2688301898,qB4,10,200,500,314245023,2000000200,qD0,qC0,qA7,qA8,-3505210445,314245023,qC4]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,Xi,X1jw,X2nm],[3,qA5,1361477468,7122170625,2067666771,30,2057265231,qA0,6942735669,9042428120,-1264234218,qA3,qA4,2057264631,13484371065,4114530462,2743018808]⟩,⟨[Xdj,X0,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,Xi,X1kl,Xu7,X32],[3,qA5,7122170625,2067666771,30,2057265231,qA0,5571225515,6299407812,-1264234218,qA3,qA4,2057264631,13484371065,1500,qC4,2753052994]⟩,⟨[Xdj,X0,X1,X6,X3,X19,X91,X68,X5d,X35,X4,Xvw,X3t,X34,Xi,X2am,X2nn],[9,5786981973,26872617863,6203000313,90,6171795693,6942735669,20828207007,14783692974,-3792702654,899211222,321498999,6171793893,2753052994,43206166189,4114534962,12343591386]⟩,⟨[Xdj,X0,X1,X6,X3,X19,X9b,Xh,X4p,X36,X7e,Xyw,X4,Xb5,X3t,Xam,Xso],[4,qB7,8515009925,2756889028,40,2743020308,2000,15316395499,6743020708,14743021508,8399210416,-1685645624,qC5,qC6,2743019508,5486040616,2662765921]⟩,⟨[Xdj,X0,X23,Xc,X1,X6,X3,X19,Xr,X10,X9b,X4p,X36,Xu,X7e,Xbu,X2no],[2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,857331762,1101042049,2830574144,1797916302,4199605208,842822812,71444222]⟩]
private theorem K2:FQ.allOk 16 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xdj,X0,X23,Xc,X1,X6,X3,X19,Xr,X10,X9b,X4p,X36,Xu,X7e,X1yz,X1z6],[2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,1271489242,1101042049,2830574144,1797916302,4199605208,71444222,842822812]⟩,⟨[Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,X9b,X4p,X5e,X36,Xu,X6m,X5r,X102],[24,qB3,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,30412818224,5144558593,13600929993,-9139332246,3997975134,-18977349400,-15431951928,qC2]⟩,⟨[Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,Xbt,X9b,X4p,X5e,X36,Xu,X12r,X102],[24,qB3,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,qB2,33958215696,5144558593,13600929993,-9139332246,3997975134,-18977349400,qC2]⟩,⟨[Xdj,X23,Xc,X1,X7,Xe,X3,X19,X10,X9b,X4p,X5e,X36,Xu,X1z7,X1oc,X102],[24,qB3,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,68367517024,5144558593,13600929993,-9139332246,3997975134,3545397472,qB2,qC2]⟩]
private theorem Kb:FQ.allOk 16 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,X4,X1km,X2np,X103],[4,qB7,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,1686151287,4400790864,2857418464,qC5,qC9,qC6,qC9]⟩,⟨[Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,X1kn,X1z8,X51,X103],[4,qB7,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2342802566,4400790864,2857418464,qC9,qC5,qC6,qC9]⟩,⟨[Xdj,X0,Xc,X1,X5,X18,X7,Xe,X3,X19,X97,Xf1,Xfr,Xv,X1b0,X1ko,X2nq,X103],[4,qB7,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2200154981,4400790864,2857418464,qC5,886105705,qC6,qC9]⟩,⟨[Xdj,Xc,X1,X5,X18,X7,Xe,X3,X1e,X19,X97,X1z9,Xf1,Xv,X1b0,X1te,X2nr,X103],[3,2817405266,5847562440,1600486189,1970765202,1360670104,3428336875,30,858317425,600,1371509754,qA5,5527483395,1799736878,qA3,4199606229,qA4,835568739]⟩,⟨[Xdj,X0,Xc,X1,X6,X3,X19,X68,X5d,X35,X4,Xvw,X3t,X1oe,Xi,X2ns,X3m1,X3m2],[40,25719919880,103870042040,184789063612,27568890280,400,27430203080,-13715101540,31422299240,16572322145,3996494320,1428884440,27430195080,qC4,207221817280,2743020308,188575519700,148002845390]⟩,⟨[Xdj,X0,Xc,X6,X3,X19,X68,X7x,X5d,X35,X4,Xvw,X3t,X34,X1oe,Xi,X2ns,X3m3],[130,83589739610,676614993549,89598893410,1300,89148160010,-91717959930,188575519700,762136791480,-146501442710,12988606540,4643874430,89148134010,175870958873,9171795993,943629624883,18343591986,61145371620]⟩]
private theorem Ka:FQ.allOk 17 Cd=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x49gen71s0r13 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f13 Kp 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.so h.cz re un ut ezr kwz l0 y0
  ·exact f0 Kf 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   rcases h.vCases with j|⟨j,s,t,x,y,m⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with l|l;exact FQ.f5 Yn 0 h.q.hv.1 ez kwz l;exact f0 Kf 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz ut uk hmin kwz tf y0 j l
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    exact f0 Kf 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin kz kwz tf y0 j m ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have t:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;exact q0 K3 0 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg l n j;exact j0 K7 0 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg m l j;rcases more (by clear ζ;omega) with j|j;exact q0 K3 1 ζ h.q.hc h.q.hL s h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg m l j;exact j0 K7 1 ζ h.q.hc h.q.hL s h.q.hi h.b0 h.so h.cz un ut uv hmin hg m l j;exact j0 K7 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz ut uv cm hmin ie gr her m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.hc
  have n:=h.q.he.2
  have d:=h.q.he.1
  have u7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 Ka 0 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av hmin hg hk hL wax0 wax1 j;exact q0 K3 2 ζ m n l h.b0 h.so h.cz un ut uv hmin hg hk hL wax0 wax1 j;rcases nu with j|j;exact FQ.f17 Ka 1 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av hmin hg hk wax0 wax1 wax3 j;exact q0 K3 3 ζ m n l h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f17 Ka 2 ζ m n l u7 h.q.ha h.b0 h.so h.cz ut av hmin hg hk lmu wax0 wax3 j;rcases splitGap53 h.q.hp (by decide) 31 with s|s;exact q0 K3 4 ζ m n h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk lmu wax0 wax3 j s;rcases splitMultiple53 h.hd (by decide) 8 with x|x;exact j0 K7 3 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 s x;rcases splitGap53 h.q.hp (by decide) 35 with u0|u0;exact q0 K3 5 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j x u0;rcases splitMultiple53 h.hd (by decide) 9 with u1|u1;exact j0 K7 4 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u0 u1;rcases splitGap53 h.q.hp (by decide) 39 with u2|u2;exact q0 K3 6 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j u1 u2;rcases splitMultiple53 h.hd (by decide) 10 with u3|u3;exact j0 K7 5 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u2 u3;rcases splitGap53 h.q.hp (by decide) 43 with u4|u4;exact q0 K3 7 ζ m n h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 j u3 u4;rcases splitMultiple53 h.hd (by decide) 11 with u5|u5;exact j0 K7 6 ζ m d l h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 u4 u5;exact q0 K3 8 ζ m n l h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 j u5;exact j0 K7 7 ζ m d l h.q.hr h.b0 h.so h.cz ut ue hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f17 Ka 3 ζ n l u7 h.q.ha h.b0 h.so h.cz re ut av cm hmin hk lmu g0x0 y j;rcases nearDiv53 nuq with s|⟨s,u6⟩;exact q0 K3 9 ζ n l h.b0 h.so h.cz un ut uv cm hmin hk lmu g0x0 y j s;rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩;exact FQ.f2 Km 0 hmin g0x0 x;exact q0 K3 10 ζ l h.b0 h.so h.cz ut ue hmin ie hk rv g0x0 y j s u6 o;exact q0 K3 11 ζ l h.b0 h.so h.cz ut ue cm hmin ie hk rv y j s u6 x;exact q0 K3 12 ζ l h.b0 h.so h.cz ut ue cm hmin ie hk rv y j s u6 o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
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
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Ke 0 u0 v7 o h.b0 h.so hmin hg hw j wax0
   ·exact FQ.f9 Ke 1 u0 v7 o h.b0 h.so hmin hg hw j wax0
   ·exact q0 K3 13 ζ l t u0 h.b0 h.so h.cz ut av hmin hg la hw j wax0 wax1 wax2
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;rcases splitMultiple53 hgre (by decide) (-44) with s|s;rcases splitMultiple53 h.hd (by decide) 8 with x|x;exact q0 K3 14 ζ l u2 n u0 o h.b0 h.cz v1 la j g0x0 wax0 wax1 m s x;rcases splitMultiple53 hgap (by decide) 7 with u5|u5;exact q0 K3 15 ζ l u2 n h.b0 h.so h.cz v1 uv hg ie j wax0 wax1 m x u5;rcases splitMultiple53 hkpe (by decide) 21 with u6|u6;exact q0 K4 0 ζ l u2 t u0 o h.b0 h.cz v1 hg la j wax0 wax1 m u5 u6;rcases splitMultiple53 h.hd (by decide) 9 with u3|u3;exact FQ.f6 Kc 0 t wax0 u5 u6 u3;rcases splitMultiple53 hgap (by decide) 8 with u4|u4;exact q0 K4 1 ζ l u2 n h.b0 h.so h.cz v1 av hg la j wax0 wax1 m u3 u4;rcases splitMultiple53 h.hd (by decide) 10 with u1|u1;exact FQ.f10 Ko 0 t u0 v7 o h.b0 h.so hg j wax0 u4 u1;rcases splitMultiple53 hgre (by decide) (-61) with u7|u7;rcases splitMultiple53 h.hd (by decide) 11 with v0|v0;exact q0 K4 2 ζ l u2 n u0 o h.b0 h.cz v1 la j g0x0 wax0 wax1 m u7 v0;exact q0 K4 3 ζ l u2 t n u0 o h.b0 h.cz v1 hg la j wax0 wax1 m v0;exact q0 K4 4 ζ l u2 t u0 o h.b0 h.cz v1 hg la j wax0 wax1 m u1 u7;exact q0 K4 5 ζ l u2 t u0 o h.b0 h.cz v1 hmin hg la j wax0 wax1 m s;exact q0 K4 6 ζ l u2 t n u0 h.b0 h.so h.cz um hmin hg j wax0 wax1 d u8
   ·exact q0 K4 7 ζ l t n u0 h.b0 h.so h.cz ut av hmin hg la j wax0 wax1 wax3
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;rcases splitMultiple53 hkpe (by decide) 21 with s|s;exact q0 K4 8 ζ l u2 n u0 o h.b0 h.cz v1 hmin hg la j wax0 wax2 m s;rcases splitMultiple53 h.hd (by decide) 8 with x|x;exact q0 K4 9 ζ l u2 t n h.b0 h.so h.cz v1 un uv j g0x0 wax0 wax2 s x;exact q0 K4 10 ζ l u2 t n u0 o h.b0 h.cz v1 hg la j wax0 wax2 m x;exact q0 K4 11 ζ l u2 t n u0 h.b0 h.so h.cz um hmin hg j wax0 wax2 d u8
   ·rcases h.mains60 high with ⟨m,d⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2,v4⟩|⟨m,d,u8,v2,v4⟩;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;rcases splitGap53 h.modT (by decide) 0 with x|x;exact q0 K4 12 ζ l n h.bi h.cz av hmin lm j high.w5 g0x0 wax0 wax1 wax2 m s x;rcases h.cash67 with u5|⟨u5,y4⟩;exact FQ.f1 Yv 0 m u5;rcases step53 r 85 with u6|u6;exact q0 K4 13 ζ l t u0 o h.bi h.cz av hmin hg lm u9 wax0 wax1 wax2 x u6;rcases splitMultiple53 h.hd (by decide) 8 with u3|u3;exact q0 K4 14 ζ l t n h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u6 u3;rcases splitMultiple53 hrp (by decide) (-25) with u4|u4;rcases splitMultiple53 h.hd (by decide) 9 with u1|u1;exact FQ.f7 Kd 0 t u0 v7 o lm g0x0 u4 u1;rcases splitMultiple53 hgre (by decide) 1 with u7|u7;rcases step53 e 0 with v0|v0;exact q0 K4 15 ζ l n o h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u1 v0;rcases h.uCases with y0|⟨y0,y5,y1,y6,y8⟩;exact q0 K2 0 ζ l n h.bi h.cz lm j g0x0 wax0 wax1 wax2 s x u1 u7 v0 y0;exact q0 K2 1 ζ l t n h.bi h.cz um lm j g0x0 wax0 wax1 wax2 s x u1 y1;exact q0 K2 2 ζ l t o h.bi h.cz av lm j g0x0 wax0 wax1 wax2 s x u1 u7;exact q0 K2 3 ζ l n h.bi h.cz av lm j u9 g0x0 wax0 wax1 wax2 s x u3 u4;exact FQ.f1 Yv 0 m v5;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;rcases splitMultiple53 hgap (by decide) 21 with x|x;exact q0 K2 4 ζ l h.q.he.1 n h.bi h.cz ut hmin j g0x0 wax0 wax1 wax2 m d s x;rcases splitMultiple53 hkpe (by decide) 27 with u5|u5;exact q0 K2 5 ζ l t u0 o h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m x u5;rcases splitMultiple53 h.hd (by decide) 8 with u6|u6;exact FQ.f6 Kc 1 t wax0 x u5 u6;rcases splitMultiple53 hkpe (by decide) 30 with u3|u3;exact q0 K2 6 ζ l n u0 o h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m u6 u3;rcases splitMultiple53 h.hd (by decide) 9 with u4|u4;exact q0 K2 7 ζ l t n h.bi h.cz ut j g0x0 wax0 wax1 wax2 m u8 s u3 u4;rcases step53 e 0 with u1|u1;exact q0 K2 8 ζ l n u0 h.bi h.cz ut j u9 g0x0 wax0 wax1 wax2 m d u4 u1;exact q0 K2 9 ζ l n o h.bi h.cz ut j g0x0 wax0 wax1 wax2 m u8 s u4 u1;exact q0 K2 10 ζ l t n h.bi h.cz v1 hmin j u9 g0x0 wax0 wax1 wax2 s v3 v6;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;rcases step53 r 85 with x|x;exact FQ.f7 Kd 1 t o hmin hg lm d s x;rcases splitMultiple53 h.hd (by decide) 8 with u5|u5;exact q0 K2 11 ζ l t n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m s x u5;rcases splitMultiple53 hrp (by decide) (-25) with u6|u6;rcases splitMultiple53 h.hd (by decide) 9 with u3|u3;exact FQ.f8 Kn 0 t o lm j u9 g0x0 d u6 u3;rcases splitMultiple53 hgre (by decide) 1 with u4|u4;rcases step53 p 508 with u1|u1;rcases step53 k 133 with u7|u7;exact FQ.f9 Ke 2 t lm j g0x0 wax0 d s u3 u7;rcases splitMultiple53 h.hd (by decide) 10 with v0|v0;exact FQ.f17 Ka 4 ζ l t n h.bi h.cz ut j g0x0 wax0 wax1 wax2 m v2 s u1 u7 v0;exact FQ.f17 Ka 5 ζ l t h.bi h.cz ut j high.w5 g0x0 wax0 wax1 wax2 m d v2 s u1 v0;rcases step53 e 0 with u7|u7;exact FQ.f3 Yw 0 n d s u7;exact q0 K2 12 ζ l n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m s u3 u4 u7;exact FQ.f7 Kd 2 t o lm j u9 d u4;exact q0 K2 13 ζ l n h.bi h.cz ut lm j g0x0 wax0 wax1 wax2 m d s u5 u6;exact FQ.f6 Kc 2 t n u9 u8 s v3;exact q0 K2 14 ζ l n h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 m d u8;exact q0 K2 14 ζ l n h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 m d u8
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact q0 K2 15 ζ l u2 t n h.bi h.cz ut uv av hmin lm j u9 g0x0 wax0 y7
    ·exact q0 Kb 0 ζ l u2 t n h.bi h.cz ut uv av hmin lm j u9 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 1 ζ u2 t n h.b0 h.so h.cz ut av hmin lm la j u9 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 2 ζ u2 t n h.b0 h.so h.cz ut av cm hmin lm la j u9 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 Kb 3 ζ u2 t n h.b0 h.so h.cz ut av hmin lm la j u9 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x49gen71s0r13

section ProofsPointG64Skip63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[X25,X3mm,X3mn],[2,1,1]⟩,⟨[Xym,X3mt,X3mu],[2,1,1]⟩,⟨[X1ku,X3d,Xl6],[1,1,1]⟩,⟨[Xhw,X1fu,Xl6],[1,1,1]⟩]
private theorem Kg:FQ.allOk 2 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[X183,X2az,X3mw,X1tq,X3mx,X2os],[8,(-4),1,4,4,8]⟩,⟨[X1f,X183,X3ng,X3nh,X3ni,X3nj],[2,2,(-1),1,1,4]⟩,⟨[X2az,Xyy,X3nk,X3nl,X8n,X3nm],[4,8,1,4,4,8]⟩]
private theorem Kk:FQ.allOk 5 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[X7,Xp4,Xg,X13z,X1zr,X16d,X2oa],[3,2,3,4,1,1,6]⟩,⟨[Xlj,X7,Xp4,X13z,X16d,X1tk,X2au],[5,3,3,4,1,6,3]⟩,⟨[X3mv,X1kt,X1zu,X2ar,X2or,Xn0,X25],[4,16,5,20,4,8,20]⟩,⟨[Xlj,X1,X1om,X1zy,Xsf,X60],[2,1,1,1,(-3),1]⟩,⟨[Xlj,X7,Xp4,Xg,X13z,X16d,X3na],[5,3,3,3,4,1,6]⟩,⟨[Xlj,X7,Xp4,X13z,X16d,X2au,X1tk],[5,3,3,4,1,3,6]⟩,⟨[Xlj,X7,Xp4,Xg,X16d,X1nd,X3nn],[5,3,3,3,1,(-4),6]⟩,⟨[Xlj,X7,Xp4,X16d,X1nd,X2au,X2p3],[5,3,3,1,(-4),3,6]⟩]
private theorem K8:FQ.allOk 6 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[X5,X7,X18t,X1tf,X3m8,X14o,X1ol,Xo],[28,4,4,12,(-1),4,12,12]⟩,⟨[X1ks,X18u,Xzm,X1zu,X1tk,X2oh,X25,X2ar],[4,12,8,3,4,4,12,12]⟩,⟨[X7,X2om,X13z,X1zr,X16d,X3mr,X1fc,X3ms],[3,3,4,3,1,2,3,8]⟩,⟨[X7,X1kr,X2ax,Xzm,X1g9,X2av,X1zv,Xeo],[20,20,4,16,5,20,4,12]⟩,⟨[X7,Xp4,X1kr,X2ax,Xzm,X1g9,X1zv,X2aq],[20,12,8,4,16,5,4,20]⟩,⟨[X7,Xp4,Xk,Xkd,X1ks,X18u,X2b0,X2oa],[3,3,5,6,1,(-1),1,9]⟩,⟨[Xlj,Xp4,Xkd,X18u,X1om,X1tk,Xsf,X60],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[X7,Xp4,X1kr,X2ax,Xzm,X1g9,X1tm,X2aq],[20,8,12,4,16,5,4,20]⟩,⟨[X1f,X1ks,X18u,Xzm,X1zu,X25,X2ar],[4,4,12,8,3,12,12]⟩,⟨[Xlj,Xp4,X18u,X1om,X3o0,Xsf,X60,X2p3],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Kh:FQ.allOk 7 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xg,Xp4,X3m4,X3m5,X2nx,X2an,Xsf,X2ao,X1g5],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[X5,Xd,X9,X7,Xyx,X182,X1kp,X104,X3m6],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[X5,Xd,X9,X7,Xyx,X182,X1kp,X104,X3m7],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[X5,Xd,X9,X7,Xyx,X182,X104,X3m9,X2ap],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[X5,Xd,X9,X7,Xyx,X182,X104,X3ma,X1zp],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[X7,Xp4,X1kr,X1zs,X1zt,X1tj,X1g9,X2aq],[12,8,4,4,12,8,3,12]⟩,⟨[X2oi,X2oj,X2ok,X1tj,X3mo,X1tk,X2ol,X2at,X25],[3,3,1,10,1,5,28,3,98]⟩,⟨[X1di,X1zs,X1zt,X1tj,X1g9,X2ou,X2m,X2av],[14,4,12,8,3,6,6,12]⟩,⟨[X1f,X2oi,X2oj,X2ok,X1tj,X1zu,X2ol,X2at,X25],[20,4,4,8,40,7,4,4,164]⟩,⟨[X7,X3nu,X1zr,X1ks,X18u,X3nv,X2oy],[3,1,3,1,2,1,2]⟩]
private theorem K6:FQ.allOk 8 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[X7,X3mp,X1kr,X1zs,X1zt,X1tj,X1g9,X1tm,X2av,X3mq],[3,1,3,1,4,4,1,2,4,1]⟩,⟨[X7,Xp4,X2oo,X1kr,X2ay,X2op,X1to,X1g9,X1zv,X2oq],[210,183,5,27,5,11,54,10,1,5]⟩,⟨[X1di,X2ay,X1to,X3n0,X3n1,X3n2,X2m,X3n3,X3n4,X4b],[336,76,152,23,8,8,168,412,16,164]⟩,⟨[X7,Xp4,X2oo,X1kr,X2ay,X2op,X1to,X1g9,X1tm,X2oq],[210,182,5,28,5,11,54,10,1,5]⟩,⟨[X5,X7,Xyx,X2oz,X104,X2p0,X3nw,X2p1,X3nx,X25],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem Ki:FQ.allOk 9 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[X1f,X3me,X3mf,X3mg,X3mh,X3mi,X3mj,X2oh,X3mk,X25,X3ml],[30,55,180,140,30,3,70,40,54,165,3]⟩,⟨[X5,X7,X18t,X3np,X1op,X3nq,X3nr,X2ow,X3ns,X2ox,X3nt],[5,2,2,13,13,26,1,9,13,3,19]⟩]
private theorem Kq:FQ.allOk 10 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[X7,Xp4,Xg,X2ob,X2oc,X2od,X2oe,X2of,X2og,X3mb,X3mc,X3md],[165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[X7,X2ob,X2oc,X2od,X2oe,X2of,X2og,X3nb,Xeo,X3nc,X3nd,X3ne],[315,315,105,480,540,80,8,144,208,170,8,125]⟩]
private theorem Kr:FQ.allOk 11 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xu8,X0,X1,X6,Xa,X8,Xk,X1r,Xm,Xf,X2i,X2e,X3,X4],[1,1423834,4042721,422562,249455,1593169,85967,5413685,86567,8210690,600,(-3774533),196361,352124]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xa,X2,X1w,Xl,X4i,X2i,Xbk,X1zg],[4,qE6,785444,35635120,35033264,1690248,997820,6372676,9258056,19208648,23584704,22003408,5710921,1408496]⟩,⟨[Xu9,X0,X1,X6,Xe,Xa,X8,Xk,X1r,Xm,Xf,X2e,X3,X4],[2,2049210,8582347,462860,600,500260,3185846,649495,10857729,648895,15989570,(-7452516),386372,702548]⟩,⟨[Xu9,X0,X6n,Xc,X1,X6,Xa,X2,X1w,Xl,X4i,X2i,Xbk,X1zg],[4,qD6,772744,31861880,38997412,926920,qC7,6371692,10268664,23130508,21714076,23012048,5806551,qD7]⟩]
private theorem Kl:FQ.allOk 13 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[Xu8,X0,X6n,X9,X5,X6,Xa,X17,X2,Xl,Xf,X1of,X4c,Xri,X2nt],[4,5695336,785444,534262984,654586792,1690248,997820,9258056,6372676,435245248,142859800,11001704,(-25778541),1408496,11001704]⟩,⟨[Xu8,X0,X6n,X9,X5,Xg,Xj,X6,Xo2,Xl,Xm,Xf,X4c,Xri,Xsp],[36,51258024,7068996,267380960,781223906,28044098,21725732,15212232,5794042,99871870,83083646,556293624,(-77427661),12676464,3186338]⟩,⟨[Xu8,X0,X6n,X9,X5,Xd,Xj,X6,Xm3,Xm,Xf,X4c,Xri,X1og,Xsp],[108,153774072,21206988,459190640,2502200446,438672618,5384552,45636696,129321148,55269216,1807937880,(-255459151),38029392,5794042,9559014]⟩,⟨[Xu8,X0,X6n,X1,X6,Xrj,X8,Xk,Xr,Xl,Xm,X4c,Xri,X1og,X1za],[12,17086008,2356332,99251492,5070744,143430180,19118028,9657364,3516340,123466580,36075624,(-60902969),4225488,997820,158397480]⟩,⟨[Xu8,X0,X6n,X9,X1,X5,Xg,X6,Xrj,X2,Xf,X4c,Xri,Xb,X1zb],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xrj,X8,Xk,X1r,Xm,Xf,X4c,Xri,X1zc],[4,5695336,785444,7481250,205764,1690248,14967300,6372676,10324468,11678940,10324468,22864560,(-8764233),1408496,498910]⟩,⟨[Xu8,X0,X6n,X5,Xj,X6,X1e,X2,X1r,Xf,X4c,Xri,Xb,X1zd,X1ze],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[Xu8,X0,X6n,X6,Xrj,X2,Xl,X4c,Xri,Xb,X1b1,X2nu,Xi,X2o,X2nv],[116,165164744,22777876,49017192,2103155676,319049416,1426983492,(-436450417),40846384,134241812,32697156,36457532,497980132,1009389320,512616804]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xrj,X2,Xf,X4c,Xri,Xb,X1b1,Xi,X2nw],[4,5695336,785444,49441058,883000,1690248,45925404,11001704,2908160,(-8764233),1408496,4629028,498910,60561736,6012604]⟩,⟨[Xu8,X0,X6n,X6,Xrj,X8,X1e,Xk,X1r,X4c,Xri,X1og,X1b1,Xi,X65],[236,336024824,46341196,99724632,334399300,375987884,976131936,851686704,2149887776,(-442258047),83101264,14966340,6986180,3916305304,2416532440]⟩,⟨[Xu8,X0,X6n,X1,X5,X6,Xrj,X8,Xk,Xm,Xf,X4c,Xri,X1b1,X2ny],[4,5695336,785444,37826040,43309160,1690248,2560,6372676,22002128,22002768,32840840,(-3775453),1408496,32,997756]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xrj,X8,Xk,Xl,Xm,Xf,X4c,Xri,X1zf],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[Xu8,X0,X6n,X1,X6,Xrj,X2,Xr,X8l,Xl,Xm,Xo3,Xeb,Xb,X1za],[12,17086008,2356332,57343052,5070744,158397480,18620088,28461840,997820,158390280,6141024,(-60902969),4225488,23449740,158397480]⟩,⟨[Xu8,X0,X6n,X9,X1,X5,Xg,X6,Xrj,X2,Xf,Xo3,Xeb,Xb,X1zb],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[Xu8,X0,X6n,Xc,X1,X5,X6,Xrj,X8,Xk,Xm,Xf,Xo3,Xeb,X1zc],[4,5695336,785444,7481250,11884704,23357880,1690248,14967300,6372676,22003408,22003408,22864560,(-8764233),1408496,498910]⟩,⟨[Xu8,X0,X6n,X5,Xj,X6,X1e,X2,X1r,Xf,Xo3,Xeb,Xb,X1zd,X1ze],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xrj,X8,Xk,Xl,Xm,Xf,Xo3,Xeb,X1b1],[4,5695336,785444,904530,43406924,1690248,39912800,6372676,2047008,36511320,12025208,2908160,(-8764233),1408496,498910]⟩,⟨[Xu8,X0,X6n,Xc,X1,X6,Xrj,X8,Xk,Xl,Xm,Xf,Xo3,Xeb,X1zf],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[Xu8,X0,X6n,X9,X5,Xd,Xg,X6,Xo2,Xm3,Xm,Xf,Xo3,Xeb,Xsp],[36,51258024,7068996,134920492,737772442,99871870,60632696,15212232,5794042,21725732,50495048,556293624,(-77427661),12676464,3186338]⟩,⟨[Xu8,X0,X6n,X9,X5,X6,Xo2,X17,X8l,Xl,Xm,Xf,X1of,X1oh,Xwu],[24,34172016,4712664,178363067,446686238,10141488,1207413,83107512,1593169,167481950,34015482,304720830,1207413,40997314,8450976]⟩,⟨[X114,X6n,X1,Xd,X6,Xe,Xa,X8,Xk,X1w,X1b2,Xkk,Xh,X1zh,X1oi],[1,196361,19710392,12748134,212493,210069,249455,1593169,2079631,7580483,1423834,9087529,3006104,352124,5710921]⟩,⟨[X114,X1,Xd,X7,Xe,Xa,X2,Xr,X1b2,Xkk,Xh,X4c,Xwu,X3,X1oi],[12,59690792,3915712,27772016,32842760,2993460,19118028,27774168,17086008,169694212,36073248,5095981,4225488,2356332,98852984]⟩,⟨[X114,X6n,X1,Xd,X7,Xe,Xa,X2,Xr,X1b2,Xh,X1oj,X4c,Xwu,Xen],[12,2356332,158543776,3915712,27772016,32842760,2993460,19118028,27774168,17086008,36073248,98852984,5095981,4225488,70841228]⟩,⟨[X114,X6n,X1,X7,Xa,X2,Xr,X1b2,Xkk,Xh,Xjn,X1oj,Xxs,Xxt,X2nz],[2,392722,31897756,3260221,498910,3186338,4629028,2847668,8417356,12138620,4105345,13085982,2021067,1947638,704248]⟩,⟨[X114,X0,X9,X1,X6k,X6,Xa,X8,X1w,X30,X1d,X3o,Xdk,X1ok,X1b3],[18,25629012,54109872,145379127,4657755,7606116,4490190,28677042,49321374,24846981,23508172,102334282,67646646,3534498,6338232]⟩,⟨[X114,X0,X6n,X5,X7,Xe,Xa,X8,Xdk,Xjw,X1g8,X14o,Xo,X1ol,X32],[4,5695336,785444,30103320,22430096,24120344,997820,6372676,15032588,(-1594529),1408496,46123752,22003408,39518272,12024416]⟩,⟨[X114,X0,X6n,X9,X1,X6,Xa,X8,Xdk,Xjw,X1g8,X14o,Xi,Xo,X1tg],[4,qE6,785444,12024416,70670784,1690248,997820,6372676,15032588,4435557,1408496,22003408,66378056,22003408,32842760]⟩,⟨[X114,X0,X5,X7,Xe,Xa,X8,Xh,Xdk,Xsq,Xv2,Xqx,Xt3,Xo,X1aj],[2,2847668,116810954,25752090,26597214,498910,3186338,43611126,7516294,(-4431525),392722,704248,37598918,11001704,63370262]⟩,⟨[X114,X0,X1,X7,Xe,Xa,X8,Xh,Xdk,Xsq,Xv2,Xqx,Xt3,Xo,X1d3],[20,28476680,467243816,23898992,32350232,4989100,31863380,202489352,75162940,14090227,3927220,7042480,142367272,110017040,67163104]⟩,⟨[X114,X0,X6n,Xh,Xdk,Xh5,Xeb,Xi,Xhm,Xo,X18v,Xsr,X1tl,X2m,X5l],[4,qE6,785444,12024416,15032588,4435557,1408496,54353640,22003408,9258056,6372676,32842760,997820,1690248,84385448]⟩,⟨[X114,X0,X6n,X6,Xdk,Xh5,Xeb,Xi,Xgh,Xhm,Xo,X18v,Xsr,X1tl,Xak],[4,qE6,785444,72361032,15032588,4435557,1408496,66378056,12024416,34027824,9258056,6372676,32842760,997820,70670784]⟩,⟨[Xu9,X0,X6n,X9,X5,X6,Xa,X17,X2,Xl,X1of,X16,X4c,Xri,X2nt],[2,2049210,386372,206196858,194660710,463460,500260,5134332,3185846,227940040,5753012,73521490,(-13369453),702548,5753012]⟩]
private theorem Ks:FQ.allOk 14 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[Xu9,X0,X6n,X5,Xg,X6,Xo2,Xl,Xm,Xf,X1of,X16,X4c,Xri,Xsp],[18,18442890,3477348,127944431,37993659,4171140,2909417,45725027,43812493,147054194,10874032,105608456,(-38518925),6322932,1592923]⟩,⟨[Xu9,X0,X6n,X5,X6,Xk,Xl,Xm,Xf,X1of,X16,X4c,Xri,X1og,Xsp],[54,55328670,10432044,302369617,12513420,88309938,207001089,175592448,321362771,67535100,436625179,(-127194443),18968796,2909417,4778769]⟩,⟨[Xu9,X0,X6n,X1,X6,Xrj,X8,Xk,Xr,Xl,Xm,X4c,Xri,X1og,X1za],[12,12295260,2318232,99519116,2780760,140971620,19115076,9685816,680872,120954020,39020544,(-60180629),4215288,1000520,155979420]⟩,⟨[Xu9,X0,X6n,X9,X1,X5,Xg,X6,Xrj,X2,Xf,X4c,Xri,Xb,X1zb],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[Xu9,X0,X6n,Xc,X1,X6,Xrj,X8,Xk,X1r,Xm,Xf,X4c,Xri,X1zc],[2,2049210,386372,3750750,577587,463460,7503900,3185846,5650895,5855129,5650895,10988770,(-4364729),702548,250130]⟩,⟨[Xu9,X0,X6n,X5,Xj,X6,X2,X1r,Xm,Xf,X4c,Xri,Xb,X1zd,X1ze],[2,2049210,386372,16356326,2400,463460,3718996,1427716,1320158,23497670,(-4364729),702548,533150,3750750,250130]⟩,⟨[Xu9,X0,X6n,X6,Xrj,X2,Xl,X4c,Xri,Xb,X1b1,X2nu,Xi,X2o,X2nv],[58,59427090,11204788,13440340,1054423453,166837348,715425721,(-217967251),20373892,74447814,16392781,18278022,249674849,519817130,256999027]⟩,⟨[Xu9,X0,X6n,X6,Xrj,X8,X1e,Xk,X1r,X4c,Xri,X1og,X1b1,Xi,X65],[118,120903390,22795948,27344140,167651900,187964914,489402372,398987858,1077843274,(-220001911),41450332,7503420,3502540,1963480470,1183543630]⟩,⟨[Xu9,X0,X6n,X1,X5,X6,Xrj,X8,Xk,Xm,Xf,X4c,Xri,X1b1,X2ny],[2,2049210,386372,19438484,21712898,463460,1280,3185846,11505384,11505704,15990410,(-1863589),702548,16,500228]⟩,⟨[Xu9,X0,X6n,X1,X6,Xrj,X8,X2,X1r,Xl,Xm,Xf,X4c,Xri,X1zf],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[Xu9,X0,X6n,X1,X6,Xrj,X2,Xr,X8l,Xl,Xm,Xo3,Xeb,Xb,X1za],[12,12295260,2318232,57497276,2780760,155979420,18669312,25693872,1000520,155972220,9004944,(-60180629),4215288,23566716,155979420]⟩,⟨[Xu9,X0,X6n,X9,X1,X5,Xg,X6,Xrj,X2,Xf,Xo3,Xeb,Xb,X1zb],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[Xu9,X0,X6n,Xc,X1,X5,X6,Xrj,X8,Xk,Xm,Xf,Xo3,Xeb,X1zc],[2,2049210,386372,3750750,6432716,11710258,463460,7503900,3185846,11506024,11506024,10988770,(-4364729),702548,250130]⟩,⟨[Xu9,X0,X6n,X5,Xj,X6,X1e,X2,X1r,Xf,Xo3,Xeb,Xb,X1zd,X1ze],[2,2049210,386372,13716010,2400,463460,1320158,5039154,1427716,23497670,(-4364729),702548,1853308,3750750,250130]⟩,⟨[Xu9,X0,X6n,X1,X6,Xrj,X8,Xk,X1r,Xl,Xm,Xf,Xo3,Xeb,X1b1],[2,2049210,386372,22463362,463460,20010400,3185846,1274220,226604,18758550,6276820,983570,(-4364729),702548,250130]⟩,⟨[Xu9,X0,X6n,X1,X6,Xrj,X8,X2,X1r,Xl,Xm,Xf,Xo3,Xeb,X1zf],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[Xu9,X0,X6n,X9,X5,Xd,Xg,Xj,X6,Xo2,Xm,Xf,Xo3,Xeb,Xsp],[18,18442890,3477348,81631493,382657471,45725027,16245595,10874032,4171140,2909417,43812493,274410714,(-38518925),6322932,1592923]⟩,⟨[Xu9,X0,X6n,X5,X6,Xo2,X17,X8l,Xl,Xm,Xf,X1of,X16,X1oh,Xwu],[24,24590520,4636464,96256168,5561520,1224351,77090952,1592923,161851826,40048206,126829945,1224351,172885385,40739080,8430576]⟩,⟨[Xwv,X6n,Xc,X1,X6,Xe,Xa,X8,Xk,Xr,X1w,X1b2,Xkk,X1zh,X1oi],[1,193186,13748047,3966726,178191,53539,250130,1592923,18507565,16425509,7835068,1024605,8896728,351274,5806551]⟩,⟨[Xwv,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,X1b2,Xkk,X4c,Xwu,X3,X1oi],[3,41244141,4599683,7300495,qE7,qF0,qE8,677219,qE0,3073815,42360320,1202699,qE9,579558,qB6]⟩,⟨[Xwv,X6n,Xc,X1,X7,Xe,Xa,X2,Xr,X1b2,Xh,X1oj,X4c,Xwu,Xen],[3,579558,51478898,40089161,7300495,qE7,qF0,qE8,7701498,3073815,10234757,qB6,1202699,qE9,17105599]⟩,⟨[Xwv,X6n,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,X1b2,X1oj,Xxs,Xxt,X2nz],[3,579558,24138542,qF1,7300495,qE7,qF0,qE8,677219,qE0,3073815,8149122,17105599,1958767,qE9]⟩,⟨[Xwv,X0,X5,X7,Xe,Xa,X8,Xk,X1r,Xv,Xdk,X1ok,X1b3,X8n,X25],[1,1024605,15340475,7763305,7995035,250130,1592923,7995035,13748047,(-3726208),3740979,193186,351274,15989420,19785999]⟩,⟨[Xwv,X0,Xc,X7,Xe,Xa,X8,X1e,Xv,Xdk,X1ok,X1b3,Xi,Xo,X5l],[3,3073815,15989420,7300495,qE7,qF0,qE8,qB6,4810796,11222937,579558,qE9,qE0,17259036,qF1]⟩,⟨[Xwv,X0,Xc,X6,Xa,X1w,Xv,Xdk,X1ok,X1b3,Xi,X8n,X41,X2d,X3n7],[1,1024605,13748047,231730,250130,11962411,4268827,3740979,193186,351274,16639665,3966726,6209399,1592923,5753012]⟩,⟨[Xwv,X0,Xc,X1,X6,Xa,X8,X1r,Xv,Xdk,X1ok,X1b3,Xi,Xn0],[1,1024605,7995035,11962411,231730,250130,1592923,5753012,4268827,3740979,193186,351274,16639665,qE7]⟩,⟨[Xwv,X0,Xc,X1,X7,Xe,Xa,X8,X1d,Xdk,X1ok,X1b3,X1j,Xo,X9y],[3,3073815,15989420,qF1,4895097,5590287,qF0,qE8,2405398,11222937,579558,qE9,qE0,17259036,qB6]⟩,⟨[Xwv,X0,X6n,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,Xdk,Xjw,X1g8,X2b6],[3,3073815,579558,15989420,qF1,7300495,qE7,qF0,qE8,677219,qE0,11222937,1202699,qE9,qB6]⟩,⟨[Xwv,X0,X6n,Xc,Xdk,Xh5,Xeb,Xi,X18v,X1dp,Xo,Xsr,X1tl,X2m,X5l],[4,qD6,772744,31980140,14963916,4268827,qD7,qD2,6371692,23012048,10268664,31982740,qC7,926920,71788612]⟩,⟨[Xwv,X0,X6n,Xc,X6,Xdk,Xh5,Xeb,Xi,X18v,X1dp,Xo,Xsr,X1tl,Xak],[4,qD6,772744,31980140,71788612,14963916,4268827,qD7,qD2,6371692,23012048,10268664,31982740,qC7,70861692]⟩,⟨[Xwv,X1,X5,X6,Xa,X8,Xu,X18x,X2ba,Xqx,X18w,Xv2,Xo,Xis,X1yr],[2,19439476,30686150,463460,500260,3185846,15991370,6115818,683070,702548,(-1863429),386372,11506024,27496094,31981440]⟩,⟨[Xwv,Xc,X7,Xe,Xa,X8,X18x,X2ba,Xqx,X18w,Xv2,Xo,Xis,Xi,X5l],[3,15989420,7300495,qE7,qF0,qE8,9173727,1024605,qE9,1202699,579558,17259036,qB6,qE0,qF1]⟩]
private theorem K1:FQ.allOk 14 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xwv,Xc,X1,X7,Xe,Xa,Xr,X18x,X2ba,Xqx,X18w,Xv2,X41,X2d,X1st],[3,15989420,qF1,7300495,qE7,qF0,qE0,9173727,1024605,qE9,1202699,579558,677219,qE8,qB6]⟩]
private theorem Kt:FQ.allOk 14 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[⟨[Xhr,X0,X6n,Xc,Xj,X6,X2,Xhi,Xh5,Xeb,Xb,X1b5,Xgh,Xi,X2ot,Xm4],[28,39867352,5498108,232943792,117784640,11831736,77011928,105228116,31048899,9859472,32403196,11778464,317114704,464646392,16572188,701037880]⟩,⟨[Xhr,X0,X6n,Xj,X6,X2,Xa7,Xhi,Xf3,Xeb,Xb,X1tr,Xgh,Xhm,Xi,X2b1],[4,5695336,785444,37828024,1690248,11001704,(-2492632),10047324,3775133,1408496,4629028,35335392,82695200,64377952,31042664,997820]⟩,⟨[Xhr,X0,X6n,X6,X2,Xh,Xa7,Xhi,Xf3,Xeb,Xb,X1zw,X1b5,Xcu,Xi,X3my],[124,176555416,24348764,52397688,341052824,7876464,1817795380,4101600988,640522163,43663376,143499868,1294302340,52349304,929421908,2049843272,73766188]⟩,⟨[Xhr,X0,X6n,X9,X1,X6,X2,Xa7,Xhi,Xf3,Xeb,Xb,X1zw,Xcu,Xi,X3mz],[4,qE6,785444,34027824,70670784,1690248,11001704,16421380,47875348,3775133,1408496,4629028,16421380,38424788,66378056,997820]⟩,⟨[Xhr,X0,X6n,X1,X6,X8,Xh,Xa7,Xhi,Xf3,Xeb,X1b5,Xcu,X1j,X1ti,Xo],[4,5695336,785444,169386308,1690248,6372676,119669744,52799160,120630908,8764233,1408496,498910,107645328,(-53291688),47810060,22003408]⟩,⟨[Xhr,X0,X6n,Xc,X1,X6,X2,Xa7,Xhi,Xh5,Xeb,Xb,X1zx,Xi,Xm4,X2b4],[2,2847668,392722,3965992,34836482,845124,5500852,(-3006302),1503690,4216629,704248,2314514,249455,38178128,34394982,511752]⟩,⟨[Xhr,X0,X6n,X1,Xj,X6,X2,Xi1,Xa7,Xh5,Xeb,Xb,X2ov,Xi,Xm4,X2b1],[4,5695336,785444,82695200,7995600,1690248,11001704,12983028,(-14007808),9440561,1408496,4629028,6012208,72390264,52862776,997820]⟩,⟨[Xhr,X0,X6n,X9,X1,X6,X2,Xh,X12u,Xa7,Xhi,Xf3,Xeb,Xb,X1on,X1oo],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,41259999,4225488,13887084,36075624,2993460]⟩,⟨[Xhr,X0,X6n,X1,X6,Xo2,Xr,Xm3,Xh,X12u,Xa7,Xu,Xhi,Xwu,Xqy,Xsp],[972,1383966648,190862892,4818480282,410730264,156439134,493306968,1331069972,8259495980,4750968128,13508429176,1511498672,11665904724,342264528,2090546847,86031126]⟩,⟨[Xhr,X0,X6n,X9,X1,X5,X6,X2,Xa7,Xu,Xhi,Xwu,Xqy,Xb,X1zw,X1b5],[4,qE6,785444,96132,25763072,29435912,1690248,11001704,16917384,23953492,48867356,1408496,8764233,4629028,11928284,498910]⟩,⟨[Xhr,X0,X6n,X1,X6,X8,X2,Xr,Xh,Xa7,Xu,X1do,Xhi,Xwu,Xqy,X1zx],[4,5695336,785444,15881004,1690248,561350,5811326,10380756,13974500,(-4989100),13000250,10953242,48867356,1408496,8764233,498910]⟩,⟨[Xhr,X0,X6n,X9,X1,X6,X2,Xh,X12u,Xa7,Xhi,Xwu,Xqy,Xb,X1on,X1oo],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,4225488,41259999,13887084,36075624,2993460]⟩,⟨[Xhr,X6n,X9,X1,X5,X7,Xe,Xa,X8,X2,Xm3,Xa7,Xu,X1ts,X1tt,Xqx],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,(-3226952),8322933,(-1785278),(-2847668),704248]⟩,⟨[Xhr,X6n,X9,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xa7,X1b6,X1b7,Xqx,X1zz],[60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,(-296558952),(-424582444),28476680,21127440,74906397]⟩,⟨[Xhr,X9,X1,X6,Xa,X8,X2,Xm3,X12u,Xa7,Xu,X1b6,X1b7,Xqx,X18w,Xv2],[84,393294928,729481776,35495208,20954220,150504,133675692,64906728,140782192,357439848,332258112,387700572,39867352,29578416,(-79277793),16494324]⟩,⟨[Xhr,X6n,X9,X1,X6,Xo2,X2,Xm3,Xh,X12u,Xa7,Xu,X1b6,X1b7,Xqx,X200],[12,2356332,48288432,2348040,5070744,2993460,19118028,9258056,23847344,33069068,92942608,41507192,87316036,qE6,4225488,17312319]⟩,⟨[Xhr,X6n,X9,X1,X5,X7,Xe,Xa,X8,X2,Xm3,X16c,Xa7,Xu,Xqo,Xqx],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,1062390,(-3226952),8322933,1785278,704248]⟩,⟨[Xu9,X0,X6n,Xc,X6,Xrj,X3n5,X2,X3n6,Xf,X4c,Xri,Xb,X1b1,Xi,X2nw],[2,2049210,386372,25261974,463460,22582408,679704,5753012,679704,983570,(-4364729),702548,2567166,250130,31312190,3251712]⟩,⟨[Xh6,X6n,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,X16c,Xi1,Xb3,X1zh,X1zi],[30,5795580,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,5667051,10538220,151528326]⟩,⟨[Xh6,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,X16c,Xi1,X4c,Xwu,X3,X1zi],[30,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,37281711,10538220,5795580,151528326]⟩,⟨[Xh6,X6n,Xc,X1,X6,Xo2,X2,Xr,Xm3,X16c,Xh,X1zj,Xxs,X4r,X2o0,Xri],[2,386372,52069116,49068304,463460,qD3,3185846,3633552,qD3,qD1,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[Xh6,X6n,Xc,X1,X6,Xo2,X2,Xr,Xm3,X16c,Xh,X1zj,Xxs,X4r,Xf3,Xwu],[2,386372,52069116,49068304,463460,qD3,3185846,3633552,qD3,qD1,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[Xwv,X0,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,Xkk,X1d,Xv2,X2o1,X1zl,X1g7],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,1159116,qB6,2107644,qB6]⟩,⟨[Xwv,X0,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,Xkk,X1d,X2o2,X3,X1zn,X1g7],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,qB6,1159116,2107644,qB6]⟩,⟨[Xwv,X0,Xc,X1,X7,Xe,Xa,X8,Xk,Xr,Xkk,X1d,X2o3,X3r,X1b3,X1g7],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,qB6,1159116,2107644,qB6]⟩,⟨[Xwv,Xc,X1,X7,Xe,Xa,X8,X2,X1r,X1b2,X1d,X3o,X2o7,Xen,X2o8,X1g7],[12,129758382,54271242,19580388,22361148,3001560,2206095,16908981,35218182,12295260,9621592,35872510,2318232,27259896,4215288,14964096]⟩,⟨[Xh6,X0,X6n,Xc,X5,X7,Xe,Xa,X2,Xm3,Xi1,X1b4,X7k,Xa7,Xo3,X2o9],[14,14344470,2704604,132328944,33846702,120604970,3561762,3501820,22300922,11980108,91873938,60143714,7053016,(-72123822),18808735,4917836]⟩,⟨[Xh6,X0,X6n,Xc,X5,Xj,X7,Xe,Xa,X8,Xi1,Xa7,Xjw,X1g8,Xo,X2b5],[3,3073815,579558,65746760,21869617,29854404,17251963,17947153,750390,4778769,48485871,(-29854404),6178433,1053822,17259036,24502619]⟩,⟨[Xh6,X0,X6n,Xc,X1,X5,X7,Xe,Xa,X17,Xi1,Xa7,Xjw,X1g8,X2d,X1th],[10,10246050,1931860,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,3512740,15929230,50509442]⟩,⟨[Xh6,X0,Xc,X5,Xj,X7,Xa,X8,Xi1,X1b4,Xa7,Xsq,Xv2,Xqx,Xo,X3n8],[8,8196840,74090070,10459904,7823132,69934772,2001040,12743384,57507044,35894306,(-43717438),10493437,1545488,2810192,46024096,5516474]⟩,⟨[Xh6,X0,Xc,X1,X7,Xa,X8,Xm3,Xi1,X1b4,Xa7,Xsq,Xv2,Xqx,Xo,X3n9],[3,3073815,28926466,4570759,23940160,750390,4778769,648295,14709003,12317675,(-12965970),3363694,579558,1053822,15314151,3644771]⟩,⟨[Xh6,X0,Xc,X1,X5,X7,Xe,Xa,X17,Xi1,Xa7,Xsq,Xv2,Xqx,X2d,X1th],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩]
private theorem K5:FQ.allOk 15 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[⟨[Xh6,X0,Xc,X1,X5,Xj,X7,Xa,X8,Xi1,X1b4,Xa7,Xo4,X3,X1zq,Xo],[10,10246050,93991706,5516474,7558406,7020678,84660228,2501300,15929230,63609094,43488764,(-50509442),12427237,1931860,3512740,57530120]⟩,⟨[Xh6,X0,Xc,X1,X5,X7,Xe,Xa,X17,Xi1,Xa7,Xo4,X3,X1zq,X2d,X1th],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩,⟨[Xh6,X0,X6n,Xc,X6,Xa7,X1do,Xhi,Xh5,Xeb,Xsp,Xi,X201,Xo,X3nf,Xsr],[200,204921000,38637200,402765900,46346000,929609660,708616920,5441882800,24877445,70254800,185921932,3327933000,3028010176,5347403432,135895932,8281758660]⟩,⟨[Xh6,X0,X6n,Xc,X12u,Xa7,Xhi,Xf3,Xeb,Xsp,Xi,X201,Xo,X1dp,X2m,X25],[2,qD1,386372,3989480,14501890,46006970,41488338,6866029,702548,qD3,33279330,5818834,18141092,6503424,463460,7611364]⟩,⟨[Xh6,X0,X6n,Xc,Xa7,Xhi,Xh5,Xeb,Xsp,Xi,X201,Xo,X1dp,Xsr,X2m,X5l],[4,qD6,772744,36982740,5002600,24969116,8020777,qD7,qC7,qD2,11637668,36282184,13006848,87011340,926920,71788612]⟩,⟨[Xh6,X0,X6n,Xc,X6,Xa7,Xhi,Xh5,Xeb,Xsp,Xi,X201,Xo,X1dp,Xsr,Xak],[4,qD6,772744,36982740,71788612,5002600,24969116,8020777,qD7,qC7,qD2,11637668,36282184,13006848,87011340,70861692]⟩,⟨[Xh6,X0,X6n,Xd,X6,X17,Xh,Xa7,X1do,Xhi,Xf3,Xeb,Xsp,Xi,Xcu,X2on],[2,qD1,386372,462792,463460,18141092,7612032,2501300,8701134,47289094,6866029,702548,qD3,25204506,15204558,5818834]⟩,⟨[Xh6,X0,X6n,Xo2,X17,Xa7,X1do,Xhi,Xf3,Xeb,Xsp,Xi,Xcu,X1tp,X2m,X25],[14,14344470,2704604,2378760,69311568,7994060,39974850,228261226,29032123,4917836,1123060,232955310,104528898,2085842,3244220,22355668]⟩,⟨[Xh6,X0,X6n,Xc,Xo2,X17,Xa7,Xhi,Xh5,Xeb,Xi,Xcu,X1tp,Xsr,X2m,X5l],[4,qD6,772744,32980660,qC7,23012048,qC7,16964956,5019217,qD7,qD2,21011008,6371692,42988460,926920,40772492]⟩,⟨[Xh6,X0,X6n,Xc,X6,Xo2,X17,Xa7,Xhi,Xh5,Xeb,Xi,Xcu,X1tp,Xsr,Xak],[4,qD6,772744,32980660,40772492,qC7,23012048,qC7,16964956,5019217,qD7,qD2,21011008,6371692,42988460,39845572]⟩,⟨[Xh6,X0,X6n,Xc,Xo2,Xa7,Xhi,Xh5,Xeb,Xi,X18v,X1dp,Xo,Xsr,X2m,X5l],[4,qD6,772744,32980660,qC7,qC7,16964956,5019217,qD7,qD2,6371692,21011008,10268664,42988460,926920,40772492]⟩,⟨[Xh6,X0,X6n,Xc,X6,Xo2,Xa7,Xhi,Xh5,Xeb,Xi,X18v,X1dp,Xo,Xsr,Xak],[4,qD6,772744,32980660,40772492,qC7,qC7,16964956,5019217,qD7,qD2,6371692,21011008,10268664,42988460,39845572]⟩,⟨[Xh6,X0,X6n,Xc,X1,Xj,Xo2,Xi1,Xa7,Xh5,Xeb,Xi,X18v,Xo,X2m,Xm4],[4,4098420,772744,53991668,40772492,10505504,1000520,4046052,(-9504984),7645593,1405096,66558660,6371692,10268664,926920,53493964]⟩,⟨[Xh6,X0,X6n,Xc,Xd,X6,Xo2,X17,Xa7,X1do,Xhi,Xf3,Xeb,Xi,X18v,Xcu],[2,qD1,386372,3593792,1571444,463460,qD3,5134332,qD3,4298846,25677862,2863949,702548,31707886,3185846,14804350]⟩,⟨[Xh6,X0,X6n,Xc,X6,X2,Xa7,Xhi,Xf3,Xeb,Xb,X1zw,X1tr,X1b5,Xi,X2b4],[6,6147630,1159116,23818009,1390380,17259036,24495746,71437366,13094187,2107644,7701498,16105885,37388079,qF0,62449911,36502118]⟩,⟨[Xh6,X0,X6n,Xc,X6,X2,Xa7,Xhi,Xf3,Xeb,Xb,X1tr,X1b5,Xi,Xm4,X2ot],[82,84017610,15841252,901975942,19001860,235873492,404896426,1116553130,41883642,28804468,105253806,112681956,29221447,1251770574,1306925668,37932234]⟩,⟨[Xh6,X0,X6n,Xc,X1,Xj,X6,X2,Xi1,Xa7,Xh5,Xeb,Xb,Xi,Xm4,X2b1],[4,4098420,772744,54992188,70861692,11506024,926920,11506024,8048132,(-11506024),7145333,1405096,5134332,66558660,43488764,1000520]⟩,⟨[Xh6,X0,X6n,Xc,X1,X6,X8,Xa7,Xu,Xhi,Xf3,Xeb,X1b5,X1j,X1ti,Xo],[6,6147630,1159116,82488282,21282194,1390380,9557538,24495746,53493964,71437366,13094187,2107644,750390,(-114137866),16991846,34518072]⟩,⟨[Xh6,X0,X6n,Xc,X1,X6,X2,Xa7,Xhi,Xh5,Xeb,Xb,X1zx,Xi,Xm4,X2b4],[4,4098420,772744,75002588,69861172,926920,11506024,(-6503424),1957068,8395983,1405096,5134332,500260,76563860,68501764,1500824]⟩,⟨[Xh6,X0,X6n,Xc,X6,X2,Xh,X12u,Xa7,Xhi,Xf3,Xeb,Xb,X1on,Xso,X1oo],[2,qD1,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,qD3]⟩,⟨[Xh6,X0,X6n,Xd,X6,X2,Xh,X12u,Xa7,Xhi,Xf3,Xeb,Xb,X1on,Xso,X1oo],[2,qD1,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,qD3]⟩,⟨[Xh6,X0,X6n,Xc,X6,Xo2,Xr,Xm3,Xh,X12u,Xa7,Xu,Xhi,Xwu,Xqy,Xsp],[162,165986010,31296132,1897784691,37540260,26184753,338065017,150186619,463845574,695378209,2033814296,435882130,1892154354,56906388,346670325,14336307]⟩,⟨[Xh6,X0,X6n,Xc,X5,Xj,X6,X2,Xa7,Xu,Xhi,Xwu,Xqy,Xb,X1tr,X1b5],[6,6147630,1159116,39923894,50291284,4290348,1390380,17259036,24495746,32211770,71437366,2107644,13094187,7701498,21282194,qF0]⟩,⟨[Xh6,X0,X6n,Xc,X1,X6,X8,X2,Xr,Xa7,Xu,X1do,Xhi,Xwu,Xqy,X1zx],[6,6147630,1159116,80504236,4290348,1390380,8716807,840731,32836610,(-7503900),20502295,15999823,71437366,2107644,13094187,750390]⟩,⟨[Xh6,X0,X6n,Xd,X6,X2,Xh,X12u,Xa7,Xhi,Xwu,Xqy,Xb,X1on,Xso,X1oo],[2,qD1,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,qD3]⟩,⟨[Xh6,X0,X6n,Xc,X6,X2,Xh,X12u,Xa7,Xhi,Xwu,Xqy,Xb,X1on,Xso,X1oo],[2,qD1,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,qD3]⟩,⟨[Xh6,X6n,Xc,X1,X5,X7,Xe,Xa,X2,Xm3,X1b4,Xa7,X1ts,X1tt,Xqx,X2b7],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[Xh6,X6n,Xc,X1,X5,X7,Xe,Xa,X2,Xm3,X1b4,Xa7,X1ts,X1tt,Xqx,X2b8],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[Xh6,X6n,Xc,Xj,X6,Xa,Xo2,X2,Xm3,X12u,Xa7,X1ts,X1tt,Xqx,Xi,X2b9],[246,47523756,2312575868,456053472,57005580,20472588,41059392,391859058,210507612,1028384302,2459651214,1473993224,(-252052830),86413404,3882849978,311320551]⟩,⟨[Xh6,X6n,Xc,X1,X7,Xe,Xa,X8,Xa7,Xu,X1ts,X1tt,Xqx,X1j,X1ti,Xo],[3,579558,41244141,24643361,4895097,5590287,750390,4778769,(-5211043),12427237,(-2272964),(-3073815),1053822,(-22151101),(-5211043),17259036]⟩,⟨[Xh6,X6n,Xc,X1,X5,X7,Xe,Xa,X2,Xm3,X1b4,Xa7,X1b6,X1b7,Xqx,X1zz],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-70439794),3415350,3512740,12427237]⟩,⟨[Xh6,X1,X6,Xa,X8,Xa7,X1b6,X1b7,Xqx,X18w,Xv2,Xo,Xis,Xi,X2ov,X3no],[2,35433446,463460,500260,3185846,(-1300),6113218,683070,702548,(-1863429),386372,11506024,27498694,33280630,1300,15993970]⟩]
private theorem K0:FQ.allOk 15 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[⟨[Xh6,X1,X6,X8,Xo2,Xh,Xa7,X1b6,X1b7,Xqx,X18w,Xv2,Xo,X1j,X1ti,X1st],[2,46420916,463460,3185846,500260,26498130,21994490,50104798,683070,702548,(-2863949),386372,11506024,6781200,21494230,53493964]⟩,⟨[Xh6,X6n,Xc,X5,X6,Xo2,X2,Xm3,Xh,X12u,Xa7,Xu,X1b6,X1b7,Xqx,X200],[6,1159116,74713108,136398,1390380,1500780,9557538,5134332,9848664,16123058,44735622,21247848,43326466,qD1,2107644,8591847]⟩,⟨[Xh6,X6n,Xc,X1,X7,Xa,Xk,X2,Xm3,X16c,X12u,X1b4,Xa7,Xu,Xqo,Xqx],[21,4056906,227805121,111599661,73397688,5252730,3440961,33451383,19117149,5605957,21771857,39132009,7066413,43446945,15910748,7376754]⟩]
private theorem Kj:FQ.allOk 15 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[⟨[Xhr,X0,X9,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,Xv2,X1zk,X1zl,X1g6],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,5890830,qE1,10563720,qE1]⟩,⟨[Xhr,X0,X9,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,X1zm,X3,X1zn,X1g6],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,qE1,5890830,10563720,qE1]⟩,⟨[Xhr,X0,X9,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,X1zo,X3r,X1b3,X1g6],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,qE1,5890830,10563720,qE1]⟩,⟨[Xhr,X9,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,X16c,X1d,Xv2,X2o4,X2o5,X2o6,X1g6],[30,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,42715020,74906397,512121,5378709,226529562,10563720,qE1]⟩,⟨[Xhr,X0,X6n,X9,X1,X6,X2,X2b2,Xa7,Xhi,Xf3,Xeb,Xb,X1b5,Xcu,Xi,X2b3],[4,qE6,785444,119669744,49716564,1690248,11001704,47810060,52799160,120630908,8764233,1408496,4629028,498910,107645328,66378056,47810060]⟩,⟨[Xh6,X0,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,Xv2,X1zk,X1zl,X1g6],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,11591160,qF2,21076440,qF2]⟩,⟨[Xh6,X0,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,X1zm,X3,X1zn,X1g6],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,qF2,11591160,21076440,qF2]⟩,⟨[Xh6,X0,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,Xi1,X1d,X1zo,X3r,X1b3,X1g6],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,qF2,11591160,21076440,qF2]⟩,⟨[Xh6,Xc,X1,X5,Xj,X7,Xe,Xa,X8,Xm3,X1r,X16c,X1d,X2o4,X2o5,X2o6,X1g6],[9,122788740,43727241,22992094,27947813,14685291,16770861,2251170,14336307,16944475,943683,9221445,22180290,1738674,65337210,3161466,11223072]⟩,⟨[Xh6,X1,X7,Xe,Xa,X2b2,Xa7,X1b6,X1b7,Xqx,X18w,Xv2,Xo,Xis,Xi,X2b3,X2d],[1,13149352,1367537,1599267,250130,3197884,3197884,9453677,341535,351274,(-132081),193186,5753012,13748047,10242597,3197884,1592923]⟩,⟨[Xh6,Xc,X1,X6,Xa,X8,X2b2,Xa7,X1b6,X1b7,Xqx,X18w,Xv2,Xo,Xi,X2b3,X1ys],[2,27496094,35430846,463460,500260,3185846,15991370,15991370,38098558,683070,702548,(-1863429),386372,11506024,33279330,15991370,43488764]⟩,⟨[Xh6,Xc,X1,X6,Xa,X8,X3ny,Xa7,X1b6,X1b7,Xqx,X18w,Xv2,Xo,Xi,X3nz,X2p2],[4,54992188,70861692,926920,1000520,6371692,11506024,(-11506024),(-10780412),1366140,1405096,7145333,772744,23012048,66558660,11506024,43488764]⟩]
private theorem K9:FQ.allOk 16 Cu=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_skip_1_63:MixRules62 .skip 64 ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hX
  have d:=h.limit
  have u0:=h.q.hi
  have u1:=h.q.hv.1
  have u2:=h.pay.pole.1
  have u5:=h.q.he.1
  have u9:=h.q.he.2
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,l,v0,v1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·exact LB fun ζ=>FQ.f13 Kl 2 ζ n u0 h.bi h.so h.pay.pos u2 un ue ezr erz j v0 v1
  ·rcases h.noGPay with y|⟨y,u8⟩|y
   ·exact LB fun ζ=>f0 Ks 31 ζ n s u5 u1 h.bi h.pay.pos um ut ez az hz.hw j l y
   ·exact LB fun ζ=>f0 K1 0 ζ n s u1 h.q.hr h.bi v2 ez ezr erz az hz.hw j l u8
   ·rcases h.zeros60 with ⟨t,x⟩|⟨t,x⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩
    ·exact LB fun ζ=>f0 K1 1 ζ n s u1 h.bi un ez ezr erz az hz.hw j l y x
    ·exact LB fun ζ=>f0 K1 2 ζ n s u0 h.bi d u2 un uv ez ezr j l y x
    ·exact LB fun ζ=>f0 K1 3 ζ n s u5 u0 u1 h.q.hr h.bi d ut erz j l t m
    ·exact LB fun ζ=>f0 K1 4 ζ n s u9 u0 h.bi d u2 un ue ezr erz j l m
    ·exact LB fun ζ=>f0 K1 5 ζ n s u1 h.q.ha h.bi ut ue ezr erz j l t o m
    ·rcases step53 p 219 with u4|u4
     ·rcases h.vCases with u3|⟨u3,v3,v5,v6,v7,v8⟩
      ·rcases h.neg hz with u6|⟨u6,v9⟩;rcases step53 a 3 with u7|u7;exact LB fun ζ=>f0 K1 6 ζ n s h.bi d ut ez j l t m u4 u3 u6 u7;exact LB fun ζ=>j0 K5 17 ζ n s u9 h.bi d h.oddLimit ut ay erz j l t m u3 u7;exact LB fun ζ=>f0 K1 7 ζ n s h.bi d u2 re un ue j l y m u3 u6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u3
       exact LB fun ζ=>FQ.f8 K6 0 u5 h.q.hv.2 j y m u4 u3 v3 vr
     ·exact LB fun ζ=>f0 K1 8 ζ n s u0 u1 h.bi d u2 un ezr erz j l m u4
    ·exact LB fun ζ=>f0 K1 9 ζ n s u0 h.bi d u2 ut ue ez ezr erz j l m
  ·rcases h.fix with y|⟨y,u8,v4⟩;rcases h.zeros60 with ⟨t,x⟩|⟨t,x⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩|⟨t,x,o,m⟩;exact LB fun ζ=>FQ.f1 Yx 0 y t;exact LB fun ζ=>f0 K1 10 ζ n s u0 h.bi d ut uv rb ez ezr j l y x;exact LB fun ζ=>f0 K1 11 ζ n s u5 u0 u1 h.q.hr h.bi d ut erz j l y m;exact LB fun ζ=>f0 K1 12 ζ n s u9 u0 u1 h.bi d u2 un ezr erz j l m;exact LB fun ζ=>f0 K1 13 ζ n s u1 h.q.ha h.bi re ut ue erz j l y o m;exact LB fun ζ=>f0 K1 14 ζ n s u0 h.bi d u2 un ue ez ezr erz j l m;exact LB fun ζ=>f0 K1 15 ζ n s u0 h.bi d u2 ut ue ez ezr erz j l m;exact LB fun ζ=>f0 K1 16 ζ n s u5 u1 h.q.hv.2 h.q.hr h.q.ha h.bi v2 ezr erz j l v4
  ·exact LB fun ζ=>f0 K1 17 ζ n s u1 h.bi v2 um rb ez ezr erz az hz.hw j l
  ·exact LB fun ζ=>FQ.f13 Kl 3 ζ n s u9 u0 h.bi h.pay.pos ut uk ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.q.hi
  have t:=h.q.hX
  have x:=h.pay.pos
  have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,y⟩|⟨j,l,y⟩|⟨j,l⟩;rcases hf with m|m;exact f0 K1 18 ζ t n s h.bi h.so x o un uv uk cm hg l m;exact j0 K5 18 ζ t n s h.q.hv.1 h.q.ha h.b0 h.so x o av cm hg j l m;rcases h.far1 hg more j with m|m;rcases hf with d|d;exact f0 K1 19 ζ n s h.b0 h.so x o un uv cm hg j l m d;exact j0 K5 19 ζ n s h.q.hv.1 h.q.ha h.b0 h.so x o av cm hg j l m d;exact f0 K1 20 ζ t n s h.b0 h.so x ut uv cm ie gr j l m;exact f0 K1 21 ζ t n s h.b0 h.so x o un uv cm gr her j y;exact j0 K5 20 ζ t n s h.bi h.pay.floor ut uv av cm ie gr her hw j y;exact j0 K5 21 ζ t n s h.bi h.pay.floor ut uv av cm ie gr her hw j l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact LB fun ζ=>q0 K9 5 ζ s l x d h.q.ha h.b0 h.so m n av hg hs hX wax0 wax1 j;exact LB fun ζ=>j0 K5 22 ζ s l x h.b0 h.so m n un uv hg hs hX wax0 wax1 j
   ·rcases nu with j|j;exact LB fun ζ=>q0 K9 6 ζ s l x d h.q.ha h.b0 h.so m n av hg hs wax0 wax2 wax3 j;exact LB fun ζ=>j0 K5 23 ζ s l x h.b0 h.so m n un uv hg hs wax0 wax2 wax3 j
   ·rcases nu with j|j;exact LB fun ζ=>q0 K9 7 ζ s l x d h.q.ha h.b0 h.so m n av hg hs wax0 wax2 wax3 j;exact LB fun ζ=>j0 K5 24 ζ s l x h.b0 h.so m n un uv hg hs wax0 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,u5,u6,u7,u8,u2⟩
    ·rcases step53 k 0 with o|o;rcases h.uCases with u0|⟨u0,u3,u9,u4,v0⟩;rcases step53 i 0 with u1|u1;exact LB fun ζ=>f0 K1 22 ζ s d h.b0 h.so m n un ue hk g0x0 wax1 wax2 o u1;exact LB fun ζ=>f0 K1 23 ζ s l h.b0 h.so m n re hk g0x0 wax1 wax2 j u0 u1;exact LB fun ζ=>f0 K1 24 ζ s l h.bi m uk hk g0x0 wax1 wax2 j o u0 u3 u4;exact LB fun ζ=>f0 K1 25 ζ s l x h.bi m n ue hk g0x0 wax1 wax2 j o
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact LB fun ζ=>FQ.f2 Kg 2 l vr o;exact LB fun ζ=>f0 K1 26 ζ s l x h.b0 h.so m n hs g0x0 wax1 wax2 j u2 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact LB fun ζ=>q0 K9 8 ζ l x d h.q.ha h.b0 h.so m n av ue cm hs xmu g0x0 y j;exact LB fun ζ=>j0 K5 25 ζ l x h.b0 h.so m n ut ue cm hs rv xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have t:=h.q.hX
  have d:=h.q.hc
  have u4:=h.q.hv.1
  have u5:=h.q.hi
  have u8:=h.pay.pos
  have v0:=h.q.hv.2
  have v1:=h.q.ha
  have v2:=h.pay.pole.1
  have v3:=h.pay.floor
  have v4:=high.w2
  have v6:=h.q.hp
  have v9:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact LB fun ζ=>FQ.f8 K6 1 u4 v0 v1 h.b0 h.so hg hw j wax0
   ·exact LB fun ζ=>FQ.f8 K6 2 u4 v0 v1 h.b0 h.so hg hw j wax0
   ·exact LB fun ζ=>j0 K5 26 ζ d t l u4 h.b0 h.so u8 ut av hg la hw j wax0 wax2
   ·rcases h.uCases with n|⟨n,u0,u1,u6,v5⟩;rcases splitGap53 v6 (by decide) 28 with m|m;exact LB fun ζ=>j0 K5 27 ζ d t l u4 v1 h.b0 h.so u8 v2 hg j wax0 wax1 n m;exact LB fun ζ=>f0 K1 27 ζ d t l u5 h.b0 h.so u8 v2 un uv g0x0 wax0 wax1 m;exact LB fun ζ=>j0 K5 28 ζ d t l u5 u4 h.b0 h.so u8 um hg j wax0 wax1 u0 u1
   ·rcases h.uCases with n|⟨n,u0,u1,u6,v5⟩;rcases step53 r 51 with m|m;exact LB fun ζ=>j0 K5 29 ζ d l u4 v1 h.b0 u8 v2 hg la j wax0 wax2 wax3 n m;exact LB fun ζ=>j0 K5 30 ζ d l u5 h.b0 u8 v2 av hg la j wax0 wax2 wax3 n m;exact LB fun ζ=>j0 K5 31 ζ d l u5 u4 h.b0 h.so u8 um hg j wax0 wax2 wax3 u0 u1
   ·rcases h.uCases with n|⟨n,u0,u1,u6,v5⟩;exact LB fun ζ=>j0 K0 0 ζ d l u5 u4 v1 h.b0 u8 v2 hg la j wax0 wax1 wax2 n;exact LB fun ζ=>j0 K0 1 ζ d l u5 u4 h.b0 h.so u8 um hg j wax0 wax1 wax2 u0 u1
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨n,u0⟩|⟨n,u0,u1,u6⟩|⟨n,u0,u1,u6⟩|⟨n,u0,u1,u6,v5⟩|⟨n,u0,u1,u6,v5⟩
     ·rcases h.vCases with m|⟨m,y0,y2,y6,y3,y9⟩;rcases splitGap53 h.modT (by decide) 12 with x|x;rcases h.uCases with u2|⟨u2,y4,y8,w0,w1⟩;rcases splitGap53 v6 (by decide) 20 with s|s;exact LB fun ζ=>FQ.f6 K8 4 l u4 v0 v1 hg lm s;rcases step53 p 167 with o|o;rcases step53 a 1 with u3|u3;exact LB fun ζ=>FQ.f11 Kr 1 u4 ie lm j g0x0 wax0 u0 x u2 s o u3;rcases splitGap53 (remAeps73 a) (by decide) 0 with u7|u7;exact LB fun ζ=>FQ.f2 Kg 3 ay u3 u7;rcases step53 k 68 with u9|u9;exact LB fun ζ=>FQ.f8 K6 5 u4 v0 ie lm j g0x0 wax0 u9;exact LB fun ζ=>j0 K0 2 ζ d t l h.bi j v9 g0x0 eq7 y7 u0 m x u2 o u9;rcases step53 k 68 with u3|u3;exact LB fun ζ=>FQ.f8 K6 5 u4 v0 ie lm j g0x0 wax0 u3;rcases step53 b 0 with u7|u7;rcases step53 i 0 with u9|u9;exact LB fun ζ=>j0 K0 3 ζ d t l lm j g0x0 wax0 y7 u0 m x u2 s u7 u9;exact LB fun ζ=>j0 K0 4 ζ d t l j g0x0 eq7 y7 u0 m x u2 s u3 u7 u9;exact LB fun ζ=>j0 K0 5 ζ d t l h.bi j g0x0 eq7 y7 u0 m x u2 s u3 u7;rcases splitGap53 v6 (by decide) 21 with s|s;exact LB fun ζ=>FQ.f6 K8 5 l u4 v0 hg lm y8 s;rcases step53 T 49 with o|o;rcases splitGap53 h.modT (by decide) 11 with u3|u3;exact LB fun ζ=>j0 K0 6 ζ d t v0 h.bi um ie j v9 g0x0 wax0 y7 u0 m s u3;exact LB fun ζ=>FQ.f2 Kg 1 u2 o u3;rcases step53 p 138 with u3|u3;exact LB fun ζ=>FQ.f9 Ki 3 u4 v0 v3 ie j v9 g0x0 wax0 s u3;rcases step53 k 68 with u7|u7;exact LB fun ζ=>FQ.f7 Kh 7 u4 v0 ie v9 g0x0 wax0 s u7;rcases step53 b 0 with u9|u9;rcases step53 i 0 with v7|v7;exact LB fun ζ=>j0 K0 7 ζ d t v3 um j v9 g0x0 wax0 y7 u0 m s o u9 v7;exact LB fun ζ=>j0 K0 8 ζ d t l v3 um j g0x0 eq7 y7 m s o u7 u9 v7;exact LB fun ζ=>j0 K0 9 ζ d t l h.bi v3 um j g0x0 eq7 y7 m s o u7 u9;rcases splitGap53 v6 (by decide) 20 with u2|u2;exact LB fun ζ=>FQ.f6 K8 4 l u4 v0 v1 hg lm u2;rcases h.uCases with s|⟨s,w9,w3,k0,k1⟩;rcases step53 k 68 with o|o;exact LB fun ζ=>FQ.f8 K6 5 u4 v0 ie lm j g0x0 wax0 o;rcases step53 p 155 with u3|u3;rcases step53 b 0 with u7|u7;rcases step53 i 0 with u9|u9;exact LB fun ζ=>FQ.f8 K6 8 h.q.he.1 v3 j v9 g0x0 wax0 o u3 u9;exact LB fun ζ=>j0 K0 10 ζ d t l v3 j g0x0 eq7 y7 m x u2 s o u7 u9;exact LB fun ζ=>j0 K0 11 ζ d t l h.bi v3 j g0x0 eq7 y7 m x u2 s o u7;rcases step53 b 0 with u7|u7;rcases step53 i 0 with u9|u9;rcases step53 k 69 with v7|v7;exact LB fun ζ=>FQ.f7 Kh 8 h.q.he.1 lm j g0x0 wax0 u9 v7;exact LB fun ζ=>j0 K0 12 ζ d t l u5 v1 v3 hg j eq7 y7 m x s u7 v7;exact LB fun ζ=>f0 K1 28 ζ d t l g0x0 eq7 y7 m x u2 s o u3 u7 u9;exact LB fun ζ=>f0 K1 29 ζ d t l h.bi g0x0 eq7 y7 m x u2 s o u3 u7;rcases splitGap53 v6 (by decide) 21 with o|o;exact LB fun ζ=>FQ.f6 K8 5 l u4 v0 hg lm w3 o;exact LB fun ζ=>j0 K0 13 ζ d t l v0 h.bi v3 um j v9 g0x0 wax0 y7 m x o;exact LB fun ζ=>FQ.f1 Yx 1 n y3
     ·rcases splitGap53 v6 (by decide) 20 with m|m;exact LB fun ζ=>FQ.f6 K8 4 l u4 v0 v1 hg lm m;rcases h.vCases with x|⟨x,w4,k2,k3,k4,w6⟩;rcases step53 k 69 with u2|u2;rcases step53 a 0 with s|s;rcases step53 r 42 with o|o;exact LB fun ζ=>FQ.f5 Kk 1 v1 hg j u0 m o;exact LB fun ζ=>FQ.f5 Kk 2 j g0x0 wax0 u2 s o;exact LB fun ζ=>j0 K0 14 ζ d t l h.bi ut j g0x0 wax0 y7 n u0 u1 u6 x s;rcases step53 p 514 with s|s;exact LB fun ζ=>j0 K0 15 ζ d t l h.bi ut j g0x0 wax0 y7 n u1 u6 x u2 s;exact LB fun ζ=>j0 K0 16 ζ d t l u5 v1 h.bi ut hg j eq7 y7 n x u2 s;exact LB fun ζ=>j0 K0 17 ζ d t l u5 h.bi v2 j v4 g0x0 wax0 y7 u6 x w4 w6
     ·rcases h.vCases with m|⟨m,y0,y2,y6,y3,y9⟩;rcases step53 k 69 with x|x;exact LB fun ζ=>FQ.f8 K6 7 l lm j g0x0 wax0 u0 m x;rcases step53 p 514 with u2|u2;rcases step53 a 0 with s|s;exact LB fun ζ=>FQ.f9 Ki 2 l j g0x0 eq7 u1 u6 m x u2 s;exact LB fun ζ=>j0 K0 18 ζ d t l u5 h.bi ut j g0x0 eq7 y7 n u6 m x s;exact LB fun ζ=>j0 K0 16 ζ d t l u5 v1 h.bi ut hg j eq7 y7 n m x u2;exact LB fun ζ=>FQ.f6 K8 3 l u5 v4 u1 m y0
     ·exact LB fun ζ=>j0 K0 19 ζ d t l h.bi ut ie lm j g0x0 wax0 y7 n u0 u1 u6
     ·exact LB fun ζ=>j0 K0 20 ζ d t v0 h.bi ut ie lm j g0x0 wax0 y7 n u0 u1 u6
    ·rcases h.mains60 high with ⟨n,u0⟩|⟨n,u0,u1,u6⟩|⟨n,u0,u1,u6⟩|⟨n,u0,u1,u6,v5⟩|⟨n,u0,u1,u6,v5⟩;exact LB fun ζ=>j0 K0 21 ζ d t l h.bi v3 uv av ie lm j v4 g0x0 wax1 ge8 u0;exact LB fun ζ=>j0 K0 22 ζ d t l u4 v1 h.bi ut j v4 g0x0 wax1 ge8 n u1 u6;exact LB fun ζ=>j0 K0 23 ζ d t l u5 h.bi v2 ut uv j v4 v9 g0x0 wax1 ge8 u6;exact LB fun ζ=>j0 K0 24 ζ d t v0 h.bi ut ie lm j g0x0 wax1 ge8 n u0 u1 u6;exact LB fun ζ=>j0 K0 25 ζ d t l h.bi ut ie lm j g0x0 wax1 ge8 n u0 u1 u6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with n|⟨n,u0,u1,u6,v5,w7⟩;rcases hb2 g0x0 with m|⟨m,y0⟩|m;exact LB fun ζ=>j0 K0 26 ζ t l u5 u4 h.b0 h.so u8 ut av la j g0x0 g0x1 y m;exact LB fun ζ=>j0 K0 27 ζ t l u5 u4 h.b0 h.so u8 ut av la j g0x0 g0x1 y m;exact LB fun ζ=>j0 K0 28 ζ t l v1 h.bi u8 v3 ut av lm j g0x0 g0x1 y n m;exact LB fun ζ=>j0 K0 29 ζ t l u5 h.b0 h.so u8 v2 j v4 g0x0 g0x1 y n u0 w7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with n|⟨n,u0,u1⟩|n;exact LB fun ζ=>j0 K0 30 ζ t l u5 u4 h.b0 h.so u8 ut av la j g0x0 g0x1 y n;rcases h.uCases with m|⟨m,y0,y2,y6,y3⟩;rcases splitGap53 v6 (by decide) 63 with x|x;exact LB fun ζ=>FQ.f6 K8 6 l u4 v0 v1 lm g0x0 x;rcases h.vCases with u2|⟨u2,y4,y8,w0,w1,k5⟩;rcases splitGap53 (remAeps73 a) (by decide) 0 with s|s;rcases h.mains60 high with ⟨o,v8⟩|⟨o,v8,y1,y5⟩|⟨o,v8,y1,y5⟩|⟨o,v8,y1,y5,w8⟩|⟨o,v8,y1,y5,w8⟩;exact LB fun ζ=>q0 K9 9 ζ u5 h.b0 h.so u8 ay j g0x0 g0x1 y n u1 m x u2 s o;rcases step53 r 128 with u3|u3;exact LB fun ζ=>f0 K1 30 ζ u5 u4 h.bi u8 v2 v4 g0x0 g0x1 y n u1 m x u3;exact LB fun ζ=>q0 K9 10 ζ l u5 h.bi u8 v2 ay j g0x0 g0x1 y n u1 m u2 s u3;rcases step53 w 256 with u3|u3;exact LB fun ζ=>j0 K0 31 ζ u5 h.bi u8 v2 j g0x0 g0x1 y n u1 m x u2 y1 u3;exact LB fun ζ=>FQ.f10 Kq 1 u4 h.b0 h.so ay j g0x0 n x s v8 u3;exact LB fun ζ=>FQ.f8 K6 9 u4 ay ie lm j s v8;exact LB fun ζ=>FQ.f8 K6 9 u4 ay ie lm j s v8;rcases step53 k 128 with o|o;rcases step53 i 0 with u3|u3;exact LB fun ζ=>FQ.f9 Ki 4 u4 h.b0 h.so ya j g0x0 n s o u3;exact LB fun ζ=>f0 K1 31 ζ l h.b0 h.so u8 v2 g0x0 g0x1 y n u1 m x u2 u3;exact LB fun ζ=>q0 K9 11 ζ l u5 h.bi u8 v2 ya j g0x0 g0x1 y n u1 m u2 s o;rcases splitGap53 v6 (by decide) 64 with s|s;exact LB fun ζ=>FQ.f7 Kh 9 l v0 j v4 g0x0 u2 y4 s;exact LB fun ζ=>j0 Kj 0 ζ u5 h.bi v2 v3 ie j g0x0 g0x1 y n u1 m u2 y4 s;rcases splitGap53 v6 (by decide) 64 with x|x;exact LB fun ζ=>FQ.f6 K8 7 l u4 v0 lm g0x0 y2 x;exact LB fun ζ=>f0 Kt 0 ζ l u5 h.b0 h.so u8 uv g0x0 g0x1 y n u1 m y0 x;exact LB fun ζ=>j0 Kj 1 ζ t l u4 h.bi v3 ut av ie lm j v4 g0x0 g0x1 y n
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun ζ=>j0 Kj 2 ζ t l u5 h.b0 u8 un ut av cm lm la j v4 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Skip63
