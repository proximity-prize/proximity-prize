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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->r0
private def aj:Int:=83740404
private def ai:Int:=27914468
private def a7:Int:=116002784
private def ab:Int:=571192364
private def al:Int:=279144680
private def a8:Int:=37473832
private def a9:Int:=32773848
private def ak:Int:=55828936
private def aK:Int:=251221212
private def aq:Int:=1713577092
private def aR:Int:=83743404
private def am:Int:=971846180
private def ao:Int:=788621532
private def ap:Int:=183224648
private def aD:Int:=13957234
private def aw:Int:=285596182
private def aA:Int:=348008352
private def aB:Int:=112421496
private def aI:Int:=1943692360
private def aC:Int:=98321544
private def aF:Int:=58001392
private def aG:Int:=18736916
private def aH:Int:=16386924
private def aL:Int:=200345637
private def aM:Int:=5218447671
private def aJ:Int:=91612324
private def aN:Int:=142798091
private def aO:Int:=579827519
private def aP:Int:=20935101
private def aS:Int:=1126853148
private def aT:Int:=9718461800
private def aQ:Int:=29000696
private def aU:Int:=601036911
private def aV:Int:=291877312
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofF12863x117
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cj:List FQ.C:=[_c [X1,Xdx,Xdy,Y2m,Y0W] [4,4,4,1,4],_c [Xw,Xnj,Xbq,VWz,Xek,Xk9,VWA] [10,12,-6,1,-6,2,10],_c [X1,X1y,X5,Xnk,Yvk,Yvl,Y2D] [28,12,4,4,-1,4,12],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem Kr:FQ.YKv 6 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[_c [X1,X7,X22,X1f,X4f,X5s,X5t,Y33,X5u] [1,51,43,2,2,1,4,1,1],_c [X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xut] [14,6,1,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xuu] [14,6,1,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,X9g,X40,Xzq,Yvm] [14,6,6,2,2,12,-6,1,10],_c [Xw,Xiz,Xkf,Xvm,Y9P,Xxl,X4b,Xxk] [14,4,12,8,-3,6,6,12]]
private theorem Kv:FQ.YKv 8 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,Xrz,Xhl,VUV,VUW] [10,14,6,6,2,2,12,-6,1,10],_c [X1,X7,X5,Xiy,X9g,Xob,Xoc,Xyn,VUX,VUY] [14,6,2,2,12,6,-6,1,16,6],_c [Xw,X7,X5,X1f,Xs4,Xwd,Xwe,Y1K,VZI,X4b] [8,8,4,4,12,2,-6,1,10,8],_c [Xw,X7,X22,X1f,X4f,X9g,Xmf,YAH,VZI,Xkw] [10,14,6,2,2,12,-6,1,10,6]]
private theorem Ky:FQ.YKv 9 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[_c [Xw,X7,X22,X1f,X4f,YAI,Yvn,YAJ,YAK,YAL,YAM] [10,14,6,2,2,6,12,-6,1,10,6]]
private theorem aX:FQ.YKv 10 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[_c [Xln,X0,X1,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X4i,X2e,X4,Xj,X18] [1,aN,399622527,aP,100,aD,45806162,188191005,297732085,188191005,281697287,16000,-216149589,aQ,9368458,8193462],_c [Xln,X0,Xt,X1b,Xc,X1,X4a,X6,X3,Xa,X2,X2i,X2s,Xi,Xb,VZq] [1,aN,aQ,9368458,767620377,211431522,281713287,aP,100,aD,242961545,485923090,8193462,939808584,197155383,47739615],_c [Xln,X0,Xt,X1b,X1,X6,X3,Xa,X2,X2i,X2s,Xi,Xb,Xg8,VWK,X4b] [4,ab,a7,a8,3916207596,aj,400,ak,am,64000,a9,3759234336,ao,3070481508,576661917,aS],_c [Xln,X0,Xt,X1b,Xc,X5,X7,Xe,X3,Xa,X2,Xl,Xaa,X2s,Xb,X92] [2,aw,aF,aG,1232337623,1493831471,725766175,767636377,200,ai,485923090,302903131,95479230,aH,394310766,1739482557],_c [Xln,X0,Xt,X1b,Xc,X1,X4a,X6,X3,Xa,X2i,X2s,Xi,Xo,X52,VZq] [1,aN,aQ,9368458,767620377,211431522,281713287,aP,100,aD,485923090,8193462,939808584,394310766,45806162,47739615],_c [Xln,X0,Xt,X1b,X1,X6,X3,Xa,X2i,X2s,Xi,Xo,Xg8,X52,VWK,X4b] [4,ab,a7,a8,3916207596,aj,400,ak,64000,a9,3759234336,1577243064,3070481508,ap,576661917,aS],_c [Xln,X0,Xt,X1b,Xc,X5,X7,Xe,X3,Xa,Xl,Xaa,X2s,Xo,X52,X92] [2,aw,aF,aG,1232337623,1493831471,725766175,767636377,200,ai,302903131,95479230,aH,ao,aJ,1739482557],_c [Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xa,X17,X1w,X2s,Xi,Xg8,VWK,VUo] [2,aw,aF,aG,563394574,1394709224,41870202,200,ai,408419606,563426574,aH,1879617168,am,147482315,aJ],_c [Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xa,X17,X1w,X2i,X2s,Xi,Xg8,Xyo] [1,aN,aQ,9368458,576661917,402389982,aP,100,aD,112597479,281713287,294964630,8193462,939808584,190958460,45806162],_c [Xln,X0,Xt,X1b,X1,X6,X3,Xa,X8,Xaa,X2s,X1j,Xel,Xo,X3z,X2o] [2,aw,aF,aG,1958135798,41870202,200,ai,aJ,95479230,aH,1879617168,767636377,am,1535240754,1739482557],_c [Xln,X0,Xt,X1b,X1,X6,X3,Xa,X8,X4i,Xaa,X2s,X1j,Xo,X3z,Xhc] [1,aN,aQ,9368458,697354612,aP,100,aD,45806162,281713287,47739615,8193462,-109541080,485923090,767620377,485923090]]
private theorem Kl:FQ.YKv 15 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[_c [Xln,X0,Xt,X1b,X9,X1,X5,Xg,X1i,X6,X3,X27,X30,Xf,X4x,Xx,X26] [4,ab,a7,a8,1164068232,1065949852,4231757976,244662654,239053584,aj,400,10022774,742815370,3995496156,399308125,a9,45806162],_c [Xln,X0,Xt,X1b,X9,X1,X5,Xg,X1i,X6,X3,X30,Xf,X4x,Xx,X2q,X26] [12,aq,aA,aB,3752796820,2957302980,13176367080,252894810,837434040,aK,1200,2228446110,12227035044,1238015471,aC,10022774,137418486],_c [Xln,X0,Xt,X1b,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,X4x,Xx,X2q,X5o] [3,428394273,87002088,28105374,452701459,907286796,62805303,300,1473215391,137418486,620335230,741321252,1039052250,501116533,24580386,aD,1682573901],_c [Xln,X0,Xt,X1b,X9,X1,X5,X6,X3,Xs,X8,X2,Xm,Xf,X4x,Xx,X72] [4,ab,a7,a8,697925700,779576752,2940146040,aj,400,al,38492108,144732540,827113640,2801721228,aL,a9,ai],_c [Xln,X0,Xt,X1b,X9,X1,Xg,X6,X3,Xs,X2,Xf,X16,X4x,Xx,Xb,X54] [4,ab,a7,a8,484003740,779576752,827113640,aj,400,al,am,2158761848,642959380,aL,a9,ao,ai],_c [Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X57] [4,ab,a7,a8,779576752,1190928340,aj,400,al,777371520,194474660,1685142508,aL,a9,594146872,353430300,ai],_c [Xln,X0,Xt,X1b,X1,Xg,X6,X3,X2,X10,Xf,X4x,Xx,Xb,X2v,X2h,X4m] [44,6283116004,1276030624,412212152,10090138472,15587379240,921144444,4400,8940036040,1166847960,20092364868,2203802007,360512328,6924564912,134082108,4363669180,172977040],_c [Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X4u] [12,aq,aA,aB,2338730256,3572785020,aK,1200,558289360,2332114560,583423980,5055427524,aU,aC,1782440616,781146220,aD],_c [Xln,X0,Xt,X1b,X1,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X2h,X59] [12,aq,aA,aB,2338730256,4131074380,aK,1200,al,2890403920,25134620,5613716884,aU,aC,2340729976,781146220,6978617],_c [Xln,X0,Xt,X1b,X9,X1,X5,Xg,X6,X3,X2,Xf,X4x,Xx,Xb,X83,X54] [4,ab,a7,a8,1126963120,1058721432,1285918760,827113640,aj,400,am,2801721228,aL,a9,ao,al,ai],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X57] [4,ab,a7,a8,1058721432,706860600,837498040,aj,400,423941220,547904960,1685142508,aL,a9,240716572,al,ai],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X1i,X6,X3,X2,Xf,X4x,Xx,Xb,X2v,X4m] [100,14279809100,2900069600,936845800,16584977720,10042383160,24318340360,7412293560,2093510100,10000,24296154500,52011620780,5008640925,819346200,19715538300,225392624,472469076],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X4u] [12,aq,aA,aB,2897019616,1562292440,2791638800,aK,1200,1550968340,1364570200,5055427524,aU,aC,1001294396,558289360,aD],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,Xm,Xf,X4x,Xx,Xb,X83,X59] [12,aq,aA,aB,2617874936,1562292440,3349928160,aK,1200,2109257700,806280840,5613716884,aU,aC,1559583756,al,6978617],_c [Xln,X0,Xt,X1b,X5,X1i,X6,X3,X1e,X2,X1r,Xf,X4x,Xx,Xb,X2z,X73] [4,ab,a7,a8,169596040,128000,aj,400,187045228,582121804,779448752,1964415188,aL,a9,398897156,418653020,ai],_c [Xln,X0,Xt,X1b,X9,X1,X5,Xg,X6,X3,Xs,X2,Xf,X4x,Xx,Xb,X54] [4,ab,a7,a8,1126963120,779576752,1285918760,827113640,aj,400,al,am,2801721228,aL,a9,ao,ai]]
private theorem K7:FQ.YKv 16 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X57] [4,ab,a7,a8,779576752,706860600,837498040,aj,400,al,423941220,547904960,1685142508,aL,a9,240716572,ai],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,X1r,Xf,X4x,Xx,Xb,X2t,X4m] [44,6283116004,1276030624,412212152,7991710972,187872360,13818365660,921144444,4400,9979774310,1421067340,20769725028,2203802007,360512328,7964303182,aR,223315744],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X4u] [12,aq,aA,aB,2338730256,1562292440,2791638800,aK,1200,558289360,1550968340,1364570200,5055427524,aU,aC,1001294396,aD],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,Xs,X2,Xm,Xf,X4x,Xx,Xb,X59] [12,aq,aA,aB,2338730256,1562292440,3349928160,aK,1200,al,2109257700,806280840,5613716884,aU,aC,1559583756,6978617],_c [Xln,X0,Xt,X1b,X1,X5,Xg,X6,X3,X2,X1r,Xf,X4x,Xx,Xb,X2y,X4m] [20,2855961820,580013920,187369160,3461302570,846700200,6490433810,418702020,2000,4640940305,436581190,9821435940,1001728185,163869240,3724817065,41871702,97700638],_c [Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X27,X2,Xaa,X2s,Xi,Xb,X8p,X2z] [12,aq,aA,aB,9043957716,1585030620,1489750232,1740971444,1200,167486808,2915538540,2382144107,aC,4313817232,2365864596,14306663008,7237074908],_c [Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2v] [12,aq,aA,aB,8792727504,4264819548,1154776616,1405997828,1200,2915538540,2382144107,aC,5653711696,2365864596,16986451936,7237074908,aR],_c [Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2t] [12,aq,aA,aB,8792727504,3427385508,1433921296,1685142508,1200,2915538540,2870647297,aC,4537132976,2365864596,18382175336,5841351508,aR],_c [Xln,X0,Xt,X1b,Xc,X1,X7,Xe,X3,X2,Xaa,X2s,Xi,Xb,X8p,X2z,X2y] [4,ab,a7,a8,2930909168,863317156,571021992,654762396,400,am,980144489,a9,1140184752,ao,6034343552,2040165396,ai],_c [Xln,X0,Xt,X1b,Xc,X1,X6,X3,X1w,X2i,X2s,Xi,X41,X6i,X26,Xvn,VZq] [1,aN,aQ,9368458,697834207,323089394,aP,100,1119147327,206778410,8193462,939808584,752751029,69786170,aD,10022774,47739615],_c [Xln,X0,Xt,X1b,Xc,X1,X6,X3,X1w,X2s,Xi,X41,X6i,X26,Xg8,VWK,Xsj] [2,aw,aF,aG,982111594,1059735608,41870202,200,2238294654,aH,1879617168,1545593154,139572340,ai,413556820,7909975,20045548],_c [Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X42,X1t,Xaa,Xvo,Xl7] [4,a7,a8,302074204,553848776,aV,375617716,400,ak,ap,313071112,2256763472,ab,3650188412,770785979,a9,2319310076],_c [Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X17,X42,X1t,Xaa,Xvo,X2d,Xi,Xl7] [4,a7,a8,302074204,553848776,aV,375617716,400,ak,aI,ab,3650188412,770785979,a9,ap,2256763472,2319310076],_c [Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X2,Xr,X42,X1t,Xh,X46,Xe0,Xmo,Y1L] [4,a7,a8,3552679260,aV,375617716,400,ak,ap,1577243064,ab,349283724,679520408,1337715464,981594612,28356731,a9],_c [Xjt,X0,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,X1l,Xrb,Y0p,Yus] [10,1427980910,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,3899060260,290006960,93684580,81934620],_c [Xjt,X0,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,X1l,Xbs,V_p,Xxo,Xi,Xo] [4,ab,a7,a8,302074204,2873158852,aV,375617716,400,ak,ap,1559624104,-28356731,a9,2319310076,2256763472,aI]]
private theorem K2:FQ.YKv 16 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[_c [Xjt,X0,X1a,Xc,Xd,X6,X4,Xa,X8,X1l,X7o,X18,X7a,X5l,Yu6,Xo,Xyp] [2,aw,aF,151037102,1879617168,41870202,200,ai,aJ,779812052,32773849,aG,aH,3837752966,am,am,563426574],_c [Xjt,X0,X1a,X9,X1,X7,Xe,X4,Xa,X1l,X7o,X18,X7a,Xkh,Xo,Xi,X2d] [4,ab,a7,2017235872,2873158852,aV,375617716,400,ak,1559624104,-28356731,a8,a9,2319310076,aI,2256763472,ap]]
private theorem aW:FQ.YKv 16 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[_c [Xln,X0,Xt,X1b,X4a,Xe,X3,Xa,X2,Xnd,Xl,X2s,Xi,Xb,Xg8,X5o,Xpp,X92] [1,aN,aQ,9368458,1513859614,aP,100,aD,242961545,979051899,576661917,8193462,279406263,197155383,190958460,979051899,979051899,2274003529],_c [Xjt,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xq,X42,X1t,Xvo,X2g,Xfq] [5,145003480,46842290,377592755,1470049088,753715699,858391204,500,69786170,229030810,1169077008,98870927,1166607177,713990455,3007259279,40967310,954792300,1166607177],_c [Xjt,X1a,X1x,Xc,X1,X12,X7,Xe,X4,Xa,X2,Xq,X42,X1t,Xaa,Xvo,Xb,Xfq] [5,145003480,46842290,377592755,1851966008,1237838293,944674159,1049349664,500,69786170,462341329,501644264,713990455,2243425439,238698075,40967310,233310519,1739482557],_c [Xjt,X1a,X1x,Xc,X1,X12,X7,Xe,X4,Xa,Xq,X42,X1t,Xvo,X2d,Xi,X2g,Xfq] [15,435010440,140526870,1132778265,4410147264,1070206081,2261147097,2575173612,1500,209358510,2429615450,2141971365,9021777837,122901930,687092430,1366818862,2864376900,3499821531],_c [Xjt,X1a,X1x,Xc,X1,X5,X12,X7,Xe,X4,Xa,Xq,X42,X1t,Xaa,Xvo,X2d,Xfq] [15,435010440,140526870,1132778265,5555898024,924682658,2788832221,2834022477,3148048992,1500,209358510,2429615450,2141971365,6730276317,716094225,122901930,687092430,aM],_c [Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,Xj,Xea,Xvp,Y1M,X3m] [2,aw,151037102,616684592,339760204,145938656,187808858,200,ai,aJ,ao,1539498024,-56713462,aF,aG,aO,aH,aO],_c [Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,Xvq,Xa0,X18,X67,X3m] [2,aw,151037102,616684592,339760204,145938656,187808858,200,ai,aJ,ao,1539498024,-56713462,aO,aF,aG,aH,aO],_c [Xjt,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X1t,Xv,VUZ,Xa0,X5v,Xu1,X3m] [2,aw,151037102,616684592,339760204,145938656,187808858,200,ai,aJ,ao,1539498024,-56713462,aO,aF,aG,aH,aO],_c [Xjt,Xc,X1,Xd,X7,Xe,X4,Xa,X2,Xr,X42,Xv,Xuv,Xrc,X8q,Xzr,X3m,Xxp] [2,151037102,616684592,339760204,145938656,187808858,200,ai,aJ,ao,aw,-56713462,aF,aG,140475842,aH,aO,421154591],_c [Xjt,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,Xrc,X8q,Xzr,X4j,X76,X1s] [10,4375688925,34022529,661648222,870999232,1000,139572340,458061620,2052022695,755185510,-283567310,2957044456,93684580,702379210,81934620,290006960,503357680,-1427980910],_c [Xjt,X1,X6k,X7,Xe,X4,Xa,X8,X30,X1r,Xv,X3o,Xrc,Xzr,X4j,X76,Xad,X2n] [30,13127066775,102067587,1984944666,2612997696,3000,418717020,1374184860,6156068085,2265556530,-850701930,8871133368,281053740,245803860,870020880,1510073040,-679156720,1427980910],_c [Xjt,X1,Xe,X4,Xa,X2,X30,X1r,X42,Xv,X1d,X3o,Xrc,Xzr,X3m,X4j,X76,Xdz] [4,1682230512,aj,400,ak,ap,637584430,302074204,290240680,-697181548,aV,1128381736,a8,a9,125634853,a7,75708219,280951684],_c [Xjt,X0,X1x,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1t,X39,X7k,Xn,X5k,Xj,Xbj] [12,aq,aB,5457740536,1914592466,4352939196,2791715184,1200,167486808,549673944,aI,4850142564,906222612,2948746506,-4764507438,1200472131,aA,aC],_c [Xjt,X0,X1a,X1x,Xc,X1,X7,Xe,X4,Xa,X17,X1t,Xn,Xbs,V_p,Xi,X2d,X7m] [20,2855961820,580013920,187369160,1510371020,7407864032,3778696636,4197398656,2000,al,aT,6117739936,-6957930228,1017871383,163869240,2006577056,916123240,6957930228],_c [Xjt,X0,X1a,X1x,X1,X6,X4,X8,X1g,Xh,Xn,X1l,Xbs,V_p,X1j,X75,Xo,Xpc] [4,ab,a7,a8,7253306688,aj,400,ap,ak,5067732108,1796800380,5153224864,-327823461,a9,-1308497772,1740971444,aI,5313977376],_c [Xjt,X0,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1t,X39,Xn,Xs5,Xj,Xea,X67] [60,8567885460,17692479036,3698730632,6624215824,15867202968,8061082908,6000,837434040,2748369720,aT,18353219808,4531113060,-20873790684,3053614149,1740041760,562107480,491607720]]
private theorem Kf:FQ.YKv 17 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[_c [Xjt,X0,X1a,X9,X1,X6,X4,Xa,X8,Xn,X1l,X7o,X18,X7a,Xkh,Xo,Xi,X5b] [4,ab,a7,3895324452,3916271596,aj,400,ak,ap,aS,3813330400,-216165589,a8,a9,4197398656,aI,3759234336,aS],_c [Xjt,X0,X1a,X1,X7,Xe,X4,Xa,X8,X1t,Xn,X7o,X18,X7a,Xkh,Xo,Xi,Xmz] [20,2855961820,580013920,8314086644,3476622432,3895324452,2000,al,916123240,4305294712,-6051707616,866834281,187369160,163869240,1510371020,aT,3214873872,6051707616],_c [Xjt,X0,X1a,Xc,X1,X5,X7,Xe,X4,X8,X1g,X1t,Xn,X7o,X18,X7a,Xo,Xu2] [4,ab,a7,14720395084,528343540,10623852436,5321300016,5405040420,400,ap,ak,12802867840,-7181245972,2374696749,a8,a9,aI,7237074908],_c [Xjt,X0,X1a,X1,X6,X4,Xa,X8,Xh,Xn,X1l,X7o,X18,X7a,Xkh,Xo,X1j,X75] [4,ab,a7,7811596048,aj,400,ak,ap,3895324452,aS,3813330400,-216165589,a8,a9,4197398656,aI,-136090116,aS],_c [Xjt,X0,X1a,Xc,X1,X7,Xe,X4,Xa,X17,Xr,X1t,Xn,X7o,X18,X7a,X2d,X7m] [20,2855961820,580013920,1510371020,7407864032,3778696636,4197398656,2000,al,7711884744,2006577056,6117739936,-6957930228,1017871383,187369160,163869240,916123240,6957930228],_c [Xjt,X0,X1x,X1,X6,X4,X1g,Xr,Xq,Xh,X15,Xn,Xu,X1l,X2x,Xj,Xay,X28] [108,15422193828,1011793464,74207267442,2260990908,10800,270614898,1508008872,12868007036,31784166716,33485723456,94043610100,13834786112,96254177184,-18745364439,3132075168,884893896,1236766374],_c [Xjt,X0,X1x,X6,X4,X2,Xn,X1l,X2x,Xj,Xay,Xb,X5p,X3u,X9j,Xi,X6q,Y2E] [36,5140731276,337264488,753663636,3600,8746615620,13787771816,41612160568,-5432263361,1044025056,294964632,7097593788,10300998756,348677306,17883329676,23532110268,38704013552,194894188],_c [Xjt,X0,X1x,X1,X12,X6,X4,X2,Xn,X2x,Xj,Xay,Xb,X5p,X9j,Xi,X6q,Y2F] [4,ab,a8,102941196,2686477252,aj,400,am,-779812052,-216165589,a7,a9,ao,1906665200,3511256196,1852569136,1988659252,ak],_c [Xjt,X0,X1x,X1,X6,X4,X2,Xh,Xn,X1l,X2x,Xj,Xay,Xb,X6c,X5p,X3u,X9k] [4,ab,a8,4496169121,aj,400,am,3090257951,1261288274,4082200652,-495310269,a7,a9,ao,313167209,668976385,ai,2367546594],_c [Xjt,X0,X1x,Xc,X1,X6,X4,X2,Xn,X1l,X2x,Xj,Xay,Xb,X6b,Xi,X9z,Y2E] [8,1142384728,74947664,4491533128,7638173956,167480808,800,aI,-971846180,1175555848,859980031,232005568,65547696,1577243064,97184618,9462161032,9056629556,82711364],_c [Xjt,X0,X1x,Xc,X1,X12,X6,X4,X2,X1t,Xn,X2x,Xj,Xay,Xb,Xi,X9z,Y2F] [4,ab,a8,302074204,3916271596,am,aj,400,am,384068256,-971846180,308509243,a7,a9,ao,3759234336,2098699328,ak],_c [Xjt,X0,X1x,X9,X5,X6,X4,X2,Xh,X15,Xn,X1l,X2x,Xj,Xay,Xb,X55,X56] [12,aq,aB,4244549272,1395457056,aK,1200,2915538540,12673160064,6968250628,17585976924,11977823648,-2323364847,aA,aC,2365864596,4156209000,167486808],_c [Xjt,X0,X1a,X1x,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1l,X7h,Y13] [4,ab,a7,a8,137817872,30185648,aj,400,ak,ap,525747688,111330200,495393340,1016261268,780539112,1610573280,327823461,a9],_c [Xjt,X0,X1a,X1x,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X1l,Y1L,Xc3] [4,ab,a7,a8,137817872,30185648,aj,400,ak,ap,525747688,111330200,495393340,1016261268,780539112,1610573280,a9,327823461],_c [Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X93,X1s,X3e] [6,174004176,56210748,2583545010,668232175,503150753,600,aR,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-1063516314,-856788546,49160772],_c [Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xad,X2n,X3e] [6,174004176,56210748,2583545010,668232175,503150753,600,aR,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,-777920132,aw,49160772]]
private theorem K8:FQ.YKv 17 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[_c [Xjt,X1a,X1x,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xfm,Xdz,X3e] [6,174004176,56210748,2583545010,668232175,503150753,600,aR,274836972,1390965180,1435501240,307765292,145346014,-657551378,402340799,206727768,856788546,49160772]]
private theorem aY:FQ.YKv 17 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[_c [Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,Xj,Xea,Xzs,Y1M,X3n] [60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,aT,18353219808,-12969935340,12592195968,1740041760,562107480,aM,491607720,aM],_c [Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,Xzt,Xa0,X18,X67,X3n] [60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,aT,18353219808,-12969935340,12592195968,aM,1740041760,562107480,491607720,aM],_c [Xjt,X0,Xc,X1,X5,X12,X6,X4,Xa,X8,Xq,X1t,Xv,X1d,Y0h,Xa0,X5v,Xu1,X3n] [60,8567885460,4531113060,20967486036,3698730632,11155328884,1256106060,6000,837434040,2748369720,aT,18353219808,-12969935340,12592195968,aM,1740041760,562107480,491607720,aM],_c [Xjt,Xc,X1,X5,X7,Xe,X4,Xa,X8,X1e,Xk,Xq,X42,X1d,Xnw,Xwp,X8q,Yut,X3n] [2,49201584,801887714,352565592,174295387,216165589,200,ai,aJ,101835518,932228956,634691712,aw,183207173,aF,aG,775167554,aH,158672928]]
private theorem Kz:FQ.YKv 18 Cu=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kZP:Rules53 .f 256 ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.hi
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u3:=h.q.he.2
  have u4:=h.limit
  have u6:=h.pay.pos
  have v1:=h.q.he.1
  have v6:=h.pay.pole.1
  have y2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -256\/0<=4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact p0 Kl 0 ζ m t h.bi h.cz u6 v6 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with y|⟨y,y1⟩|y;exact FQ.f8 Kv 0 v1 o h.q.hv.2 h.b0 h.so az hz.hw t0 y;rcases h.cash67 with l|⟨l,u2⟩;exact g0 Yj 0 y l;exact q0 K7 0 ζ m n s v1 t o d h.q.ha h.bi h.cz y2 ur erz t0 y0 u2;rcases h.ucJ with ⟨l,u2⟩|⟨l,u2⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩|⟨l,u2,v2,u7⟩;rcases h.cash67 with j|⟨j,v3⟩;exact g0 Yj 0 l j;exact q0 K7 1 ζ m n s v1 t o d h.q.ha h.bi h.cz ur erz t0 y0 y v3;exact q0 K7 2 ζ m n s u3 t h.bi h.cz u4 v6 un ez ezr t0 y0 y u2;exact q0 K7 3 ζ m n s v1 t o h.bi h.cz u4 v6 ut ezr erz t0 y0 u7;rcases h.zero66 with j|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;rcases h.zero67 with x|x|x|⟨x,v4⟩|x|x|x;exact g0 Yj 1 l x;exact r0 Y1 0 u2 x;exact q0 K7 4 ζ m n s v1 t d h.bi h.cz u4 ut erz hz.hw t0 y0 l x;exact q0 K7 5 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j v4;exact q0 K7 6 ζ m n s t d h.bi h.cz ut av erz t0 y0 l u7 j x;exact q0 K7 7 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j x;exact q0 K7 8 ζ m n s t d h.bi h.cz u4 ut ezr erz t0 y0 l j x;rcases h.zero67 with x|x|x|⟨x,v4⟩|x|x|x;exact g0 Yj 1 l x;exact r0 Y1 0 u2 x;exact q0 K7 9 ζ m n s v1 t o d h.bi h.cz ut erz t0 y0 l j x;exact q0 K7 10 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j v4;exact q0 K7 11 ζ m n s t o d h.q.ha h.bi h.cz ut erz t0 y0 l u7 x;exact q0 K7 12 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j x;exact q0 K7 13 ζ m n s t o d h.bi h.cz ut ezr erz t0 y0 l j x;exact q0 K7 14 ζ m n s o h.q.ha h.bi h.cz re ut ue erz t0 y0 l v2 u7;rcases h.zero67 with j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;exact q0 K7 15 ζ m n s v1 t o d h.bi h.cz u4 ut erz t0 y0 l j;exact q0 K2 0 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l v3;exact q0 K2 1 ζ m n s t o d h.bi h.cz ut ue erz t0 y0 l u7 j;exact q0 K2 2 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;exact q0 K2 3 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;rcases h.zero67 with j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yj 1 l j;exact r0 Y1 0 u2 j;exact q0 K7 15 ζ m n s v1 t o d h.bi h.cz u4 ut erz t0 y0 l j;exact q0 K2 0 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l v3;exact q0 K2 4 ζ m n s t o d h.bi h.cz ut ue erz t0 y0 l u7 j;exact q0 K2 2 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j;exact q0 K2 3 ζ m n s t o d h.bi h.cz u4 ut ezr erz t0 y0 l j
  ·have tf:4*(k-r+w)<= -256:=by clear ζ;omega
   rcases h.vCases with y|⟨y,y1,y4,y3,y5,v8⟩
   ·rcases h.fix with l|⟨l,u2,v2⟩;obtain j|j:=h.byR74 31;exact FQ.f6 Kr 0 o ez kwz tf j;obtain x|x:=ubV hb0 (by decide) (-2);exact p0 Kl 1 ζ m n s u3 t h.q.hK h.bi h.cz u6 ut kwz y0 y l x;rcases h.ucJ with ⟨u0,u5⟩|⟨u0,u5⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩|⟨u0,u5,u9,v0⟩;exact g0 Yj 1 l u0;obtain u8|u8:=ubS (ubj a) (by decide) 0;obtain u1|u1:=step53 w 0;exact p0 Kl 2 ζ m n s t h.bi h.cz u6 ut kwz y0 y l j x u1;exact j0 Kf 0 ζ m n s h.q.hK h.so h.cz u6 ut ay ez y0 y l j u5 u8 u1;obtain u1|u1:=step53 w 0;exact p0 Kl 2 ζ m n s t h.bi h.cz u6 ut kwz y0 y l j x u1;exact p0 Kl 3 ζ m n s u3 o h.b0 h.so h.cz u6 ut ez tf y0 l u1;exact q0 K2 5 ζ m n s u3 t h.b0 h.so h.cz y2 ut tf y0 y l u5 u9;exact q0 K2 6 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;exact q0 K2 5 ζ m n s u3 t h.b0 h.so h.cz y2 ut tf y0 y l u5 u9;exact q0 K2 7 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;exact q0 K2 8 ζ m n s u3 t h.b0 h.so h.cz ut tf y0 y l u5 u9 v0;rcases h.uCases with j|⟨j,v3,v9,y6,y7⟩;obtain x|x:=h.byR74 31;exact FQ.f6 Kr 0 o ez kwz tf x;obtain u0|u0:=h.byT74 0;exact FQ.f2 Yk 0 l j u0;obtain u8|u8:=ubV hb0 (by decide) (-2);exact p0 Kl 4 ζ m n s u3 t h.q.hK h.bi h.cz u6 kwz y0 y j u0 u8;obtain u1|u1:=step53 w 0;exact p0 Kl 5 ζ m n s t h.bi h.cz u6 kwz y0 y j x u0 u8 u1;exact p0 Kl 6 ζ m n s u3 o h.b0 h.so h.cz u6 ez tf y0 j u0 u1;rcases h.cash67 with x|⟨x,v4⟩;exact g0 Yj 0 l x;obtain u0|u0:=h.byR74 31;exact FQ.f6 Kr 0 o ez kwz tf u0;obtain u8|u8:=step53 T 15;obtain u1|u1:=h.byT74 3;obtain v5|v5:=ubV hb0 (by decide) (-2);exact q0 K2 9 ζ m n s u3 t h.bi h.cz uk kwz y0 y j v9 v4 u1 v5;obtain v7|v7:=step53 T 10;exact q0 K2 10 ζ m n s u3 t h.bi h.cz uk y0 y j v9 v4 u0 v5 v7;exact p0 Kl 7 ζ m n s u3 t h.bi h.cz u6 um uk y0 y u0 v5 v7;exact FQ.f2 Yk 1 j u8 u1;obtain u1|u1:=h.byT74 3;exact FQ.f2 Yk 2 um u8 u1;exact p0 Kl 8 ζ m n s u3 t h.bi h.cz u6 um uk kwz y0 y u0 u1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
    rcases h.neg hz with l|⟨l,u2⟩;exact p0 Kl 9 ζ m n s t h.bi h.cz u6 v6 tf y0 y y3 v8 ve l;exact p0 Kl 10 ζ m n s t h.bi h.cz u6 v6 kz tf y0 y v8 ve u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.hi
  have y:=h.pay.pos
  have d:=h.q.he.2
  have u2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,aZ,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with n|⟨n,u1,u3⟩;rcases hf with u0|u0;rcases more (by clear ζ;omega) with l|l;exact j0 Kf 1 ζ s t d x h.b0 h.so h.cz y u2 un uv av cm hg j u0 l;exact q0 K2 11 ζ s t d x h.b0 h.so h.cz y u2 un uv cm hg m j l;rcases more (by clear ζ;omega) with l|l;exact j0 Kf 2 ζ s t d x h.q.ha h.b0 h.so h.cz y ut av cm hg m j n l;exact q0 K2 11 ζ s t d x h.b0 h.so h.cz y u2 un uv cm hg m j l;rcases h.cash67 with u0|⟨u0,u4⟩;exact g0 Yj 0 n u0;rcases hf with l|l;rcases more (by clear ζ;omega) with o|o;exact j0 Kf 3 ζ s t d x h.q.ha h.b0 h.so h.cz y av cm hg j n u1 l o;exact q0 K2 12 ζ s t d x h.b0 h.so h.cz y um cm hg m j n u1 o;rcases more (by clear ζ;omega) with o|o;exact j0 Kf 4 ζ s t d x h.q.hv.1 h.q.ha h.b0 h.so h.cz y av cm hg m j n o;exact q0 K2 12 ζ s t d x h.b0 h.so h.cz y um cm hg m j n u1 o;exact q0 K2 13 ζ s t x h.b0 h.so h.cz y ut uv cm hg ie gr aZ m j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact f0 Kz 0 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs hL hX wax0 wax1 j;exact j0 Kf 5 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk hL hX wax0 wax1 j;rcases nu with j|j;exact f0 Kz 1 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kf 6 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact f0 Kz 2 ζ s n l u2 h.q.ha h.bi h.cz m x av hg hk hs wax0 wax1 wax2 wax3 j;exact j0 Kf 7 ζ s n l u3 h.b0 h.so h.cz m ut uv hg hk wax0 wax1 wax2 wax3 j;exact q0 K2 14 ζ s l h.q.hs h.b0 h.so h.cz m x ur ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact f0 Kz 3 ζ n l u2 h.b0 h.so h.cz m x re un av cm hs lmu xmu g0x0 y j;rcases uca nuq with o|⟨o,u1⟩;exact j0 Kf 8 ζ n l u3 h.b0 h.so h.cz m ut uv cm hk lmu xmu g0x0 y j o;rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact g0 Yj 2 g0x0 d;exact j0 Kf 9 ζ l h.q.hs h.b0 h.so h.cz m x ur ue hk rv xmu g0x0 y o u1 u0;exact j0 Kf 10 ζ l h.q.hs h.b0 h.so h.cz m x ur ue hk rv xmu y o u1 d u0;exact j0 Kf 11 ζ l h.so h.cz m ut ur ue cm hk hs rv xmu y j o u1 u0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have s:=h.q.hc
  have t:=h.q.hi
  have o:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.he.2
  have u1:=h.q.hL
  have u2:=h.pay.pos
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=h.q.hv.2
  have v1:=high.w2
  have v5:=h.q.he.1
  have v9:=h.pay.floor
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
   ·exact FQ.f8 Kv 1 d u6 u4 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Kv 2 d u6 u4 h.b0 h.so hg hw l wax0
   ·exact j0 Kf 12 ζ s o d u4 h.b0 h.so h.cz u2 u3 av hg la hw l wax0 wax1 wax2
   ·obtain n|n:=step53 r 230;obtain j|j:=h.byR74 114;exact FQ.f9 Ky 0 u0 d u6 u4 h.b0 h.so hg l wax0 j;exact FQ.f9 Ky 1 d u4 h.b0 h.so hg ie l wax0 n j;rcases h.vCases with j|⟨j,u7,v6,v7,y1,y2⟩;rcases h.uCases with m|⟨m,v2,v8,y3,y4⟩;exact q0 K2 15 ζ s u1 o u0 t h.b0 h.so h.cz u2 u3 g0x0 wax0 wax1 n j m;exact j0 Kf 13 ζ s u1 o u0 t h.b0 h.so h.cz u2 um hg l wax0 wax1 j v2 v8;obtain m|m:=h.byR74 115;exact FQ.f6 Kr 1 u0 hg l wax0 u7 v7 m;exact j0 Kf 14 ζ s u1 o t h.bi h.cz u3 v9 ie l g0x0 wax0 wax1 j u7 y2 m
   ·exact j0 Kf 15 ζ s t d u4 h.b0 h.so h.cz u2 u3 av hg la l wax0 wax1 wax2 wax3
   ·obtain n|n:=h.byR74 89;obtain j|j:=step53 i 0;exact FQ.f9 Ky 2 u0 d u4 h.b0 hg la l wax0 n j;obtain m|m:=step53 r 178;exact FQ.f8 Kv 3 d u6 u4 h.b0 h.so hg l wax0 m;rcases h.uCases with x|⟨x,v3,v4,y5,y9⟩;obtain v0|v0:=ubS (ubj a) (by decide) 0;obtain y0|y0:=step53 k 165;exact FQ.f6 Kr 2 d u6 h.b0 h.so wax0 m y0;exact q0 aW 0 ζ s u1 u0 u6 h.bi h.cz u2 u3 g0x0 wax0 wax1 wax2 j m x y0;exact FQ.f10 aX 0 u0 d u6 h.b0 h.so ya hg l wax0 n v0;exact FQ.f9 Ky 3 u0 d u6 h.b0 h.so hg l wax0 n v4;rcases h.uCases with j|⟨j,u7,v6,v7,y1⟩;rcases h.vCases with m|⟨m,v2,v8,y3,y4,y6⟩;rcases h.ueM high with ⟨x,v3⟩|x|⟨x,v3,v4,y5⟩|⟨x,v3,v4,y5⟩;exact q0 aW 1 ζ s u1 v5 t h.b0 h.so h.cz u2 g0x0 wax0 wax1 wax2 n j m x;exact j0 K8 0 ζ s u1 v5 t h.bi h.cz u2 u3 l g0x0 wax0 wax1 wax2 n j m x;exact j0 K8 1 ζ s u1 t h.b0 h.so h.cz u2 u3 hg l wax0 wax1 wax2 n j m v3;exact j0 K8 2 ζ s u1 u0 t d h.b0 h.so h.cz u3 v9 hg l wax0 wax1 wax2 j v4;exact j0 K8 3 ζ s u1 t h.bi h.cz u2 u3 ie l g0x0 wax0 wax1 wax2 n j m v2;exact j0 K8 4 ζ s u1 u0 t h.b0 h.so h.cz u2 um uv hg l wax0 wax1 wax2 u7 v6
   ·rcases h.ubv high with ⟨n,u5⟩|⟨n,u5,u9,u8⟩|⟨n,u5,u9,u8⟩|⟨n,u5,u9,u8,y8⟩|⟨n,u5,u9,u8,y8⟩;rcases h.cash67 with j|⟨j,u7⟩;exact g0 Yj 0 n j;exact j0 K8 5 ζ s o t h.bi h.cz v9 uv av ie lm l v1 g0x0 wax0 wax1 wax2 u7;obtain j|j:=h.byR74 85;rcases h.vCases with m|⟨m,v2,v8,y3,y4,y6⟩;obtain x|x:=step53 r 170;exact FQ.f7 Yl 0 d u6 u4 hg lm l u5 x;obtain v0|v0:=step53 p 834;exact j0 K8 6 ζ s o h.bi h.cz ut l g0x0 wax0 wax1 wax2 n u9 u8 j m x v0;exact j0 K8 7 ζ s o t u4 h.bi h.cz ut l wax0 wax1 wax2 n u9 j m x v0;exact FQ.f7 Yl 1 u0 u6 hg l v1 j m v2;exact j0 K8 8 ζ s o t h.bi h.cz ut ie l g0x0 wax0 wax1 wax2 n u5 u9 u8 j;rcases h.vCases with j|⟨j,u7,v6,v7,y1,y2⟩;obtain m|m:=step53 k 213;exact FQ.f8 Kv 4 u0 lm l g0x0 wax0 u5 j m;obtain x|x:=step53 p 834;exact j0 K8 9 ζ s o u0 t h.bi h.cz ut l g0x0 wax0 wax1 wax2 n u8 j m x;exact j0 K8 10 ζ s o u0 t u4 h.bi h.cz ut hg l wax0 wax1 wax2 n j m x;exact FQ.f6 Kr 3 u0 t v1 u9 j u7;exact j0 K8 11 ζ s o v5 d h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 n u5 u8;exact j0 K8 11 ζ s o v5 d h.bi h.cz ut ie lm l g0x0 wax0 wax1 wax2 n u5 u8
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 K8 12 ζ s u1 o v5 t h.bi h.cz v9 ut av ie lm l v1 g0x0 wax0 y7
    ·exact j0 K8 13 ζ s u1 o v5 t h.bi h.cz v9 ut av ie lm l v1 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 K8 14 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 K8 15 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 aY 0 ζ u1 o t h.b0 h.so h.cz u2 u3 un av lm la l v1 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF12863x117
