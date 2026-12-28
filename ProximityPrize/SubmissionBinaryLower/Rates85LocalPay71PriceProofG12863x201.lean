import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
private theorem LB {a b:Int} (h:a < b->False):b<=a:=Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->j0
private def a7:Int:=172500280
private def a8:Int:=100969396
private def ak:Int:=427948428
private def a9:Int:=47116232
private def ab:Int:=41884848
private def ai:Int:=16828164
private def aj:Int:=5636456
private def al:Int:=141348696
private def am:Int:=125654544
private def ao:Int:=302908188
private def aw:Int:=517500840
private def aD:Int:=-230501205
private def ap:Int:=16909368
private def aq:Int:=50484492
private def aB:Int:=299811773
private def aA:Int:=11675226
private def aJ:Int:=1283845284
private def aC:Int:=57879808
private def aF:Int:=625286976
private def aG:Int:=116752260
private def aH:Int:=312643488
private def aI:Int:=254763680
private def aQ:Int:=2398494184
private def aO:Int:=158277936
private def aP:Int:=173639424
private def aK:Int:=23350452
private def aL:Int:=70051356
private def aR:Int:=862501400
private def aS:Int:=235581160
private def aT:Int:=209424240
private def aU:Int:=504846980
private def aM:Int:=35025678
private def aN:Int:=43409856
private def aV:Int:=937930464
private def aW:Int:=-79930207
private def b9:Int:=1670553488
private def a_:Int:=522633256
private def b7:Int:=359415892
private def aX:Int:=28182280
private def aY:Int:=84140820
private def aZ:Int:=17512839
private def bj:Int:=1254266480
private def ba:Int:=391782456
private def bl:Int:=350256780
private def bm:Int:=151454094
private def bo:Int:=469188652
private def bq:Int:=289399040
private def bt:Int:=266532019
private def bu:Int:=764291040
private def be:Int:=14469952
private def bf:Int:=25242246
private def bI:Int:=756137776
private def bJ:Int:=752559888
private def bK:Int:=129375210
private def bL:Int:=190303007
private def bM:Int:=130658314
private def bN:Int:=835276744
private def bx:Int:=70674348
private def bA:Int:=86819712
private def bB:Int:=62827272
private def bC:Int:=35337174
private def bD:Int:=75727047
private def bE:Int:=31413636
private def bF:Int:=12621123
private def bO:Int:=1356349224
private def bP:Int:=1042144960
private def cO:Int:=-2398494184
private def bQ:Int:=872890036
private def bV:Int:=258750420
private def bW:Int:=175642420
private def bZ:Int:=761212028
private def c9:Int:=431250700
private def cg:Int:=627133240
private def ch:Int:=839030602
private def ci:Int:=365485646
private def cj:Int:=678174612
private def cq:Int:=234594326
private def cs:Int:=252423490
private def cv:Int:=144699520
private def cw:Int:=521072480
private def cx:Int:=533064038
private def cy:Int:=104712120
private def cP:Int:=1398677524
private def bG:Int:=8454684
private def bH:Int:=4227342
private def cQ:Int:=1710758028
private def cT:Int:=3514466924
private def cB:Int:=43910605
private def cF:Int:=58376130
private def cH:Int:=14091140
private def cN:Int:=42070410
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsPay69PriceProofG12863N2
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[_c [X25,Xho,Xtf] [2,1,1],_c [Xhg,X71,Y0j] [4,1,1],_c [Xhg,X71,Y0k] [4,1,1],_c [Xhg,X71,Y0l] [4,1,1]]
private theorem K5:FQ.YKv 2 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[_c [Xef,X0,X1,X6,Xe,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18,X1i] [2,86250140,16325456,213958213,16001,50484698,aA,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,8414082],_c [Xef,X0,X1,X6,Xe,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18,X1o,X3p] [2,86250140,16325456,213958213,16001,aA,28939904,88384755,224290735,88368754,261268625,-227465888,23558116,20942424,2818228,50484698,8414082],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X2,X8l,Xl,Xf,X14,X2a,Xb,X1o,X3p] [4,a7,a9,ab,1772855748,1034034748,aO,ak,359344392,7783484,158213932,989642296,-191583785,aj,488268200,a8,ai],_c [Xef,X0,Xp,X1,X4a,X6,X3,Xa,X7c,Xz1,Xy,X2l,Xi,Xds,Xo,X52,X4b] [1,43125070,11779058,250942408,16001,106987107,25242349,5837613,1409114,-32660578,10471212,4207041,349669381,286964057,127381840,be,130642313],_c [Xef,X0,Xp,Xc,X5,X7,Xe,X3,Xa,Xl,X87,X7c,Xy,X2l,Xo,X52,X92] [4,a7,a9,857757944,1187261224,146011688,573960116,a8,aK,290098284,156321745,aj,ab,ai,509527360,aC,1199247092],_c [Xef,X0,Xp,X1,X4a,X6,X3,Xa,X8,X7c,Xz1,Xy,X2l,Xi,Xds,Xo,X4b] [1,43125070,11779058,250942408,16001,106987107,25242349,5837613,be,1409114,-32660578,10471212,4207041,349669381,286964057,156321744,130642313],_c [Xef,X0,Xp,Xc,X5,X7,Xe,X3,Xa,X8,Xl,X87,X7c,Xy,X2l,Xo,X92] [4,a7,a9,857757944,1187261224,146011688,573960116,a8,aK,aC,290098284,156321745,aj,ab,ai,aF,1199247092],_c [Xef,X0,Xp,Xc,X1,X6,X3,Xa,X17,X1w,X87,X7c,Xy,X2l,Xi,Xds,VUo] [4,a7,a9,522569252,481200380,ak,a8,aK,102653720,a_,1,aj,ab,ai,cP,aF,aC],_c [Xef,X0,Xp,X1,X6,X3,Xa,X8,X87,X7c,Xy,X2l,X1j,Xel,Xo,X3z,X2o] [4,a7,a9,1003833636,ak,a8,aK,aC,156321745,aj,ab,ai,cP,573960116,aF,1147856228,1199247092],_c [Xef,X0,Xp,X1,X6,X3,Xa,X8,X4i,X87,X7c,Xy,X2l,X1j,Xo,X3z,Xhc] [4,a7,a9,481200380,ak,a8,aK,aC,a_,156321745,aj,ab,ai,-271875964,aF,1147856228,aF],_c [Xef,X0,Xp,Xz,X1,X6,Xa,X2,Xr,X1w,Xl,X4i,X2i,X87,X7c,X1o,X3p] [12,aw,al,am,3011308896,aJ,aL,aP,224609504,1303972576,3443568684,263927192,1875860928,468965235,ap,ao,aq],_c [Xef,X0,Xp,Xz,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X4i,X2i,X7c,Xs7,Y2N] [12,aw,al,am,3011308896,aJ,ao,aL,aP,224609504,1303972576,3443568684,263927192,1875860928,ap,468965235,aq]]
private theorem K3:FQ.YKv 16 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[_c [Xef,X0,Xp,Xz,X5,Xd,X6,X3,X2k,X2,X8l,Xl,Xm,X14,X2a,Xb,X2l,Xh2] [4,a7,a9,ab,110127028,202670388,ak,a8,989642296,201066456,7783484,989578292,aO,-438994359,aj,329990264,ai,989642296],_c [Xef,X0,Xp,Xz,X5,X6,X3,X8,Xk,Xm,Xf,X16,X14,X2a,X2l,X96,Xj1,X5b] [4,a7,a9,ab,546778152,ak,a8,aC,886268832,755777904,333702194,646780990,aD,aj,ai,121331816,aA,b7],_c [Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xbw] [4,a7,a9,ab,1018467780,1173527480,aO,ak,a8,aG,aH,b7,1223146816,aD,aj,aI,ai,aA],_c [Xef,X0,Xp,Xz,X5,Xd,X6,X3,X2k,X8,Xk,Xm,Xf,X16,X14,X2a,X2l,Xjy] [4,a7,a9,ab,555937264,b7,ak,a8,aG,aC,aO,ba,405816992,350320784,aD,aj,ai,aA],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X96,Xdl] [4,a7,a9,ab,308795108,706518440,b7,216654066,ak,a8,aH,bQ,aD,aj,aI,ai,175128390,aA],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xm,Xf,X14,X2a,Xb,X2l,Xpw] [4,a7,a9,ab,478102424,b7,389238204,ak,a8,77834840,310099236,2544252,bI,aD,aj,252219428,ai,1945871],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,Xti] [8,345000560,94232464,83769696,150581176,1257367200,718831784,783564912,855896856,201938792,77834840,aF,1667945232,-461002410,11272912,509527360,33656328,1945871],_c [Xef,X0,Xp,Xz,X1,Xg,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X7g,X2h,X5b] [4,a7,a9,ab,224345408,915590510,ak,a8,aC,195133076,410210026,289128736,aD,aj,ai,aA,390141336,bl],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,Xbw] [4,a7,a9,ab,659051888,1173527480,b7,aO,ak,a8,aG,aH,1223146816,aD,aj,aI,ai,aA],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,X2h,Xjy] [4,a7,a9,ab,473013920,b7,ba,ak,a8,aG,aH,bI,aD,aj,aI,ai,41461672,aA],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X7g,X2h,Xdl] [4,a7,a9,ab,356261660,242663632,508534716,ak,a8,aH,bI,aD,aj,aI,ai,5837613,70649737,5837613],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X14,X2a,Xb,X2l,X2h,Xpw] [4,a7,a9,ab,473013920,b7,ba,ak,a8,77834840,aH,bI,aD,aj,aI,ai,2544252,1945871],_c [Xef,X0,Xp,Xz,Xc,X1,X5,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X7g,Y9k] [4,a7,a9,ab,175064386,224345408,430153900,ak,a8,aC,aF,aF,289128736,aD,aj,ai,aA,bl],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X14,X2a,Xb,X2l,X96,Xj2] [4,a7,a9,ab,706518440,142825830,216654066,ak,a8,aH,216590062,bQ,aD,aj,aI,ai,175128390,aA],_c [Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6h,Xju,X5b] [20,aR,aS,aT,792790735,733933000,4385548600,2139742140,aU,1563217440,4295756840,-1152506025,aX,1273818400,aY,15166477,43209653,1645414690],_c [Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6h,Xkx,X5b] [20,aR,aS,aT,3449953215,2139742140,aU,870465355,633894350,929323090,2567370720,-1152506025,aX,344495310,aY,15166477,43209653,1645414690],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xjy] [4,a7,a9,ab,473013920,317954220,ba,ak,a8,aG,aH,41461672,bI,aD,aj,aI,ai,aA],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6h,Xit] [44,1897503080,518278552,460733328,1470333898,6720932500,3603318032,4309607016,4707432708,1110663356,3439078368,9251533616,-2535513255,62001016,2802400480,185109804,aM,93401808],_c [Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6h,Xic,X5b] [500,21562535000,5889529000,5235606000,84304395990,53493553500,12621174500,19385102960,12390586510,26689849490,60727495760,-28812650625,704557000,5155610510,2103520500,422371578,172838612,40703270720],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2k,X2,Xl,Xf,X14,X2a,Xb,X2l,Xpw] [4,a7,a9,ab,473013920,356871640,ba,ak,a8,77834840,aH,2544252,bI,aD,aj,aI,ai,1945871],_c [Xef,X0,Xp,Xz,X5,Xg,X6,X3,X8,Xk,Xm,Xf,X14,X2a,X2l,X6h,Xhy,X5b] [260,11212518200,3062555080,2722515120,21335809640,44633343530,27816647820,6563010740,3762187520,4854556540,22749104990,33375819360,-14982578325,366369640,1093830660,240373854,43209653,20958294440],_c [Xef,X0,Xp,Xz,X9,X5,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6w,Xju,X5b] [60,2587504200,706743480,628272720,1089221660,1291810380,14369963960,6419226420,1514540940,4689652320,12280611440,-3457518075,84546840,3821455200,252422460,60665908,114462482,5391238380],_c [Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xkx,X5b] [60,2587504200,706743480,628272720,10880686340,6419226420,1514540940,2990557990,1901683050,2787969270,7702112160,-3457518075,84546840,1033485930,252422460,60665908,114462482,5391238380],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2,Xf,X14,X2a,Xb,X2l,X6w,Xit] [20,aR,aS,aT,755897785,3532592200,1797079460,1958912280,2139742140,aU,1563217440,4364450180,-1152506025,aX,1273818400,aY,aZ,40863291],_c [Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xic,X5b] [380,16387526600,4476042040,3979060560,67957159470,40655100660,9592092620,17604804980,9754743010,19946388350,46490794040,-21897614475,535463320,4256161250,1598675580,422371578,114462482,34144509740],_c [Xef,X0,Xp,Xz,Xg,X6,X3,X1e,X2,Xm,Xf,X14,X2a,Xb,X2l,X6w,Xhy,X5b] [400,17250028000,4711623200,4188484800,72919450540,42794842800,10096939600,19555511660,12677887000,18586461800,51347414400,-23050120500,563645600,6889906200,1682816400,480747708,57231241,35941589200],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X1g,Xq,Xm,Xf,X14,X2a,X28,X2l] [4,a7,a9,ab,549218746,1988542708,74300544,181917598,ak,a8,8880500,81230260,118448338,1497396376,-276209465,aj,be,ai],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X1g,Xq,Xm,Xf,X14,X2a,X28,X1o,X3p] [4,a7,a9,ab,549218746,1988542708,74300544,181917598,ak,8880500,81230260,118448338,1497396376,-276209465,aj,be,a8,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1g,Xm,Xf,Xee,X16,X4t,X9c,X28,X3p] [4,a7,a9,ab,808874956,74300544,222532728,ak,a8,8880500,240293728,826332240,81230260,508603616,-276209465,aj,be,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xm,Xf,Xee,X16,X4t,X9c,X4v,X28,X3p] [12,aw,al,am,2604234868,436033632,454466184,aJ,ao,720881184,2461235720,bl,1543571848,-864150395,ap,8880500,aN,aq],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X4t,X9c,X4v,Xh2,X3p] [4,a7,a9,ab,102043740,22192200,ak,a8,bQ,aC,aO,615112612,ba,-438994359,aj,7783484,989642296,ai],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X4t,X9c,Xb,Xj1,X3p] [4,a7,a9,ab,133666718,1173527480,b7,aO,ak,a8,aG,aH,1223146816,aD,aj,aI,aA,ai]]
private theorem K0:FQ.YKv 17 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[_c [Xef,X0,Xp,Xz,Xc,X5,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X4t,X9c,X7g,X3p] [4,a7,a9,ab,49153014,556065272,ak,a8,bl,aC,aF,125911372,aF,289128736,aD,aj,aA,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X4t,X9c,Xb,X96,Xj2,X3p] [4,a7,a9,ab,706518440,142825830,216654066,ak,a8,aH,216590062,bQ,aD,aj,aI,175128390,aA,ai],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X4t,X9c,X4v,X6h,X3p] [300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,-16842889615,422734200,88940152,742231722,1262112300],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X4t,X9c,X6w,X3p] [4,a7,a9,ab,138209246,144448288,ak,a8,817265820,aC,aO,503864180,ba,55624216,aD,aj,aA,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X1g,Xm,Xf,Xee,X16,X69,X77,X28,X3p] [4,a7,a9,ab,808874956,74300544,222532728,ak,a8,8880500,240293728,826332240,81230260,508603616,276209465,aj,be,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,Xm,Xf,Xee,X16,X69,X77,X4v,X28,X3p] [12,aw,al,am,2604234868,436033632,454466184,aJ,ao,720881184,2461235720,bl,1543571848,864150395,ap,8880500,aN,aq],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X69,X77,X4v,Xh2,X3p] [4,a7,a9,ab,102043740,22192200,ak,a8,bQ,aC,aO,615112612,ba,438994359,aj,7783484,989642296,ai],_c [Xef,X0,Xp,Xz,X9,X5,Xd,Xg,X6,X3,X2k,X2,Xf,X69,X77,Xb,Xj1,X3p] [4,a7,a9,ab,133666718,1173527480,b7,aO,ak,a8,aG,aH,1223146816,230501205,aj,aI,aA,ai],_c [Xef,X0,Xp,Xz,Xc,X5,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X69,X77,X7g,X3p] [4,a7,a9,ab,49153014,556065272,ak,a8,bl,aC,aF,125911372,aF,289128736,230501205,aj,aA,ai],_c [Xef,X0,Xp,Xz,X5,Xd,Xg,X6,X3,X2,Xl,Xf,X69,X77,Xb,X96,Xj2,X3p] [4,a7,a9,ab,706518440,142825830,216654066,ak,a8,aH,216590062,bQ,230501205,aj,aI,175128390,aA,ai],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,X69,X77,X4v,X6h,X3p] [300,12937521000,3533717400,3141363600,6416227630,23931366660,32096132100,7572704700,58044435480,4340985600,11870845200,46133445900,29383684200,16842889615,422734200,88940152,742231722,1262112300],_c [Xef,X0,Xp,Xz,Xc,X1,X6,X3,X2k,X8,Xk,Xl,Xm,Xf,X69,X77,X6w,X3p] [4,a7,a9,ab,138209246,144448288,ak,a8,817265820,aC,aO,503864180,ba,55624216,230501205,aj,aA,ai],_c [Xef,X0,Xp,Xc,X6,Xe,X3,X8,X1g,Xl,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96] [6,bV,bx,1327224872,252178528,389744114,bm,bA,aM,359533792,548888423,bG,bB,bf,179506038,aV,2480220766,1257623222],_c [Xef,X0,Xp,Xc,X1,X6,Xe,X3,X8,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X7g] [6,bV,bx,1634220147,130825700,322229884,319692758,bm,bA,548888423,bG,bB,bf,819245254,aV,3040631614,1257623222,aZ],_c [Xef,X0,Xp,Xc,X1,X6,Xe,X3,X8,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X6h] [12,aw,al,3268440294,28146880,527707508,bI,ao,aP,1302093301,ap,am,aq,1171481468,1875860928,6665024528,1931485144,aM],_c [Xef,X0,Xp,Xc,X6,Xe,X3,X8,Xl,X87,X7c,Xy,X2l,Xi,Xo,Xrd,X96,X6w] [6,bV,bx,1531541327,205477624,436445018,bm,bA,102678820,665640683,bG,bB,bf,249557394,aV,3274136134,1024118702,aZ],_c [Xef,X0,Xp,Xc,X1,X6,X3,X1w,X87,X7c,Xy,X2l,Xi,Xds,X41,X7m,X28,Xsj] [4,a7,a9,872826032,200994956,ak,a8,1923660376,116752261,aj,ab,ai,cP,aO,1531877920,aG,aK,35522000],_c [Xeg,Xy,X1k,X1,Xd,X6,Xe,X4,Xa,X8,Xr,X1w,X37,X1o,Xh,Xh7,X2g,Xol] [1,11779058,10471212,287984295,261292620,106987106,1,25242349,5837613,be,25663433,130658311,43125070,201457043,62713324,1409114,156321745,4207041],_c [Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,Xh7,X2g,Xmo,X53] [12,al,am,bW,144657680,bZ,a_,ao,aL,aP,1528582080,aw,3462751004,576917468,ap,aQ,130658311,aq],_c [Xeg,Xy,X1,X6,Xe,X4,Xa,X17,X2,Xr,X37,X1o,Xh,X14,X5g,X2g,X18,X53] [12,al,320300100,bZ,a_,ao,aL,bW,aP,1352939660,aw,3462751004,bJ,aW,ap,aQ,am,aq],_c [Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,X6v,X1s,X53] [12,al,am,320300100,bZ,a_,ao,aL,bW,aP,1352939660,bJ,aW,ap,aQ,3462751004,-517500840,aq],_c [Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,X8o,X2n,X53] [12,al,am,320300100,bZ,a_,ao,aL,bW,aP,1352939660,bJ,aW,ap,aQ,-3290250724,a7,aq],_c [Xeg,Xy,X1k,X1,X6,Xe,X4,Xa,X17,X2,Xr,Xh,X14,X5g,X2g,Xdp,Xc2,X53] [12,al,am,320300100,bZ,a_,ao,aL,bW,aP,1352939660,bJ,aW,ap,aQ,2945250164,aw,aq],_c [Xeg,X1k,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,X1o,Xh,Xqf,Xtg,Xj,X53,X2g] [12,am,bW,144657680,bZ,a_,ao,aL,aP,1528582080,aw,3462751004,576917468,130658311,ap,al,aq,aQ],_c [Xeg,X0,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,X1v,Xmp,Xt6,Xht,VU6] [6,bV,376279944,514151966,203906973,380606014,261316628,bm,aM,bA,468965232,-159860414,526374887,925869102,bx,bB,bG,bf],_c [Xeg,X0,Xy,X5,X7,Xe,X4,Xa,X8,Xh,X1v,X7b,X18,X9q,Xm5,Xn3,Xo,Xyj] [12,aw,al,3287068756,398790076,1682635360,ao,aL,aP,bJ,1851738204,-369930733,am,ap,aq,3558496288,1875860928,3480006312]]
private theorem K2:FQ.YKv 17 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[_c [Xef,X0,Xp,X5,X7,Xe,X3,Xa,X8,Xre,Xl,X7c,Xy,X2l,Xds,Xo,Xh2,Y1N,X92] [3,bK,bC,1297270105,167626507,488587828,bD,aZ,aN,585200717,391926936,bH,bE,bF,468965235,468965232,585200717,585200717,1658989259],_c [Xeg,Xy,X1k,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,X1o,Xh,Xb3,Xh7,X9v,Xol] [20,aS,aT,2932327684,1985237772,bO,bo,b9,aU,aG,bq,bP,aR,2573259428,bj,181985179,aX,aQ,aY],_c [Xeg,Xy,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,X1o,Xh,X14,X5g,X9v,X18,X53] [20,aS,2932327684,1985237772,bO,bo,b9,aU,aG,bq,bP,aR,2573259428,bj,bt,aX,aQ,aT,aY],_c [Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X14,X5g,X9v,X6v,X1s,X53] [20,aS,aT,bj,1678061204,730971292,bO,bo,b9,aU,aG,bq,bP,bt,aX,aQ,2573259428,-862501400,aY],_c [Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X14,X5g,X9v,X8o,X2n,X53] [60,706743480,628272720,3762799440,5034183612,2192913876,4069047672,1407565956,5011660464,1514540940,bl,868197120,3126434880,799596057,84546840,7195482552,-6857276884,aR,252422460],_c [Xeg,Xy,X1k,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,Xh,X14,X5g,X9v,Xdp,Xc2,X53] [20,aS,aT,2932327684,1985237772,bO,bo,b9,aU,aG,bq,bP,bj,bt,aX,aQ,cQ,aR,aY],_c [Xeg,X1k,X1,X6,X4,Xa,X2,X2f,X37,X1o,Xh,Xjn,X46,Xbr,Xqf,Xtg,Xj,X53,X9v] [6,bB,1531254323,382244251,bm,aM,bA,aI,bV,361909466,804539042,259678391,519500788,168580707,66148274,bG,bx,bf,aI],_c [Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,Xtg,X69,X53] [4,a9,ab,1215820692,574507940,ak,a8,aK,aC,439476004,aK,a7,361343128,444745788,87139380,802838680,aj,177359217,ai],_c [Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,Xxz,X2l,X53] [4,a9,ab,1215820692,574507940,ak,a8,aK,aC,439476004,aK,a7,361343128,444745788,87139380,802838680,160449849,aj,ai],_c [Xeg,Xy,X1k,X1,Xd,X6,X4,X5y,X2,Xr,X2f,X37,Xh,X46,Xbr,X4r,X70,X5g,X53] [4,a9,ab,1215820692,574507940,ak,a8,aK,aC,439476004,aK,a7,361343128,444745788,87139380,802838680,160449849,aj,ai],_c [Xeg,X0,X1,X6,Xe,X4,Xa,X17,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xsh,Xv5,X8v,Xm5] [3,bK,80075025,bL,bM,bD,aZ,cB,aN,338234915,736312541,188139972,aW,bC,bE,aB,bH,aB,bF],_c [Xeg,X0,X1,X6,Xe,X4,Xa,X17,X2,Xr,X1o,Xh,Xv,Xj,Xdo,Xv5,X8v,Xsh,Xm5] [3,bK,80075025,bL,bM,bD,aZ,cB,aN,338234915,736312541,188139972,aW,bC,bE,bH,aB,aB,bF],_c [Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,Xsi,X7n,X18,Xth,X8v,Xv6] [3,bK,cB,36164420,bL,bM,bD,aZ,aN,382145520,736312541,144229367,aW,aB,bC,bE,bH,aB,bF],_c [Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,X1o,Xh,Xv,X7n,X18,Xth,X8v,Xsi,Xv6] [3,bK,cB,36164420,bL,bM,bD,aZ,aN,382145520,736312541,144229367,aW,bC,bE,bH,aB,aB,bF],_c [Xeg,X0,X9,X1,X6,Xe,X4,Xa,X2,Xr,Xh,Xv,X1v,X7n,X9b,Xht,X8v,VV4,Xqg] [3,bK,cB,36164420,bL,bM,bD,aZ,aN,382145520,144229367,aW,462934551,bC,bE,bH,aB,aB,bF],_c [Xeg,X0,X1k,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X1o,Xh,X7k,X29,X4t,Xj,Xqq,X53] [12,aw,am,3912355732,1153961168,398790076,1682635360,ao,aL,aP,aF,1706758084,bJ,1700758168,-1779248144,500070845,al,ap,aq],_c [Xeg,X0,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,X29,Xa5,X3p,Xv6] [20,aR,aS,aT,bj,1678061204,730971292,bO,bo,b9,aU,aG,bq,bP,cQ,cO,bt,aX,aY],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,X29,Xnh,Xj,Xdo,X5i,Xqg] [20,aR,bj,1678061204,730971292,bO,bo,b9,aU,aG,bq,bP,cQ,cO,bt,aS,aT,aX,aY],_c [Xeg,X0,Xy,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X1o,Xh,X29,X7b,X18,X9q,Xm5,Xwr] [12,aw,al,3912355732,2854719336,398790076,1682635360,ao,aL,aP,aF,5108274420,bJ,-3480006312,500070845,am,ap,aq,3401516336],_c [Xeg,X0,Xy,X9,X1,X6,X4,Xa,X8,X29,X1v,X7b,X18,X9q,Xm5,Xn3,Xi,Xo,VY1] [4,a7,a9,250853296,1003833636,ak,a8,aK,aC,a_,1662512580,-113748945,ab,aj,ai,b9,cP,aF,a_],_c [Xeg,X0,Xy,X9,X1,X6,X4,Xa,X8,X1o,X29,X7b,X18,X9q,Xm5,Xi,Xo,VVR,Xzo] [4,a7,a9,250853296,1003833636,ak,a8,aK,aC,8040908,-312643488,95070241,ab,aj,ai,cP,aF,aH,bN],_c [Xeg,X0,Xy,X9,X1,X6,Xe,X4,Xa,X17,X1o,X29,X7b,X18,X9q,Xm5,Xi,X2d,Xra] [20,aR,aS,bj,1678061204,bo,b9,aU,aG,3126434880,cQ,cO,bt,aT,aX,aY,311173668,bq,aQ],_c [Xeg,X0,Xy,X1,X6,Xe,X4,Xa,X8,X1o,Xh,X29,X7b,X18,X9q,Xm5,X1j,Xpd,Xo] [20,aR,aS,2932327684,bo,b9,aU,aG,bq,cQ,bj,cO,bt,aT,aX,aY,-943092812,cO,3126434880],_c [Xeg,X0,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X4g,Xj,X2l,Xbi,X53] [12,aw,am,423950492,1546428984,aJ,ao,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,-828628395,al,ap,aN,aq],_c [Xeg,X0,X1k,X5,X3i,X6,X4,X2,X49,Xu,X1v,X4g,Xj,X2l,Xb,Xhh,X53,Xs2,Xpb] [44,1897503080,460733328,3573967944,5293204180,4707432708,1110663356,3439078368,1315907776,4403484964,1526075644,-1251238395,518278552,62001016,2802400480,1345480852,185109804,6766255736,256854972],_c [Xeg,X0,X1k,X1,X6,X4,X2,Xh,X29,X1v,X4g,Xj,X2l,Xb,Xl8,Xhh,Xal,X53,Xbc] [4,a7,ab,1345120339,ak,a8,aH,1209667081,553197278,1723640624,aD,a9,aj,aI,247434575,189010443,aA,ai,828227474],_c [Xeg,X0,X1k,Xc,X3i,X6,X4,X2,X49,X29,X1v,X4g,Xj,X2l,Xb,X34,Xil,X53,Xi] [12,aw,am,1202926058,237416904,aJ,ao,aV,1419038044,3669440448,cT,-691503615,al,ap,bu,657832290,aM,aq,5554378422],_c [Xeg,X0,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X4g,Xj,X2l,Xb,Xff,Xfg,X53] [12,aw,am,1089437872,2034964080,aJ,ao,aV,6230996652,2590473028,6946328496,5382503084,-1041760395,al,ap,bu,1175347368,aL,aq],_c [Xeg,X0,Xy,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X70,Xjx,Xbi,X53] [12,aw,al,am,423950492,1546428984,aJ,ao,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,828628395,ap,aN,aq],_c [Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X29,Xu,X1v,X70,Xjx,Xb,Xl8,Xal,X53] [12,aw,al,am,155419792,2545819736,aJ,ao,aV,116032516,831364360,1656454948,cT,691503615,ap,bu,481107580,aM,aq],_c [Xeg,X0,Xy,X1k,Xc,X6,X4,X2,Xh,X49,X29,Xu,X2u,X1v,X70,Xjx,Xb,Xil,X53] [12,aw,al,am,545093768,aJ,ao,aV,1078247676,222139528,316161804,954574614,479740806,cT,691503615,ap,bu,aM,aq],_c [Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X70,Xjx,Xb,Xff,Xfg,X53] [12,aw,al,am,1089437872,2034964080,aJ,ao,aV,6230996652,2590473028,6946328496,5382503084,1041760395,ap,bu,1175347368,aL,aq]]
private theorem K1:FQ.YKv 18 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[_c [Xeg,X0,Xy,X1k,X9,X1,X6,X4,X5y,X2f,Xh,X49,X29,Xu,X1v,X5g,Xa6,Xbi,X53] [12,aw,al,am,423950492,1546428984,aJ,ao,26641500,480587456,2006227292,1433927116,4064884672,427304456,4245799084,ap,828628395,aN,aq],_c [Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X29,Xu,X1v,X5g,Xa6,Xb,Xl8,Xal,X53] [12,aw,al,am,155419792,2545819736,aJ,ao,aV,116032516,831364360,1656454948,cT,ap,691503615,bu,481107580,aM,aq],_c [Xeg,X0,Xy,X1k,Xc,X6,X4,X2,Xh,X49,X29,Xu,X2u,X1v,X5g,Xa6,Xb,Xil,X53] [12,aw,al,am,545093768,aJ,ao,aV,1078247676,222139528,316161804,954574614,479740806,cT,ap,691503615,bu,aM,aq],_c [Xeg,X0,Xy,X1k,X9,X5,X6,X4,X2,Xh,X49,X29,X1v,X5g,Xa6,Xb,Xff,Xfg,X53] [12,aw,al,am,1089437872,2034964080,aJ,ao,aV,6230996652,2590473028,6946328496,5382503084,ap,1041760395,bu,1175347368,aL,aq],_c [Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X8,Xk,X2f,X49,X29,Xu,X7r,X1s,X5i,Xy0] [42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-2418686186,-1811252940,59182788,176695722],_c [Xeg,Xy,X1k,X9,X1,X6,Xe,X4,Xa,X8,Xk,X2f,X49,X29,Xu,X8o,X2n,X5i,Xy0] [42,494720436,439790904,3473381378,3057651585,2104730649,2388727845,1060178658,245179746,607737984,6585527502,4383680250,839421770,-1865414940,186880593,-1814935206,603750980,59182788,176695722],_c [Xeg,Xy,X1k,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X29,Xu,Xdp,Xc2,X5i,Xy0] [6,bx,bB,376279944,556724765,645742618,193679152,300675807,341246835,bm,aM,bA,aH,-506322640,bt,86776178,bV,bG,bf]]
private theorem K6:FQ.YKv 18 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[_c [Xeg,Xy,X1k,X1,X5,X6,Xe,X4,Xa,X2,X2f,Y3I,Y6G,X37,X1o,Xh,Xb3,Xh7,X9v,X53] [60,706743480,628272720,8796983052,5376915236,1407565956,5011660464,1514540940,bl,868197120,2547636800,4647845752,4647845752,2587504200,7719778284,3762799440,545955537,84546840,7195482552,252422460],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,Xj,Xdo,Xv5,X9m,Y2O,Xm5] [10,c9,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,855379014,cx,117790580,cy,cH,aB,aB,cN],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,X7n,X18,Xth,X9m,Y2P,Xv6] [10,c9,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,855379014,cx,117790580,cy,cH,aB,aB,cN],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,X7n,X9b,Xht,X9m,V_d,Xqg] [10,c9,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,855379014,cx,117790580,cy,cH,aB,aB,cN],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,Xv,X1v,X7n,X9b,Xht,X9m,VZY,Xqg] [10,c9,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,cx,343868078,117790580,cy,cH,aB,aB,cN],_c [Xeg,X0,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X1o,Xv,V_d,X7n,X9b,Xht,X9m,Xqg] [10,c9,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,855379014,cx,aB,117790580,cy,cH,aB,cN],_c [Xeg,X0,X9,X1,X3i,X6,Xe,X4,Xa,X8,X2f,X30,X1o,Xh,Xv,Xpe,Xpf,Xht,X9m,VU6] [1,43125070,23670795,92021960,71253420,33767309,73219798,25242349,5837613,be,17747660,51539382,23690643,39042529,32690651,11779058,10471212,1409114,22250270,4207041],_c [Xeg,X9,X1,X6,Xe,X4,Xa,X2,Xr,X37,Xh,Xv,Xmq,Xot,X6v,Xvz,Xpg,X8v,VV4,Xc4] [3,cB,36164420,bL,bM,bD,aZ,aN,382145520,bK,144229367,aW,bC,bE,85140987,bF,bH,287129747,195136691,12682026],_c [Xeg,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,Xot,X6v,Xvz,Xpg,X4j,Xik,Xc4,X1s] [6,376279944,463423862,153178869,380606014,261316628,bm,aM,bA,468965232,-159860414,526374887,bB,170281974,bf,bG,bx,113311764,25364052,-258750420],_c [Xeg,X9,X1,Xg,X6,Xe,X4,Xa,X8,X30,Xv,X3o,Xot,Xvz,Xpg,X4j,Xik,Xc4,X8o,X2n] [6,376279944,463423862,153178869,380606014,261316628,bm,aM,bA,468965232,-159860414,526374887,bB,bf,bG,bx,113311764,25364052,-84031834,86250140],_c [Xeg,X9,X1,X6,Xe,X4,Xa,X8,X30,X37,Xh,Xv,X3o,Xot,Xy1,VZZ,Xc4,X4j,X8v,Xc2] [3,114695313,191844826,bL,bM,bD,aZ,aN,234482616,44234223,73444659,aW,226465114,bE,bF,bH,bf,bC,44095662,85140987]]
private theorem K4:FQ.YKv 19 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[_c [Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xj,Xpe,Xpf,X6v,Xy1,VWB,X9m,VV0] [10,cg,ch,ci,cj,cq,bN,cs,cF,cv,cw,c9,cx,49105167,68685413,cy,1286629714,cN,cH,257538353,42273420],_c [Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xpe,Xpf,Y2p,X6v,Xy1,VWB,X9m,Xv7] [7,438993268,528395221,177271685,415796028,183858095,565051654,176696443,40863291,101289664,364750736,301875490,333860693,82453406,53784711,19513773,979209067,29449287,9863798,195136691,49105167],_c [Xeg,X9,X1,X5,X3i,X6,Xe,X4,Xa,X8,X2f,X37,Xv,Xpe,Xpf,X6v,VX7,Xpg,Xv7,Y3H,X9m] [1,62713324,69888799,17862883,53803200,28130853,78856254,25242349,5837613,be,52107248,43125070,43963563,11779058,10471212,134290777,4207041,1409114,11678551,3264469,26477612],_c [Xeg,X9,X1,X3i,X6,Xe,X4,Xa,X8,X2f,X1w,X30,X37,Xv,Xpe,Xpf,X6v,VX7,Xpg,Xv7,X9m] [13,815273212,908554387,769535987,406231862,984600529,328150537,75888969,188109376,607299837,121592319,44345421,560625910,612057092,153127754,136125756,1745780101,54691533,18318482,109383066,344208956]]
private theorem K7:FQ.YKv 20 Ch=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem KeX:MixRules62 .aux 128 ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.hv.1
  have u3:=h.q.hr
  have u4:=h.q.hv.2
  have u5:=h.limit
  have u8:=h.pay.pole.1
  have v1:=h.q.hi
  have v4:=h.q.he.1
  have v5:=h.q.he.2
  have v8:=h.pay.pos
  have y2:=hz.hw
  have y4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,y7,y8⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·rcases uqn (mix) j (by decide) with ⟨s,u7,v0,y5⟩|⟨s,u7,v0,y5,w0⟩;exact FQ.f16 K3 0 ζ m v1 h.bi h.so h.cz v8 u8 un ue ezr erz j l y7 y8 y5;exact FQ.f16 K3 1 ζ m v1 h.bi h.so v8 u8 un ue ezr erz j l y7 y8 y5 w0
  ·rcases h.fix with s|⟨s,u7,v0⟩;rcases uhz (mix) j (by decide) with ⟨u0,t⟩|⟨u0,t,v7⟩;rcases h.ucJ with ⟨u2,o⟩|⟨u2,o⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩;exact FQ.f1 Yd 0 s u2;exact q0 K0 0 ζ m n y u1 u4 h.bi h.cz u5 ut rb ez ezr j l s t o;rcases h.ucM with x|x|x|x|⟨x,v9⟩|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;exact q0 K0 1 ζ m n y u1 h.bi h.cz u8 un ezr erz y2 j l t y1 v2 x;exact q0 K0 2 ζ m n y v4 u1 u3 h.bi h.cz u5 ut ez erz j l s t x;exact q0 K0 3 ζ m n y u1 u4 h.bi h.cz u5 u8 un ezr erz y2 j l t v9;exact q0 K0 4 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t y1 x;exact q0 K0 5 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ezr erz j l s t x;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t x;rcases h.zero66 with x|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;rcases h.ucM with d|d|d|d|⟨d,v3⟩|d|d|d;exact FQ.f1 Yd 0 s d;exact FQ.f3 Y14 0 o d;exact q0 K0 7 ζ m n y v1 u3 h.bi h.cz u8 un ezr erz j l t v2 x d;exact q0 K0 8 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact q0 K0 9 ζ m n y u1 u4 u3 h.bi h.cz u5 ut erz j l s t x v3;exact q0 K0 10 ζ m n y u1 u4 u3 h.bi h.cz ut erz j l s t v2 x d;exact q0 K0 11 ζ m n y u1 u4 u3 h.bi h.cz u5 ut erz j l s t x d;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact q0 K0 12 ζ m n y v5 v1 u1 h.bi h.cz u8 un ezr erz j l t v2 x;exact q0 K0 13 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l s t y1 v2;rcases h.noGPay with x|⟨x,v9⟩|x;exact FQ.f8 Y17 0 v4 u1 u4 h.b0 h.so az y2 j x;exact FQ.f1 Yd 0 s x;rcases h.ufO u2 o with ⟨d,alignedPay⟩|⟨⟨d,v3⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with u6|u6;exact q0 K0 14 ζ m n y v4 u1 u3 h.bi h.cz ut erz j l s t v2 d u6;exact q0 K0 2 ζ m n y v4 u1 u3 h.bi h.cz u5 ut ez erz j l s t u6;rcases alignedPay with u6|⟨u6,y6⟩;exact q0 K0 15 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 v3 u6;exact q0 K0 16 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t y6;exact q0 K0 17 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t v2 d;rcases alignedPay with u6|u6;exact q0 K0 18 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 d u6;exact q0 K0 19 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t u6;rcases alignedPay with u6|u6;exact q0 K0 20 ζ m n y u1 u3 h.bi h.cz u8 un ezr erz j l t v2 d u6;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t u6;rcases h.ufO u2 o with ⟨x,alignedPay⟩|⟨⟨x,v9⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with d|d;exact q0 K0 21 ζ m n y v4 u1 u3 h.bi h.cz ut erz j l s t v2 x d;exact q0 K0 8 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;rcases alignedPay with d|⟨d,v3⟩;exact q0 K0 22 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 v9 d;exact q0 K0 16 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t v3;exact q0 K0 23 ζ m n y v4 u1 u4 u3 h.bi h.cz ut erz j l s t v2 x;rcases alignedPay with d|d;exact q0 K0 24 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 x d;exact q0 K0 19 ζ m n y u1 u4 u3 h.bi h.cz u5 ut ez erz j l s t d;rcases alignedPay with d|d;exact q0 K0 25 ζ m n y u3 h.bi h.cz re ut ezr erz j l s t v2 x d;exact q0 K0 6 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l s t d;exact FQ.f16 K3 2 ζ m n y u1 u4 u3 h.bi ut rb ez erz j l s t v7;rcases h.cash67 with u0|⟨u0,t⟩;exact FQ.f1 Yd 1 s u0;rcases uhz (mix) j (by decide) with ⟨u2,o⟩|⟨u2,o,y1⟩;exact q0 K0 26 ζ m n y v4 u1 u4 u3 h.bi h.cz y4 av ezr erz j l t o;exact q0 K0 27 ζ m n y v4 u1 u4 u3 h.bi y4 av ezr erz j l t o y1
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 1 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K0 28 ζ m n y u1 u4 u3 h.bi h.cz y4 ezr erz az y2 j l t o
   ·rcases h.ucJ with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=ugc (mix) j (by decide)
      exact q0 K0 29 ζ m n y u1 u4 u3 h.bi h.cz ezr erz az y2 j l s o v9
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K0 30 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s t o
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K0 31 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l u0 u9 o
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K2 0 ζ m n y v5 u1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K2 1 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l u0 v7 u9 o
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K2 2 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s u9 o
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     exact q0 K2 3 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 2 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 4 ζ m n y u1 u4 u3 h.bi h.cz y4 ezr erz az y2 j l t o
   ·rcases h.ucJ with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=ugT (mix) j (by decide)
      exact q0 K2 5 ζ m n y u1 u4 u3 h.bi h.cz ezr erz az y2 j l s o v9
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 6 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s t o
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 7 ζ m n y v4 u1 u4 u3 h.bi h.cz u5 ut erz j l u0 u9 o
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 8 ζ m n y v5 u1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 9 ζ m n y u1 u4 u3 h.bi h.cz ut ez erz j l u0 v7 u9 o
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 10 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr j l s u9 o
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     exact q0 K2 11 ζ m n y v5 v1 h.bi h.cz u5 u8 un ez ezr erz j l u9 o
  ·rcases uqo (mix) j (by decide) with ⟨s,u7,v0⟩|⟨s,u7,v0⟩|⟨s,u7⟩
   ·rcases h.vCases with u0|⟨u0,t,v7,u9,w2,y9⟩
    ·obtain u2|u2:=h.byR74 15;exact FQ.f6 Yq 0 u1 ez kwz j u2;rcases h.uCases with x|⟨x,v9,w1,w3,w4⟩;rcases h.ucJ with ⟨d,v3⟩|⟨d,v3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩;obtain u6|u6:=h.byT74 0;exact FQ.f2 K5 0 x d u6;obtain v6|v6:=step53 w 0;exact FQ.f16 K3 3 ζ m n v1 h.q.hK h.bi h.cz v8 l s u7 v0 u0 u2 x u6 v6;exact FQ.f16 K3 4 ζ m n v5 u1 h.b0 h.so h.cz v8 ez j l u7 v0 x u6 v6;obtain u6|u6:=ubS (ubj a) (by decide) 0;obtain v6|v6:=step53 w 0;exact FQ.f16 K3 5 ζ m n v1 h.q.hK h.bi h.cz v8 u8 l s u7 v0 u0 u2 x v6;exact j0 K1 0 ζ m n u1 h.b0 h.so h.cz v8 u8 ay ez l u7 v0 u2 x v3 u6 v6;obtain v6|v6:=step53 w 0;exact FQ.f16 K3 5 ζ m n v1 h.q.hK h.bi h.cz v8 u8 l s u7 v0 u0 u2 x v6;exact FQ.f16 K3 6 ζ m n v5 u1 h.b0 h.so h.cz v8 u8 ez j l u7 v0 x v6;exact q0 K2 12 ζ m n v5 h.bi h.so h.cz u8 y4 ez j l u7 v0 u0 x v3 y0;exact q0 K2 13 ζ m n v5 v1 h.bi h.so h.cz u8 j l u7 v0 u0 x v3 y0 y3;exact q0 K2 12 ζ m n v5 h.bi h.so h.cz u8 y4 ez j l u7 v0 u0 x v3 y0;exact q0 K2 14 ζ m n v5 v1 h.bi h.so h.cz u8 j l u7 v0 u0 x v3 y0 y3;exact q0 K2 15 ζ m n v5 h.bi h.so h.cz u8 ez j l u7 v0 u0 x v3 y0 y3;rcases h.fix with d|⟨d,v3,y0⟩;exact FQ.f1 Yd 1 v9 d;rcases h.cash67 with u6|⟨u6,y6⟩;exact FQ.f1 Yd 1 v9 u6;obtain v6|v6:=step53 T 10;exact q0 K2 16 ζ m n v5 v1 h.bi h.cz uk j l u7 v0 u0 u2 x w1 y6 v6;exact FQ.f16 K3 7 ζ m n v5 v1 h.bi h.cz v8 um uk j l u7 v0 u0 u2 v6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
     rcases h.neg hz with u2|⟨u2,o⟩;exact FQ.f16 K3 8 ζ m n v1 h.bi h.cz v8 u8 j l u7 v0 u0 u9 y9 ve u2;exact FQ.f16 K3 9 ζ m n v1 h.bi h.cz v8 u8 kz j l u7 v0 u0 y9 ve o
   ·exact FQ.f16 K3 10 ζ m n y v1 h.bi v8 ut uv uk ez kz kwz j l u7 v0
   ·exact FQ.f16 K3 11 ζ m n y v1 h.bi h.cz v8 ut uv uk ez kz kwz l s u7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.pay.pos
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  have v0:=h.q.hv.2
  have v1:=h.q.he.1
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,dk,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,s⟩|⟨j,s⟩|⟨j,s,u4⟩|⟨j,s,u4⟩|⟨j,s⟩
  ·rcases hf with l|l;rcases ulh (ucN mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;exact q0 K2 17 ζ x y t v0 h.bi h.so h.cz d u7 uv uk cm hg ie s l u1;exact q0 K2 18 ζ x y v1 t h.bi h.so h.cz d ut uv cm hg ie s l m u2;rcases ulh (ucN mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;exact j0 K1 1 ζ x y t u8 h.q.ha h.bi h.so h.cz d u7 av cm hg ie j s l u1;exact FQ.f19 K4 0 ζ x y t u8 h.bi h.so h.cz d ut av yn ya cm hg ie j s l u2
  ·rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=uet (ucN mix hp) j (by decide)
     exact q0 K2 19 ζ x t h.bi h.so h.cz d um ut uv cm hg ie j s l m u9
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact q0 K2 20 ζ x y t h.bi h.so h.cz d um ut uv ie j s l m o u0
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact q0 K2 21 ζ x y t h.bi h.so h.cz d um ut uv ie j s l n o u0
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact q0 K2 22 ζ x y t h.bi h.so h.cz d um ut uv ie j s l n o u0
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=uet (ucN mix hp) j (by decide)
     exact j0 K1 2 ζ x t u8 h.q.ha h.bi h.so h.cz d u7 av cm hg ie j s l m u9
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact j0 K1 3 ζ x y v1 t u8 h.q.ha h.bi h.so h.cz d u7 av j s l m o u0
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact j0 K1 4 ζ x y v1 t u8 h.q.ha h.bi h.so h.cz d u7 av j s l n o u0
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      exact j0 K1 5 ζ x y t u8 h.q.ha h.bi h.so h.cz d u7 av ie j s l n o u0
  ·rcases id hp with l|⟨l,u3⟩|l;exact FQ.f3 Y14 1 j l;rcases umh (ucN mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;rcases hf with n|n;exact q0 K2 23 ζ y v1 t h.bi h.so h.cz d ut uv cm hg ie j u4 u3 u2 n;exact j0 K1 6 ζ y t h.bi h.cz d ut av cm hg ie ef gr dk j u4 u3 u2 n;exact FQ.f3 Y14 2 l m;rcases umh (ucN mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;exact FQ.f3 Y14 3 l m;exact j0 K1 7 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr dk hw u4 l u1
  ·obtain ⟨l,u3⟩:=uqh (ucN mix hp) j (by decide)
   exact j0 K1 8 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr dk hw j u4 u3
  ·obtain ⟨l,u3⟩:=uqi (ucN mix hp) j (by decide)
   exact j0 K1 9 ζ x y t v0 h.bi h.cz v2 ut uv av cm ie gr dk hw j s u3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hc
  have u1:=h.pay.pole.1
  have u5:=h.q.ha
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨R,dj,cZ,cW,di,dp,cU⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize cU g0x0
   simp only[ubq,auxSpec] at cU
   specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,dA,dB⟩:=uq7 nu lmu xmu nuq dj cZ cW di
   have dj:=nu
   have cZ:=lmu
   have cW:=xmu
   have di:=nuq
   rcases u1e eqn cU dA dB (by decide) with ⟨⟨wax0,wax1⟩,cU⟩|⟨⟨wax0,wax1,wax2,wax3⟩,cU⟩|⟨⟨wax0,wax1,wax2,wax3⟩,cU⟩|⟨⟨wax0,wax1,wax2⟩,cU⟩
   ·obtain n|n:=dj
    ·rcases nu with l|l
     ·obtain ⟨j,u3⟩:=cU
      exact FQ.f19 K4 1 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk hL hX wax1 n j u3
     ·obtain ⟨j,u3⟩:=cU
      exact j0 K1 10 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax0 wax1 l u3
    ·rcases uca di with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=cU
       exact j0 K1 11 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax1 n m o
      ·obtain ⟨m,o⟩:=cU
       exact j0 K1 11 ζ u0 s h.bi h.so h.cz x um ut uv hg ie hk hL hX wax1 n m o
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=cU
       exact FQ.f2 K5 1 hg u4 m
      ·obtain ⟨m,o⟩:=cU
       exact FQ.f2 K5 1 hg u4 m
   ·obtain n|n:=dj
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=cU
      exact FQ.f19 K4 2 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax1 wax2 wax3 n j u9
     ·obtain ⟨j,u3,u6,u9⟩:=cU
      exact j0 K1 12 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax0 wax1 wax2 wax3 l u9
    ·rcases uca di with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact j0 K1 13 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax1 wax2 wax3 n m u2
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact j0 K1 13 ζ u0 d s h.bi h.so h.cz x ut uv hg ie hk wax1 wax2 wax3 n m u2
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f2 K5 2 hg u4 m
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f2 K5 2 hg u4 m
   ·obtain n|n:=dj
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=cU
      exact FQ.f19 K4 3 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax1 wax2 wax3 n j u9
     ·rcases uca di with j|⟨j,u3⟩
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f19 K4 4 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hk g0x0 wax1 wax2 wax3 n j u2
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f2 K5 3 hg u3 m
    ·rcases uca di with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f19 K4 5 ζ u0 d s u8 u5 h.bi h.so h.cz x u1 av hg hk wax0 wax1 wax2 wax3 j u2
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact j0 K1 14 ζ u0 d s h.bi h.so h.cz x ut uv ie hk g0x0 wax1 wax2 wax3 n l u2
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f2 K5 3 hg u4 m
      ·obtain ⟨m,o,u7,u2⟩:=cU
       exact FQ.f2 K5 3 hg u4 m
   ·obtain n|n:=dj
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=cU
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk cZ cW wax2 n u6
     ·obtain ⟨j,u3,u6⟩:=cU
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk cZ cW wax2 n u6
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=cU
      exact FQ.f19 K4 6 ζ u0 d s u5 h.bi h.so h.cz x u1 av ur hg ie hk lmu xmu wax2 l u6
     ·obtain ⟨j,u3,u6⟩:=cU
      exact q0 K2 24 ζ u0 d s h.q.hr h.bi h.so h.cz x u1 ur hk rv g0x0 wax0 wax1 wax2 u6
  ·have y2:=dp (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain n|n:=dj;rcases nu with l|l;exact FQ.f20 K7 0 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk hL cZ cW g0x0 y2 y n l;exact FQ.f20 K7 1 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk cZ cW xmu g0x0 y2 y n l;rcases uca di with l|⟨l,u4⟩;rcases nu with j|j;exact FQ.f20 K7 2 ζ d s u8 u5 h.bi h.so h.cz x u1 av cm hk lmu xmu g0x0 y2 y n l j;exact FQ.f19 K4 7 ζ d s h.bi h.so h.cz x ut uv cm ie hk cZ cW g0x0 y2 y n l j;rcases nu with j|j;exact FQ.f20 K7 3 ζ d s u5 h.bi h.so h.cz x u1 av uk ur cm hk lmu xmu g0x0 y2 y n j;rcases h.bucket hg with m|⟨m,o⟩|⟨m,o⟩|⟨m,o⟩;exact FQ.f1 Yd 2 g0x0 m;exact FQ.f19 K4 8 ζ d s h.q.hr h.bi h.so h.cz x u1 ur hk rv cW g0x0 y2 y l u4 j o;exact FQ.f19 K4 9 ζ d s h.q.hr h.bi h.so h.cz x u1 ur hk rv cW y2 y l u4 j m o;exact FQ.f19 K4 10 ζ d s h.bi h.so h.cz x u1 ur cm ie hk rv xmu y2 y n l j o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u3:=h.q.hv.1
  have u4:=h.q.hi
  have u5:=h.pay.pos
  have u6:=high.w2
  have u7:=h.pay.pole.1
  have v1:=h.q.ha
  have v6:=h.q.he.2
  have y3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,ubq,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y17 3 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y17 4 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·obtain ⟨j,l,x⟩:=uqj (extra) wax0 (by decide)
    exact j0 K1 15 ζ o d u3 v1 h.b0 h.so h.cz u5 u7 av hg ie hw m wax0 wax1 wax2 x
   ·obtain ⟨j,l⟩:=uqk (extra) wax0 (by decide)
    exact j0 K1 16 ζ o u0 d u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av hg m wax0 wax1 l
   ·obtain ⟨j,l,x,n⟩:=uql (extra) wax0 (by decide)
    exact j0 K1 17 ζ o u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av hg m wax0 wax1 wax2 wax3 n
   ·obtain ⟨j,l,x⟩:=uqm (extra) wax0 (by decide)
    obtain s|s:=step53 r 89;exact j0 K1 18 ζ o u0 u3 v1 h.b0 h.so h.cz u5 u7 av hg ie m wax0 wax1 wax2 x s;rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;rcases h.uCases with u9|⟨u9,y0,y1,y4,y5⟩;obtain v4|v4:=step53 a 0;exact j0 K1 19 ζ o u0 u1 u4 h.bi h.cz u5 u7 m g0x0 wax0 wax1 wax2 x s u2 u9 v4;obtain v5|v5:=step53 k 83;exact q0 K2 25 ζ o u0 u3 h.b0 h.so h.cz u5 u7 ie g0x0 wax0 wax1 wax2 x s u9 v5;exact j0 K1 20 ζ o u0 u1 u4 h.bi h.cz u5 u7 hg m wax0 wax1 wax2 x u2 u9 v4 v5;exact j0 K1 21 ζ o u0 u1 u4 h.bi h.so h.cz u5 um hg m wax0 wax1 wax2 x u2 y0 y1;exact j0 K1 22 ζ o u0 u4 h.bi h.so h.cz u5 u7 hg ie m wax0 wax1 wax2 x u2 u8 v7
   ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
    ·rcases h.cash67 with s|⟨s,t⟩
     ·exact FQ.f1 Yd 1 j s
     ·obtain ⟨u2,u8,v3,_⟩:=uiO (extra) wax0 (by decide)
      exact j0 K1 23 ζ o d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax0 wax1 wax2 t v3
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     obtain u2|u2:=h.byR74 42;obtain u9|u9:=step53 p 373;exact FQ.f9 Yr 0 v6 u3 h.q.hv.2 m g0x0 wax0 l n u2 u9;exact j0 K1 24 ζ o d u3 v1 h.bi h.cz ut lm u6 g0x0 wax0 wax1 wax2 j x v0 u2 u9;exact j0 K1 25 ζ o d u4 h.bi h.cz ut ie m g0x0 wax0 wax1 wax2 j l x n v0 u2
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;exact j0 K1 26 ζ o d v6 v1 h.bi h.cz ut lm m g0x0 wax0 wax1 wax2 j l n v0 u2;exact FQ.f6 Yq 1 v6 u4 u6 x u2 u8
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     exact j0 K1 27 ζ o d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j l n v0
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     exact j0 K1 27 ζ o d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j l n v0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=ued (extra) wax0 (by decide)
       exact j0 K1 28 ζ o u0 d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax0 y7 t u8
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K1 29 ζ o u0 d u1 u3 h.bi h.cz ut ie m u6 g0x0 wax0 y7 j l n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K1 30 ζ o u0 d v6 h.bi h.cz ut ie lm m u6 high.w5 g0x0 wax0 y7 j n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K1 31 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 y7 j l n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K1 31 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax0 y7 j l n t
    ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=ued (extra) wax0 (by decide)
       exact j0 K6 0 ζ o u0 d u1 u4 h.bi h.cz y3 av ie lm m u6 g0x0 wax1 ge8 t u8
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K6 1 ζ o u0 d u1 u3 h.bi h.cz ut ie m u6 g0x0 wax1 ge8 j l n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K6 2 ζ o u0 d v6 h.bi h.cz ut ie lm m u6 high.w5 g0x0 wax1 ge8 j n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K6 3 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax1 ge8 j l n t
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      exact j0 K6 3 ζ o u0 d u1 u3 h.bi h.cz ut ie lm m g0x0 wax1 ge8 j l n t
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact j0 K6 4 ζ u0 d u1 u4 h.bi h.so h.cz u5 u7 un av lm m u6 g0x0 g0x1 y y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact j0 K6 5 ζ u0 d u1 u4 h.bi h.so h.cz u5 u7 un av lm m u6 g0x0 g0x1 y y2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   exact j0 K6 6 ζ u0 d u1 u4 u3 v1 h.bi h.so h.cz u5 u7 av m u6 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPay69PriceProofG12863N2
