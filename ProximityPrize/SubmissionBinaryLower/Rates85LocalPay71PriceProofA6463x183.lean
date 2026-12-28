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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->r0
private def a8:Int:=15715816674
private def a7:Int:=547032887
private def a9:Int:=2587171002
private def ab:Int:=5488025688
private def ai:Int:=3658683778
private def ak:Int:=9604044918
private def al:Int:=1756645274
private def am:Int:=7777324064
private def ao:Int:=1296220674
private def aq:Int:=6841990612
private def aj:Int:=914670944
private def aA:Int:=19208089836
private def ap:Int:=973883504
private def aB:Int:=10976051376
private def aC:Int:=17434455114
private def aD:Int:=7317367556
private def aF:Int:=1829341888
private def aw:Int:=738121671
private def aG:Int:=5174342004
private def aH:Int:=1476243342
private def aK:Int:=15861094074
private def aL:Int:=-9624370559
private def aJ:Int:=5470328870
private def aI:Int:=908615435
private def aP:Int:=12907688052
private def aM:Int:=3191642716
private def aN:Int:=2725846305
private def aQ:Int:=69737820456
private def aO:Int:=6383285432
private def aS:Int:=14242812398
private def aT:Int:=90000000300
private def aY:Int:=60000000200
private def aR:Int:=2952486684
private def ba:Int:=34868910228
private def aU:Int:=3723947181
private def aV:Int:=5074406391
private def aW:Int:=1056928578
private def aX:Int:=4057632696
private def bo:Int:=-14555073475
private def bq:Int:=111722189348
private def bf:Int:=27930547337
private def aZ:Int:=7116269362
private def a_:Int:=2482631454
private def b7:Int:=3382937594
private def be:Int:=1595821358
private def bt:Int:=16555624904
private def bu:Int:=11999869978
private def bx:Int:=30023733191
private def bj:Int:=1094065774
private def bl:Int:=4312882466
private def bm:Int:=5530546279
private def bE:Int:=66889342932
private def bF:Int:=23331972192
private def b9:Int:=704619052
private def bA:Int:=2744012844
private def bB:Int:=1293585501
private def bC:Int:=1829341889
private def bL:Int:=11148223822
private def bM:Int:=23008567025
private def bN:Int:=79999994000
private def bO:Int:=18172306701
private def bP:Int:=10674404043
private def bQ:Int:=54516920103
private def bG:Int:=5269935822
private def bH:Int:=3282197322
private def bI:Int:=2921650512
private def bJ:Int:=3888662022
private def bK:Int:=1641098661
private def cs:Int:=360000001200
private def bW:Int:=68313580654
private def bZ:Int:=47147450022
private def c9:Int:=60047466382
private def bD:Int:=457335472
private def bV:Int:=5574111911
private def cv:Int:=63422091660
private def cw:Int:=28485624796
private def cx:Int:=21881315480
private def cy:Int:=15467218237
private def cB:Int:=36344613402
private def cU:Int:=120000000400
private def cF:Int:=42697616172
private def cH:Int:=14895788724
private def cN:Int:=20297625564
private def cO:Int:=36344617400
private def cg:Int:=7381216710
private def ch:Int:=2953406022
private def ci:Int:=1817230870
private def dJ:Int:=1200000004000
private def dK:Int:=-244849562380
private def cW:Int:=49377598124
private def cZ:Int:=78579083370
private def di:Int:=38886620320
private def dj:Int:=14232538724
private def cP:Int:=2374622203
private def cQ:Int:=5470323552
private def dL:Int:=180000000600
private def cT:Int:=4227714312
private def dM:Int:=142325387240
private def dN:Int:=68313581694
private def dP:Int:=15855522915
private def dQ:Int:=40703301264
private def dk:Int:=1476703011
private def dU:Int:=77446128312
private def dp:Int:=8860218066
private def dV:Int:=27496282644
private def dA:Int:=8783226370
private def dB:Int:=4869417520
private def dC:Int:=6481103370
private def dW:Int:=14767030110
private def dD:Int:=4965262908
private def dF:Int:=8625764932
private def dH:Int:=6765875188
private def dI:Int:=1409238104
private def dY:Int:=21348808086
private def dZ:Int:=10148812782
private def e5:Int:=12938647398
private def e6:Int:=49652629080
private def e7:Int:=67658751880
private def e8:Int:=86257649320
private def e9:Int:=14092381040
private def ee:Int:=-7876850056
private def eC:Int:=129666911112
private def eD:Int:=121012014100
private def eF:Int:=176555627304
private def eH:Int:=-12242478119
private def eJ:Int:=109033828212
private def eK:Int:=-24484956238
private def fu:Int:=-145550734750
private def fv:Int:=-115492446708
private def eg:Int:=4802022459
private def eh:Int:=3888662032
private def ei:Int:=9840872668
private def el:Int:=3558134681
private def eo:Int:=2705088464
private def ep:Int:=7447894362
private def es:Int:=2113857156
private def eL:Int:=20106476808
private def eM:Int:=13805140215
private def eN:Int:=94294900044
private def eQ:Int:=10539871644
private def eR:Int:=46663944384
private def eT:Int:=95166564444
private def eU:Int:=28944028828
private def eV:Int:=11646510533
private def eW:Int:=30934436474
private def fz:Int:=174344551140
private def fN:Int:=142428123980
private def g6:Int:=188589800088
private def g7:Int:=124765682064
private def g8:Int:=300000001000
private def ew:Int:=878322637
private def eA:Int:=486941752
private def eB:Int:=648110337
private def fb:Int:=5843301024
private def fh:Int:=7777324044
private def fi:Int:=8277812452
private def fk:Int:=5854062997
private def fo:Int:=9086154350
private def fs:Int:=5451692610
private def g9:Int:=19809077317
private def gb:Int:=93110669068
private def gh:Int:=66889341332
private def gi:Int:=77731971726
private def gl:Int:=96040449180
private def gm:Int:=25871710020
private def go:Int:=36586837780
private def gp:Int:=54880256880
private def gq:Int:=12881849458
private def gx:Int:=16722335733
private def gy:Int:=34156790847
private def gz:Int:=20351650632
private def gD:Int:=31722188148
private def gN:Int:=23573725011
private def gT:Int:=11665986096
private def gV:Int:=20781530408
private def hx:Int:=21079743288
private def hB:Int:=11686602048
private def hC:Int:=82103887344
private def hE:Int:=93327888768
private def hI:Int:=15554648088
private def hJ:Int:=66939046464
private def hN:Int:=25877294796
private def i7:Int:=-146909737428
private def i8:Int:=-134667259309
private def hO:Int:=46401654711
private def hP:Int:=35581346810
private def hQ:Int:=12413157270
private def ft:Int:=246040557
private def i9:Int:=164977695864
private def ij:Int:=-57746223354
private def il:Int:=373718022688
private def im:Int:=109033840206
private def io:Int:=-73454868714
private def ip:Int:=249531364128
private def iu:Int:=218067656424
private def iy:Int:=720000002400
private def iz:Int:=199895351722
private def iQ:Int:=660000002200
private def iR:Int:=201478620734
private def hR:Int:=6589425778
private def hS:Int:=9146709440
private def hT:Int:=9841622280
private def hU:Int:=2214365013
private def hV:Int:=2744012833
private def hW:Int:=7857908337
private def hY:Int:=3420995306
private def hZ:Int:=3970346932
private def i0:Int:=2634967911
private def i1:Int:=1460825256
private def i2:Int:=1944331011
private def i3:Int:=3523095260
private def i4:Int:=7188263547
private def iS:Int:=15523026012
private def iT:Int:=32928154128
private def iU:Int:=21952102668
private def iV:Int:=56971249592
private def iW:Int:=31711045830
private def iX:Int:=38416179672
private def iY:Int:=10348684008
private def iZ:Int:=14634735112
private def i_:Int:=21952102752
private def j3:Int:=48207104886
private def j5:Int:=34156790327
private def j6:Int:=47583282222
private def j7:Int:=41051943672
private def j8:Int:=65643882624
private def j9:Int:=64833437956
private def ja:Int:=76486672106
private def jc:Int:=11061092558
private def je:Int:=-1969212514
private def jg:Int:=20794280344
private def ji:Int:=54101769280
private def jk:Int:=92803309422
private def jl:Int:=85395232344
private def jm:Int:=29791577448
private def jo:Int:=40595251128
private def jp:Int:=51754589592
private def jr:Int:=12318245703
private def jt:Int:=78278962982
private def ju:Int:=27308945994
private def jw:Int:=37212313534
private def jx:Int:=47441707126
private def jz:Int:=45972918579
private def jG:Int:=16914687970
private def i5:Int:=791790932
private def jK:Int:=8857460052
private def jL:Int:=5488025664
private def jN:Int:=3658683776
private def ka:Int:=6440924729
private def kb:Int:=8695102721
private def kc:Int:=8455428624
private def kg:Int:=7750809572
private def kh:Int:=7268923480
private def kl:Int:=254772968198
private def ko:Int:=138051402150
private def kp:Int:=136627161788
private def kq:Int:=-29110146950
private def ks:Int:=-58220293900
private def kt:Int:=-14347713530
private def ku:Int:=136627161308
private def kw:Int:=122637053548
private def kx:Int:=173777482384
private def kC:Int:=249378364896
private def kL:Int:=158610940740
private def kN:Int:=394256648638
private def kV:Int:=237028319800
private def l1:Int:=103035222116
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofA6463x151tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cb:List FQ.C:=[_c [X25,Xho,Xtf] [2,1,1],_c [Xp5,YwO,VZm] [1,1,1]]
private theorem l2:FQ.YKv 2 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[_c [X1,Xdx,Xdy,Y7h,VWQ] [4,4,4,1,4],_c [Xw,X7,X22,X1f,VZl,Xqu,Yuc] [5,3,3,3,4,1,6],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem l3:FQ.YKv 6 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,VZk,Xhl,YDL,Y2Z] [10,14,6,6,2,2,12,-6,1,10]]
private theorem li:FQ.YKv 9 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[_c [Xc6,X0,X1,X5,X6k,X3,Xa,X8,Xk,X1r,Xf,X2e,X4,Xj,X18] [1,eg,5843212073,17589147591,80,bA,aw,be,80,17434455194,16722335253,-14347713210,bB,bC,bD],_c [Xc6,X0,X1,X5,X6k,Xa,X8,Xk,X1r,Xf,X2e,X4,Xj,X3r,Xkn] [1,eg,5843212073,17589147591,80,aw,be,80,17434455194,16722335253,-14347713210,bB,bC,bA,bD],_c [Xc6,X0,X1h,X1,X7,Xe,X3,Xa,Xl,Xjh,X3l,X7d,Xec,Xo,X52,X4b] [12,57624269508,iS,448288984570,31711046630,31711046630,iT,jK,63422088460,-27187617275,iU,jL,346459396904,170913748776,19149856296,105534888906],_c [Xc6,X0,X1h,Xc,X5,X7,Xe,X3,Xa,Xl,Xjh,X3l,X7d,Xo,X52,X92] [4,aA,aG,91686428706,kl,dN,dN,aB,aR,44940733082,g9,aD,aF,iV,aO,ko],_c [Xc6,X0,X1h,X1,X4a,X3,Xa,X8,Xjh,X3l,X7d,Xec,Xo,Xi,VXG] [4,aA,aG,gb,bE,aB,aR,aO,cP,aD,aF,kp,aQ,cv,gh],_c [Xc6,X0,X1h,X1,X3,Xa,X8,X4i,Xjh,X3l,X7d,Xec,Xo,X1j,X3z] [4,aA,aG,gb,aB,aR,aO,bE,cP,aD,aF,aQ,aQ,-70356594204,gh],_c [Xc6,X0,X1h,X1,X4a,X3,Xa,X8,Xjh,X3l,X7d,Xec,Xo,X4b,Xi] [2,ak,a9,80000005200,800,ab,aH,aM,-7173856565,ai,aj,68313580894,ba,33444670666,iW],_c [Xc6,X0,X1h,Xc,X5,X7,Xe,X3,Xa,X8,Xl,Xjh,X3l,X7d,Xo,X92] [4,aA,aG,91686428706,kl,dN,dN,aB,aR,aO,44940733082,g9,aD,aF,aQ,ko],_c [Xc6,X0,X1h,Xc,X1,X3,Xa,X17,X1w,Xjh,X3l,X7d,Xec,Xi,VUo] [4,aA,aG,gh,gb,aB,aR,2848477524,bE,cP,aD,aF,aQ,cv,aO],_c [Xc6,X0,X1h,X1q,X1,X7,Xe,Xa,Xl,Xjh,X3r,Xkn,Xec,Xo,X52,X4b] [12,57624269508,iS,iU,448288984570,31711046630,31711046630,jK,63422088460,-27187617275,iT,jL,346459396904,170913748776,19149856296,105534888906],_c [Xc6,X0,X1h,X1q,Xc,X5,X7,Xe,Xa,Xl,Xjh,X3r,Xkn,Xo,X52,X92] [4,aA,aG,aD,91686428706,kl,dN,dN,aR,44940733082,g9,aB,aF,iV,aO,ko],_c [Xc6,X0,X1h,X1q,X1,X4a,Xa,X8,Xjh,X3r,Xkn,Xec,Xo,Xi,VXG] [4,aA,aG,aD,gb,bE,aR,aO,cP,aB,aF,kp,aQ,cv,gh],_c [Xc6,X0,X1h,X1q,X1,Xa,X8,X4i,Xjh,X3r,Xkn,Xec,Xo,X1j,X3z] [4,aA,aG,aD,gb,aR,aO,bE,cP,aB,aF,aQ,aQ,-70356594204,gh],_c [Xc6,X0,X1h,X1q,X1,X4a,Xa,X8,Xjh,X3r,Xkn,Xec,Xo,X4b,Xi] [2,ak,a9,ai,80000005200,800,aH,aM,-7173856565,ab,aj,68313580894,ba,33444670666,iW],_c [Xc6,X0,X1h,X1q,Xc,X5,X7,Xe,Xa,X8,Xl,Xjh,X3r,Xkn,Xo,X92] [4,aA,aG,aD,91686428706,kl,dN,dN,aR,aO,44940733082,g9,aB,aF,aQ,ko],_c [Xc6,X0,X1h,X1q,Xc,X1,Xa,X17,X1w,Xjh,X3r,Xkn,Xec,Xi,VUo] [4,aA,aG,aD,gh,gb,aR,2848477524,bE,cP,aB,aF,aQ,cv,aO]]
private theorem Kj:FQ.YKv 15 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[_c [Xc6,X0,X1h,X1q,Xc,X1,X3,Xa,X8,X2,X1w,Xl,X2i,VW6,Y7i] [4,aA,aG,aD,73205070128,86794940272,aB,aR,4959046670,1424238762,bE,cv,aQ,g9,aF]]
private theorem lj:FQ.YKv 15 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[_c [Xc6,X0,X1h,X1q,X9,X5,Xd,X3,Xa,X2,Xf,X5a,X4c,X7d,Xb,Xt2] [2,ak,a9,ai,156910096826,0xfd15de95be,703126235368,ab,aH,aC,207789222606,aC,-42042766993,aj,aS,aC],_c [Xc6,X0,X1h,X1q,Xc,X5,X3,Xs,X8,Xk,Xl,Xm,X4c,X7d,X2q,X5o] [4,aA,aG,aD,48789678636,59707533968,aB,111176643192,aO,10688086776,42703718396,40212953616,-55674104963,aF,984162228,125939076612],_c [Xc6,X0,X1h,X1q,X9,X1,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X72,X2c] [2,ak,a9,ai,13108999187,i5,108990464202,eL,ab,aC,gi,bo,aj,aS,aw,cg],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X4c,X7d,Xb,X4d] [2,ak,a9,ai,46324474382,115579889980,hR,5344043388,ab,cg,aC,gi,bo,aj,aS,aw],_c [Xc6,X0,X1h,X1q,X5,Xg,X3,Xs,X1e,X2,Xf,X4c,X7d,Xb,X89,X4o] [20,gl,gm,go,383454608300,155542251520,gp,139706424880,111416774340,fz,350282533300,fu,hS,fN,3294712889,4086503821],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,X2,Xf,X4c,X7d,Xb,X2z,X45] [2,ak,a9,ai,24180824252,86055023140,hR,9034651743,ab,aC,55588321596,bo,aj,aS,11071825065,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X4c,X7d,Xb,X5x] [4,aA,aG,aD,8995159384,142585179440,13178851556,40212953616,aB,hT,ba,96414209772,kq,aF,cw,ft],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X4c,X7d,Xb,X6x] [8,iX,iY,iZ,37673563328,324536848000,26357703112,80425907232,i_,hT,aQ,212511664104,ks,jN,iV,ft],_c [Xc6,X0,X1h,X1q,X9,X1,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X54,X2c] [2,ak,a9,ai,46324474382,i5,108990464202,eL,ab,aC,gi,bo,aj,aS,aw,cg],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,Xs,X2,Xf,X4c,X7d,Xb,X4o] [2,ak,a9,ai,2037174122,71292589720,hR,eL,ab,cg,aC,j3,bo,aj,aS,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2z,X2v,X45] [20,gl,gm,go,27651904735,662867458060,255082161880,gp,fz,489988958180,fu,hS,fN,11876863980,3294712889,4086503821],_c [Xc6,X0,X1h,X1q,X9,X1,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X57,X2c] [2,ak,a9,ai,2037174122,i5,64703163942,ba,ab,aC,j3,bo,aj,aS,aw,cg],_c [Xc6,X0,X1h,X1q,X5,Xg,X3,Xs,X2,Xf,X4c,X7d,Xb,X2h,X89,X4o] [20,gl,gm,go,383454608300,266959025860,gp,139706424880,fz,350282533300,fu,hS,fN,111416774340,3294712889,4086503821],_c [Xc6,X0,X1h,X1q,X9,X1,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2v,X4m] [4,aA,aG,aD,383739889,1583581864,129406327884,54975387036,aB,ba,96414209772,kq,aF,cw,aw,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2v,X4u,X2c] [130,624262919670,168166115130,237814445570,121309679585,4005471899670,2113487904520,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,7579164443,378254236430],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2v,X59,X2c] [280,1344566288520,362203940280,512215728920,389545169680,9280144412840,4412204758480,768323596320,2440823715960,6859845414520,-2037710286500,128053932160,1993993735720,12387060624,7579164443,674778396440]]
private theorem K0:FQ.YKv 16 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[_c [Xc6,X0,X1h,X1q,X1,X5,X3,X8,Xk,Xm,Xf,X4c,X7d,X2v,X83,X54] [34,163268763606,43981907034,62197624226,426808588004,1414513153386,93296436696,54257926172,415622285636,504196879756,494747235022,-247436249075,15549406048,10333703554,332154755150,2214364853],_c [Xc6,X0,X1h,X1q,X9,X1,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X83,X57] [2,ak,a9,ai,2037174122,i5,64703163942,eL,ab,aC,j3,bo,aj,aS,cg,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2v,X83,X4u] [130,624262919670,168166115130,237814445570,121309679585,4005471899670,1356979431660,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,378254236430,7579164443],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2z,X83,X59] [8,iX,iY,iZ,21157482496,265146983224,72167866816,i_,aQ,195995583272,ks,jN,iV,8258040416,26357703112,ft],_c [Xc6,X0,X1h,X1q,X5,Xg,X3,X1e,X2,Xl,Xf,X4c,X7d,Xb,X2z,X73] [2,ak,a9,ai,86055023140,6589426578,ab,2445225165,aC,hR,55588321596,bo,aj,aS,11071825065,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,X4o] [2,ak,a9,ai,8626599900,71292589720,eL,ab,cg,aC,hR,j3,bo,aj,aS,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,X2,Xf,X4c,X7d,Xb,X2t,X45] [22,105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,hU,5904973368],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,X5x] [4,aA,aG,aD,22174010940,142585179440,40212953616,aB,hT,ba,13178851556,96414209772,kq,aF,cw,ft],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,X6x] [8,iX,iY,iZ,64031266440,324536848000,80425907232,i_,hT,aQ,26357703112,212511664104,ks,jN,iV,ft],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,X4d] [2,ak,a9,ai,52913900160,115579889980,5344043388,ab,cg,aC,hR,gi,bo,aj,aS,aw],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,X2,Xf,X4c,X7d,Xb,X2t,X4m] [22,105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,hU,5904973368],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2t,X4u,X2c] [250,1200505614750,323396375250,457335472250,291047582825,7687427979630,4110607606360,686003211000,2179306889250,5825654354190,-1819384184375,114333868000,1780351549750,2502921957,14960381153,798649002680],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2t,X59,X2c] [520,2497051678680,672664460520,951257782280,0xee7b3a7310,0xfacbb76b138,8406444162160,1426886678880,4532958329640,0xb9632100d28,-3784319103500,237814445440,3703131223480,12387060624,14960381153,1589380096040],_c [Xc6,X0,X1h,X1q,X1,X5,Xg,X3,Xs,X8,Xk,Xm,X4c,X7d,X65,X54] [2,ak,a9,ai,71142545948,16341515438,51668517770,ab,cg,aM,27946084460,31407497344,bo,aj,gi,aw],_c [Xc6,X0,X1h,X1q,X9,Xg,X3,Xs,X8,Xk,X1r,Xm,X4c,X7d,X65,X57] [2,ak,a9,ai,11303271259,10840379671,ab,cg,aM,38459814710,41617679108,dP,bo,aj,j3,aw],_c [Xc6,X0,X1h,X1q,X1,Xg,X1i,X3,X8,Xk,X1r,Xm,X4c,X7d,X65,X4m] [2,ak,a9,ai,33446921389,22143650930,22143650130,ab,aM,12394110031,15551974429,dP,bo,aj,gi,aw]]
private theorem K3:FQ.YKv 16 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[_c [Xc6,X0,X1h,X1q,X9,Xg,X3,Xs,X8,Xk,X1r,Xm,X4c,X7d,X65,X4u] [4,aA,aG,aD,27527353658,21680759342,aB,hT,aO,76919629420,83235358216,iW,kq,aF,96414209772,ft],_c [Xc6,X0,X1h,X1q,X1,Xg,X3,Xs,X8,Xk,X1r,Xm,X4c,X7d,X65,X59] [8,iX,iY,iZ,74737951876,118099470560,i_,hT,12766570864,98784551524,111416009116,cv,ks,jN,212511664104,ft],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xl,Xf,X4c,X7d,Xb,X2y,X45] [20,gl,gm,go,208056074715,860550231400,201064768080,gp,fz,65894257780,555883215960,fu,hS,fN,hU,5166851697],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,X2,Xf,X4c,X7d,Xb,X2y,X45] [20,gl,gm,go,142161816935,860550231400,65894257780,201064768080,gp,fz,555883215960,fu,hS,fN,hU,5166851697],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X3,X2,Xf,X4c,X7d,Xb,X2y,X4m] [20,gl,gm,go,142161816935,860550231400,65894257780,201064768080,gp,fz,555883215960,fu,hS,fN,hU,5166851697],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2y,X4u,X2c] [190,912384267210,245781245190,347574958910,206178631205,5846449939650,3162106194580,521362440360,1656273235830,4429499646750,-1382731980125,86893739680,1353067177810,2502921957,11269772798,625995448910],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X2,Xf,X4c,X7d,Xb,X2y,X59,X2c] [200,960404491800,258717100200,365868377800,353453703560,6628674580600,3328532836400,548802568800,1743445511400,4899889581800,-1455507347500,91467094400,1424281239800,6193530312,5634886399,658942577800],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X1i,X3,X27,X10,X30,Xf,X4c,X7d,X26] [6,28812134754,7761513006,10976051334,77440827978,452888287166,25155792357,2738058490,16464077064,2034997989,11265599684,23436305631,268377912486,-49528886643,2744012832,2393732037],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xa,X2,Xf,X5a,X4c,X3r,Xkn,Xb,Xt2] [2,ak,a9,ai,156910096826,0xfd15de95be,703126235368,aH,aC,207789222606,aC,-42042766993,ab,aj,aS,aC],_c [Xc6,X0,X1h,X1q,X5,Xd,Xg,X1i,X2,Xl,Xf,X4c,X3r,Xkn,Xb,X2q] [2,ak,a9,ai,122961106690,25849438890,5344043388,cg,aC,2883637018,62969538306,-12094667905,ab,aj,aS,492081114],_c [Xc6,X0,X1h,X1q,X9,X5,Xd,Xg,X1i,X27,Xm,Xf,X4c,X3r,Xkn,Xf0] [18,86436404262,23284539018,32928154002,90813986014,1265971190264,179437125634,86211300776,19669475510,11690368720,148930989236,537035749314,-103903661905,49392231192,8232038496,be],_c [Xc6,X0,X1h,X1q,X9,X5,Xg,X3,X27,X10,X8l,Xl,Xm,Xf,Xxt,Xkn] [24,115248539016,31046052024,43904205336,385094689057,1675937126728,71570611665,65856308256,12927456030,12927456030,be,340318186852,199397205471,652214811432,127899406820,10976051328],_c [Xc6,X0,X1h,Xc,X1,X5,X7,Xe,X3,Xa,X8,Xjh,X3l,X7d,Xo,X8p,X2z] [2,ak,a9,68313580894,46555334534,gq,bL,bL,ab,aH,aM,21408822171,ai,aj,ba,92034268100,46017134050],_c [Xc6,X0,X1h,Xc,X1,X5,X7,Xe,X3,X8,Xjh,X3l,X7d,Xo,X8p,X2z,X2v] [4,aA,aG,129245945078,16346015284,45446943476,27217258784,27217258784,aB,aO,44047847127,aD,aF,aQ,238197458740,96955079240,aH],_c [Xc6,X0,X1h,Xc,X1,X5,X7,Xe,X3,X8,Xjh,X3l,X7d,Xo,X8p,X2z,X2t] [2,ak,a9,64622972539,i5,32565094018,16069034962,16069034962,ab,aM,26329633311,ai,aj,ba,131400757220,36175511770,aw],_c [Xc6,X0,X1h,Xc,X5,X7,Xe,X3,X8,Xl,Xjh,X3l,X7d,Xo,X8p,X2z,X2y] [4,aA,aG,116067093522,97992284152,37058881064,37058881064,aB,aO,13178851556,53889469407,aD,aF,aQ,257880703300,77271834680,aH]]
private theorem Kc:FQ.YKv 16 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[_c [Xc6,X0,X1h,Xc,X1,X3,X1w,Xjh,X3l,X7d,Xec,X41,X6i,Xi,X26,Xsj] [4,aA,aG,111176641592,57680828860,aB,244038543972,17137055623,aD,aF,10688086776,203825590356,14762433420,cv,aR,5426661304],_c [Xc6,X0,X1h,X1q,Xc,X1,X5,X7,Xe,Xa,X8,Xjh,X3r,Xkn,Xo,X8p,X2z] [2,ak,a9,ai,68313580894,46555334534,gq,bL,bL,aH,aM,21408822171,ab,aj,ba,92034268100,46017134050],_c [Xc6,X0,X1h,X1q,Xc,X1,X5,X7,Xe,X8,Xjh,X3r,Xkn,Xo,X8p,X2z,X2v] [4,aA,aG,aD,129245945078,16346015284,45446943476,27217258784,27217258784,aO,44047847127,aB,aF,aQ,238197458740,96955079240,aH],_c [Xc6,X0,X1h,X1q,Xc,X1,X5,X7,Xe,X8,Xjh,X3r,Xkn,Xo,X8p,X2z,X2t] [2,ak,a9,ai,64622972539,i5,32565094018,16069034962,16069034962,aM,26329633311,ab,aj,ba,131400757220,36175511770,aw],_c [Xc6,X0,X1h,X1q,Xc,X5,X7,Xe,X8,Xl,Xjh,X3r,Xkn,Xo,X8p,X2z,X2y] [4,aA,aG,aD,116067093522,97992284152,37058881064,37058881064,aO,13178851556,53889469407,aB,aF,aQ,257880703300,77271834680,aH],_c [Xc6,X0,X1h,X1q,Xc,X1,X1w,Xjh,X3r,Xkn,Xec,X41,X6i,Xi,X26,Xsj] [4,aA,aG,aD,111176641592,57680828860,244038543972,17137055623,aB,aF,10688086776,203825590356,14762433420,cv,aR,5426661304],_c [Xj4,X3l,X3b,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1w,X7j,X3r,Xh,VYw,X2g] [1,bB,bC,35869481156,5181280779,cP,cP,bA,aw,be,4644343274,9598469124,eg,26897777537,1712690829,bD,g9],_c [Xj4,X3l,X3b,Xc,X1,X5,X7,Xe,X4,Xa,X17,X2,X7j,X3r,Xmo,X7l,X2g] [1,bB,bC,j5,269100242,ka,bV,bV,bA,aw,aS,be,eg,33296756953,799872427,bD,bM],_c [Xj4,X3b,Xc,X1,X5,X7,X4,Xa,X17,X2,X7j,Xjn,X46,Xxs,Xo3,Xj,X7l] [8,iZ,168652355548,186221338136,6934502544,33444671466,i_,5904973368,113942499184,12766570864,iX,33444671466,101763016776,71157295602,-11973091327,iY,jN],_c [Xj4,X0,Xc,X1,X4,Xa,X8,Xv,X3f,Xv3,Xx8,VUL,X4b,X1j,Xo,X5c] [1,eg,j5,40000003000,bA,aw,be,kt,17522399556,bB,bC,bD,gx,dP,aC,gy],_c [Xj4,X0,Xc,X5,X7,Xe,X4,Xa,X8,Xv,X3f,Xv3,Xx8,VUL,X92,Xo,X25] [2,ak,bW,104916117558,gy,gy,ab,aH,aM,39618154634,35044799112,a9,ai,aj,69025701075,ba,22470366541],_c [Xj4,X0,Xc,X5,X7,Xe,X4,Xa,X8,X1e,Xv,X3f,Xv3,Xx8,VUL,Xo,X5l] [1,eg,11148223302,ka,bV,bV,bA,aw,be,bM,-3199489708,17522399556,bB,bC,bD,aC,23277667267],_c [Xj4,X0,Xc,X1,X4,Xa,Xr,X1w,X30,Xv,X3f,Xv3,Xx8,VUL,X41,X2d] [1,eg,j5,5843212153,bA,aw,dP,gx,aC,cP,17522399556,bB,bC,bD,50012313762,be]]
private theorem Kx:FQ.YKv 16 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[_c [Xc6,X0,X1h,Xc,X1,X3,Xa,X8,Xnd,Xjh,X3l,X7d,Xo,X5o,Xpp,Xi,VXH] [4,aA,aG,kp,160000012000,aB,aR,aO,bE,-31070049263,aD,aF,aQ,bE,bE,cv,203516506320],_c [Xc6,X0,X1h,X1q,Xc,X1,Xa,X8,Xnd,Xjh,X3r,Xkn,Xo,X5o,Xpp,Xi,VXH] [4,aA,aG,aD,kp,160000012000,aR,aO,bE,-31070049263,aB,aF,aQ,bE,bE,cv,203516506320],_c [Xj4,X3l,X3b,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X7j,X3r,Xb3,VYw,X6j] [2,a9,ai,bW,18945054104,61318526774,15987310354,gz,gz,ab,aH,aM,11622970076,ak,29779806666,3001968551,aj,27610280430],_c [Xj4,X3l,X3b,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X7j,X3r,VW7,X7l,X6j] [2,a9,ai,bW,18945054104,61318526774,15987310354,gz,gz,ab,aH,aM,11622970076,ak,29779806666,3001968551,aj,27610280430],_c [Xj4,X3l,X3b,Xc,X1,X4,X1g,X2,Xr,Xq,X7j,Xh,X46,Xxs,X4r,VXZ,X7l] [2,a9,ai,69492062364,40414370116,ab,aH,aM,24056894770,aH,ak,6177907718,25440754194,3523182666,51159591570,10126343449,aj],_c [Xj4,X0,Xc,X1,X5,X7,Xe,X4,Xa,X17,X2,X3r,Xv,Xj,Xlq,VWT,Xif,X3m] [2,ak,bW,538200484,gq,bL,bL,ab,aH,cw,aM,56989468988,-6398979416,a9,ai,bM,aj,bM],_c [Xj4,X0,Xc,X1,X5,X7,Xe,X4,Xa,X17,X2,X3r,Xv,VWU,Xen,X18,Xsd,X3m] [2,ak,bW,538200484,gq,bL,bL,ab,aH,cw,aM,56989468988,-6398979416,bM,a9,ai,aj,bM],_c [Xj4,X0,Xc,X1,X5,X7,Xe,X4,Xa,X17,X2,X3r,Xv,VWN,Xen,Xi1,VYx,X3m] [2,ak,bW,538200484,gq,bL,bL,ab,aH,cw,aM,56989468988,-6398979416,bM,a9,ai,aj,bM],_c [Xj4,Xc,X1,X5,X7,Xe,X4,Xa,X17,X2,X7j,Xv,VWV,Xks,Xnp,VSL,X3m,Y20] [2,bW,538200484,gq,bL,bL,ab,aH,cw,aM,ak,-6398979416,a9,ai,6860032478,aj,bM,14933370357],_c [Xj4,Xc,X1,X5,X7,Xe,X4,Xa,X8,Xk,X1r,Xv,Xks,Xnp,VSL,X4j,X76,X1s] [1,11148223302,269100242,ka,bV,bV,bA,aw,be,bV,bM,-3199489708,bC,3430016239,bD,bB,hV,-4802022459],_c [Xj4,Xc,X1,X4,Xa,X8,Xv,Xks,VSL,X4j,X76,Xm0,X2n,X4b,X1j,Xo,X5c] [1,j5,40000003000,bA,aw,be,kt,bC,bD,bB,hV,-1829342086,1600674153,gx,dP,aC,gy],_c [Xj4,Xc,X5,X7,Xe,X4,Xa,X8,Xv,Xks,VSL,X4j,X76,Xm0,X2n,X92,Xo,X25] [2,bW,104916117558,gy,gy,ab,aH,aM,39618154634,ai,aj,a9,5488025666,-3658684172,3201348306,69025701075,ba,22470366541],_c [Xj4,Xc,X5,X7,Xe,X4,Xa,X8,X1e,Xv,Xks,VSL,X4j,X76,Xm0,X2n,Xo,X5l] [1,11148223302,ka,bV,bV,bA,aw,be,bM,-3199489708,bC,bD,bB,hV,-1829342086,1600674153,aC,23277667267],_c [Xj4,Xc,X1,X4,Xa,Xr,X1w,X30,Xv,Xks,VSL,X4j,X76,Xm0,X2n,X41,X2d] [1,j5,5843212153,bA,aw,dP,gx,aC,cP,bC,bD,bB,hV,-1829342086,1600674153,50012313762,be],_c [Xj4,Xc,X1,X5,X7,Xe,X4,Xa,X8,Xk,X1r,X7j,Xv,Xks,VSL,X4j,X76,Xqo] [1,11148223302,269100242,ka,bV,bV,bA,aw,be,bV,bM,1372006220,-3199489708,bC,bD,bB,hV,3430016239],_c [Xj4,X0,X3b,Xc,X5,X7,Xe,X4,Xa,X2,Xq,X3r,X39,X7k,Xn,Xo3,Xj,X7l] [42,201684943278,76832359338,0xf4dceff0aa,1262925630774,815271016184,49458093632,115248539448,31001110182,67024497036,199399373572,428670888344,382906461276,12449729090,-582305834848,65531285389,54330591042,19208089824]]
private theorem Kk:FQ.YKv 17 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[_c [Xj4,X0,X3l,X3b,Xc,X1,X5,X7,Xe,X4,Xa,X2,Xq,X3r,X39,Xn,Xjw,Xsd] [6,28812134754,7761513006,10976051334,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,cw,60527285244,54345216494,-82830841290,9005905653,2744012832],_c [Xj4,X0,Xc,X1,X5,X7,Xe,X4,Xa,X2,Xq,X3r,X39,Xn,Xsq,Xj,Xlq,Y7j] [6,28812134754,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,cw,60527285244,54345216494,-82830841290,9005905653,7761513006,10976051334,2744012832],_c [Xj4,X0,X3l,Xc,X5,X12,X7,X4,Xa,X8,X3r,X39,Xn,Xo4,X18,Xif,Xo,Xcu] [2,ak,a9,46555333494,48288960170,6555331534,40000003000,ab,aH,aM,18065866956,20000001500,-26555333034,2826143985,ai,aj,ba,1758245660],_c [Xj4,X0,X3l,Xc,X1,X5,X7,Xe,X4,Xa,X17,X3r,Xn,Xo4,X18,Xif,X2d,X7m] [2,ak,a9,bW,18945054104,49695556698,gz,gz,ab,aH,ba,20175761748,-27610280430,3001968551,ai,aj,aM,27610280430],_c [Xj4,X0,X3b,Xc,X1,X4,X1g,Xk,Xq,X15,Xn,Xu,X3f,X8c,Xj,X7l,X28] [42,201684943278,76832359338,710487106718,50815226781,115248539448,14244985923,69107687364,211264519854,626072479798,1764978526758,113666860644,1761607915676,-346702206501,54330591042,19208089824,16756124259],_c [Xj4,X0,X3b,Xc,X1,X12,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X3u,Xi,Xlr] [2,ak,ai,bW,48998895818,10053238404,ab,aC,-2672021694,29700755724,1855316525,a9,aj,aS,aw,iW,65641560000],_c [Xj4,X0,X3b,Xc,X5,Xd,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X6c,X3u,Y2n] [10,48020224590,18293418890,1199048271350,1608277071212,1766832300362,27440128440,87172275570,1373392827690,2922009650940,-551781743435,12935855010,4573354720,71214061990,857480368080,51591245961,95801275212],_c [Xj4,X0,X3b,X5,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X6c,X5p,X3u,Xi9,X25] [6,28812134754,10976051334,16941483164,16464077064,52303365342,57625494918,220385387172,-43665220425,7761513006,2744012832,42728437194,19208499346,112074620654,hU,95801275212,77152553854],_c [Xj4,X0,X3b,Xc,X4,X2,X3f,X8c,Xj,X7l,Xb,X6c,Y9J,Xi,Xi9,VZ9,X5l] [2,ak,ai,100334013358,ab,aC,35044799112,-7173856765,a9,aj,aS,33444671466,1424238762,iW,33444671466,aH,80000006000],_c [Xj4,X0,X3b,Xc,X1,X4,X8,Xn,Xu,X3f,X8c,Xj,X7l,X3u,X1j,X75,Xo] [2,ak,ai,bW,5237855818,ab,aM,19208498306,43761040000,73461795724,bo,a9,aj,aw,-143333114170,11827281596,ba],_c [Xj4,X0,X3b,Xc,X1,X12,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X6b,Xi,Xlr] [4,aA,aD,195676894988,157047525316,5344043388,aB,ba,-20106476808,29876644608,14782458115,aG,aF,cw,aH,92946958500,175570420260],_c [Xj4,X0,X3b,X5,Xd,X4,X2,Xh,X15,Xn,X3f,X8c,Xj,X7l,Xb,X55,X56] [2,ak,ai,74141067244,43392480276,ab,aC,62459632798,51617002964,142125748794,112828284844,-21936290185,a9,aj,aS,eL,aH],_c [Xj4,X0,X3b,Xc,X5,X4,X2,Xh,X15,Xn,X3f,X8c,Xj,X7l,Xb,X55,X56] [2,ak,ai,43392480276,74141067244,ab,aC,105852113074,51617002964,142125748794,112828284844,-21936290185,a9,aj,aS,eL,aH],_c [Xj4,X0,X3l,X3b,Xc,X5,Xd,X4,X8,X1g,Xq,X15,Xn,Xu,X3f,Xf3,X7l] [2,ak,a9,ai,49292059008,41663713720,27069855906,ab,aM,aH,11622970076,17545278304,42489108178,8670483392,49841902252,10126343449,aj],_c [Xj4,X0,X3l,X3b,Xc,X5,Xd,X4,X8,X1g,Xq,X15,Xn,Xu,X3f,X7l,Xqy] [2,ak,a9,ai,49292059008,41663713720,27069855906,ab,aM,aH,11622970076,17545278304,42489108178,8670483392,49841902252,aj,10126343449],_c [Xj4,X3l,X3b,Xc,X1,X5,X7,X4,Xa,X8,X2,Xq,X15,X39,Xn,Xvj,X1s,VSX] [12,iS,iU,293775517234,45595854750,215642439834,172172562360,iT,jK,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-82615846364,-57624269508,jL]]
private theorem Kl:FQ.YKv 17 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[_c [Xj4,X3l,X3b,Xc,X1,X5,X7,X4,Xa,X8,X2,Xq,X15,X39,Xn,Xm0,X2n,VSX] [12,iS,iU,293775517234,45595854750,215642439834,172172562360,iT,jK,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-63407756528,aA,jL],_c [Xj4,X3l,X3b,Xc,X1,X5,X7,X4,Xa,X8,X2,Xq,X15,X39,Xn,Xz0,Xqo,VSX] [12,iS,iU,293775517234,45595854750,215642439834,172172562360,iT,jK,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,24991576856,57624269508,jL]]
private theorem l9:FQ.YKv 17 Cm=true:=by decide +kernel
@[reducible] private noncomputable def Cn:List FQ.C:=[_c [Xj4,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,Xj,Xlq,VX9,Xif,X3n] [4,aA,ku,37890108208,kw,31974620708,dQ,dQ,aB,aR,aO,23245940152,40351523496,24015748408,aG,aD,eM,aF,eM],_c [Xj4,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,VXa,Xen,X18,Xsd,X3n] [4,aA,ku,37890108208,kw,31974620708,dQ,dQ,aB,aR,aO,23245940152,40351523496,24015748408,eM,aG,aD,aF,eM],_c [Xj4,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X3r,Xv,VXb,Xen,Xi1,VYx,X3n] [4,aA,ku,37890108208,kw,31974620708,dQ,dQ,aB,aR,aO,23245940152,40351523496,24015748408,eM,aG,aD,aF,eM],_c [Xj4,X0,X1,X4,Xa,X8,VZh,X1e,X1r,Xux,Xv,X3f,Xv3,Xx8,VUL,X4b,Xi] [1,eg,22565547366,bA,aw,be,260,16722335213,aC,260,kt,17522399556,bB,bC,bD,gx,dP],_c [Xj4,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X7j,Xv,Xj,VZS,VZT,Xnp,Y7k,X3n] [4,ku,37890108208,kw,31974620708,dQ,dQ,aB,aR,aO,23245940152,aA,24015748408,2345253121,2829088883,aD,59559613332,aF,eM]]
private theorem ki:FQ.YKv 18 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[_c [Xj4,X1,X4,Xa,X8,VZh,X1e,X1r,Xux,Xv,YDM,YDN,X4j,Xv9,Xm0,X2n,X4b,Xi] [1,22565547366,bA,aw,be,260,16722335213,aC,260,kt,bC,bD,bB,hV,-1829342086,1600674153,gx,dP]]
private theorem lk:FQ.YKv 19 Co=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kXh:Rules53 .a 64 ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u0:=h.q.he.1
  have u3:=h.limit
  have u4:=h.q.hv.2
  have u8:=h.q.hi
  have v1:=h.pay.pole.1
  have v2:=h.pay.pos
  have v3:=h.q.he.2
  have y3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,n,u7,v8⟩|⟨l,n,u7,v8,y1⟩|⟨l,n⟩|⟨l,n,u7⟩|⟨l,n⟩|⟨l,n,u7⟩|⟨l,n,u7⟩|⟨l,n⟩
  ·exact p0 Kj 0 ζ t u8 o h.q.hs h.cz v2 v1 un ue erz l n u7 v8
  ·exact p0 Kj 1 ζ t u8 o h.q.hs v2 v1 un ue erz l n u7 v8 y1
  ·rcases h.fix with s|⟨s,y2,y0⟩
   ·rcases h.noGPay with u5|⟨u5,v6⟩|u5
    ·exact q0 K0 0 ζ t x y u0 o u4 h.cz v2 ut erz az l n s u5
    ·exact f0 Yy 0 s u5
    ·rcases h.ucJ with ⟨v0,u2⟩|⟨v0,u2⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩
     ·exact f0 Yy 0 s v0
     ·exact q0 K0 1 ζ t x y v3 o h.cz u3 v1 un ez ezr l n u5 u2
     ·rcases h.ucM with u1|u1|u1|u1|⟨u1,v7⟩|u1|u1|u1;exact f0 Yy 0 s u1;exact g0 Y4 0 u2 u1;exact q0 K0 2 ζ t x y u0 u8 o d h.cz ut erz l n s u6 u1;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s u1;exact q0 K0 4 ζ t x y o d h.cz u3 re ut erz l n s u1 v7;exact q0 K0 5 ζ t x y u0 o u4 d h.cz ut erz l n s u9 u1;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s u1;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s u1
     ·rcases h.zero66 with u1|u1|u1|u1;exact f0 Yy 0 s u1;exact g0 Y4 0 u2 u1;rcases h.zero67 with j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 8 ζ t x y u0 u8 o d h.cz ut erz l n s j m;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v4;exact q0 K0 10 ζ t x y u0 o d h.cz ut erz l n s u9 u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 11 ζ t x y u0 u8 o d h.cz ut erz l n s v5 m;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 12 ζ t x y o d h.cz u3 ut erz l n s u1 m v4;exact q0 K0 10 ζ t x y u0 o d h.cz ut erz l n s u9 u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 13 ζ t x y u0 u8 o d h.cz ut erz l n s u6 j;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 14 ζ t x y u0 o d h.cz ut erz l n s u6 j m;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 12 ζ t x y o d h.cz u3 ut erz l n s u1 m v4;exact q0 K0 10 ζ t x y u0 o d h.cz ut erz l n s u9 u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 15 ζ t x y u0 o d h.cz ut erz l n s u6 j m;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 12 ζ t x y o d h.cz u3 ut erz l n s u1 m v4;exact q0 K0 10 ζ t x y u0 o d h.cz ut erz l n s u9 u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;rcases h.zero67 with j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 K3 0 ζ t x y u8 o h.cz v1 un ezr erz l n u6 u1 j;exact q0 K3 1 ζ t x y u0 u8 o d h.cz ut erz l n s u1 v5;exact q0 K0 13 ζ t x y u0 u8 o d h.cz ut erz l n s u6 j;exact q0 K3 2 ζ t x y u0 o d h.cz ut erz l n s u6 u1 j;exact q0 K3 3 ζ t x y u0 o d h.cz ut erz l n s u9 u1 j
     ·exact q0 K3 4 ζ t x y o d h.cz re ut ez erz l n s u9 u6
     ·rcases h.neg hz with u1|⟨u1,v7⟩;rcases h.zero67 with j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 8 ζ t x y u0 u8 o d h.cz ut erz l n s j m;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K3 5 ζ t x y u0 o d h.cz u3 ut ez erz l n s v4;exact q0 K3 6 ζ t x y u0 o u4 d h.cz ut erz l n s u6 m;exact q0 K3 7 ζ t x y u0 o d h.cz u3 ut ez erz l n s m;exact q0 K3 8 ζ t x y u0 o d h.cz u3 ut ez erz l n s m;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K0 11 ζ t x y u0 u8 o d h.cz ut erz l n s v5 m;exact q0 K3 9 ζ t x y u0 o d h.cz u3 ut ez erz l n s m;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v4;exact q0 K3 6 ζ t x y u0 o u4 d h.cz ut erz l n s u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K3 10 ζ t x y u0 o u4 d h.cz ut erz l n s u6 j;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K3 11 ζ t x y u0 o d h.cz ut erz l n s u6 j m;exact q0 K3 9 ζ t x y u0 o d h.cz u3 ut ez erz l n s m;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v4;exact q0 K3 6 ζ t x y u0 o u4 d h.cz ut erz l n s u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;rcases h.ucM with m|m|m|m|⟨m,v4⟩|m|m|m;exact f0 Yy 0 s m;exact g0 Y4 0 u2 m;exact q0 K3 12 ζ t x y u0 o d h.cz ut erz l n s u6 j m;exact q0 K3 9 ζ t x y u0 o d h.cz u3 ut ez erz l n s m;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v4;exact q0 K3 6 ζ t x y u0 o u4 d h.cz ut erz l n s u6 m;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s m;rcases h.zero67 with j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 K3 13 ζ t x y u8 o d h.cz u3 v1 un ezr l n u1 j;exact q0 K3 14 ζ t x y u0 d h.cz u3 v1 un ue ezr l n u1 v5;exact q0 K3 15 ζ t x y u8 d h.q.ha h.cz v1 un ue ezr l n u1 j;exact q0 Kc 0 ζ t x y u0 d h.cz u3 v1 un ue ezr l n u1 j;exact q0 Kc 1 ζ t x y u8 d h.cz u3 v1 un ue ezr l n u1 j
     ·rcases h.zero67 with u1|u1|u1|⟨u1,v7⟩|u1|u1|u1;exact f0 Yy 0 s u1;exact g0 Y4 0 u2 u1;rcases h.ucM with j|j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 K0 8 ζ t x y u0 u8 o d h.cz ut erz l n s u1 j;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 K3 5 ζ t x y u0 o d h.cz u3 ut ez erz l n s v5;exact q0 Kc 2 ζ t x y u0 o d h.cz ut ez erz l n s u6 j;exact q0 K3 7 ζ t x y u0 o d h.cz u3 ut ez erz l n s j;exact q0 K3 8 ζ t x y u0 o d h.cz u3 ut ez erz l n s j;rcases h.ucM with j|j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 K0 11 ζ t x y u0 u8 o d h.cz ut erz l n s v7 j;exact q0 K0 3 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v5;exact q0 Kc 3 ζ t x y u0 o u4 d h.cz ut erz l n s u6 j;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 Kc 4 ζ t x y u0 o u4 d h.cz ut erz l n s u6 u1;rcases h.ucM with j|j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 Kc 5 ζ t x y u0 o d h.cz ut erz l n s u6 u1 j;exact q0 K3 9 ζ t x y u0 o d h.cz u3 ut ez erz l n s j;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v5;exact q0 Kc 3 ζ t x y u0 o u4 d h.cz ut erz l n s u6 j;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;rcases h.ucM with j|j|j|j|⟨j,v5⟩|j|j|j;exact f0 Yy 0 s j;exact g0 Y4 0 u2 j;exact q0 Kc 6 ζ t x y u0 o d h.cz ut erz l n s u6 u1 j;exact q0 K3 9 ζ t x y u0 o d h.cz u3 ut ez erz l n s j;exact q0 K0 9 ζ t x y u0 o u4 d h.cz u3 ut erz l n s v5;exact q0 Kc 3 ζ t x y u0 o u4 d h.cz ut erz l n s u6 j;exact q0 K0 6 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j;exact q0 K0 7 ζ t x y u0 o u4 d h.cz u3 ut erz l n s j
   ·rcases h.cash67 with u5|⟨u5,v6⟩;exact f0 Yy 1 s u5;exact q0 Kc 7 ζ t x y u0 o d h.q.ha h.cz y3 av ur erz l n v6
  ·rcases h.fix with s|⟨s,y2,y0⟩;rcases h.noGPay with u5|⟨u5,v6⟩|u5;exact q0 Kc 8 ζ t x y u0 o u4 v2 ut erz az l n u7 s u5;exact f0 Yy 0 s u5;exact q0 Kc 9 ζ t x y o u4 d h.q.ha ut ez erz l n u7 s u5;exact q0 Kc 10 ζ t x y u0 o u4 d h.q.ha y3 ezr erz l n u7 y0
  ·exact q0 Kc 11 ζ t x y u0 o d h.cz y3 av rb ez ezr erz l n
  ·obtain s|s:=h.byR74 7
   ·exact r0 l3 0 o ez kwz l s
   ·rcases h.uCases with u5|⟨u5,v6,v9,y4,y5⟩
    ·rcases h.ucJ with ⟨v0,u2⟩|⟨v0,u2⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩
     ·obtain u1|u1:=h.byT74 0;exact FQ.f2 l2 0 u5 v0 u1;obtain j|j:=step53 w 0;exact p0 Kj 2 ζ t x u8 h.b0 h.so h.cz v2 ez l n u7 s u5 u1 j;exact p0 Kj 3 ζ t x v3 o h.b0 h.so h.cz v2 ez l n u7 u5 u1 j
     ·obtain u1|u1:=ubS (ubj a) (by decide) 0
      ·rcases h.vCases with j|⟨j,v5,y6,y7,y8,y9⟩
       ·obtain m|m:=step53 r 16;exact p0 Kj 4 ζ t x u8 h.q.hK h.cz v2 v1 l n u7 s u5 j m;exact j0 Kk 0 ζ t x v3 u8 h.cz v2 v1 ay l n u7 u5 u2 u1 j m
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact p0 Kj 5 ζ t x u8 h.cz v2 v1 kz l n u7 s u5 j ve
      ·obtain j|j:=step53 w 0
       ·rcases h.vCases with m|⟨m,v4,w0,w1,w2,w3⟩
        ·exact p0 Kj 6 ζ t x u8 h.q.hK h.cz v2 v1 l n u7 s u5 j m
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
         exact FQ.f2 l2 1 ya u1 v4
       ·exact p0 Kj 7 ζ t x v3 o h.b0 h.so h.cz v2 v1 ez l n u7 u5 j
     ·exact q0 Kc 12 ζ t x v3 u8 o h.b0 h.so h.cz v2 v1 l n u7 u5 u2 u9
     ·exact q0 Kc 13 ζ t x v3 u8 o h.b0 h.so h.cz v1 l n u7 u5 u2 u9 u6
     ·exact q0 Kc 12 ζ t x v3 u8 o h.b0 h.so h.cz v2 v1 l n u7 u5 u2 u9
     ·exact q0 Kc 14 ζ t x v3 u8 o h.b0 h.so h.cz v1 l n u7 u5 u2 u9 u6
     ·exact q0 Kc 15 ζ t x v3 o h.b0 h.so h.cz v1 ez l n u7 u5 u2 u9 u6
    ·rcases h.fix with v0|⟨v0,u2,u9⟩;exact f0 Yy 1 v6 v0;rcases h.cash67 with u1|⟨u1,v7⟩;exact f0 Yy 1 v6 u1;obtain j|j:=step53 T 10;exact q0 Kx 0 ζ t x v3 u8 h.cz uk l n u7 s u5 v9 u2 v7 j;exact p0 Kj 8 ζ t x v3 u8 h.cz v2 um uk l n u7 s u2 j
  ·obtain s|s:=h.byR74 7
   ·exact r0 l3 0 o ez kwz l s
   ·rcases h.uCases with u5|⟨u5,v6,v9,y4,y5⟩
    ·rcases h.ucJ with ⟨v0,u2⟩|⟨v0,u2⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩|⟨v0,u2,u9,u6⟩
     ·obtain u1|u1:=h.byT74 0;exact FQ.f2 l2 0 u5 v0 u1;obtain j|j:=step53 w 0;exact p0 Kj 9 ζ t x y u8 h.b0 h.so v2 ez l n u7 s u5 u1 j;exact p0 Kj 10 ζ t x y v3 o h.b0 h.so v2 ez l n u7 u5 u1 j
     ·obtain u1|u1:=ubS (ubj a) (by decide) 0
      ·rcases h.vCases with j|⟨j,v5,y6,y7,y8,y9⟩
       ·obtain m|m:=step53 r 16;exact p0 Kj 11 ζ t x y u8 h.q.hK v2 v1 l n u7 s u5 j m;exact j0 Kk 1 ζ t x y v3 u8 v2 v1 ay l n u7 u5 u2 u1 j m
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact p0 Kj 12 ζ t x y u8 v2 v1 kz l n u7 s u5 j ve
      ·obtain j|j:=step53 w 0
       ·rcases h.vCases with m|⟨m,v4,w0,w1,w2,w3⟩
        ·exact p0 Kj 13 ζ t x y u8 h.q.hK v2 v1 l n u7 s u5 j m
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m
         exact FQ.f2 l2 1 ya u1 v4
       ·exact p0 Kj 14 ζ t x y v3 o h.b0 h.so v2 v1 ez l n u7 u5 j
     ·exact q0 Kx 1 ζ t x y v3 u8 o h.b0 h.so v2 v1 l n u7 u5 u2 u9
     ·exact q0 Kx 2 ζ t x y v3 u8 o h.b0 h.so v1 l n u7 u5 u2 u9 u6
     ·exact q0 Kx 1 ζ t x y v3 u8 o h.b0 h.so v2 v1 l n u7 u5 u2 u9
     ·exact q0 Kx 3 ζ t x y v3 u8 o h.b0 h.so v1 l n u7 u5 u2 u9 u6
     ·exact q0 Kx 4 ζ t x y v3 o h.b0 h.so v1 ez l n u7 u5 u2 u9 u6
    ·rcases h.fix with v0|⟨v0,u2,u9⟩;exact f0 Yy 1 v6 v0;rcases h.cash67 with u1|⟨u1,v7⟩;exact f0 Yy 1 v6 u1;obtain j|j:=step53 T 10;exact q0 Kx 5 ζ t x y v3 u8 uk l n u7 s u5 v9 u2 v7 j;exact p0 Kj 15 ζ t x y v3 u8 v2 um uk l n u7 s u2 j
  ·exact p0 lj 0 ζ t x y v3 u8 h.cz v2 v1 ut uk ez kwz l n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.pay.pos
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,lr,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact q0 Kx 6 ζ h.q.hL s t x h.b0 h.so h.cz y ut uv uk cm hg ie j m;exact j0 Kk 2 ζ h.q.hL s t x o h.q.ha h.b0 h.so h.cz y h.pay.pole.1 av cm hg l j m;rcases hf with m|m;exact q0 Kx 7 ζ h.q.hL s t x o h.b0 h.so h.cz y um ut cm hg l n m;exact j0 Kk 3 ζ h.q.hL s t x o h.q.ha h.b0 h.so h.cz y h.pay.pole.1 av cm hg j n m;exact q0 Kx 8 ζ s t x o h.b0 h.cz y um ut cm ef gr lr l j n;exact j0 Kk 4 ζ h.q.hL s t x h.cz h.pay.floor ut uv av cm ie gr lr hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hi
  have o:=h.q.hv.1
  have d:=h.pay.pole.1
  have u1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact l0 ki 0 ζ u1 n s o h.q.ha h.b0 h.so h.cz m d av hg hk hL hX wax0 wax1 j;exact j0 Kk 5 ζ u1 n s o h.b0 h.so h.cz m um ut hg hk hL hX wax0 wax1 j
   ·rcases nu with j|j;exact l0 ki 1 ζ u1 n s o h.q.ha h.b0 h.so h.cz m d av hg hk wax0 wax1 wax2 wax3 j;exact j0 Kk 6 ζ u1 n s o h.b0 h.so h.cz m um ut hg hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact l0 ki 2 ζ u1 n s o h.q.ha h.b0 h.so h.cz m d av hg hk wax0 wax1 wax2 wax3 j;exact j0 Kk 7 ζ u1 n s o h.b0 h.so h.cz m um ut hg hk wax0 wax1 wax2 wax3 j
   ·obtain j|j:=step53 w 0
    ·rcases h.vCases with l|⟨l,u0,u7,u8,u9,v0⟩
     ·exact l0 ki 3 ζ u1 s h.cz m d h.oddLimit re ue yn hk g0x0 wax0 wax1 wax2 j l
     ·have vr:=hv l
      exact q0 Kx 9 ζ u1 n s h.cz m d hk g0x0 wax0 wax1 wax2 j l v0 vr
    ·rcases h.uCases with l|⟨l,u0,u7,u8,u9⟩;obtain x|x:=step53 i 0;exact q0 Kx 10 ζ u1 n o h.b0 h.so h.cz m d hk g0x0 wax0 wax1 wax2 j l x;exact q0 Kx 11 ζ u1 n o h.b0 h.so h.cz m d re hk g0x0 wax0 wax1 wax2 l x;exact q0 Kx 12 ζ u1 n s h.cz m uv uk ur hk g0x0 wax0 wax1 wax2 l u0
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact l0 ki 4 ζ n s o h.q.ha h.b0 h.so h.cz m d av cm hk hL lmu xmu g0x0 y j
   ·rcases uca nuq with l|⟨l,u0⟩
    ·exact j0 Kk 8 ζ n s o h.b0 h.so h.cz m um ut cm hk lmu xmu g0x0 y j l
    ·rcases h.bucket hg with x|⟨x,u2⟩|⟨x,u2⟩|⟨x,u2⟩
     ·exact f0 Yy 2 g0x0 x
     ·exact j0 Kk 9 ζ n s o h.b0 h.so h.cz m d un ue hk xmu g0x0 y l u0 u2
     ·obtain u4|u4:=step53 w 0
      ·rcases h.vCases with u3|⟨u3,u6,v1,v2,v3,v4⟩
       ·exact FQ.f19 lk 0 ζ s h.cz m d h.oddLimit re ue yn hk xmu y l u0 x u2 u4 u3
       ·have vr:=hv u3
        exact j0 Kk 10 ζ n s h.cz m d hk xmu y l u0 x u2 u4 u3 v4 vr
      ·rcases h.uCases with u3|⟨u3,u6,v1,v2,v3⟩;obtain u5|u5:=step53 i 0;exact j0 Kk 11 ζ n o h.b0 h.so h.cz m d hk xmu y l u0 x u2 u4 u3 u5;exact j0 Kk 12 ζ n o h.b0 h.so h.cz m d re hk xmu y l u0 x u2 u3 u5;exact j0 Kk 13 ζ n s h.cz m uv uk ur hk xmu y l u0 x u2 u3 u6
     ·exact j0 Kk 14 ζ n s o h.b0 h.so h.cz m d un ue cm hk xmu y l u0 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have n:=h.q.hv.1
  have t:=h.q.hc
  have x:=h.q.hX
  have u0:=h.q.hi
  have u6:=h.q.hv.2
  have u7:=h.q.ha
  have u8:=h.pay.pos
  have u9:=h.q.hL
  have v0:=h.pay.pole.1
  have v2:=high.w2
  have v4:=h.pay.floor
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
   ·exact FQ.f8 Y26 0 n u6 u7 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y26 1 n u6 u7 h.b0 h.so hg hw j wax0
   ·exact j0 Kk 15 ζ t x l n h.b0 h.so h.cz u8 ut av hg la hw j wax0 wax1 wax2
   ·exact j0 Kl 0 ζ t u9 x l u0 n h.b0 h.so h.cz u8 ut av hg la j wax0 wax1
   ·exact j0 Kl 1 ζ t l u0 n h.b0 h.so h.cz u8 ut av hg la j wax0 wax1 wax2 wax3
   ·rcases h.uCases with s|⟨s,o,u3,d,v3⟩;obtain m|m:=h.byR74 21;exact FQ.f9 li 0 l n u6 u7 h.b0 h.so hg j wax0 m;exact j0 Kl 2 ζ t u9 l n u7 h.b0 h.cz u8 v0 hg la j wax0 wax1 wax2 s m;exact j0 Kl 3 ζ t u9 l u0 n h.b0 h.so h.cz u8 um hg j wax0 wax1 wax2 o u3
   ·rcases h.ubv high with ⟨s,o⟩|⟨s,o,u3,d⟩|⟨s,o,u3,d⟩|⟨s,o,u3,d,v3⟩|⟨s,o,u3,d,v3⟩;rcases h.cash67 with m|⟨m,v1⟩;exact f0 Yy 1 s m;exact j0 Kl 4 ζ t x l u0 h.cz v4 un av lm j v2 g0x0 wax0 wax1 wax2 v1;obtain m|m:=h.byR74 20;exact r0 l3 1 l n u6 u7 hg lm m;rcases h.vCases with u1|⟨u1,v5,v7,v8,v9,v6⟩;obtain u2|u2:=step53 a 0;obtain u4|u4:=step53 k 53;obtain u5|u5:=step53 r 42;exact FQ.f5 Y25 0 u7 hg j o m u5;exact FQ.f5 Y25 1 j g0x0 wax0 u2 u4 u5;exact j0 Kl 5 ζ t x l u0 u7 h.cz ut j g0x0 wax0 wax1 wax2 s d u1 u4;obtain u4|u4:=step53 p 158;exact j0 Kl 6 ζ t x l n u6 h.cz ut j g0x0 wax0 wax1 wax2 s o d u4;obtain u5|u5:=step53 i 0;exact j0 Kl 7 ζ t x n h.cz ut j g0x0 wax0 wax1 wax2 s o u3 d u2 u5;exact j0 Kl 8 ζ t x l h.cz ut g0x0 wax0 wax1 wax2 s o m u1 u2 u4 u5;exact j0 Kl 9 ζ t x l u0 h.cz v0 j v2 g0x0 wax0 wax1 wax2 d u1 v5 v6;rcases h.vCases with m|⟨m,v1,y0,y1,y2,y3⟩;obtain u1|u1:=step53 i 0;obtain u2|u2:=step53 k 53;exact FQ.f8 Y26 2 lm j g0x0 wax0 o m u1 u2;exact j0 Kl 10 ζ t x l u0 u7 h.cz ut j g0x0 wax0 wax1 wax2 s d m u2;exact g0 Y4 1 l o m u1;exact r0 l3 2 l u0 v2 u3 m v1;exact j0 Kl 11 ζ t x n u6 h.cz ut ie lm j g0x0 wax0 wax1 wax2 s o d;exact j0 Kl 12 ζ t x l n h.cz ut ie lm j g0x0 wax0 wax1 wax2 s o d
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 Kl 13 ζ t u9 x l n u6 h.cz v0 v4 av lm j v2 g0x0 wax0 wax1
    ·exact j0 Kl 14 ζ t u9 x l n u6 h.cz v0 v4 av lm j v2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kl 15 ζ u9 x l u0 n h.b0 h.cz u8 v0 ut av lm la j g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 l9 0 ζ u9 x l u0 n h.b0 h.cz u8 v0 ut av lm la j g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 l9 1 ζ u9 x l u0 n h.b0 h.cz u8 v0 ut av lm la j g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x151tr1
section ProofsLocalPay72PriceProofA6463x145tr9
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cp:List FQ.C:=[_c [YDO,Xek,VWt,VWs,Y5f] [1,-4,4,4,4]]
private theorem ll:FQ.YKv 5 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[_c [X1,Xdx,Xdy,Y7h,VWQ] [4,4,4,1,4],_c [Xw,VWM,Xbq,Y5I,Y2v,Xek,Xk9] [10,12,-6,1,10,-6,2],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem kj:FQ.YKv 6 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[_c [Xcc,X0,X1,X4a,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X18] [1,hW,12819114530,400,hY,eh,a7,dk,11722186448,4138907626,11722186448,8277812052,-8308082978,ew,eA,eB],_c [Xcc,X0,X1,X4a,X6,Xa,X8,Xk,X1r,Xm,Xf,X2e,X4,Xj,X3r,Xkn] [1,hW,12819114530,400,hY,a7,dk,11722186448,4138907626,11722186448,8277812052,-8308082978,ew,eA,eh,eB],_c [Xcc,X0,X1h,X1,X4a,X6,X3,Xa,X2,Xjh,X3l,X7d,Xi,Xb,Xec,VXG] [2,a8,al,33916044312,bt,aq,am,bj,aK,-15135463,ap,ao,bN,aP,48277812252,16555624104],_c [Xcc,X0,X1h,X1,X4a,X6,X3,Xa,X2,Xjh,X3l,X7d,Xi,Xb,Xec,X4b] [2,a8,al,50471668416,800,aq,am,bj,aK,-4154041489,ap,ao,bN,aP,48277812252,16555624104],_c [Xcc,X0,X1h,Xc,X5,X7,Xe,X3,Xa,X2,Xl,Xjh,X3l,X7d,Xb,X92] [1,hW,ew,16587376251,15829345927,8648457957,12069453263,eh,a7,7930547037,7551529875,3957705787,eA,eB,6453844026,bf],_c [Xcc,X0,X1h,Xc,X1,X6,Xe,X3,Xa,Xjh,X3l,X7d,Xi,Xo,Xec,X52] [6,bZ,bG,33111247408,118303757840,hZ,bt,bF,bH,-4184312615,bI,bJ,kx,dU,bq,dp],_c [Xcc,X0,X1h,Xc,X1,X6,X3,Xa,X17,X1w,Xjh,X3l,X7d,Xi,Xec,VUo] [2,a8,al,16555624104,33916044312,aq,am,bj,15166563244,bt,-15135463,ap,ao,bN,gD,ch],_c [Xcc,X0,X1h,X1,X6,X3,Xa,X8,Xjh,X3l,X7d,X1j,Xel,Xo,X3z,X2o] [1,hW,ew,25235834608,hY,eh,a7,dk,3957705787,eA,eB,39999997000,12069453263,aK,24138906126,bf],_c [Xcc,X0,X1h,X9,X1,X6,X3,Xa,X8,Xjh,X3l,X7d,X1j,Xo,X65,Y5g] [2,a8,al,800,50471669216,aq,am,bj,ch,-4154041689,ap,ao,bN,gD,bt,48277813052],_c [Xcc,X0,X1h,X1q,X1,X6,Xa,X2,Xr,X1w,Xl,X4i,X2i,Xjh,X3r,Xkn] [3,gN,i0,i1,75707502624,10262985918,bK,4430109033,25120842074,13602222082,72416718378,11231215274,j6,11873117361,gT,i2],_c [Xcc,X0,X1h,X1q,X1,X6,X3,Xa,X2,Xr,X1w,Xl,X4i,X2i,VW6,Y7i] [3,gN,i0,i1,75707502624,10262985918,gT,bK,4430109033,25120842074,13602222082,72416718378,11231215274,j6,11873117361,i2]]
private theorem cj:FQ.YKv 15 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[_c [Xcc,X0,X1h,X1q,X9,X5,Xd,X6,X3,Xa,X2,Xf,X5a,X4c,X7d,Xb,Xt2] [2,a8,al,ap,142749847466,918444138158,648111000870,aq,am,bj,aK,175166565644,aK,-35876229837,ao,aP,aK],_c [Xcc,X0,X1h,X1q,X1,X6,X3,Xs,X8,Xk,Xr,Xl,Xm,X4c,X7d,X2q,X5o] [6,bZ,bG,bI,27785572786,20525971836,bF,98899834542,dp,67814900894,38292282890,77018516662,62344591224,-52230488095,bJ,bj,115310821152],_c [Xcc,X0,X1h,X1q,X9,X1,X5,X6,X3,X8,Xk,Xm,Xf,X4c,X7d,X72,X2c] [2,a8,al,ap,24616480715,5318,49377605324,aq,am,ch,ei,gV,cW,aL,ao,a7,aJ],_c [Xcc,X0,X1h,X1q,X9,X5,Xd,X6,X3,Xs,X2,Xm,Xf,X4c,X7d,Xb,X4d] [2,a8,al,ap,38292302890,32966613396,cQ,aq,am,aJ,6020221406,ei,cW,aL,ao,3066815384,a7],_c [Xcc,X0,X1h,X1q,X9,X5,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X4c,X7d,X4o] [2,a8,al,ap,21881310962,22025955656,aq,am,aJ,ch,ei,cQ,gV,dV,aL,ao,a7],_c [Xcc,X0,X1h,X1q,X9,X5,X6,X3,X2,Xl,Xm,Xf,X4c,X7d,Xb,X2z,X45] [2,a8,al,ap,30086804267,16555626786,aq,am,3285056971,cQ,12576037103,32966611514,aL,ao,331650949,8205493305,a7],_c [Xcc,X0,X1h,X1q,X9,X5,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X4c,X7d,X5x] [12,eN,eQ,fb,142228523512,132155733936,j7,eR,cx,17720436132,59045236008,32821941312,124689182448,i9,ij,fh,a7],_c [Xcc,X0,X1h,X1q,X9,X5,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,X4c,X7d,X6x] [24,g6,hx,hB,328219677984,351836729792,hC,hE,cx,35440872264,118090472016,j8,kC,il,fv,hI,a7],_c [Xcc,X0,X1h,X1q,X9,X1,X5,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X54,X2c] [2,a8,al,ap,28451430222,5318,7814544508,gV,aq,am,aK,cW,aL,ao,aP,a7,aJ],_c [Xcc,X0,X1h,X1q,X9,X5,Xg,X6,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,X4d] [2,a8,al,ap,33921753774,13284868060,ei,aq,am,aJ,aK,cQ,cW,aL,ao,aP,a7],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,Xi,X4o] [2,a8,al,ap,1099780554,gV,aq,am,aJ,aK,cQ,dV,aL,ao,aP,19537105160,a7],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X2z,X2v,X2h,Xi,X45] [10,cZ,dA,dB,131259229915,34209953060,di,79305470370,137481439810,-48121852795,dC,64538440260,39885,1367580888,28690539660,125037090380,1367583547],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,Xi,X5x] [12,eN,eQ,fb,17539341064,124689182448,j7,eR,cx,eT,32821941312,i9,ij,fh,dU,117222630960,a7],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,Xs,X2,Xl,Xf,X4c,X7d,Xb,Xi,X6x] [24,g6,hx,hB,78841313088,kC,hC,hE,cx,190333128888,j8,il,fv,hI,154892256624,146920000000,a7],_c [Xcc,X0,X1h,X1q,X1,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X2h,Xi,X57,X2c] [2,a8,al,ap,5318,gD,aq,am,aK,dV,aL,ao,aP,4370542998,25007428712,a7,aJ],_c [Xcc,X0,X1h,X1q,X1,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X2v,X2h,Xi,X4m] [4,31431633348,3513290548,1947767008,10636,52503718556,13683981224,15554648128,gD,54992565288,-19248741118,2592441348,25815376104,a7,11476250431,50014857424,a7]]
private theorem K1:FQ.YKv 16 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X2v,X2h,Xi,X4u,X2c] [260,2043056167620,228363885620,126604855520,4014476818240,889458779560,0xeb67672840,2061942229620,3355704227080,-1251168172670,168508687620,1677999446760,5470312916,704927721300,3688590765840,10940660399,601735803440],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X2,Xf,X4c,X7d,Xb,X2v,X2h,Xi,X59,X2c] [560,4400428668720,491860676720,272687381120,8444584031920,1915757371360,2177650737920,4441106340720,7698960629360,-2694823756520,362941788720,3614152654560,21881283572,1333156223740,7002077061280,10940660399,0xfebb59e1f0],_c [Xcc,X0,X1h,X1q,X1,X6,X3,X8,X4c,X7d,X2v,X2h,X1j,X6t,Xo,X5c,X4b] [2,a8,al,ap,27496287962,aq,am,ch,aL,ao,a7,45542647817,bN,16410986610,gD,70159128532,5614967164],_c [Xcc,X0,X1h,X1q,X9,X1,X5,X6,X3,X2,Xm,Xf,X4c,X7d,Xb,X83,X54] [2,a8,al,ap,38292302890,5318,27496289844,aq,am,6020221406,ei,cW,aL,ao,3066815384,aJ,a7],_c [Xcc,X0,X1h,X1q,X9,X1,Xg,X6,X3,X2,Xm,Xf,X4c,X7d,Xb,X83,X57] [2,a8,al,ap,8133171358,5318,8277816052,aq,am,3357379718,12503714356,dV,aL,ao,403973696,aJ,a7],_c [Xcc,X0,X1h,X1q,X9,X1,X5,X6,X3,X8,Xk,Xm,Xf,X4c,X7d,X2v,X4m] [4,31431633348,3513290548,1947767008,41027468125,10636,54992579688,13683981224,15554648128,5906812044,41563060816,52503718556,54992565288,-19248741118,2592441348,a7,a7],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X8,X2,Xm,Xf,X4c,X7d,X2v,X83,X4u] [260,2043056167620,228363885620,126604855520,1139367661620,966709828440,889458779560,0xeb67672840,166295936160,217646846700,1844295382920,3355704227080,-1251168172670,168508687620,5470312916,601735803440,10940660399],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xm,Xf,X4c,X7d,Xb,X2z,X83,X59] [24,g6,hx,hB,119479371776,77452572868,hC,hE,40288620432,150044508456,329955455544,fv,hI,4847748168,21881283572,j8,a7],_c [Xcc,X0,X1h,X1q,X9,X5,Xd,X6,X3,X2,Xm,Xf,X4c,X7d,Xb,X2z,X73] [2,a8,al,ap,800,16555626786,cQ,aq,am,3285056971,12576037103,32966611514,aL,ao,331650949,8205493305,a7],_c [Xcc,X0,X1h,X1q,X1,X6,X3,X1e,X2,Xf,X16,X4c,X7d,Xb,Xi,X54,X2c] [2,a8,al,ap,5318,aq,am,gV,aK,144637494,49232960630,aL,ao,aP,90651376752,a7,aJ],_c [Xcc,X0,X1h,X1q,X9,X5,X6,X3,Xs,X1e,X2,Xl,Xf,X4c,X7d,Xb,X4d] [2,a8,al,ap,43762626442,13284868060,aq,am,aJ,ei,aK,cQ,cW,aL,ao,aP,a7],_c [Xcc,X0,X1h,X1q,X9,X6,X3,Xs,X1e,X2,Xl,Xf,X4c,X7d,Xb,Xi,X4o] [2,a8,al,ap,21881310962,aq,am,aJ,gV,aK,cQ,dV,aL,ao,aP,19537105160,a7],_c [Xcc,X0,X1h,X1q,X9,X6,X3,X1e,X2,Xl,Xf,X4c,X7d,Xb,X2t,Xi,X45] [22,172873983414,19323098014,10712718544,314543860327,75261896732,85550564704,228596834488,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,bK,143793881450,4376263096],_c [Xcc,X0,X1h,X1q,X9,X6,X3,Xs,X1e,X2,Xl,Xf,X4c,X7d,Xb,Xi,X5x] [12,eN,eQ,fb,142228523512,j7,eR,cx,124689182448,eT,32821941312,i9,ij,fh,dU,117222630960,a7],_c [Xcc,X0,X1h,X1q,X9,X6,X3,Xs,X1e,X2,Xl,Xf,X4c,X7d,Xb,Xi,X6x] [24,g6,hx,hB,328219677984,hC,hE,cx,kC,190333128888,j8,il,fv,hI,154892256624,146920000000,a7],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X1e,X2,X1r,Xf,X4c,X7d,Xb,Xi,X57,X2c] [2,a8,al,ap,27351645150,aq,am,4370537680,15861091415,5318,dV,aL,ao,12907685393,25007428712,a7,aJ]]
private theorem K9:FQ.YKv 16 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xl,Xf,X4c,X7d,Xb,X2t,Xi,X45] [22,172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,bK,143793881450,4376263096],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xl,Xf,X4c,X7d,Xb,X2t,Xi,X4m] [22,172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,bK,143793881450,4376263096],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xf,X4c,X7d,Xb,X2t,Xi,X4u,X2c] [500,3928954168500,439161318500,243470876000,6591745876780,1710497653000,1944331016000,1229392242900,3965273518500,6436445627720,-2406092639750,324055168500,3226922013000,5470312916,7127107244560,21881318139,1312877758840],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xf,X4c,X7d,Xb,X2t,Xi,X59,X2c] [1040,8172224670480,913455542480,506419422080,0xcd60b090e14,3557835118240,4044208513280,1944458957340,8247768918480,0xd01075e2ad0,-5004672690680,674034750480,6711997787040,21881283572,0xbd3b24d0ee0,21881318139,2625755411320],_c [Xcc,X0,X1h,X1q,X1,Xg,X6,X3,Xs,X1e,X2,X4c,X7d,Xb,Xi,X65,X54] [2,a8,al,ap,43907274572,38292302890,aq,am,aJ,20926167902,aK,aL,ao,aP,90940651740,cW,a7],_c [Xcc,X0,X1h,X1q,X1,Xg,X6,X3,Xs,X1e,X2,X4c,X7d,Xb,Xi,X65,X57] [2,a8,al,ap,22025959092,16410987410,aq,am,aJ,31866825642,aK,aL,ao,aP,bN,dV,a7],_c [Xcc,X0,X1h,X1q,X9,X1,X1i,X6,X3,X1e,X2,X4c,X7d,Xb,Xi,X65,X4m] [2,a8,al,ap,16410987410,27496287962,16410986610,aq,am,37337155312,aK,aL,ao,aP,bN,cW,a7],_c [Xcc,X0,X1h,X1q,X9,X1,X6,X3,Xs,X1e,X2,X4c,X7d,Xb,Xi,X65,X4u] [12,eN,eQ,fb,109406582200,132155754552,j7,eR,cx,289666878312,eT,ij,fh,dU,479999964000,i9,a7],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,Xs,X1e,X2,X1r,X4c,X7d,Xb,Xi,X65,X59] [24,g6,hx,hB,262575795360,hC,hE,cx,52446452160,36296058856,308074140064,fv,hI,855186592,959999928000,il,a7],_c [Xcc,X0,X1h,X1q,X1,X6,X3,X8,X4c,X7d,X2q,X2t,X1j,X6t,Xo,X3z,X5c] [150,1178686250550,131748395550,73041262800,1818226372410,513149295900,583299304800,221505451650,-681161921135,97216550550,8133174158,28827705288,5999999550000,2184218810670,2379164111100,3436031521670,5927052401940],_c [Xcc,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,Xs,X2,Xf,X4c,X7d,Xb,X4d] [2,a8,al,ap,28451430222,13284868060,cQ,ei,aq,am,aJ,aK,cW,aL,ao,aP,a7],_c [Xcc,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X1e,X2,Xf,X4c,X7d,Xb,Xi,X4o] [2,a8,al,ap,cQ,16410987410,aq,am,aJ,4370542998,aK,dV,aL,ao,aP,19537105160,a7],_c [Xcc,X0,X1h,X1q,X9,X6,X3,X1e,X2,Xl,Xf,X4c,X7d,Xb,X2y,Xi,X45] [20,157158166740,17566452740,9738835040,309073535975,68419906120,77773240640,207815304080,kL,54703235520,329666115140,-96243705590,12962206740,129076880520,bK,85964474200,3829230209],_c [Xcc,X0,X1h,X1q,Xd,Xg,X6,X3,Xs,X1e,X2,Xf,X4c,X7d,Xb,Xi,X5x] [12,eN,eQ,fb,32821941312,109406582200,j7,eR,cx,15282600248,eT,i9,ij,fh,dU,117222630960,a7],_c [Xcc,X0,X1h,X1q,X9,Xd,Xg,X6,X3,Xs,X2,Xf,X4c,X7d,Xb,Xi,X6x] [24,g6,hx,hB,13197430464,j8,kC,hC,hE,cx,190333128888,il,fv,hI,154892256624,146920000000,a7],_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xl,Xf,X4c,X7d,Xb,X2y,Xi,X45] [20,157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,kL,54703235520,329666115140,-96243705590,12962206740,129076880520,bK,85964474200,3829230209]]
private theorem K6:FQ.YKv 16 Cu=true:=by decide +kernel
@[reducible] private noncomputable def Cv:List FQ.C:=[_c [Xcc,X0,X1h,X1q,X9,Xg,X6,X3,X2,Xl,Xf,X4c,X7d,Xb,X2y,Xi,X4m] [20,157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,kL,54703235520,329666115140,-96243705590,12962206740,129076880520,bK,85964474200,3829230209],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xf,X4c,X7d,Xb,X2y,Xi,X4u,X2c] [380,2986005168060,333762602060,185037865760,5060053745180,1299978216280,1477691572160,967159982100,3013607874060,4896074927400,-1828630406210,246281928060,2452460729880,5470312916,5407849005200,16410989269,0xf1fec58140],_c [Xcc,X0,X1h,X1q,Xg,X6,X3,X1e,X2,Xf,X4c,X7d,Xb,X2y,Xi,X59,X2c] [800,6286326669600,702658109600,389553401600,0xa0ccb1ac3f4,2736796244800,3110929625600,1638807590540,6344437629600,0xa00ca9734a0,-3849748223600,518488269600,5163075220800,21881283572,0x918ff4ef7c0,16410989269,2188129420800],_c [Xcc,X0,X1h,X1q,X1,X6,X3,X8,X4c,X7d,X2q,X2y,X1j,X6t,Xo,X3z,X5c] [10,cZ,dA,dB,130824326590,34209953060,di,dW,-47012333925,dC,221903774,2402308774,399999970000,164833057570,kL,228267998520,433573767180],_c [Xcc,X0,X1h,X1q,X9,X1,X5,X1i,X6,X3,X27,X1r,Xm,Xf,X4c,X7d,X26] [4,31431633348,3513290548,1947767008,72854493928,6068367731,135726646340,8094943592,13683981224,15554648128,711428537,13451857670,17612744258,130250572912,-24497970562,2592441348,dk],_c [Xcc,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X27,X10,X8l,Xm,Xf,X4c,X3r,Xkn] [16,125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,5799120170,5799120170,984468674,124096884381,261102561712,-54675260592,62218592512,10369765392],_c [Xcc,X0,X1h,X1q,X9,X5,Xd,Xg,X6,X3,X27,X10,X8l,Xm,Xf,Xxt,Xkn] [16,125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,62218592512,5799120170,5799120170,984468674,124096884381,261102561712,54675260592,10369765392],_c [Xcc,X0,X1h,Xc,X1,X6,Xe,X3,Xa,X2,Xjh,X3l,X7d,Xi,Xb,X8p,X2z] [6,bZ,bG,144833436756,118303757840,hZ,bt,bF,bH,j6,51676782059,bI,bJ,kx,38723064156,223444378696,bq],_c [Xcc,X0,X1h,Xc,X1,X7,Xe,X3,X2,Xjh,X3l,X7d,Xi,Xb,X8p,X2z,X2v] [12,eN,eQ,273255886902,73873948800,2999963876,44051907548,eR,eT,106088728553,fb,fh,303792333808,dU,567235992532,234385036436,bH],_c [Xcc,X0,X1h,Xc,X1,X7,Xe,X3,X2,Xjh,X3l,X7d,Xi,Xb,X8p,X2z,X2t] [2,a8,al,45542647817,6841995930,2323436936,9165427548,am,aK,20872479933,ap,ao,43338283808,aP,103656546872,29946957956,a7],_c [Xcc,X0,X1h,Xc,X7,X6,Xe,X3,X2,Xjh,X3l,X7d,Xi,Xb,X8p,X2z,X2y] [12,eN,eQ,273255886902,33111281716,8230002360,65933223028,eR,eT,127970044033,fb,fh,216267071888,dU,610998623492,190622405476,bH],_c [Xcc,X0,X1h,Xc,X1,X6,X3,X1w,Xjh,X3l,X7d,Xi,X26,X41,X6i,Xec,Xsj] [2,a8,al,32966610714,20787255024,aq,am,82199571344,5455193407,ap,ao,bN,bj,61418040936,aJ,ei,1422857074],_c [Xls,X3l,X3b,X1,X6,Xe,X4,Xa,X8,X2,Xr,X7j,X3r,Xh,Xmo,X7l,X2g] [6,bG,bI,101748132456,hZ,bt,bF,bH,582395054,8277823012,78610918420,bZ,182417204764,95166563964,4184312615,bJ,bq],_c [Xls,X3b,X1,X6,Xe,X4,Xa,X2,Xr,X7j,X3r,Xh,X46,Xxs,Xo3,Xj,X7l] [6,bI,214635111912,hZ,bt,bF,bH,dp,dU,bZ,69530225308,96331354072,110557399240,1164790108,-4184312615,bG,bJ],_c [Xls,X0,X1,Xg,X6,X4,Xa,X8,X1w,X30,Xh,Xv,X3o,X3f,Xv3,Xx8,VUL] [1,hW,29027475339,1760,hY,eh,a7,dk,fi,3791640811,15861093994,-30270926,12069451503,14695770659,ew,eA,eB],_c [Xls,X0,X3l,X9,X1,X6,Xe,X4,Xa,X8,Xh,X3f,Xo4,X18,Xif,VWm,Xo] [6,bZ,bG,33111270928,292081240224,hZ,bt,bF,bH,dp,kx,88174623954,-4184312615,bI,bJ,bq,eT]]
private theorem Kg:FQ.YKv 16 Cv=true:=by decide +kernel
@[reducible] private noncomputable def Cw:List FQ.C:=[_c [Xls,X0,X3l,X9,X1,X6,Xe,X4,Xa,Xr,X3f,Xo4,X18,Xif,X41,X2d,Y3r] [6,bZ,bG,95166563964,118303757840,hZ,bt,bF,bH,kx,88174623954,-4184312615,bI,bJ,78610917940,dp,bq]]
private theorem lq:FQ.YKv 16 Cw=true:=by decide +kernel
@[reducible] private noncomputable def Cx:List FQ.C:=[_c [Xcc,X0,X1h,Xc,X1,X6,X3,Xa,X2,Xnd,Xjh,X3l,X7d,Xi,Xb,X5o,Xpp,VXH] [2,a8,al,48277812252,50471669216,aq,am,bj,aK,bt,-8292947915,ap,ao,bN,aP,bt,bt,j9],_c [Xls,X3l,X3b,X1,Xd,X6,X4,Xa,X8,X1g,Xr,Xq,X1w,X7j,X3r,Xh,VYw,X2g] [2,al,ap,66648900345,33308003787,aq,am,1078930311,ch,15135463,14939531299,15135463,16737250460,a8,49647567948,31737323451,ao,31661646296],_c [Xls,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X7j,X3r,Xh,Xb3,VYw,X6j] [10,dA,dB,eC,eD,30623484896,j9,di,aJ,dW,eF,bq,cZ,155065755476,eU,eV,dC,bq],_c [Xls,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X7j,X3r,Xh,VW7,X7l,X6j] [10,dA,dB,eC,eD,30623484896,j9,di,aJ,dW,eF,bq,cZ,155065755476,eU,eV,dC,bq],_c [Xls,X3l,X3b,X1,Xd,X6,X4,X8,X1g,Xr,Xq,X7j,Xh,X46,Xxs,X4r,VXZ,X7l] [2,al,ap,67021567622,3979483230,aq,am,ch,bj,28439990826,bj,a8,46486454170,13675724644,13670200408,29684414192,6342173237,ao],_c [Xls,X0,X1,X6,Xe,X4,Xa,X8,X2,Xr,X3r,Xh,Xv,Xj,Xlq,VWT,Xif,X3m] [3,gN,50874066228,1985173466,fi,gT,bK,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,i0,i1,bf,i2,bf],_c [Xls,X0,X1,X6,Xe,X4,Xa,X8,X2,Xr,X3r,Xh,Xv,VWU,Xen,X18,Xsd,X3m] [3,gN,50874066228,1985173466,fi,gT,bK,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,bf,i0,i1,i2,bf],_c [Xls,X0,X1,X6,Xe,X4,Xa,X8,X2,Xr,X3r,Xh,Xv,VWN,Xen,Xi1,VYx,X3m] [3,gN,50874066228,1985173466,fi,gT,bK,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,bf,i0,i1,i2,bf],_c [Xls,X1,X6,Xe,X4,Xa,X8,X2,Xr,X7j,Xh,Xv,VWV,Xks,Xnp,VSL,X3m,Y20] [3,50874066228,1985173466,fi,gT,bK,291197527,4138911506,39305459210,gN,47583281982,-8368625230,i0,i1,11424233790,i2,bf,19946092148],_c [Xls,X1,Xg,X6,X4,Xa,X8,X1w,X30,Xh,Xv,X3o,Xks,Xnp,VSL,X4j,X76,X1s] [1,29027475339,1760,hY,eh,a7,dk,fi,3791640811,15861093994,-30270926,12069451503,eA,3808077930,eB,ew,1783162426,-7857908337],_c [Xls,X1,Xg,X6,X4,Xa,X8,X1w,X30,Xh,Xv,X3o,Xks,VSL,X4j,X76,Xm0,X2n] [1,29027475339,1760,hY,eh,a7,dk,fi,3791640811,15861093994,-30270926,12069451503,eA,eB,ew,1783162426,-1188775151,2619302779],_c [Xls,X1,X6,Xe,X4,Xa,X8,Xk,X1w,X1r,X7j,Xh,Xv,Xks,VSL,X4j,X76,Xqo] [5,172373389682,8827167598,8277808932,19443310160,2735164435,7383515055,24833444396,16555635464,87583279302,20249152035,166888749272,-8429163562,2434708760,3240551685,4391613185,8915812130,19040389650],_c [Xls,X0,X3b,X5,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,X7k,Xn,Xo3,Xj,X7l] [6,bZ,bI,303411179358,68509875980,89035847816,bF,bH,dp,181137053946,92101206130,96027788306,95166563964,125339462606,-92101206130,32055798841,bG,bJ],_c [Xls,X0,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,Xn,Xjw,Xsd] [10,cZ,dA,dB,eC,eD,30623484896,j9,di,aJ,dW,eF,bq,ja,eU,-111722189348,eV,dC],_c [Xls,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,Xn,Xsq,Xj,Xlq,Y7j] [10,cZ,eC,eD,30623484896,j9,di,aJ,dW,eF,bq,ja,eU,-111722189348,eV,dA,dB,dC],_c [Xls,X0,X3l,X1,X7,X4,Xa,X2,Xq,X3r,X39,Xn,Xo4,X18,Xif,Xxu,Xpu,Xi] [2,a8,al,6992159284,18318759660,am,bj,ch,8605125368,12979459690,12580375136,-21185500504,2136145879,ap,ao,44302563124,46234125400,21073368088]]
private theorem Km:FQ.YKv 17 Cx=true:=by decide +kernel
@[reducible] private noncomputable def Cy:List FQ.C:=[_c [Xls,X0,X3b,X9,X1,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X3f,X8c,Xj,X7l,X28] [4,31431633348,1947767008,28169642380,95951892917,13683981224,15554648128,711428537,16225782062,84562505986,41192828798,115447647924,14802924988,124907063292,-24497970562,3513290548,2592441348,dk],_c [Xls,X0,X3b,X6,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X5p,Xgh,Xhm,Xi,VZ9,Y9G] [2,a8,ap,aq,am,aK,25235834608,79863210534,-12633052767,al,ao,aP,25235834608,82193857204,139151879960,54764159392,bj,33916044312],_c [Xls,X0,X3b,X1,X12,X6,X4,X2,Xn,X3f,Xj,X7l,Xb,X3u,Xgh,Xhm,Xi,Xlr] [2,a8,ap,27496287962,5530870722,aq,am,aK,-60541852,29270457614,al,ao,aP,a7,31722187988,41441976952,bN,38497482236],_c [Xls,X0,X3b,X9,X1,X6,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X3u,Xcu,Xi,X5b] [2,a8,ap,118436941424,27496287962,aq,am,aK,38436940384,106265422086,aL,al,ao,aP,a7,86714753436,bN,32966611514],_c [Xls,X0,X3b,X6,X4,X2,Xh,Xn,X3f,X8c,Xj,X7l,Xb,X6c,Xcu,Xi,Xxf,Yw4] [62,487190316894,30190388624,212101708972,241097045984,491693916294,827615206696,1680562752912,4272263286682,-698355519119,54456003494,40182840894,400138329612,1110982526152,955209905220,1652384607304,56958022676,80000006358],_c [Xls,X0,X3b,X9,X1,X6,X4,X2,X3f,X8c,Xj,X7l,Xb,X6c,Xcu,Xi,Xmz,Yw5] [2,a8,ap,30333126328,50471669216,aq,am,aK,29391541318,-4154041689,al,ao,aP,bt,15166563244,bN,bt,bj],_c [Xls,X0,X3b,X1,X6,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,X6c,Xcu,Xi,Xu2,X8a] [6,bZ,bI,187496300678,20525971836,bF,j6,65860903881,219896431716,-28873111677,bG,bJ,38723064156,101953635667,111794508495,292503700396,19681745176,bK],_c [Xls,X0,X3b,X1,X6,X4,X8,Xh,Xn,X3f,X8c,Xj,X7l,X3u,Xcu,X1j,X75,Xo] [2,a8,ap,145933229386,aq,am,ch,118436941424,38436940384,106265422086,aL,al,ao,a7,86714753436,-38436947424,32966611514,gD],_c [Xls,X0,X3b,X1,X12,X6,X4,X2,Xn,X3f,X8c,Xj,X7l,Xb,Xu2,X6b,Xi,Xlr] [8,62863266696,3895534016,236873903800,9840872828,27367962448,31109296256,63444376296,-51403933324,14758298624,28651535473,7026581096,5184882696,51630752208,19681745016,2188131548,383444351976,268596070836],_c [Xls,X0,X3b,X9,X5,X6,X4,X2,Xh,X15,Xn,X3f,X8c,Xj,X7l,Xb,X55,X56] [6,bZ,bI,134703305374,32388063984,20525971836,bF,j6,272388045984,118292303290,308943305256,232892021306,-45284098287,bG,bJ,38723064156,62344591224,bH],_c [Xls,X0,X3l,X3b,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X3f,Xf3,X7l] [2,a8,al,ap,19007164560,1459801612,aq,am,bj,ch,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,6342173237,ao],_c [Xls,X0,X3l,X3b,X9,X1,X6,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X3f,X7l,Xqy] [2,a8,al,ap,19007164560,1459801612,aq,am,bj,ch,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,ao,6342173237],_c [Xls,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xvj,X1s,VSX] [6,bG,bI,26555500322,142486271658,4398278298,24924250134,bF,bH,dp,84969657423,60045407289,80257574175,eV,-25105875690,-55770619580,-47147450022,bJ],_c [Xls,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xm0,X2n,VSX] [6,bG,bI,26555500322,142486271658,4398278298,24924250134,bF,bH,dp,84969657423,60045407289,80257574175,eV,-25105875690,-40054802906,a8,bJ],_c [Xls,X3l,X3b,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,Xh,X15,Xn,Xz0,Xqo,VSX] [6,bG,bI,26555500322,142486271658,4398278298,24924250134,bF,bH,dp,84969657423,60045407289,80257574175,eV,-25105875690,8623169558,bZ,bJ]]
private theorem Kn:FQ.YKv 17 Cy=true:=by decide +kernel
@[reducible] private noncomputable def Cz:List FQ.C:=[_c [Xls,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,X1d,Xj,Xlq,VX9,Xif,X3n] [10,cZ,eC,eD,7330463830,41540416890,di,aJ,dW,eF,bq,ja,eU,23293021066,dA,dB,bf,dC,bf],_c [Xls,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,X1d,VXa,Xen,X18,Xsd,X3n] [10,cZ,eC,eD,7330463830,41540416890,di,aJ,dW,eF,bq,ja,eU,23293021066,bf,dA,dB,dC,bf],_c [Xls,X0,X9,X1,X7,Xe,X4,Xa,X8,Xk,Xq,X3r,Xh,X1d,VXb,Xen,Xi1,VYx,X3n] [10,cZ,eC,eD,7330463830,41540416890,di,aJ,dW,eF,bq,ja,eU,23293021066,bf,dA,dB,dC,bf],_c [Xls,X9,X1,X12,X7,Xe,X4,Xa,X8,Xq,X30,X7j,Xh,X1d,VZS,VZT,Xnp,Y7k,X3n] [1,5795044532,18921995534,5943662986,733046383,4154041689,eh,a7,dk,4702277266,877131138,hW,10066049462,2153875879,ew,eA,14454018182,eB,2661485063]]
private theorem l4:FQ.YKv 18 Cz=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kXi:Rules53 .a 64 ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u2:=h.limit
  have u3:=h.q.hi
  have u6:=h.q.hv.1
  have v2:=h.pay.pos
  have v5:=h.pay.pole.1
  have v7:=h.q.hv.2
  have v9:=h.q.he.2
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,m,u8,y2⟩|⟨j,m,u8,y2,y6⟩|⟨j,m⟩|⟨j,m,u8⟩|⟨j,m⟩|⟨j,m,u8⟩|⟨j,m,u8⟩|⟨j,m⟩
  ·exact p0 cj 0 ζ s u3 h.q.hK h.bi h.cz v2 v5 un ue ezr erz j m u8 y2
  ·exact p0 cj 1 ζ s u3 h.q.hK h.bi v2 v5 un ue ezr erz j m u8 y2 y6
  ·rcases h.fix with l|⟨l,y7,y8⟩
   ·rcases h.noGPay with u5|⟨u5,y1⟩|u5
    ·exact q0 K1 0 ζ s t o d u6 v7 h.bi h.cz v2 ut erz az j m l u5
    ·exact f0 Yy 0 l u5
    ·rcases h.ucJ with ⟨u9,u7⟩|⟨u9,u7⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩
     ·exact f0 Yy 0 l u9
     ·exact q0 K1 1 ζ s t o u3 h.bi h.cz u2 v5 un uv ez ezr j m u5 u7
     ·rcases h.ucM with y|y|y|y|⟨y,v0⟩|y|y|y;exact f0 Yy 0 l y;exact g0 Y1 0 u7 y;exact q0 K1 2 ζ s t o d u3 u6 h.bi h.cz v5 un ezr erz j m u4 y;exact q0 K1 3 ζ s t o d u6 v7 h.bi h.cz u2 ut ezr erz j m l y;exact q0 K1 4 ζ s t o d u6 h.bi h.cz u2 v5 un ez ezr erz j m v0;exact q0 K1 5 ζ s t o d u6 h.bi h.cz ut ez ezr erz j m l v6 y;exact q0 K1 6 ζ s t o d u6 h.bi h.cz u2 v5 un ez ezr erz j m y;exact q0 K1 7 ζ s t o d u6 h.bi h.cz u2 v5 un ez ezr erz j m y
     ·rcases h.zero66 with y|y|y|y
      ·exact f0 Yy 0 l y
      ·exact g0 Y1 0 u7 y
      ·rcases h.vCases with u1|⟨u1,y0,w2,w3,w4,y9⟩
       ·rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K1 8 ζ s t o d u3 u6 u0 h.bi h.cz ut erz j m l x n;exact q0 K1 9 ζ s t o d u6 u0 h.bi h.cz u2 ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 v1;exact q0 K1 11 ζ s t o u0 h.bi h.cz ut erz j m l v6 u4 y u1 n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K1 14 ζ s t o u3 u0 h.bi h.cz ut erz j m l y u1 v3 n;exact q0 K1 9 ζ s t o d u6 u0 h.bi h.cz u2 ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 v1;exact q0 K1 11 ζ s t o u0 h.bi h.cz ut erz j m l v6 u4 y u1 n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;exact q0 K1 15 ζ s t o u3 u0 h.bi h.cz ut erz j m l u4 y u1 x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K9 0 ζ s t o u0 h.bi h.cz ut erz j m l u4 y u1 x n;exact q0 K1 9 ζ s t o d u6 u0 h.bi h.cz u2 ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 v1;exact q0 K1 11 ζ s t o u0 h.bi h.cz ut erz j m l v6 u4 y u1 n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K9 1 ζ s t o u0 h.bi h.cz ut erz j m l u4 y u1 x n;exact q0 K1 9 ζ s t o d u6 u0 h.bi h.cz u2 ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 v1;exact q0 K1 11 ζ s t o u0 h.bi h.cz ut erz j m l v6 u4 y u1 n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l u1 n
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u1
        exact q0 K9 2 ζ s t o u3 h.bi h.cz v5 j m u4 y u1 y0 y9 vr vw
      ·rcases h.zero67 with u1|u1|u1|⟨u1,y0⟩|u1|u1|u1;exact f0 Yy 0 l u1;exact g0 Y1 0 u7 u1;exact q0 K9 3 ζ s t o d u3 u6 h.bi h.cz ut ezr erz j m l y u1;exact q0 K9 4 ζ s t o d u3 u0 h.bi h.cz ut ezr erz j m l y y0;exact q0 K9 5 ζ s t o d u3 u6 h.bi h.cz v5 un ezr erz j m u4 u1;exact q0 K9 6 ζ s t o d u0 h.bi h.cz v5 ut ezr erz j m u4 y u1;exact q0 K9 7 ζ s t o d u0 h.bi h.cz ut ezr erz j m l v6 y u1
     ·exact q0 K9 8 ζ s t o d u6 v7 h.bi h.cz ut ezr erz j m l v6 u4
     ·rcases h.vCases with y|⟨y,v0,v4,v8,y4,y3⟩
      ·rcases h.neg hz with u1|⟨u1,y0⟩;rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K9 9 ζ s t o u3 h.bi h.cz re ut erz hz.hw j m l y x n;exact q0 K9 10 ζ s t o d u6 h.bi h.cz u2 re ut ez erz j m l n;exact q0 K9 11 ζ s t o d h.bi h.cz u2 re ut ez erz j m l y v1;exact q0 K9 12 ζ s t o d h.bi h.cz re ut ez erz j m l u4 y n;exact q0 K9 13 ζ s t o d h.bi h.cz u2 re ut ez erz j m l y n;exact q0 K9 14 ζ s t o d h.bi h.cz u2 re ut ez erz j m l y n;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K9 15 ζ s t o u0 h.bi h.cz re ut ue erz j m l y v3 n;exact q0 K9 10 ζ s t o d u6 h.bi h.cz u2 re ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v1;exact q0 K6 0 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;exact q0 K6 1 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K6 2 ζ s t o u0 h.bi h.cz re ut erz j m l u4 y x n;exact q0 K9 10 ζ s t o d u6 h.bi h.cz u2 re ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v1;exact q0 K6 0 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;exact q0 K6 3 ζ s t o u0 h.bi h.cz re ut erz j m l u4 y x n;exact q0 K9 10 ζ s t o d u6 h.bi h.cz u2 re ut ez erz j m l n;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v1;exact q0 K6 0 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y n;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y n;rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;exact q0 K6 4 ζ s t o u3 u0 h.bi h.cz u2 re ut j m l y u1 x;exact q0 K6 5 ζ s t o u3 u0 h.bi h.cz u2 re ut j m l y u1 v3;exact q0 K6 6 ζ s t o d u3 h.q.ha h.bi h.cz re ut j m l y u1 x;exact q0 K6 7 ζ s t o d u3 h.bi h.cz u2 re ut j m l y u1 x;exact q0 K6 8 ζ s t o u0 h.bi h.cz u2 re ut ue j m l y u1 x
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact q0 K6 9 ζ s t o u3 h.bi h.cz v5 j m u5 u4 y v0 y3 ve vr
     ·rcases h.vCases with y|⟨y,v0,v4,v8,y4,y3⟩
      ·rcases h.zero67 with u1|u1|u1|⟨u1,y0⟩|u1|u1|u1;exact f0 Yy 0 l u1;exact g0 Y1 0 u7 u1;rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;exact q0 K9 9 ζ s t o u3 h.bi h.cz re ut erz hz.hw j m l y u1 x;exact q0 K6 10 ζ s t o d u6 v7 u0 h.bi h.cz u2 ut erz j m l x;exact q0 K6 11 ζ s t o v7 u0 h.bi h.cz u2 re ut erz j m l y v3;exact q0 K6 12 ζ s t o d h.bi h.cz re ut ez erz j m l u4 y x;exact q0 K6 13 ζ s t o v7 u0 h.bi h.cz u2 re ut erz j m l y x;exact q0 K6 14 ζ s t o d v7 u0 h.bi h.cz u2 ut erz j m l y x;rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;exact q0 K9 15 ζ s t o u0 h.bi h.cz re ut ue erz j m l y y0 x;exact q0 K6 10 ζ s t o d u6 v7 u0 h.bi h.cz u2 ut erz j m l x;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v3;exact q0 K6 15 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y x;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x;exact q0 Kg 0 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y u1;rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;exact q0 Kg 1 ζ s t o u0 h.bi h.cz re ut erz j m l u4 y u1 x;exact q0 K6 10 ζ s t o d u6 v7 u0 h.bi h.cz u2 ut erz j m l x;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v3;exact q0 K6 15 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y x;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x;rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;exact q0 Kg 2 ζ s t o u0 h.bi h.cz re ut erz j m l u4 y u1 x;exact q0 K6 10 ζ s t o d u6 v7 u0 h.bi h.cz u2 ut erz j m l x;exact q0 K1 10 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y v3;exact q0 K6 15 ζ s t o d u0 h.bi h.cz ut ez erz j m l u4 y x;exact q0 K1 12 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x;exact q0 K1 13 ζ s t o d u0 h.bi h.cz u2 ut ez erz j m l y x
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact q0 Kg 3 ζ s t o u3 h.bi h.cz v5 j m u5 u4 y v0 y3 ve vr
   ·rcases h.cash67 with u5|⟨u5,y1⟩;exact f0 Yy 1 l u5;exact q0 Kg 4 ζ s t o d u3 u6 h.q.ha h.bi h.cz w0 ue ezr erz j m y1
  ·exact q0 Kg 5 ζ s t o d u6 v7 u0 h.bi w0 av rb ezr erz j m u8
  ·exact q0 Kg 6 ζ s t o d u6 v7 u0 h.bi h.cz w0 av rb ezr erz j m
  ·rcases h.vCases with l|⟨l,y7,y8,w1,w5,y5⟩
   ·rcases h.fix with u5|⟨u5,y1,w6⟩;obtain u9|u9:=h.byR74 7;exact r0 kj 0 u6 ez kwz j u9;rcases h.ucJ with ⟨y,v0⟩|⟨y,v0⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩;exact f0 Yy 0 u5 y;obtain u1|u1:=ubS (ubj a) (by decide) 0;obtain x|x:=step53 r 16;exact p0 cj 2 ζ s t u3 h.q.hK h.bi h.cz v2 ut j m u8 l u5 u9 x;exact j0 Km 0 ζ s t v9 u3 h.bi h.cz v2 ut ay j m u8 l u5 v0 u1 x;obtain x|x:=step53 w 0;exact p0 cj 3 ζ s t u3 h.q.hK h.bi h.cz v2 ut j m u8 l u5 u9 x;exact p0 cj 4 ζ s t v9 u6 h.b0 h.so h.cz v2 ut ez j m u8 u5 x;exact q0 Kg 7 ζ s t v9 u3 h.bi h.so h.cz v2 ut j m u8 l u5 v0 v4;exact q0 Kg 8 ζ s t v9 u3 h.b0 h.so h.cz ut j m u8 l u5 v0 v4 v8;exact q0 Kg 7 ζ s t v9 u3 h.bi h.so h.cz v2 ut j m u8 l u5 v0 v4;exact q0 Kg 9 ζ s t v9 u3 h.b0 h.so h.cz ut j m u8 l u5 v0 v4 v8;exact q0 Kg 10 ζ s t v9 h.b0 h.bi h.so h.cz ut j m u8 l u5 v0 v4 v8;rcases h.cash67 with u9|⟨u9,u7⟩;exact f0 Yy 1 u5 u9;rcases h.uCases with y|⟨y,v0,v4,v8,y4⟩;obtain u1|u1:=h.byR74 7;exact r0 kj 0 u6 ez kwz j u1;obtain x|x:=h.byT74 0;exact FQ.f2 Y27 0 u5 y x;exact p0 cj 5 ζ s t v9 u3 h.bi h.so h.cz v2 j m u8 l y u1 x;obtain u1|u1:=h.byR74 7;exact r0 kj 0 u6 ez kwz j u1;obtain x|x:=step53 T 10;exact q0 Kg 11 ζ s t v9 u3 h.bi h.cz uk j m u8 l u7 y v4 u1 x;exact p0 cj 6 ζ s t v9 u3 h.bi h.cz v2 um uk j m u8 l u1 x
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
    rcases h.neg hz with u5|⟨u5,y1⟩;exact p0 cj 7 ζ s t u3 h.bi h.cz v2 v5 j m u8 l w1 y5 ve u5;obtain u9|u9:=h.byR74 8;exact FQ.f5 ll 0 j l ve y1 u9;exact p0 cj 8 ζ s t d u3 h.bi h.cz v2 v5 j m u8 l y5 u5 u9
  ·exact p0 cj 9 ζ s t o u3 h.bi v2 ut uv uk ez kz kwz j m u8
  ·exact p0 cj 10 ζ s t o u3 h.bi h.cz v2 ut uv uk ez kz kwz j m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hi
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,lr,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact j0 Km 1 ζ h.q.hL s t h.q.hv.2 h.bi h.cz x y h.pay.floor uv av uk cm hg ie j m;exact j0 Km 2 ζ h.q.hL s h.q.he.1 t h.b0 h.so h.cz x y un av cm hg ie l j m;rcases hf with m|m;exact q0 Kg 12 ζ h.q.hL s t h.bi h.so h.cz x y ut uv cm hg ie l n m;exact j0 Km 3 ζ h.q.hL s h.q.he.1 t h.b0 h.so h.cz x y un av cm hg ie j n m;exact q0 Kg 13 ζ s t h.bi h.so h.cz x ut uv cm hg ie gr lr l j n;exact j0 Km 4 ζ h.q.hL s t h.q.hv.2 h.bi h.cz y h.pay.floor uv av cm ie gr lr hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have u1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact l0 l4 0 ζ s u1 l h.b0 h.so h.cz m n un av hg ie hs hL hX wax0 wax1 j;exact j0 Km 5 ζ s l h.bi h.so h.cz m n ut uv hg ie hk hL hX wax0 wax1 j;rcases nu with j|j;exact l0 l4 1 ζ s u1 l h.b0 h.so h.cz m n un av hg ie hs wax0 wax1 wax2 wax3 j;exact j0 Km 6 ζ s l h.bi h.so h.cz m n ut uv hg ie hk wax0 wax1 wax2 wax3 j;rcases nu with j|j;exact l0 l4 2 ζ s u1 l h.b0 h.so h.cz m n un av hg ie hs wax0 wax1 wax2 wax3 j;exact j0 Km 7 ζ s l h.bi h.so h.cz m n ut uv hg ie hk wax0 wax1 wax2 wax3 j;exact q0 Kg 14 ζ s l h.q.hr h.bi h.cz m n uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact l0 l4 3 ζ u1 l h.q.ha h.b0 h.so h.cz m n av ur cm ie hs lmu xmu g0x0 y j;rcases uca nuq with x|⟨x,u0⟩;exact j0 Km 8 ζ l h.bi h.so h.cz m n ut uv cm ie hk lmu xmu g0x0 y j x;rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact f0 Yy 2 g0x0 o;exact j0 Km 9 ζ l h.q.hr h.bi h.cz m n uk ur ie hk rv xmu g0x0 y x u0 d;exact j0 Km 10 ζ l h.q.hr h.bi h.cz m n uk ur ie hk rv xmu y x u0 o d;exact j0 Km 11 ζ l h.bi h.so h.cz m n un uk ue cm ie hk xmu y x u0 d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have s:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hi
  have o:=h.q.he.1
  have u2:=h.q.hv.1
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u6:=h.pay.pole.1
  have v1:=h.q.hv.2
  have v2:=h.q.ha
  have v5:=h.q.he.2
  have v6:=high.w2
  have y6:=h.pay.floor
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
   ·exact FQ.f8 Y29 0 u2 v1 v2 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y29 1 u2 v1 v2 h.b0 h.so hg hw j wax0
   ·exact j0 Km 12 ζ s t u2 h.b0 h.so h.cz u3 u6 un av hg ie hw j wax0 wax1 wax2
   ·exact j0 Km 13 ζ s u4 t o x h.b0 h.so h.cz u3 u6 un av hg ie j wax0 wax1
   ·exact j0 Km 14 ζ s o x h.b0 h.so h.cz u3 u6 un av hg ie j wax0 wax1 wax2 wax3
   ·obtain n|n:=h.byR74 22;obtain l|l:=step53 r 44;exact FQ.f8 Y29 2 u2 v1 v2 h.b0 h.so hg j wax0 l;rcases h.vCases with m|⟨m,v4,y1,v8,y2,v9⟩;exact j0 Km 15 ζ s u4 x h.b0 h.cz u3 ut av hg la j wax0 wax1 wax2 n l m;exact r0 kj 1 v5 hg j wax0 n v4 v8;rcases h.uCases with l|⟨l,v0,y0,y3,y4⟩;exact q0 Kg 15 ζ s u4 o x h.bi h.so h.cz u3 u6 ie g0x0 wax0 wax1 wax2 n l;obtain m|m:=step53 r 46;exact FQ.f9 Y2a 0 u2 h.b0 h.so hg ie j wax0 n y0 m;exact q0 lq 0 ζ s u4 o x h.bi h.so h.cz u3 uv g0x0 wax0 wax1 wax2 l v0 m
   ·rcases h.ubv high with ⟨n,d⟩|⟨n,d,u7,u0⟩|⟨n,d,u7,u0⟩|⟨n,d,u7,u0,y5⟩|⟨n,d,u7,u0,y5⟩;rcases h.cash67 with l|⟨l,v0⟩;exact f0 Yy 1 n l;exact j0 Kn 0 ζ s t o x h.bi h.cz y6 av ie lm j v6 g0x0 wax0 wax1 wax2 v0;obtain l|l:=h.byR74 21;obtain m|m:=step53 r 42;exact FQ.f7 Y28 0 u2 v1 v2 hg lm j d m;rcases h.vCases with u1|⟨u1,u8,v7,v3,y8,y9⟩;obtain u9|u9:=step53 p 158;exact FQ.f9 Y2a 1 v5 u2 v1 j g0x0 wax0 d u0 l u9;obtain u5|u5:=step53 k 53;exact j0 Kn 1 ζ s t h.bi h.cz ut j g0x0 wax0 wax1 wax2 n u7 l m u1 u9 u5;exact j0 Kn 2 ζ s t x v2 h.bi h.cz ut j g0x0 wax1 wax2 n u0 l m u1 u5;exact FQ.f7 Y28 1 v5 v1 hg j v6 l u1 u8;rcases h.vCases with m|⟨m,v4,y1,v8,y2,v9⟩;rcases h.ueM high with ⟨u1,u8⟩|u1|⟨u1,u8,v7,v3⟩|⟨u1,u8,v7,v3⟩;exact f0 Yy 0 n u1;exact j0 Kn 3 ζ s t o x h.bi h.cz ut j g0x0 wax0 wax1 wax2 n u0 l m u1;obtain u9|u9:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y27 1 ay u8 u9;obtain u5|u5:=step53 p 189;exact j0 Kn 4 ζ s t h.bi h.cz ut ie j g0x0 wax0 wax1 wax2 n d l m v3 u5;exact j0 Kn 5 ζ s t o x h.bi h.cz ut g0x0 wax0 wax1 wax2 n d l m u8 u5;exact j0 Kn 6 ζ s t x h.bi h.cz ut j g0x0 wax0 wax1 wax2 n d l m v7 v3;exact j0 Kn 7 ζ s t x h.bi h.cz u6 ie j g0x0 wax0 wax1 wax2 u0 l m v4 v9;rcases h.vCases with l|⟨l,v0,y0,y3,y4,w0⟩;obtain m|m:=step53 k 53;exact FQ.f8 Y29 3 v5 lm j g0x0 wax0 d l m;exact j0 Kn 8 ζ s t x v2 h.bi h.cz ut j g0x0 wax0 wax1 wax2 n u7 u0 l m;exact r0 kj 2 v5 x v6 u7 l v0;exact j0 Kn 9 ζ s t o u2 h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 n d u0;exact j0 Kn 9 ζ s t o u2 h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 n d u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 Kn 10 ζ s u4 t o x h.bi h.cz y6 ut av ie lm j v6 g0x0 wax0 wax1
    ·exact j0 Kn 11 ζ s u4 t o x h.bi h.cz y6 ut av ie lm j v6 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kn 12 ζ u4 t o x h.b0 h.so h.cz u3 u6 un av ie lm j g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kn 13 ζ u4 t o x h.b0 h.so h.cz u3 u6 un av ie lm j g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kn 14 ζ u4 t o x h.b0 h.so h.cz u3 u6 un av ie lm j g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x145tr9
section ProofsLocalPay71PriceProofA6463x183
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C10:List FQ.C:=[_c [Xw,VYZ,VZ0] [2,1,1],_c [Xw,Xho,Xq9] [1,1,1]]
private theorem l6:FQ.YKv 2 C10=true:=by decide +kernel
@[reducible] private noncomputable def C11:List FQ.C:=[_c [X1,Xdx,Xdy,YDP,Y2g] [4,4,4,1,4],_c [Xw,Xur,Xbq,Y0C,Y0D,Xek,Xk9] [10,12,-6,1,10,-6,2],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem kk:FQ.YKv 6 C11=true:=by decide +kernel
@[reducible] private noncomputable def C12:List FQ.C:=[_c [X1,X7,X22,X1f,X4f,X5s,X5t,VZM,X5u] [1,51,43,2,2,1,4,-1,1],_c [X1,X1y,X5,X1f,X3k,Xg5,X4l,X40,VZ4] [14,6,1,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,Xg5,X4l,X40,VZ5] [14,6,1,2,2,2,5,-1,1]]
private theorem l7:FQ.YKv 8 C12=true:=by decide +kernel
@[reducible] private noncomputable def C13:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,Xzp,Xhl,VZ6,VZ7] [10,14,6,6,2,2,12,-6,1,10],_c [X1,X7,X5,Xiy,Xg5,Xob,Xoc,VWl,Y0X,Y0Y] [14,6,2,2,12,6,-6,1,16,6],_c [Xw,X7,X22,X1f,X4f,Xg5,Xmf,VWl,Y3q,Xkw] [10,14,6,2,2,12,-6,1,10,6]]
private theorem l8:FQ.YKv 9 C13=true:=by decide +kernel
@[reducible] private noncomputable def C14:List FQ.C:=[_c [Xc7,X0,X1,X4a,X7,X3,Xa,Xk,X2,X1r,Xm,Xf,X2e,X4,Xj,X18] [1,el,13610177008,16000,2156441233,30000000100,aI,12174556685,1352544232,8702838480,9469468221,5530530279,-6312631538,1241315727,1691468797,352309526],_c [Xc7,X0,X1,X4a,X7,Xa,Xk,X2,X1r,Xm,Xf,X2e,X4,Xj,X2w,X7i] [1,el,13610177008,16000,2156441233,aI,12174556685,1352544232,8702838480,9469468221,5530530279,-6312631538,1241315727,1691468797,30000000100,352309526],_c [Xc7,X0,X11,X9,X1,X7,X3,Xa,X2,Xtj,X21,X4s,Xb,Xis,Xi,X4b] [2,aZ,a_,32000,55687123534,bl,aY,ci,bO,-3156323769,b7,b9,cy,47405705960,59999994000,jc],_c [Xc7,X0,X11,Xc,X5,X7,Xe,X3,Xa,X2,Xl,Xtj,X21,X4s,Xb,X92] [2,aZ,a_,31984238554,50232853326,28015735446,23702852980,aY,ci,bO,15421435406,kb,b7,b9,cy,c9],_c [Xc7,X0,X11,X1,X7,X3,Xa,X8,Xtj,X21,X4s,X2o,X1j,Xel,Xo,X3z] [2,aZ,a_,55687123534,bl,aY,ci,eo,kb,b7,b9,c9,59999994000,23702852980,cB,47405673960],_c [Xc7,X0,X11,X1,X7,X3,Xa,X2,X2i,Xtj,X21,X4s,Xb,Xis,X65,Xi] [2,aZ,a_,55687091534,bl,aY,ci,bO,32000,-3156315769,b7,b9,cy,47405673960,jc,59999994000],_c [Xc7,X0,X11,X1,X7,X3,Xa,X8,X4i,Xtj,X21,X4s,Xhc,X1j,Xo,X3z] [2,aZ,a_,44626030976,bl,aY,ci,eo,jc,kb,b7,b9,cB,1533195482,cB,47405673960],_c [Xc7,X0,X11,Xc,X1,X7,Xe,X3,Xa,Xtj,X21,X4s,X2d,Xi,Xo,Xis] [3,bP,aU,11061044558,hJ,bu,bm,aT,aN,je,aV,aW,aX,67877805884,bQ,c9],_c [Xc7,X0,X11,Xc,X1,X7,X3,Xa,X17,X1w,Xtj,X21,X4s,Xi,Xis,VWv] [4,dj,dD,22122121116,89252061952,dF,cU,3634461740,39746687832,22122185116,-782101259,dH,dI,119999988000,72689226804,5410176928],_c [Xc7,X0,X11,X1m,Xc,X1,X7,Xa,X2,Xr,X1w,Xl,X2i,Xtj,X2w,X7i] [2,aZ,a_,b7,7279023876,48408067658,bl,ci,eo,19873343916,jc,40126650084,cB,kb,aY,b9],_c [Xc7,X0,X11,X1m,Xc,X1,X7,X3,Xa,X2,Xr,X1w,Xl,X2i,VZO,YDQ] [2,aZ,a_,b7,7279023876,48408067658,bl,aY,ci,eo,19873343916,jc,40126650084,cB,kb,b9]]
private theorem cq:FQ.YKv 15 C14=true:=by decide +kernel
@[reducible] private noncomputable def C15:List FQ.C:=[_c [Xc7,X0,X11,X1m,X9,X5,X1i,X7,X3,X27,Xm,Xf,X5a,X1u,X4s,X26,Y3d] [124,441208700444,153923150148,209742130828,3427089352708,8250907677632,299926661137,267398712892,3720000012400,45638521072,891937737826,5093515914990,80860824275,-957267044502,43686381224,67029792868,100403686704],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X1i,X7,X3,X27,Xm,Xf,X1u,X4s,Y3e] [2,aZ,a_,b7,2746638145,70185064904,33514896434,13608471685,ci,bl,aY,ci,cy,32867862998,-6790785509,b9,eo],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,X10,Xl,Xm,Xf,X5a,X1u,X4s,X2q,X26] [6,dY,ep,dZ,162036018040,352062105696,e5,dL,20288151486,65034392610,13940611134,209429160666,6970311564,-41166722327,es,1140958754,2028816348],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,Xs,X2,Xl,Xm,X1u,X4s,X2q,Xb,X5o] [12,cF,cH,cN,30638014072,45933613344,hN,cs,229917333648,45933625338,233799534264,63100214868,-126391124951,cT,3634461740,29703094554,284434259748],_c [Xc7,X0,X11,X1m,X5,X7,X3,X8,Xk,Xm,Xf,X16,X1u,X4s,X2z,X72,X2c] [2,aZ,a_,b7,7552890870,bl,aY,eo,35124373984,35734493693,7128103092,46741789572,eH,b9,fk,aI,jg],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X27,X2,Xl,Xf,X1u,X4s,Xb,X4d] [36,128092848516,44687366172,60892876692,1519152998328,1328004189320,77631884388,0xfb75043e10,163550754312,3998,327101520618,374297070180,1180404263880,-220364594148,12683142936,278409928266,16355075831],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,Xs,X8,Xk,Xl,Xm,X1u,X4s,X89,X4o] [40,dM,e6,e7,258831518950,117555963770,e8,dJ,474057099580,ji,349556017660,123551594300,538224142850,dK,e9,14616700629,3555608071],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X2,Xf,X1u,X4s,Xb,X2z,X45] [2,aZ,a_,b7,36344653398,37433397560,jg,4543073177,bl,aY,bO,38319555608,eH,b9,cy,13629231525,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X5x] [12,cF,cH,cN,197455132852,115566533160,eJ,hN,cs,cO,im,g7,175400407548,io,cT,jk,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X1u,X4s,Xb,X6x] [24,jl,jm,jo,218068136376,376511535920,ip,iu,jp,iy,cO,218067680412,423490049896,i7,kc,185606618844,aI],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X8,Xk,Xm,X16,X1u,X4s,X2v,X54,X2c] [40,dM,e6,e7,420251517965,108588736770,e8,dJ,ji,719472526020,723182397030,843235333400,dK,e9,fk,jr,298804346940],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X2v,X4d] [40,dM,e6,e7,1687947645985,1475559979360,e8,dJ,181723126980,363446134020,415885566900,1311560213240,dK,e9,309344364740,1999,bO],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X8,Xk,Xl,Xm,X1u,X4s,X89,X4o] [40,dM,e6,e7,376387482720,235111927540,e8,dJ,474057099580,ji,584667945200,123551594300,655780106620,dK,e9,14616700629,3555608071],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X8,Xk,Xl,Xm,X16,X1u,X4s,X2v,X45] [4,dj,dD,dH,26870620999,6225050098,dF,cU,5410176928,23894509208,23416251988,48291868006,58466802516,eK,dI,aI,aI],_c [Xc7,X0,X11,X1m,X9,X7,X3,Xs,X8,X2,Xl,Xm,Xf,X16,X1u,X4s,X5x] [12,cF,cH,cN,139671866272,hN,cs,cO,16230518790,11994,g7,eJ,8583312756,166817094792,io,cT,aI],_c [Xc7,X0,X11,X1m,X9,X7,X3,Xs,X8,X2,Xl,Xm,Xf,X16,X1u,X4s,X6x] [24,jl,jm,jo,279343732544,jp,iy,cO,32461037580,23988,ip,iu,17166625512,406323424384,i7,kc,aI]]
private theorem K4:FQ.YKv 16 C15=true:=by decide +kernel
@[reducible] private noncomputable def C16:List FQ.C:=[_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2v,X57,X2c] [40,dM,e6,e7,50704146875,828641613140,e8,dJ,113951699300,249494434720,350505505280,dK,e9,59849930020,fk,jr,298804346940],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X4o] [2,aZ,a_,b7,29880470692,19261088860,18172304702,bl,aY,fo,bO,jg,29233401258,eH,b9,cy,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2v,X45] [4,dj,dD,dH,37045555509,20349869020,54516918104,dF,cU,cB,23416251988,58466802516,eK,dI,eW,aI,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X6x] [24,jl,jm,jo,467599500504,376511535920,iu,jp,iy,cO,218067680412,ip,423490049896,i7,kc,185606618844,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2v,X4m] [4,dj,dD,dH,37045555509,20349869020,54516918104,dF,cU,cB,23416251988,58466802516,eK,dI,eW,aI,aI],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2v,X4u,X2c] [260,925115017060,322742089020,439781887220,421963797460,5016623114320,560674720580,7800000026000,494321131390,1868078739740,2031920870260,-1591522155470,91600476760,142659631070,44210532332,jr,1819045798080],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2v,X59,X2c] [560,1992555421360,695136807120,947222526320,586675599220,0xa1a5775a780,1207607090480,0xf478e091ac0,1595323790200,3492922086080,4907077073920,-3427893873320,197293334560,837899020280,106593373364,jr,3690531029040],_c [Xc7,X0,X11,X1m,X9,X7,X3,Xs,X2,Xl,Xf,X16,X1u,X4s,Xb,X59,X4d] [240,853952323440,297915774480,405952511280,5701006077760,517545895920,7200000024000,0xfddd3b12e0,2180676804120,2495313641280,3442681101480,4426680337880,-1469097374280,84554286240,1856066188440,1999,eJ],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2z,X73] [2,aZ,a_,b7,16251239167,37433397560,4543073177,bl,aY,bO,jg,38319555608,eH,b9,cy,13629231525,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xf,X1u,X4s,Xb,X2t,X54,X2c] [80,284650774480,99305258160,135317503760,1578204263415,831455525300,1663542267600,172515298640,2400000008000,726892268040,1920633186680,-489699124760,28184762080,618688729480,fk,30490554403,773230583790],_c [Xc7,X0,X11,X1m,X9,X5,Xd,X7,X3,Xs,X2,Xf,X1u,X4s,Xb,X2t,X4d] [20,71162693620,24826314540,33829375940,636030834645,737779689830,207942783450,43128824660,600000002000,90861683430,181723067010,655779946700,-122424781190,7046190520,154672182370,1999,9086152351],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2t,X45] [22,jt,ju,jw,451348261337,329991984010,iz,jx,iQ,199895373711,iR,kN,i8,kg,170139400607,aN,kh],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X8,Xk,Xm,X16,X1u,X4s,Xp2,X57,X2c] [40,dM,e6,e7,197055721800,478136107860,e8,dJ,ji,473107611960,599999940000,350505505280,dK,e9,fk,jr,298804346940],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,Xp2,X4d] [40,dM,e6,e7,1687947695960,1475559979360,e8,dJ,181723126980,363446134020,415885566900,1311560213240,dK,e9,309344364740,1999,bO],_c [Xc7,X0,X11,X1m,X9,Xd,Xg,X7,X3,Xs,X8,Xk,Xm,X1u,X4s,X89,X4o] [40,dM,e6,e7,135279924650,123551594300,117555963770,e8,dJ,474057099580,ji,349556017660,538224142850,dK,e9,14616700629,3555608071],_c [Xc7,X0,X11,X1m,X9,Xd,X7,X3,X8,X2,Xm,Xf,X16,X1u,X4s,X2t,X45] [22,jt,ju,jw,84873648598,iR,jx,iQ,29755951115,21989,iz,29365304911,364891343727,i8,kg,aN,kh]]
private theorem K2:FQ.YKv 16 C16=true:=by decide +kernel
@[reducible] private noncomputable def C17:List FQ.C:=[_c [Xc7,X0,X11,X1m,X9,Xd,X7,X3,Xs,X8,X2,Xm,Xf,X16,X1u,X4s,X5x] [12,cF,cH,cN,14906184208,g7,hN,cs,cO,16230518790,11994,eJ,8583312756,166817094792,io,cT,aI],_c [Xc7,X0,X11,X1m,X9,Xd,X7,X3,Xs,X8,X2,Xm,Xf,X16,X1u,X4s,X6x] [24,jl,jm,jo,29812368416,ip,jp,iy,cO,32461037580,23988,iu,17166625512,406323424384,i7,kc,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xd,X7,X3,X8,X2,Xm,Xf,X1u,X4s,X2t,X4m] [22,jt,ju,jw,449764992325,729782687454,iR,jx,iQ,29755951115,21989,iz,kN,i8,kg,aN,kh],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2t,X4u,X2c] [500,1779067340500,620657863500,845734398500,1967744302260,0x9648fd064f0,0xfb0af4f334,0xda475acb350,814585153190,3728491522060,3771507727940,-3060619529750,176154763000,138313037190,44210532332,30490554403,4756464762680],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X4u,X4d] [120,426976161720,148957887240,202976255640,5063843127860,4426680177960,258772947960,3600000012000,545169221020,0xfddd3baf0c,1247656820640,3934680639720,-734548687140,42277143120,928033094220,1999,54516914106],_c [Xc7,X0,X11,X1m,X9,X5,Xd,X7,X3,X8,X2,Xm,Xf,X1u,X4s,X2t,X45] [22,jt,ju,jw,449764992325,729782687454,iR,jx,iQ,29755951115,21989,iz,kN,i8,kg,aN,kh],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X1u,X4s,Xb,X5x] [12,cF,cH,cN,72689450788,115566533160,g7,eJ,hN,cs,cO,im,175400407548,io,cT,jk,aI],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2t,X59,X2c] [1040,3700460068240,1290968356080,1759127548880,3678236608820,22456927232800,2242698882320,31200000104000,2962744181800,6486855302720,9113143137280,-6366088621880,366401907040,1556098180520,106593373364,30490554403,9747092045240],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X59,X4d] [240,853952323440,297915774480,405952511280,0x9360926b518,8853360675760,517545895920,7200000024000,0xfddd3b12e0,2180676804120,2495313641280,7869361439360,-1469097374280,84554286240,1856066188440,1999,eJ],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,X2,Xf,X1u,X4s,Xb,X2t,X45] [22,jt,ju,jw,249869640603,329991984010,iR,iz,jx,iQ,199895373711,kN,i8,kg,170139400607,aN,kh],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xf,X1u,X4s,Xb,X2y,X54,X2c] [60,213488080860,74478943620,101488127820,0xf6a07ad35b,535780699020,1364737960640,129386473980,1800000006000,545169201030,1381934260040,-367274343570,21138571560,464016547110,fk,21404400053,623828410320],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X2,Xl,Xf,X1u,X4s,Xb,X2y,X4d] [20,71162693620,24826314540,33829375940,843973678065,737779789780,43128824660,600000002000,90861663440,181723067010,207942803440,655779986680,-122424781190,7046190520,154672182370,1999,9086152351],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2y,X45] [4,dj,dD,dH,89745250739,74866795120,36344609404,dF,cU,cB,41588560688,76639111216,eK,dI,eW,545169261,1272061609],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X8,Xk,Xm,X16,X1u,X4s,X2y,X57,X2c] [60,213488080860,74478943620,101488127820,149232007775,892826051700,129386473980,1800000006000,81152653920,709661417940,899999910000,525758257920,-367274343570,21138571560,fk,21404400053,623828410320],_c [Xc7,X0,X11,X1m,X9,Xd,X7,X3,X8,X2,Xm,Xf,X16,X1u,X4s,X2y,X45] [4,dj,dD,dH,10723292491,41588560688,dF,cU,5410172930,3998,36344609404,2861104252,73778006964,eK,dI,545169261,1272061609],_c [Xc7,X0,X11,X1m,X9,X5,Xg,X7,X3,X2,Xl,Xf,X1u,X4s,Xb,X2y,X4m] [4,dj,dD,dH,89745250739,74866795120,36344609404,dF,cU,cB,41588560688,76639111216,eK,dI,eW,545169261,1272061609]]
private theorem Ka:FQ.YKv 16 C17=true:=by decide +kernel
@[reducible] private noncomputable def C18:List FQ.C:=[_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2y,X4u,X2c] [380,1352091178780,471699976260,642758142860,1194854049860,8556279293200,819447668540,0xa5e44f3e470,654453142290,2798285130900,2901714299100,-2326070842610,133877619880,140486334130,44210532332,21404400053,3950913265360],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,X8,X2,Xl,Xm,Xf,X1u,X4s,X2y,X45] [4,dj,dD,dH,126089860143,147556013928,dF,cU,5410172930,3998,41588560688,36344609404,76639111216,eK,dI,545169261,1272061609],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X8,X2,Xl,Xm,Xf,X1u,X4s,X5x] [12,cF,cH,cN,306488961064,333634189584,hN,cs,cO,16230518790,11994,g7,eJ,175400407548,io,cT,aI],_c [Xc7,X0,X11,X1m,X9,X5,X7,X3,Xs,X8,X2,Xl,Xm,Xf,X1u,X4s,X6x] [24,jl,jm,jo,685667156928,812646848768,jp,iy,cO,32461037580,23988,ip,iu,423490049896,i7,kc,aI],_c [Xc7,X0,X11,X1m,X9,Xg,X7,X3,X2,Xm,Xf,X1u,X4s,Xb,X2y,X59,X2c] [800,2846507744800,993052581600,1353175037600,2132456104020,18914457461600,1725152986400,24000000080000,2279033986000,4989888694400,7010110105600,-4896991247600,281847620800,1196998600400,106593373364,21404400053,8317712137600],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X7,X3,Xs,X2,Xf,X1u,X4s,Xb,X4o] [2,aZ,a_,b7,9086190348,19261088860,jg,18172304702,bl,aY,fo,bO,29233401258,eH,b9,cy,aI],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X1i,X7,X27,X8l,Xm,Xf,X1u,X2w,X7i] [6,dY,ep,dZ,25484853393,276153589964,129624390290,14450802531,4437284436,e5,4437284436,338136058,56545736451,106718854386,-21724900759,dL,es],_c [Xc7,X0,X11,X1m,X9,X5,Xd,Xg,X1i,X7,X3,X27,X8l,Xm,Xf,VVS,X7i] [6,dY,ep,dZ,25484853393,276153589964,129624390290,14450802531,4437284436,e5,dL,4437284436,338136058,56545736451,106718854386,21724900759,es],_c [Xc7,X0,X11,Xc,X5,X7,Xe,X3,X27,X2,Xl,Xtj,X21,X4s,Xb,X8p,X2z] [12,cF,cH,83344665156,78591086408,87978559052,62101264256,cs,10903385220,im,190185993384,116761159883,cN,cT,jk,505820963236,258362174228],_c [Xc7,X0,X11,Xc,X7,Xe,X3,X2,Xl,Xtj,X21,X4s,Xb,Xi,X8p,X2z,X2v] [12,cF,cH,241443750846,66171788612,40294493816,cs,im,15731829864,116761159883,cN,cT,jk,183090158872,680275126756,258362174228,fs],_c [Xc7,X0,X11,Xc,X7,Xe,X3,X2,Xl,Xtj,X21,X4s,Xb,Xi,X8p,X2z,X2t] [2,aZ,a_,31154470791,14057349552,9744467086,aY,bO,11708125994,24760450018,b7,b9,cy,9313999662,128522778376,27916771788,aI],_c [Xc7,X0,X11,Xc,X5,X7,Xe,X3,X2,Xl,Xtj,X21,X4s,Xb,X8p,X2z,X2y] [12,cF,cH,132409898646,71322162928,102516406012,76639111216,cs,im,g7,153105777283,cN,cT,jk,752964361556,185672939428,fs],_c [Xc7,X0,X11,Xc,X1,X7,X3,Xa,X1w,Xtj,X21,X4s,Xi,X26,X41,X6i,Xsj] [20,71162693620,24826314540,383195206095,228192629348,43128824660,600000002000,1999,1200949327640,86951027210,33829375940,7046190520,599999940000,bO,0xed4e9e8496,90861533505,45638342164],_c [Xji,X21,X2j,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X63,X2w,Xh,Xmo,X4z,X2g] [3,aU,aV,92584647113,28367731255,bu,bm,aT,aN,aX,hO,bP,84796418228,21476151173,1969212514,aW,c9],_c [Xji,X2j,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X63,Xh,X46,Xn1,X90,Xj,X4z] [3,aV,67835695267,88415197637,bu,bm,aT,aN,aX,hO,bP,21476151173,35298514536,24748951846,je,aU,aW],_c [Xji,X0,X1,X7,X4,Xa,X8,Xk,X1w,X1r,Xv,X2p,Xjs,Xog,VYy,Xi,X4b] [1,el,4140708787,2156441233,30000000100,aI,1352544232,bm,21000,23702831980,-6312626538,15324306193,1241315727,1691468797,352309526,29999997000,5530525279]]
private theorem Kd:FQ.YKv 16 C18=true:=by decide +kernel
@[reducible] private noncomputable def C19:List FQ.C:=[_c [Xji,X0,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X1d,X2p,Xjs,Xog,VYy,X92,Xo] [3,bP,55687060534,21374256068,15938295006,9468971307,aT,aN,aX,15421435406,18374590460,jz,aU,aV,aW,hJ,bQ],_c [Xji,X0,Xc,X1,X7,X4,Xa,X1w,X30,X2p,Xjs,Xog,VYy,Xi,X92,X41,X2d] [1,el,23702831980,4140708787,2156441233,30000000100,aI,6312647538,17390205442,15324306193,1241315727,1691468797,352309526,29999997000,782101259,22920751721,1352544232],_c [Xji,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xv,X2p,Xjs,Xog,VYy,X1j,Xo,X9y] [3,bP,11061029558,hJ,bu,bm,aT,aN,aX,ee,jz,aU,aV,aW,67877805884,bQ,c9],_c [Xji,X0,X21,X2j,Xc,X1,X7,Xe,X4,Xa,X2,Xr,Xh,X2p,Xsk,Xia,Y2s] [3,bP,aU,aV,32537180731,88415197637,bu,bm,aT,aN,aX,hO,21476151173,jz,je,aW,c9],_c [Xji,X0,X21,Xc,X1,X7,Xe,X4,Xa,X8,X2p,Xib,X18,Xa9,Xi,Y0E,Xo] [3,bP,aU,71108495940,hJ,bu,bm,aT,aN,aX,jz,je,aV,aW,67877805884,c9,bQ],_c [Xji,X0,X21,Xc,X1,X7,Xe,X4,Xa,X2,Xr,Xh,X2p,Xib,X18,Xa9,Xyl] [3,bP,aU,32537180731,88415197637,bu,bm,aT,aN,aX,hO,21476151173,jz,je,aV,aW,c9]]
private theorem i6:FQ.YKv 16 C19=true:=by decide +kernel
@[reducible] private noncomputable def C1a:List FQ.C:=[_c [Xc7,X0,X11,X1,X7,Xe,X3,Xa,X2,Xnd,Xtj,X21,X4s,Xb,Xis,Xi,X5o,Xpp] [10,hP,hQ,245252243996,32625536888,11061124558,g8,fo,90861533505,22122089116,-15781578845,jG,i3,77336091185,237028369800,255755471768,22122089116,22122089116],_c [Xji,X21,X2j,Xc,X1,X7,X4,Xa,X1g,X2,Xr,Xq,X1w,X63,X2w,Xh,W_p,X2g] [4,dD,dH,185231944455,77263603841,dF,cU,2852360481,782101259,5410176928,28015168947,782101259,31507400224,dj,92056957488,91202717794,dI,69560821768],_c [Xji,X21,X2j,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X63,X2w,Xb3,W_p,X6j] [5,6206578635,8457343985,118514159900,51517611058,26981078418,40015605424,29233399259,150000000500,4543077175,6762721160,8337630387,33066387964,17790673405,61264075204,6725890207,1761547630,c9],_c [Xji,X21,X2j,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X63,X2w,YDR,X4z,X6j] [5,6206578635,8457343985,118514159900,51517611058,26981078418,40015605424,29233399259,150000000500,4543077175,6762721160,8337630387,33066387964,17790673405,61264075204,6725890207,1761547630,c9],_c [Xji,X21,X2j,Xc,X1,X7,X4,X1g,X2,Xr,Xq,X63,Xh,X46,Xn1,X4r,Xb7,X4z] [2,a_,b7,72745105458,32052985830,bl,aY,ci,eo,25482743864,ci,aZ,32700019266,23532343024,5543346898,32867862998,6790785509,b9],_c [Xji,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X2w,Xh,Xv,Xj,Xkv,Y0Q,Xa9,X3m] [3,bP,84469381721,20252465863,bu,bm,aT,aN,aX,bQ,74122014185,13360885781,ee,aU,aV,bx,aW,bx],_c [Xji,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X2w,Xh,Xv,Y0R,Xgq,X18,Xia,X3m] [3,bP,84469381721,20252465863,bu,bm,aT,aN,aX,bQ,74122014185,13360885781,ee,bx,aU,aV,aW,bx],_c [Xji,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X2w,Xh,Xv,Yt3,Xgq,Xus,Y7l,X3m] [3,bP,84469381721,20252465863,bu,bm,aT,aN,aX,bQ,74122014185,13360885781,ee,bx,aU,aV,aW,bx],_c [Xji,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X63,Xh,Xv,Y0o,Xoh,Xe9,VTX,X3m,VWJ] [3,84469381721,20252465863,bu,bm,aT,aN,aX,bQ,bP,13360885781,ee,aU,aV,8350328376,aW,bx,19111522463],_c [Xji,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1r,Xv,X3o,Xoh,Xe9,VTX,X4j,X76,X1s] [3,38235568743,34066119267,bu,bm,aT,aN,aX,13528727514,32872927197,ee,27174539185,aV,8350328376,aW,aU,i4,-10674404043],_c [Xji,X1,X7,X4,Xa,X8,Xk,X1w,X1r,Xv,Xoh,VTX,X4j,X76,X9i,X2n,Xi,X4b] [3,12422126361,6469323699,aT,aN,aX,16591638837,63000,71108495940,-18937879614,aV,aW,aU,i4,-4792193695,el,89999991000,16591575837],_c [Xji,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X1d,Xoh,VTX,X4j,X76,X9i,X2n,X92,Xo] [3,55687060534,21374256068,15938295006,9468971307,aT,aN,aX,15421435406,18374590460,aV,aW,aU,i4,-4792193695,el,hJ,bQ],_c [Xji,Xc,X1,X7,X4,Xa,X1w,X30,Xoh,VTX,X4j,X76,X9i,X2n,Xi,X92,X41,X2d] [3,71108495940,12422126361,6469323699,aT,aN,18937942614,52170616326,aV,aW,aU,i4,-4792193695,el,89999991000,2346303777,68762255163,aX],_c [Xji,Xc,X1,X7,Xe,X4,Xa,X8,Xv,Xoh,VTX,X4j,X76,X9i,X2n,X1j,Xo,X9y] [3,11061029558,hJ,bu,bm,aT,aN,aX,ee,aV,aW,aU,i4,-4792193695,el,67877805884,bQ,c9],_c [Xji,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1r,X63,Xv,X3o,Xoh,VTX,X4j,X76,Xkg] [3,38235568743,34066119267,bu,bm,aT,aN,aX,13528727514,32872927197,2324075667,ee,27174539185,aV,aW,aU,i4,8350328376],_c [Xji,X0,X2j,Xc,X5,X7,X4,Xa,X8,X2,Xq,X2w,X39,X7k,Xn,X90,Xj,X4z] [16,56930154896,27063500752,267871064612,55188366346,257251553864,480000001600,14537846960,10799249215,10841458497,89691330074,156942255196,111374247068,44568423598,-201065577142,30436533382,19861051632,5636952416]]
private theorem Ko:FQ.YKv 17 C1a=true:=by decide +kernel
@[reducible] private noncomputable def C1b:List FQ.C:=[_c [Xji,X0,X21,X2j,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X2w,X39,Xn,Xsk,Xia,YtN] [12,cF,cH,cN,217877538884,49878394972,167999467912,cs,10903385220,16230530784,9199172892,75755617768,109741734336,71061086558,-146816704326,16592600665,cT,4504641682],_c [Xji,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X2w,Xh,X39,Xn,VZ8,Xj,Xkv,YDS] [5,17790673405,91533081482,24536532640,69249004683,150000000500,4543077175,6762721160,1580667864,30814067123,43473401799,2252320841,29233399259,-60047466382,6725890207,6206578635,8457343985,1761547630],_c [Xji,X0,X2j,Xc,X12,X7,X4,X1g,Xq,X15,Xn,X2p,X81,Xj,X4z,X28,Xi,Y2i] [78,277534505118,131934566166,328760502863,75524478597,168202416174,2340000007800,22819262535,370112513232,1256977422067,3588378243882,3344142682550,-649262566011,96822626706,27480143028,48052741395,1969887252768,86712515484],_c [Xji,X0,X2j,Xc,X5,Xd,X7,X4,X1g,Xq,X15,Xn,Xu,X2p,X81,Xj,X4z,Y2l] [6,dY,dZ,107490382330,122008215792,126027433166,e5,dL,fs,eW,29274916940,62342006956,36261582038,99530183310,-20372356527,ep,es,8115265392],_c [Xji,X0,X2j,Xc,X5,X7,X4,X2,Xh,Xn,X2p,X81,Xj,X4z,Xb,X5p,X3u,VZn] [10,hP,jG,1717349408732,3147661498762,21564412330,g8,90861533505,2791881342152,0xfa2f14e89c,2302306508770,-434533215655,hQ,i3,77336091185,655780126610,41875159681,74664165012],_c [Xji,X0,X2j,X12,X7,X4,X2,X15,Xu,X2p,X81,Xj,X4z,Xb,X5p,VZg,Xi,VZy] [14,49813885534,23680563158,187721433100,30190177262,420000001400,127206146907,8720643696,40528929626,179657711918,-53259462316,17378420178,4932333364,108270527659,161559502012,12720616090,96324737484,124660783732],_c [Xji,X0,X2j,Xc,X12,X7,X4,X2,Xn,X2p,X81,Xj,X4z,Xb,X5p,X3u,Xi,Xs9] [8,28465077448,13531750376,119521554784,53869884668,17251529864,240000000800,72689226804,17525283260,157645016064,-14708160965,9930525816,2818476208,61868872948,35050550528,3634461740,204949425472,137047006044],_c [Xji,X0,X2j,Xc,Xd,X7,X4,X8,Xn,Xu,X2p,X81,Xj,X4z,X3u,X1j,X75,Xo] [2,aZ,b7,47405663960,14078530042,bl,aY,eo,15801904652,31603805306,62252421690,eH,a_,b9,aI,-80493757266,6715750302,cB],_c [Xji,X0,X2j,Xc,X7,X4,X2,X15,Xn,X2u,X2p,X81,Xj,X4z,Xb,X34,X6b,Xi] [2,aZ,b7,90053642874,bl,aY,bO,24888051006,65577998668,3998,62252421690,eH,a_,b9,cy,10397140172,aI,88569442872],_c [Xji,X0,X2j,X5,Xd,X7,X4,X2,Xh,X15,Xn,X2p,X81,Xj,X4z,Xb,X55,X56] [6,dY,dZ,209484391644,111763347206,e5,dL,bQ,277721026438,147353399812,414801748380,332135734670,-63985897407,ep,es,hO,54516914106,fs],_c [Xji,X0,X2j,Xc,X5,X7,X4,X2,Xh,X15,Xn,X2p,X81,Xj,X4z,Xb,X55,X56] [6,dY,dZ,111763347206,209484391644,e5,dL,bQ,389484373644,147353399812,414801748380,332135734670,-63985897407,ep,es,hO,54516914106,fs],_c [Xji,X0,X21,X2j,Xc,X5,X7,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X2p,Xg7,X4z] [6,dY,ep,dZ,233517815496,122008215792,e5,dL,fs,8115265392,eW,126027433166,29274916940,62342006956,36261582038,99530183310,20372356527,es],_c [Xji,X0,X21,X2j,Xc,X5,X7,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X2p,X4z,Xlm] [6,dY,ep,dZ,233517815496,122008215792,e5,dL,fs,8115265392,eW,126027433166,29274916940,62342006956,36261582038,99530183310,es,20372356527],_c [Xji,X21,X2j,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X95,X1s,X66] [21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,-106649175220,-74720828301,7398500046],_c [Xji,X21,X2j,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,X9i,X2n,X66] [21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,-81742232453,24906942767,7398500046],_c [Xji,X21,X2j,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X15,X39,Xn,Xu,Xj0,Xkg,X66] [21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,31928346919,74720828301,7398500046]]
private theorem Kp:FQ.YKv 17 C1b=true:=by decide +kernel
@[reducible] private noncomputable def C1c:List FQ.C:=[_c [Xji,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X2w,X1d,Xj,Xkv,VZo,Xa9,X3n] [10,hP,kV,l1,53962156836,53127650020,31563237690,g8,fo,13525442320,16675260774,66132775928,86946803598,26903560828,hQ,jG,bx,i3,bx],_c [Xji,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X2w,X1d,VZp,Xgq,X18,Xia,X3n] [10,hP,kV,l1,53962156836,53127650020,31563237690,g8,fo,13525442320,16675260774,66132775928,86946803598,26903560828,bx,hQ,jG,i3,bx],_c [Xji,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X2w,X1d,Y1r,Xgq,Xus,Y7l,X3n] [10,hP,kV,l1,53962156836,53127650020,31563237690,g8,fo,13525442320,16675260774,66132775928,86946803598,26903560828,bx,hQ,jG,i3,bx],_c [Xji,Xc,X1,X12,X7,Xe,X4,Xa,X8,Xk,Xq,X63,Xv,Xkv,Xxn,Xt9,Xe9,YDT,X3n] [10,kV,l1,53962156836,80031210848,58466798518,g8,fo,13525442320,16675260774,66132775928,hP,53807121656,6350302569,hQ,10564385401,122528150408,i3,bx]]
private theorem l5:FQ.YKv 18 C1c=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kXj:Rules53 .a 512 ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hv.1
  have u0:=h.q.hr
  have u1:=h.limit
  have u4:=h.pay.pole.1
  have u6:=h.q.hv.2
  have u9:=hz.hw
  have v2:=h.pay.pos
  have v4:=h.q.hi
  have v6:=h.q.he.2
  have y0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,u7,y2⟩|⟨l,m,u7,y2,y6⟩|⟨l,m⟩|⟨l,m,u7⟩|⟨l,m⟩|⟨l,m,u7⟩|⟨l,m,u7⟩|⟨l,m⟩
  ·exact p0 cq 0 ζ n v4 h.q.hK h.b0 h.cz v2 un ut ue ezr erz l m u7 y2
  ·exact p0 cq 1 ζ n v4 h.q.hK h.b0 v2 un ut ue ezr erz l m u7 y2 y6
  ·rcases h.noGPay with u8|⟨u8,y1⟩|u8
   ·exact FQ.f8 l7 0 y d u6 h.b0 h.so az u9 l u8
   ·rcases h.cash67 with t|⟨t,u3⟩;exact f0 Yf 0 u8 t;obtain o|o:=h.byT74 258;exact q0 K4 0 ζ n s x y d h.q.ha h.b0 h.cz y0 ezr erz az l m u3 o;exact q0 K4 1 ζ n s x y d u6 u0 h.q.ha h.b0 h.cz y0 ezr erz l m o
   ·rcases h.ucJ with ⟨t,u3⟩|⟨t,u3⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩
    ·rcases h.cash67 with o|⟨o,v0⟩;exact f0 Yf 0 t o;exact q0 K4 2 ζ n s x y d h.b0 h.cz av ez ezr erz az l m u8 v0
    ·exact q0 K4 3 ζ n s x y u0 h.b0 h.cz u1 ut ez ezr l m u8 t u3
    ·rcases h.ucM with o|o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;exact q0 K4 4 ζ n s x d h.b0 h.cz u4 un ezr erz u9 l m v7 u2 o;exact q0 K4 5 ζ n s x y d h.b0 h.cz u1 y0 ut ez erz l m t o;exact q0 K4 6 ζ n s x y u0 h.b0 h.cz u1 u4 un ez ezr l m o v0;exact q0 K4 7 ζ n s x y d u6 u0 h.b0 h.cz ut erz l m t v7 o;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t o;exact q0 K4 9 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t o
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K4 10 ζ n s x y u0 h.b0 h.cz u4 un ezr u9 l m u2 o j;exact q0 K4 11 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t u2 j;exact q0 K4 12 ζ n s x y d h.b0 h.cz u1 u4 un ez ezr l m j u5;exact q0 K4 13 ζ n s x y u0 h.b0 h.cz u4 un ez ezr u9 l m u2 j;exact q0 K4 14 ζ n s x y h.b0 h.cz u1 u4 ut ez ezr erz u9 l m j;exact q0 K4 15 ζ n s x y h.b0 h.cz u1 u4 ut ez ezr erz u9 l m j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K2 0 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 v0 j;exact q0 K4 11 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t u2 j;exact q0 K2 1 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t u5;exact q0 K2 2 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 j;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 4 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K2 5 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 K4 11 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t u2 j;exact q0 K2 1 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t u5;exact q0 K2 2 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 j;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K2 6 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 K2 7 ζ n s x y h.b0 h.cz u1 ut ez erz u9 l m t o j;exact q0 K2 1 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t u5;exact q0 K2 2 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 j;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j
    ·exact q0 K2 8 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t v7 u2
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K2 9 ζ n s x y d u0 h.b0 h.cz ut erz l m t u2 o j;exact q0 K2 10 ζ n s x y d u6 h.b0 h.cz u1 ut erz l m t u2 j;exact q0 K2 1 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t u5;exact q0 K2 11 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 j;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 K2 12 ζ n s x y u0 h.b0 h.cz u4 un ezr u9 l m o v0 j;exact q0 K2 13 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 K2 14 ζ n s x y u6 u0 h.b0 h.cz u1 u4 un ezr l m j u5;exact q0 K2 15 ζ n s x y u6 h.b0 h.cz u4 ut ezr erz u9 l m u2 j;exact q0 Ka 0 ζ n s x y u6 h.b0 h.cz u1 u4 ut ezr erz u9 l m j;exact q0 Ka 1 ζ n s x y u6 h.b0 h.cz u1 u4 ut ezr erz u9 l m j;exact q0 Ka 2 ζ n s x y d u6 h.b0 h.cz u4 ut ezr erz l m u2 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Ka 3 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 Ka 4 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 K2 14 ζ n s x y u6 u0 h.b0 h.cz u1 u4 un ezr l m j u5;exact q0 Ka 5 ζ n s x y d u6 h.b0 h.cz u4 ut ezr erz l m u2 j;exact q0 Ka 6 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t j;exact q0 K4 9 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Ka 7 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 Ka 8 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 K2 14 ζ n s x y u6 u0 h.b0 h.cz u1 u4 un ezr l m j u5;exact q0 Ka 9 ζ n s x y d u6 u0 h.b0 h.cz ut erz l m t u2 j;exact q0 Ka 6 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t j;exact q0 K4 9 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t j
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Ka 10 ζ n s x y d u0 h.b0 h.cz ut erz l m t u2 o j;exact q0 Ka 11 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t u2 j;exact q0 K2 1 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t u5;exact q0 Ka 12 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 j;exact q0 K4 8 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Ka 13 ζ n s x y u0 h.b0 h.cz u4 un ezr u9 l m u2 v0 j;exact q0 K2 13 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 K2 14 ζ n s x y u6 u0 h.b0 h.cz u1 u4 un ezr l m j u5;exact q0 Ka 14 ζ n s x y u6 h.b0 h.cz u4 ut ezr erz u9 l m u2 j;exact q0 Ka 0 ζ n s x y u6 h.b0 h.cz u1 u4 ut ezr erz u9 l m j;exact q0 K4 9 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t j;exact q0 Ka 15 ζ n s x y d u0 h.b0 h.cz ut ez erz l m t u2 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Kd 0 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 Ka 4 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 K2 14 ζ n s x y u6 u0 h.b0 h.cz u1 u4 un ezr l m j u5;exact q0 Kd 1 ζ n s x y d h.b0 h.cz u4 ut ez ezr erz l m u2 j;exact q0 Kd 2 ζ n s x y d h.b0 h.cz u1 u4 ut ez ezr erz l m j;exact q0 Kd 3 ζ n s x y d h.b0 h.cz u1 u4 ut ez ezr erz l m j;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;exact q0 Kd 4 ζ n s x y u0 h.b0 h.cz ut ezr erz l m t u2 o j;exact q0 Ka 8 ζ n s x y d h.b0 h.cz u1 ut ez erz l m t o j;exact q0 Kd 5 ζ n s x y d u6 u0 h.b0 h.cz u1 ut erz l m t u5;exact q0 Kd 1 ζ n s x y d h.b0 h.cz u4 ut ez ezr erz l m u2 j;exact q0 Kd 2 ζ n s x y d h.b0 h.cz u1 u4 ut ez ezr erz l m j;exact q0 K2 3 ζ n s x y d u0 h.b0 h.cz u1 ut ez erz l m t j
  ·exact q0 Kd 6 ζ n s x y d u6 u0 h.q.ha h.b0 y0 rb ezr erz l m u7
  ·exact q0 Kd 7 ζ n s x y d u6 u0 h.q.ha h.b0 h.cz y0 rb ezr erz l m
  ·rcases h.fix with u8|⟨u8,y1,w0⟩
   ·obtain t|t:=h.byR74 63
    ·exact r0 kk 0 d ez kwz l t
    ·rcases h.neg hz with o|⟨o,v0⟩
     ·rcases h.vCases with j|⟨j,u5,y7,y5,y8,y3⟩
      ·rcases h.ucJ with ⟨v3,v1⟩|⟨v3,v1⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩;exact f0 Yf 1 u8 v3;obtain v9|v9:=ubS (ubj a) (by decide) 0;exact j0 Ko 0 ζ n s v4 h.b0 h.so h.cz v2 ut ay l m u7 u8 t j v1 v9;obtain y4|y4:=step53 w 0;exact p0 cq 2 ζ n s y v4 h.b0 h.cz v2 ut l m u7 u8 t j y4;exact p0 cq 3 ζ n s v6 d h.b0 h.so h.cz v2 ut ez l m u7 u8 y4;exact q0 Kd 8 ζ n s v6 d h.b0 h.so h.cz y0 ut ez l m u7 u8 v1 v5;exact q0 Kd 9 ζ n s v6 h.b0 h.so h.cz ut ez l m u7 u8 j v1 v5 v8;exact q0 Kd 8 ζ n s v6 d h.b0 h.so h.cz y0 ut ez l m u7 u8 v1 v5;exact q0 Kd 10 ζ n s v6 h.b0 h.so h.cz ut ez l m u7 u8 j v1 v5 v8;exact q0 Kd 11 ζ n s v6 d h.b0 h.so h.cz ut ez l m u7 u8 v1 v5 v8
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       exact p0 cq 4 ζ n s v4 h.b0 h.cz v2 u4 l m u7 o j y5 y3 ve
     ·rcases h.vCases with j|⟨j,u5,y7,y5,y8,y3⟩
      ·exact p0 cq 5 ζ n s v4 h.b0 h.cz v2 ut kwz l m u7 u8 t o j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       exact p0 cq 6 ζ n s v4 h.b0 h.cz v2 u4 kz l m u7 v0 j y3 ve
   ·rcases h.cash67 with t|⟨t,u3⟩;exact f0 Yf 0 u8 t;rcases h.uCases with o|⟨o,v0,y9,w1,w2⟩;obtain j|j:=h.byR74 63;exact r0 kk 0 d ez kwz l j;exact p0 cq 7 ζ n s v6 v4 h.b0 h.so h.cz v2 l m u7 u8 y1 o j;obtain j|j:=h.byR74 63;exact r0 kk 0 d ez kwz l j;obtain v3|v3:=step53 T 10;exact q0 Kd 12 ζ n s v6 v4 h.b0 h.cz v2 uk l m u7 y1 u3 o y9 v3;obtain v9|v9:=h.byT74 2;exact FQ.f2 l6 0 um v3 v9;exact p0 cq 8 ζ n s v6 v4 h.b0 h.cz v2 um uk l m u7 y1 j v9
  ·exact p0 cq 9 ζ n s x v6 v4 h.b0 v2 ut uv uk ez kwz l m u7
  ·exact p0 cq 10 ζ n s x v6 v4 h.b0 h.cz v2 ut uv uk ez kwz l m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,lr,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact j0 Ko 1 ζ h.q.hL s t x h.b0 h.cz y h.pay.floor ut uv av uk cm hg ie j m;exact j0 Ko 2 ζ h.q.hL s t x h.q.ha h.b0 h.so h.cz y h.pay.pole.1 un av cm hg l j m;rcases hf with m|m;exact q0 Kd 13 ζ h.q.hL s t x h.b0 h.so h.cz y ut uv cm hg ie l n m;exact j0 Ko 3 ζ h.q.hL s t x h.q.ha h.b0 h.so h.cz y h.pay.pole.1 un av cm hg j n m;exact q0 Kd 14 ζ s t x h.b0 h.so h.cz y ut uv cm ie gr lr l j n;exact j0 Ko 4 ζ h.q.hL s t x h.b0 h.cz h.pay.floor ut uv av cm ie gr lr hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have s:=h.q.hi
  have x:=h.pay.pole.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact l0 l5 0 ζ u0 m s h.q.ha h.b0 h.so h.cz n x un av hg hs hL hX wax0 wax1 j;exact j0 Ko 5 ζ u0 m s h.b0 h.so h.cz n x uv hg ie hk hL hX wax0 wax1 j
   ·rcases nu with j|j;exact l0 l5 1 ζ u0 m s h.q.ha h.b0 h.so h.cz n x un av hg hs wax0 wax1 wax2 wax3 j;exact j0 Ko 6 ζ u0 m s h.b0 h.so h.cz n x uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact l0 l5 2 ζ u0 m s h.q.ha h.b0 h.so h.cz n x un av hg hs wax0 wax1 wax2 wax3 j;exact j0 Ko 7 ζ u0 m s h.b0 h.so h.cz n x uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,u8,u9,v0,v1,u5⟩
    ·obtain l|l:=step53 w 0;exact q0 Kd 15 ζ u0 s h.b0 h.cz n x un uk ue hk g0x0 wax0 wax1 wax2 j l;rcases h.uCases with o|⟨o,d,v2,v3,v4⟩;exact q0 i6 0 ζ u0 m h.q.hv.1 h.b0 h.so h.cz n x re hs g0x0 wax0 wax1 wax2 l o;exact q0 i6 1 ζ u0 m s h.b0 h.cz n uk ur g0x0 wax0 wax1 wax2 j l o d
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;exact FQ.f2 l6 1 m vr l;exact q0 i6 2 ζ u0 m s h.b0 h.so h.cz n x hk g0x0 wax0 wax1 wax2 j u5 l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact l0 l5 3 ζ m s h.q.ha h.b0 h.so h.cz n x un av cm hk hX lmu xmu g0x0 y j
   ·rcases uca nuq with l|⟨l,u2⟩
    ·exact j0 Ko 8 ζ m s h.b0 h.so h.cz n x uv cm ie hk lmu xmu g0x0 y j l
    ·rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩
     ·exact f0 Yf 2 g0x0 o
     ·exact j0 Ko 9 ζ m s h.b0 h.so h.cz n ut uv ue hk rv xmu g0x0 y l u2 d
     ·rcases h.vCases with u3|⟨u3,v5,v6,v7,v8,u6⟩
      ·obtain u1|u1:=step53 w 0;exact j0 Ko 10 ζ s h.b0 h.cz n x un uk ue hk xmu y l u2 o d u3 u1;rcases h.uCases with u4|⟨u4,u7,v9,y0,y1⟩;exact j0 Ko 11 ζ m h.q.hv.1 h.b0 h.so h.cz n x re hs xmu y l u2 o d u1 u4;exact j0 Ko 12 ζ m s h.b0 h.cz n uk ur xmu y l u2 o d u3 u1 u4 u7
      ·have vr:=hv u3
       obtain u1|u1:=h.byR74 0;exact FQ.f2 l6 1 m vr u1;exact j0 Ko 13 ζ m s h.b0 h.so h.cz n x hk xmu y l u2 o d u3 u6 u1
     ·exact j0 Ko 14 ζ m s h.b0 h.so h.cz n ut uv ue cm hk rv xmu y l u2 d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hX
  have d:=h.q.hv.1
  have u1:=h.pay.pos
  have u2:=h.q.hL
  have u3:=h.q.hi
  have u6:=high.w2
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.2
  have u9:=h.q.ha
  have v5:=h.pay.floor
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
   ·exact FQ.f8 l7 1 d u8 u9 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 l7 2 d u8 u9 h.b0 h.so hg hw l wax0
   ·exact j0 Ko 15 ζ n s m d h.b0 h.cz u1 u7 ut av hg la hw l wax0 wax1 wax2
   ·obtain j|j:=h.byR74 230;exact j0 Kp 0 ζ n u2 s m u3 h.b0 h.cz u1 u7 un av hg la l wax0 wax1 j;exact q0 i6 3 ζ n u2 s m u3 h.b0 h.so h.cz u1 ut uv ie g0x0 wax0 wax1 j
   ·exact j0 Kp 1 ζ n m u3 h.b0 h.cz u1 u7 un av hg ie la l wax0 wax1 wax2 wax3
   ·obtain j|j:=h.byR74 179;rcases h.vCases with x|⟨x,v0,v6,v1,v7,v8⟩;obtain o|o:=step53 r 358;obtain t|t:=h.byR74 178;exact FQ.f9 l8 0 m d u8 u9 h.b0 h.so hg l wax0 t;exact FQ.f9 l8 1 d u9 h.b0 h.so hg ie l wax0 o t;rcases h.uCases with t|⟨t,y3,v9,y4,y5⟩;exact q0 i6 4 ζ n u2 m u3 h.b0 h.so h.cz u1 u7 g0x0 wax0 wax1 wax2 x o t;exact FQ.f9 l8 2 m d u8 h.b0 h.so hg l wax0 j v9;exact r0 kk 1 m hg l wax0 j v0 v1;exact q0 i6 5 ζ n u2 m u3 h.b0 h.so h.cz u1 ut uv ie g0x0 wax0 wax1 wax2 j
   ·rcases h.ubv high with ⟨j,u4⟩|⟨j,u4,u5,u0⟩|⟨j,u4,u5,u0⟩|⟨j,u4,u5,u0,y0⟩|⟨j,u4,u5,u0,y0⟩;rcases h.cash67 with x|⟨x,v0⟩;exact f0 Yf 0 j x;rcases h.vCases with o|⟨o,v2,y1,y2,v3,v4⟩;obtain t|t:=h.byT74 174;exact j0 Kp 2 ζ n s m u9 h.b0 h.cz v5 av lm l g0x0 wax0 wax1 wax2 v0 o t;exact j0 Kp 3 ζ n s m d u8 h.b0 h.cz v5 av lm l u6 g0x0 wax0 wax1 wax2 t;exact f0 Yf 0 j v3;obtain x|x:=step53 p 1653;exact j0 Kp 4 ζ n s m d h.b0 h.cz ut ie l g0x0 wax0 wax1 wax2 j u5 u0 x;rcases h.vCases with o|⟨o,v2,y1,y2,v3,v4⟩;obtain t|t:=step53 k 426;exact j0 Kp 5 ζ n s u9 h.b0 h.cz ut lm u6 g0x0 wax0 wax1 wax2 j u5 x o t;exact j0 Kp 6 ζ n s m u9 h.b0 h.cz ut l g0x0 wax0 wax1 wax2 j u5 u0 o t;exact j0 Kp 7 ζ n s m u8 h.b0 h.cz u7 l u6 g0x0 wax0 wax1 wax2 u0 o v2 v4;rcases h.vCases with x|⟨x,v0,v6,v1,v7,v8⟩;exact j0 Kp 8 ζ n s m h.b0 h.cz ut lm l high.w5 g0x0 wax0 wax1 wax2 j u4 u0 x;exact r0 kk 2 m u3 u6 u5 x v0;exact j0 Kp 9 ζ n s d u8 h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j u4 u0;exact j0 Kp 10 ζ n s m d h.b0 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j u4 u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact j0 Kp 11 ζ n u2 s m d h.b0 h.cz v5 ut av ie lm l u6 g0x0 wax0 wax1
    ·exact j0 Kp 12 ζ n u2 s m d h.b0 h.cz v5 ut av ie lm l u6 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kp 13 ζ u2 s m u3 h.b0 h.cz u1 u7 un av lm la l u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kp 14 ζ u2 s m u3 h.b0 h.cz u1 u7 un av lm la l u6 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact j0 Kp 15 ζ u2 s m u3 h.b0 h.cz u1 u7 un av lm la l u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofA6463x183
