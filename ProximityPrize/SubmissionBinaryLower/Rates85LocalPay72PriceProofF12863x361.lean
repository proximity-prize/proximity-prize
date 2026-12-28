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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8->j1
private def a8:Int:=14260032392
private def ai:Int:=23216851686
private def a9:Int:=2137146172
private def a7:Int:=884600347
private def ab:Int:=792224022
private def aj:Int:=2653801041
private def ak:Int:=2504880283
private def am:Int:=23384668284
private def ao:Int:=42780097176
private def ap:Int:=26908086670
private def al:Int:=8846003470
private def aq:Int:=3205719258
private def aw:Int:=1188336033
private def aA:Int:=6411438516
private def aB:Int:=2376672066
private def aD:Int:=19728069956
private def aG:Int:=140308025704
private def aC:Int:=5484897492
private def aF:Int:=3656598328
private def aI:Int:=28520064784
private def aJ:Int:=46433703372
private def aK:Int:=35384013880
private def aH:Int:=5307602082
private def aL:Int:=4274292344
private def aM:Int:=1584448044
private def aN:Int:=21390048588
private def aO:Int:=11385322688
private def aP:Int:=10969794984
private def aQ:Int:=35077006426
private def aT:Int:=140308009704
private def aR:Int:=1769200694
private def aU:Int:=46769336568
private def aV:Int:=69650555058
private def aW:Int:=69650571058
private def aX:Int:=19845963148
private def aY:Int:=17538503213
private def b7:Int:=161448520020
private def b9:Int:=139301110116
private def ba:Int:=106152137640
private def aZ:Int:=5009760566
private def a_:Int:=4423001735
private def be:Int:=34825285529
private def bf:Int:=85560194352
private def bj:Int:=12822877032
private def bl:Int:=15029281698
private def bm:Int:=35650080980
private def bo:Int:=19440219229
private def bq:Int:=4753344132
private def bt:Int:=7076802776
private def bu:Int:=5342865430
private def bx:Int:=1980560055
private def bB:Int:=171120388704
private def bC:Int:=278602220232
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofF12863x181
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1v:List FQ.C:=[_c [Xw,Xnj,Xbq,VWz,Xek,Xk9,VWA] [10,12,-6,1,-6,2,10],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem bG:FQ.YKv 6 C1v=true:=by decide +kernel
@[reducible] private noncomputable def C1w:List FQ.C:=[_c [X1,X7,X22,X1f,X4f,X5s,X5t,Y33,X5u] [1,51,43,2,2,1,4,1,1],_c [X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xut] [14,6,1,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,X9g,X4l,X40,Xuu] [14,6,1,2,2,2,5,-1,1],_c [Xva,Xvb,VWy,Ytq,Y0e,X4b,X8n,Xxk] [12,36,24,-9,4,4,28,36]]
private theorem bD:FQ.YKv 8 C1w=true:=by decide +kernel
@[reducible] private noncomputable def C1x:List FQ.C:=[_c [Xw,X7,X22,X1f,Xg,Xd6,Xrz,Xhl,VUV,VUW] [10,14,6,6,2,2,12,-6,1,10],_c [X1,X7,X5,Xiy,X9g,Xob,Xoc,Xyn,VUX,VUY] [14,6,2,2,12,6,-6,1,16,6],_c [X1,X7,Xpq,Y1Q,Xwf,Xtu,Y5j,Xkw,VVf,X2h] [56,8,8,8,24,-4,-1,4,20,24],_c [Xw,X7,X22,Xe6,Xkt,Y0H,Xj7,Xka,Xu0,VZi] [20,42,42,25,50,-10,15,1,5,2]]
private theorem bE:FQ.YKv 9 C1x=true:=by decide +kernel
@[reducible] private noncomputable def C1y:List FQ.C:=[_c [Xhk,X0,X9,X1,Xg,X7,Xe,X3,Xa,X8,Xk,Xm,X2i,X4,Xj] [3,aN,25153960352,50441365405,20420691286,be,8000,300,aj,aC,19845954148,44999979500,4733342066,aq,aw],_c [Xhk,X0,Xt,Xc,X4a,X7,X3,Xa,X8,X1w,Xl,Xaa,Xkl,X2o,Xi] [2,a8,a9,3244481178,16000,ai,200,aR,aF,aU,9986198254,2188980889,ab,aU,50013795746],_c [Xhk,X0,Xt,X1,X7,X3,Xa,X8,Xaa,Xkl,X2o,X1j,Xel,Xo,X3z] [2,a8,a9,36783154314,ai,200,aR,aF,2188980889,ab,70154012852,59999994000,23384676284,aU,13230679432],_c [Xhk,X0,Xt,X1,X5,X7,X3,Xa,X2,Xl,Xaa,Xkl,X65,Xhc,Xb] [2,a8,a9,50013833746,38000,ai,200,aR,am,13230679432,2188980889,ab,16000,46769352568,aD]]
private theorem bF:FQ.YKv 14 C1y=true:=by decide +kernel
@[reducible] private noncomputable def C1z:List FQ.C:=[_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,Xed,Xk,Xm,Xe1,X16,X4x,X58,X8b] [2,a8,a9,16718189347,10953854486,11394668767,ai,200,855051112,11418298766,24523069757,5425799022,54258006220,4510474857,ab,914149582],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,Xm,Xf,Xe1,X16,X4x,X58,X4n,X8b] [6,ao,aA,41604056921,53382790146,30790227762,aV,600,56441761122,6866834805,26538010410,155907183855,16951629019,aB,855051112,2742448746],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X24,X2,Xl,Xm,X4x,X58,X4n,Xb,Xd0] [6,ao,aA,126054096589,64132138299,aV,600,79614079230,47054154267,133800280830,23099850585,25206659789,aB,aR,36084359283,106152089640],_c [Xhk,X0,Xt,X9,Xd,X7,X3,X8,Xk,Xm,X16,X4x,X58,X7v,Xgi,X5z] [2,a8,a9,21376095794,17324453958,ai,200,aF,13598210414,30183773491,52338407578,ak,ab,368814621,a7,9583632712],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X24,X2,Xf,X4x,X58,Xb,Xjc] [2,a8,a9,84075374738,55368159370,ap,aO,ai,200,al,am,53076036820,ak,ab,aD,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X24,X8,X2,Xm,X4x,X58,Xnq,Xdf] [4,aI,aL,68552580756,36124150400,33908763396,aJ,400,35384029880,2481778888,4831417768,41937918800,aZ,aM,884601147,884599547],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X2,Xf,X4x,X58,Xb,X7v,Xb6] [2,a8,a9,57537364328,19984145490,ap,15808324423,ai,200,am,26538026410,ak,ab,aD,13269005205,a7],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X24,X2,Xf,X4x,X58,Xb,Xm6] [12,bf,bj,203688130448,13752831300,b7,174463977768,b9,1200,aK,aT,ba,bl,bq,118368419736,a7],_c [Xhk,X0,Xt,X9,X5,Xd,X7,X3,X24,X8,Xk,Xm,X16,X4x,X58,Xph] [24,bB,25645754064,543999941152,300753023112,322897040040,bC,2400,aK,43879179936,136623872256,348927955536,283072303040,30058563396,9506688264,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X8,Xk,Xm,X16,X4x,X58,X6u,Xgj,X5z] [2,a8,a9,45009973988,30871016358,ai,200,aF,21891622772,34330479670,16951870420,ak,ab,451552080,433048267,17877045070],_c [Xhk,X0,Xt,X9,X7,X3,X24,X2,Xl,Xm,Xf,X16,X4x,X58,Xb,Xjc] [2,a8,a9,83299381723,ai,200,al,11999345596,ap,aO,14006634447,39069402373,ak,ab,8342747268,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X24,X8,X2,Xl,Xm,X4x,X58,Xnq,Xdf] [4,aI,aL,104676731156,33908763396,aJ,400,35384029880,2481778888,4831417768,36124150400,41937918800,aZ,aM,884601147,884599547],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X2,Xm,Xf,X4x,X58,Xb,X6u,Xb6] [4,aI,aL,64129571021,36124166400,69292801276,aJ,400,40215471648,6553864920,35384045880,aZ,aM,32902274992,a7,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X24,X2,Xl,Xm,X16,X4x,X58,Xb,Xm6] [12,bf,bj,358260234818,75188255778,b9,1200,aK,41032287714,b7,99275721990,ba,bl,bq,19092697746,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X24,X2,Xl,Xm,X16,X4x,X58,Xb,Xph] [24,bB,25645754064,716520469636,150376511556,bC,2400,aK,82064575428,322897040040,198551443980,283072303040,30058563396,9506688264,38185395492,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X8,Xk,Xl,Xm,X4x,X58,X6u,Xgk,X5z] [4,aI,aL,64869687541,86984808216,aJ,400,7313196656,25721194344,740120520,59629933740,aZ,aM,884601147,884599547,35384029880]]
private theorem K2:FQ.YKv 15 C1z=true:=by decide +kernel
@[reducible] private noncomputable def C20:List FQ.C:=[_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X24,X2,Xf,X4x,X58,Xb,Xdf] [2,a8,a9,30999353918,2292138550,ap,29077329628,ai,200,al,am,17692022940,ak,ab,aD,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X2,Xl,Xm,Xf,X4x,X58,Xb,X6u,Xb6] [4,aI,aL,100253737421,69292801276,aJ,400,40215471648,36124166400,6553864920,35384045880,aZ,aM,32902274992,a7,a7],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X24,X2,Xl,Xf,X4x,X58,Xb,Xm6] [12,bf,bj,365136650468,13752831300,174463977768,b9,1200,aK,aT,b7,ba,bl,bq,118368419736,a7],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X24,X2,Xf,X4x,X58,Xb,Xph] [24,bB,25645754064,478144288656,169041718120,322897040040,348927955536,bC,2400,aK,280616019408,283072303040,30058563396,9506688264,236736839472,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X2,Xl,Xm,Xf,X4x,X58,Xb,X6u,Xep] [4,aI,aL,100253737421,69292801276,aJ,400,40215471648,36124166400,6553864920,35384045880,aZ,aM,32902274992,a7,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X8,Xk,Xl,Xm,X4x,X58,X6u,Xg3,X5z] [24,bB,25645754064,415756111656,495370862886,bC,2400,43879179936,136635175124,22132714060,348933606970,30058563396,9506688264,5307606882,884599547,194612188340],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X24,X2,Xl,Xf,X4x,X58,Xb,Xdf] [2,a8,a9,57907440588,2292138550,29077329628,ai,200,al,am,ap,17692022940,ak,ab,aD,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X6u,Xfs,X5z] [56,399280906976,59840092816,888967942824,10361687280,1182403333144,650071847208,5600,102384753184,360096720816,834819072360,70136647924,22182272616,14153615152,884599547,459992436440],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X2,Xl,Xf,X4x,X58,Xb,X7v,Xgt] [2,a8,a9,44638435383,19984145490,15808324423,ai,200,am,ap,26538026410,ak,ab,aD,13269005205,a7],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X2,Xm,Xf,X4x,X58,Xb,X5n,Xgj,X5z] [2,a8,a9,57427656188,54596167978,ai,200,12779340234,10605328050,25982912020,ak,ab,9122741906,225776040,658824307,24650326270],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X24,X2,Xl,Xf,X4x,X58,Xb,Xjc] [2,a8,a9,110983461408,55368159370,aO,ai,200,al,am,ap,53076036820,ak,ab,aD,a7],_c [Xhk,X0,Xt,X9,X5,X7,X3,X24,X8,Xk,Xl,Xm,Xf,X4x,X58,Xdf] [2,a8,a9,86984770216,60446797806,ai,200,al,aF,aO,ap,29077329628,17692022940,ak,ab,a7],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X2,Xl,Xf,X4x,X58,Xb,X5n,Xb6] [22,156860356312,23508607892,756402893313,140211569160,319850625908,255385368546,2200,257231351124,269450942960,265380280100,27553683113,8714464242,217008769516,aj,bt],_c [Xhk,X0,Xt,X9,X5,Xd,X7,X3,X24,X8,Xk,Xm,Xf,X4x,X58,Xm6] [12,bf,bj,378152108216,362680786836,b7,b9,1200,aK,21939589968,68311936128,174463977768,ba,bl,bq,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X5n,Xgk,X5z] [8,57040129568,8548584688,150374162717,1480241040,191661639372,92867406744,800,14626393312,51442388688,119259867480,10019521132,3168896088,884601147,2653800241,97306094170],_c [Xhk,X0,Xt,X9,X5,X7,X3,X24,X2,Xl,Xm,Xf,X4x,X58,Xb,Xjc] [2,a8,a9,122368784096,78138804746,ai,200,al,11999345596,ap,aO,53076036820,ak,ab,8342747268,a7]]
private theorem K1:FQ.YKv 15 C20=true:=by decide +kernel
@[reducible] private noncomputable def C21:List FQ.C:=[_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X2,Xf,X4x,X58,Xb,X5n,Xb6] [22,156860356312,23508607892,486951950353,140211569160,269450942960,319850625908,255385368546,2200,257231351124,265380280100,27553683113,8714464242,217008769516,aj,bt],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X2,Xf,X4x,X58,Xb,X5n,Xep] [22,156860356312,23508607892,486951950353,140211569160,269450942960,319850625908,255385368546,2200,257231351124,265380280100,27553683113,8714464242,217008769516,aj,bt],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X5n,Xg3,X5z] [48,342240777408,51291508128,928782978712,61957451060,0xf9362dd10a,557204440464,4800,87758359872,255578327308,689021202470,60117126792,19013376528,5307606882,2653800241,530760560200],_c [Xhk,X0,Xt,X9,X5,Xd,X7,X3,X24,X2,Xm,Xf,X4x,X58,Xb,Xjc] [2,a8,a9,95460697426,78138804746,ap,ai,200,al,11999345596,aO,53076036820,ak,ab,8342747268,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X5n,Xfs,X5z] [104,741521684384,111131600944,1994671118936,19243133520,2438525307016,1207276287672,10400,190143113056,668751052944,1550378277240,130253774716,41195649144,14153615152,2653800241,1238441221800],_c [Xhk,X0,Xt,X9,Xg,X7,X3,X8,Xk,Xm,X16,X4x,X58,X6d,Xgj,X5z] [2,a8,a9,53288428788,35386537158,ai,200,aF,24901969972,35835653270,22972564820,ak,ab,301034720,583565627,ap],_c [Xhk,X0,Xt,X9,X5,Xg,X7,X3,X2,Xl,Xf,X4x,X58,Xb,X6d,Xb6] [20,142600323920,21371461720,725033463135,199841454900,290773296280,232168516860,2000,233846682840,269080866700,265380264100,25048802830,7922240220,197280699560,aj,6192202429],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X24,X2,Xm,X16,X4x,X58,Xb,Xm6] [12,bf,bj,196811714798,b7,75188255778,b9,1200,aK,41032287714,99275721990,ba,bl,bq,19092697746,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X6d,Xgk,X5z] [2,a8,a9,35750621623,370060260,52338415578,ai,200,aF,12860597172,29814966870,ak,ab,294867049,589733298,26538026410],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X2,Xf,X4x,X58,Xb,X6d,Xb6] [20,142600323920,21371461720,455952596435,199841454900,269080866700,290773296280,232168516860,2000,233846682840,265380264100,25048802830,7922240220,197280699560,aj,6192202429],_c [Xhk,X0,Xt,X9,X5,Xd,Xg,X7,X3,X2,Xf,X4x,X58,Xb,X6d,Xep] [20,142600323920,21371461720,455952596435,199841454900,269080866700,290773296280,232168516860,2000,233846682840,265380264100,25048802830,7922240220,197280699560,aj,6192202429],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X6d,Xg3,X5z] [2,a8,a9,36733510453,2335837920,49389749088,ai,200,aF,10894819512,28832078040,ak,ab,294867049,98288883,24572248750],_c [Xhk,X0,Xt,X9,Xd,X7,X3,X24,X2,Xm,Xf,X16,X4x,X58,Xb,Xjc] [2,a8,a9,56391295053,ap,ai,200,al,11999345596,aO,14006634447,39069402373,ak,ab,8342747268,a7],_c [Xhk,X0,Xt,X9,Xd,Xg,X7,X3,X8,Xk,Xm,X4x,X58,X6d,Xfs,X5z] [40,285200647840,42742923440,720909765440,7401205200,0xf3b840dd08,464337033720,4000,73131966560,257211943440,596299337400,50097605660,15844480440,7076807576,884599947,530760528200],_c [Xhk,X0,Xt,Xc,X7,X3,Xa,X17,X97,X2i,Xaa,Xkl,X65,Xhc,Xi,X8b] [2,a8,a9,8659931522,ai,200,855051112,23915597018,4570747910,80662334250,2188980889,ab,54848990920,2673001598,52756244492,914149582],_c [Xk5,X1a,X1,X7,Xe,X4,Xa,X2,Xr,X42,X1t,Xh,Xaa,VUQ,Xb,Xl7] [6,aA,110349380942,aW,16000,600,aH,50308041704,39691926296,ao,226450268558,140307991704,41643949093,aB,39338246720,aG]]
private theorem Kb:FQ.YKv 15 C21=true:=by decide +kernel
@[reducible] private noncomputable def C22:List FQ.C:=[_c [Xk5,X1a,X9,X7,Xe,X4,Xa,X17,X42,X1t,Xh,Xaa,VUQ,X2d,Xi,Xl7] [6,aA,110349380942,aW,16000,600,aH,aT,ao,226450268558,29958610762,41643949093,aB,aP,150041307238,aG],_c [Xk5,X1a,X1,X7,Xe,X4,Xa,X17,X2,Xr,X42,X1t,Xh,X46,Xmo,Y8C] [6,aA,250657406646,aW,16000,600,aH,78676493440,aP,39691926296,ao,86142242854,140307991704,aG,2366671033,aB],_c [Xk5,X0,X1,X7,X4,Xa,X8,Xk,X30,X1r,Xh,Xv,X1d,X1l,Xrb,YIc] [3,aN,75020653619,34825277529,300,aj,aC,50308057704,50308049704,aX,89999959000,-4733358066,8000,48472940013,aq,aw],_c [Xk5,X0,X1a,X1,X7,Xe,X4,Xa,X8,X1l,Xbs,VWf,Xxo,Xo,Xi,VTG] [6,ao,aA,110349414942,aW,16000,600,aH,aP,96945880026,-2366671033,aB,280616017408,aT,179999918000,140307991704],_c [Xk5,X0,X1a,X9,X1,X7,Xe,X4,Xa,X8,X1l,Xbs,VWf,Xo,Xi,Xpc] [6,ao,aA,280616017408,110349414942,aW,16000,600,aH,aP,96945880026,-2366671033,aB,aT,179999918000,aG],_c [Xk5,X0,X1a,X9,X1,X7,Xe,X4,Xa,X8,Xh,X1l,X7o,X2b,Xkh,Xo] [6,ao,aA,100616099408,290349332942,aW,16000,600,aH,aP,179999918000,96945880026,-2366671033,aB,aG,aT]]
private theorem aS:FQ.YKv 15 C22=true:=by decide +kernel
@[reducible] private noncomputable def C23:List FQ.C:=[_c [Xk5,X1a,X9,X1,X1i,X7,Xe,X4,Xa,X2,X42,X1t,Xh,VUQ,Xb,X2g,VWn] [5,bu,42950231444,87021004353,57020127518,77048851721,19006722506,500,a_,58461670710,bm,112681720441,73973094976,bx,49320174890,21889808890,57020127518],_c [Xk5,X1a,X9,X1,X1i,X7,Xe,X4,Xa,X2,X42,X1t,Xh,Xaa,VUQ,Xb,VWn] [10,10685730860,120924157112,156530161594,aG,162853626998,46769368568,1000,al,116923341420,71300161960,190339746658,112922495728,10944904445,3961120110,98640349780,aG],_c [Xk5,X1a,X9,X1,X1i,X7,Xe,X4,Xa,X10,X42,X1t,VUQ,X2d,Xi,X2g,VWn] [5,bu,116923326420,13047909377,18045680378,77048851721,19006722506,500,a_,38974447140,bm,112681720441,bx,9141495820,34998647836,21889808890,57020127518],_c [Xk5,X1a,X9,X1,X1i,X7,Xe,X4,Xa,X10,X42,X1t,Xaa,VUQ,X2d,Xi,VWn] [10,10685730860,233846652840,43607665866,62359131424,162853626998,46769368568,1000,al,77948894280,71300161960,190339746658,10944904445,3961120110,18282991640,34973601448,aG],_c [Xk5,X0,X1,X7,Xe,X4,Xa,X17,X2,Xr,X1t,Xh,Xv,Xj,V_u,Y8D,Xae] [3,aN,55174690471,be,8000,300,aj,39338246720,aC,aX,91835085691,70153995852,-4733342066,aq,aQ,aw,aQ],_c [Xk5,X0,X1,X7,Xe,X4,Xa,X17,X2,Xr,X1t,Xh,Xv,V_v,Xa0,X1x,Xae] [3,aN,55174690471,be,8000,300,aj,39338246720,aC,aX,91835085691,70153995852,-4733342066,aQ,aq,aw,aQ],_c [Xk5,X0,X5,X7,X4,Xa,X17,X2,X1t,Xh,Xv,X1d,VYt,Xa0,VTN,Xae,Y2K] [8,57040129568,94209939528,92867406744,800,bt,157824559648,14626393312,318459815804,187077322272,-122971669118,36783148314,111930247293,8548584688,3168896088,111930247293,110349380942],_c [Xk5,X0,X1,X7,Xe,X4,Xa,X2,Xr,X1t,Xh,Xv,VYt,Xa0,VTN,Xae,Xb] [3,aN,55174690471,be,8000,300,aj,25154020852,aX,91835085691,70153995852,-4733342066,aQ,aq,aw,aQ,19669123360],_c [Xk5,X0,X9,X7,X4,Xa,X17,X1t,Xh,Xv,VYt,Xa0,VTN,Xae,V_k,Xi,X52] [1,7130016196,18391574157,11608425843,100,a7,aD,30611689897,4993091127,-1577778022,11692334142,1068573086,396112011,11692334142,8000,25006905873,1828299164],_c [Xk5,X9,X1,X7,Xe,X4,Xa,X2,Xr,X42,Xh,Xv,Y3b,X8q,VYL,Xae,Y3a] [3,39338246720,15836443751,be,8000,300,aj,aC,59184209868,aN,30815749132,-4733342066,aq,9506706267,aw,aQ,25929607003],_c [Xk5,X1,X7,X4,Xa,X8,Xk,X30,X1r,Xh,Xv,X1d,X8q,VYL,X4j,Y0q,X1s] [3,75020653619,34825277529,300,aj,aC,50308057704,50308049704,aX,89999959000,-4733358066,8000,9506706267,aw,aq,5941680165,-21390048588],_c [Xk5,X1,X7,X4,Xa,X8,Xk,X30,X1r,Xh,Xv,X1d,VYL,X4j,Y0q,Xad,X2n] [3,75020653619,34825277529,300,aj,aC,50308057704,50308049704,aX,89999959000,-4733358066,8000,aw,aq,5941680165,-2376690071,7130016196],_c [Xk5,X9,X1,X7,X4,Xa,X8,X30,X42,Xh,Xv,X1d,X3o,VYL,Xae,X4j,Xdz] [3,26541337044,51827003523,34825277529,300,aj,aC,35077002426,11883342321,43612658808,-4733358066,8000,23193650096,aw,5941680165,aq,9506706267],_c [Xk5,X0,X5,X7,Xe,X4,Xa,X8,X10,X1t,Xh,X5e,X7k,X1c,X5k,Xj,X6r] [2,a8,135482732175,72787983555,6130524719,200,aR,aF,15589778856,42304871520,68489634143,21720303575,46242386451,-37310082431,13136521136,a9,ab],_c [Xk5,X0,X1a,X1,X7,X4,X8,X27,Xh,X1c,X1l,Xbs,VWf,Xo,X1j,X6t,Xpc] [2,a8,a9,112629846510,ai,200,aF,aR,130691913710,21230424328,74776141998,-4327294399,ab,aU,-70691919710,19461223634,82153382448],_c [Xk5,X0,X1a,X7,Xe,X4,Xa,X17,Xr,X1t,X1c,Xbs,VWf,X2d,X6i,VVf,X32] [8,57040129568,8548584688,141911612496,49044205752,800,bt,143254193280,43823152992,106860378656,-118060776012,14098586521,3168896088,14626393312,118060776012,29071777244,187077322272]]
private theorem Kw:FQ.YKv 16 C23=true:=by decide +kernel
@[reducible] private noncomputable def C24:List FQ.C:=[_c [Xk5,X0,X1a,X9,X1,X7,X4,Xa,X17,X1c,X1l,Xbs,VWf,X6i,V_1,Xi,X26] [2,a8,a9,51340078478,80662334250,ai,200,855051112,37627840748,-14243172464,3828948414,7342652015,ab,18813920374,69092163384,59999994000,914149582],_c [Xk5,X0,X9,X1,X7,X4,Xa,X8,Xk,X10,X1t,Xh,X5e,X1c,Xs5,Xj,X1x] [10,71300161960,261232182816,16222135890,209622995566,1000,al,18282991640,46769288568,93538657136,119039584698,19383838592,46769368568,-140308025704,bo,10685730860,3961120110],_c [Xk5,X0,X1a,X5,X1i,X7,X4,Xa,X8,X10,X1t,Xh,X5e,X1c,X7o,X2b,VWY] [16,114080259136,17097169376,393027871936,135925348052,446378520388,1600,14153605552,29252786624,124718230848,523408517964,227022179288,130321853450,-390965432350,58849782637,6337792176,277454318706],_c [Xk5,X0,X1a,X9,X1,X7,Xe,X4,Xa,X17,Xr,X1t,X1c,X7o,X2b,X2d,X6i] [10,71300161960,10685730860,233846652840,43607665866,162853626998,46769368568,1000,al,120924187112,112922495728,119039584698,-140308025704,bo,3961120110,18282991640,aG],_c [Xk5,X0,X9,X5,X7,X4,X27,X10,Xh,X3g,X1c,Xu,X1l,X2x,Xj,X8m,X26] [6,ao,163767289096,41830002192,aV,600,2565153336,37627840748,54212007140,61393907466,162831278716,32497534076,177032807594,-34921473165,aA,aB,2742448746],_c [Xk5,X0,X7,X4,X2,X1c,X1l,X2x,Xj,X8m,Xb,Xbv,X9j,X6q,Xi,Xv8,Xjr] [4,aI,aJ,400,aU,36783154314,138196895312,-19969355179,aL,aM,39456139912,36783154314,167104969764,297426797214,83216833686,3538401388,73566276628],_c [Xk5,X0,Xd,X1i,X7,X4,X2,X1c,X1l,Xj,X8m,Xb,X7w,X9j,X6q,Xi,X9z] [2,a8,370060260,12001559514,ai,200,am,-3155556044,26004181254,a9,ab,aD,a7,46769330568,51843541168,59629933740,38539585924],_c [Xk5,X0,X9,X1,X7,X4,X2,Xh,X1c,X1l,X2x,Xj,X8m,Xb,Xa1,X7w,X9k] [2,a8,15846666196,59629933740,ai,200,am,59999994000,22115016675,76545326692,-9634896481,a9,ab,aD,13269013205,a7,42346342833],_c [Xk5,X0,X1,X1i,X7,X4,X2,X1t,X1c,X2x,Xj,X8m,Xb,VZ1,Xeq,Xi,X9z] [4,aI,92798540616,5692664344,aJ,400,aU,4909389260,-34769987972,18807051613,aL,aM,39456139912,11385316688,aR,166769318568,152307378300],_c [Xk5,X0,X9,X5,X7,X4,X2,Xh,X3g,X1c,X1l,X2x,Xj,X8m,Xb,Xam,Xcl] [6,ao,127812456236,287492339058,aV,600,70154004852,467492321058,155460713426,405688161804,286479349930,-55442699853,aA,aB,59184209868,87231988884,aH],_c [Xk5,X0,X1a,X9,X5,X7,X4,X27,X2,X10,Xh,X3g,X1c,Xu,X1l,X7h,V_2] [6,ao,aA,9276009738,214604273190,aV,600,aH,aP,39456139912,152026012414,15686428366,12910747268,50780525716,60021661098,12981883197,aB],_c [Xk5,X0,X1a,X9,X5,X7,X4,X27,X2,X10,Xh,X3g,X1c,Xu,X1l,Y8C,Xc3] [6,ao,aA,9276009738,214604273190,aV,600,aH,aP,39456139912,152026012414,15686428366,12910747268,50780525716,60021661098,aB,12981883197],_c [Xk5,X1a,X9,X1,X5,X1i,X7,X4,Xa,X8,X10,X5e,X1c,Xu,X93,X1s,X3q] [3,aq,72520674885,26267796110,20612270332,788885011,39558635595,300,aj,aC,am,2366679033,-26540232328,bo,-25997573231,-21390048588,aw],_c [Xk5,X1a,X9,X1,X5,X1i,X7,X4,Xa,X8,X10,X5e,X1c,Xu,Xad,X2n,X3q] [3,aq,72520674885,26267796110,20612270332,788885011,39558635595,300,aj,aC,am,2366679033,-26540232328,bo,-18867557035,7130016196,aw],_c [Xk5,X1a,X9,X1,X5,X1i,X7,X4,Xa,X8,X10,X5e,X1c,Xu,Xfm,Xdz,X3q] [3,aq,72520674885,26267796110,20612270332,788885011,39558635595,300,aj,aC,am,2366679033,-26540232328,bo,4607524643,aN,aw]]
private theorem Kx:FQ.YKv 16 C24=true:=by decide +kernel
@[reducible] private noncomputable def C25:List FQ.C:=[_c [Xk5,X0,X9,X1,X1i,X7,Xe,X4,Xa,X8,X10,X1t,Xh,Xv,Xj,Xvp,Y8D,Xa2] [5,bm,99436525696,39290633657,31179565712,81426813499,23384684284,500,a_,9141495820,38974447140,59519792349,17486800724,38880438458,bu,aY,bx,aY],_c [Xk5,X0,X9,X1,X1i,X7,Xe,X4,Xa,X8,X10,X1t,Xh,Xv,Xvq,Xa0,X1x,Xa2] [5,bm,99436525696,39290633657,31179565712,81426813499,23384684284,500,a_,9141495820,38974447140,59519792349,17486800724,38880438458,aY,bu,bx,aY],_c [Xk5,X0,X9,X1,X1i,X7,Xe,X4,Xa,X8,X10,X1t,Xh,Xv,VUZ,Xa0,VTN,Xa2] [5,bm,99436525696,39290633657,31179565712,81426813499,23384684284,500,a_,9141495820,38974447140,59519792349,17486800724,38880438458,aY,bu,bx,aY],_c [Xk5,X0,X9,X1,X7,X4,X17,X10,Xv,X1l,VUZ,Xa0,VTN,X3m,V_k,Xi,X26,Xdn] [1,7130016196,27807667019,55159732469,11608425843,100,4689864057,a_,16114228918,4772323983,2846330672,1068573086,396112011,2846330672,53076028820,25576995265,a7,1710102224],_c [Xk5,X9,X1,X1i,X7,Xe,X4,Xa,X8,X10,X30,X42,Xh,X1d,Xuv,X8q,YId,Xa2] [9,138631806112,100071460685,57957488288,111575869686,7100037099,900,7961403123,16454692476,51811304788,27514050096,64170145764,71830181444,29489584593,9617157774,138288911877,3565008099,27442198269]]
private theorem bA:FQ.YKv 17 C25=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kZN:Rules53 .f 256 ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.he.1
  have t:=h.q.hr
  have y:=h.q.hv.2
  have o:=h.q.hv.1
  have d:=h.limit
  have u3:=h.pay.pole.1
  have u4:=hz.hw
  have u8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -256\/0<=4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.f14 bF 0 ζ m s h.q.hi t h.b0 h.so h.cz u8 u3 un ezr kwz l0 y0
  ·rcases h.noGPay with u5|⟨u5,u9⟩|u5
   ·exact j1 bD 0 s o y h.b0 h.so az u4 t0 u5
   ·rcases h.cash67 with l|⟨l,u1⟩;exact g0 Yj 0 u5 l;exact f0 K2 0 ζ m n s y t h.b0 h.cz h.pay.floor un ezr az u4 t0 y0 u1
   ·rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u7,u0⟩|⟨l,u1,u7,u0⟩|⟨l,u1,u7,u0⟩|⟨l,u1,u7,u0⟩|⟨l,u1,u7,u0⟩
    ·rcases h.cash67 with x|⟨x,u6⟩;exact g0 Yj 0 l x;exact f0 K2 1 ζ m n s y t h.b0 h.cz ezr erz az u4 t0 y0 u5 u6
    ·exact f0 K2 2 ζ m n s t h.b0 h.cz d ut ez ezr t0 y0 u5 l u1
    ·rcases h.ucM with x|x|x|x|⟨x,u6⟩|x|x|x;exact g0 Yj 1 l x;exact p0 Y4 0 u1 x;exact f0 K2 3 ζ m n s y h.b0 h.cz u3 un ezr u4 t0 y0 u7 u0 x;exact f0 K2 4 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l x;exact f0 K2 5 ζ m n s y t h.b0 h.cz d u3 ut ezr t0 y0 x u6;exact f0 K2 6 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u7 x;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l x;exact f0 K2 8 ζ m n s o y h.b0 h.cz d u3 un ezr u4 t0 y0 x
    ·rcases h.zero67 with x|x|x|⟨x,u6⟩|x|x|x;exact g0 Yj 1 l x;exact p0 Y4 0 u1 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K2 9 ζ m n s t h.b0 h.cz u3 un ezr u4 t0 y0 u0 x j;exact f0 K2 10 ζ m n s h.b0 h.cz d ut ez ezr erz u4 t0 y0 l j;exact f0 K2 11 ζ m n s t h.b0 h.cz d u3 ut ez ezr t0 y0 j u2;exact f0 K2 12 ζ m n s y t h.b0 h.cz ut ezr erz t0 y0 l u0 j;exact f0 K2 13 ζ m n s t h.b0 h.cz d ut ez ezr u4 t0 y0 l j;exact f0 K2 14 ζ m n s t h.b0 h.cz d ut ez ezr u4 t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K2 15 ζ m n s t h.b0 h.cz u3 un ez ezr t0 y0 u0 u6 j;exact f0 K2 10 ζ m n s h.b0 h.cz d ut ez ezr erz u4 t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 K1 1 ζ m n s t h.b0 h.cz ut ez ezr erz t0 y0 l u0 j;exact f0 K1 2 ζ m n s o t h.b0 h.cz d ut ez erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 4 ζ m n s t h.b0 h.cz ut ez ezr erz t0 y0 l u0 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K1 5 ζ m n s t h.b0 h.cz u3 un ez ezr t0 y0 u0 x j;exact f0 K2 10 ζ m n s h.b0 h.cz d ut ez ezr erz u4 t0 y0 l j;exact f0 K1 6 ζ m n s o t h.b0 h.cz d ut ez erz t0 y0 l u2;exact f0 K1 1 ζ m n s t h.b0 h.cz ut ez ezr erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K1 7 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 x j;exact f0 K2 10 ζ m n s h.b0 h.cz d ut ez ezr erz u4 t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 K2 12 ζ m n s y t h.b0 h.cz ut ezr erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j
    ·exact f0 K1 8 ζ m n s o t h.b0 h.cz ut ez erz t0 y0 l u7 u0
    ·rcases h.zero67 with x|x|x|⟨x,u6⟩|x|x|x;exact g0 Yj 1 l x;exact p0 Y4 0 u1 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K1 9 ζ m n s t h.b0 h.cz ut ezr erz t0 y0 l u0 x j;exact f0 K1 10 ζ m n s o t h.b0 h.cz d ut ez erz t0 y0 l j;exact f0 K1 11 ζ m n s o h.b0 h.cz d u3 un ez ezr erz t0 y0 u2;exact f0 K1 12 ζ m n s o t h.b0 h.cz ut ez erz t0 y0 l u0 j;exact f0 K1 13 ζ m n s o y h.b0 h.cz d u3 un ezr erz t0 y0 j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 K1 14 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 u6 j;exact f0 K1 15 ζ m n s o h.b0 h.cz d ut ez ezr erz t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 0 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 Kb 1 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 2 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 x j;exact f0 Kb 3 ζ m n s o y h.b0 h.cz d ut ezr erz t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 0 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 4 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 x j;exact f0 K2 4 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 0 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j
    ·rcases h.zero67 with x|x|x|⟨x,u6⟩|x|x|x;exact g0 Yj 1 l x;exact p0 Y4 0 u1 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 5 ζ m n s t h.b0 h.cz u3 un ezr u4 t0 y0 u0 x j;exact f0 K2 4 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K2 11 ζ m n s t h.b0 h.cz d u3 ut ez ezr t0 y0 j u2;exact f0 Kb 6 ζ m n s o t h.b0 h.cz ut ez erz t0 y0 l u0 j;exact f0 Kb 7 ζ m n s y t h.b0 h.cz d ut ezr u4 t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 8 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 u6 j;exact f0 K2 10 ζ m n s h.b0 h.cz d ut ez ezr erz u4 t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 9 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 Kb 7 ζ m n s y t h.b0 h.cz d ut ezr u4 t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 Kb 10 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 x;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 11 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 x j;exact f0 Kb 12 ζ m n s y h.b0 h.cz d ut ezr erz u4 t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 9 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;rcases h.ucM with j|j|j|j|⟨j,u2⟩|j|j|j;exact g0 Yj 1 l j;exact p0 Y4 0 u1 j;exact f0 Kb 13 ζ m n s y t h.b0 h.cz u3 un ezr t0 y0 u0 x j;exact f0 K2 4 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 0 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l u2;exact f0 Kb 9 ζ m n s o y t h.b0 h.cz ut erz t0 y0 l u0 j;exact f0 K2 7 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j;exact f0 K1 3 ζ m n s o y t h.b0 h.cz d ut erz t0 y0 l j
  ·have tf:4*(k-r+w)<= -256:=by clear ζ;omega
   rcases h.neg hz with u5|⟨u5,u9⟩
   ·rcases h.vCases with l|⟨l,u1,u7,u0,v1,v0⟩
    ·exact FQ.f14 bF 1 ζ m n h.q.he.2 h.q.hK h.b0 h.cz u8 u3 uk ez tf y0 u5 l
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
     exact FQ.f14 bF 2 ζ m n h.q.hi h.b0 h.cz u8 u3 tf y0 u5 l u0 v0 ve
   ·rcases h.fix with l|⟨l,u1,u7⟩;exact FQ.f14 bF 3 ζ m n h.q.hi o h.b0 h.cz u8 ut ez tf y0 u5 u9 l;rcases h.cash67 with x|⟨x,u6⟩;exact g0 Yj 0 l x;exact f0 Kb 14 ζ m n h.q.he.2 h.b0 h.cz u8 um av kwz tf y0 u5 u9 u1 u6
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.pay.pos
  have o:=h.q.hi
  have u0:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,j⟩|⟨n,j⟩;rcases h.fix with l|⟨l,d,u1⟩;rcases hf with y|y;rcases more (by clear ζ;omega) with m|m;exact q0 Kw 0 ζ s u0 o h.q.ha h.b0 h.so h.cz t ut cm hg ie j l y m;exact f0 Kb 15 ζ s o h.b0 h.so h.cz t ut uv cm hg ie n j l m;rcases more (by clear ζ;omega) with m|m;exact q0 Kw 1 ζ s u0 o h.q.ha h.b0 h.so h.cz t ut cm hg ie n j l m;exact f0 Kb 15 ζ s o h.b0 h.so h.cz t ut uv cm hg ie n j l m;rcases h.cash67 with y|⟨y,u2⟩;exact g0 Yj 0 l y;rcases hf with m|m;rcases more (by clear ζ;omega) with x|x;exact q0 Kw 2 ζ s u0 o h.q.ha h.b0 h.so h.cz t av cm hg j l d m x;exact f0 aS 0 ζ s u0 h.b0 h.so h.cz t um cm hg ie n j l d x;rcases more (by clear ζ;omega) with x|x;exact q0 Kw 3 ζ s u0 o h.q.ha h.b0 h.so h.cz t av cm hg n j l d x;exact f0 aS 0 ζ s u0 h.b0 h.so h.cz t um cm hg ie n j l d x;exact f0 aS 1 ζ s o h.b0 h.so h.cz t um ut uv cm hg ie gr n j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hi
  have x:=h.q.hc
  have d:=h.q.he.1
  have u0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact j0 bA 0 ζ x d m h.q.ha h.b0 h.so h.cz l u0 av hg ie hk hL wax0 wax1 j;exact q0 Kw 4 ζ x m h.b0 h.so h.cz l um ut uv hg ie hk hL wax0 wax1 j;rcases nu with j|j;exact j0 bA 1 ζ x d m h.q.ha h.b0 h.so h.cz l u0 av hg ie hk wax0 wax1 wax3 j;exact q0 Kw 5 ζ x m h.b0 h.so h.cz l um ut uv hg ie hk wax0 wax1 wax3 j;rcases nu with j|j;exact j0 bA 2 ζ x d m h.q.ha h.b0 h.so h.cz l u0 av hg ie hk wax0 wax1 wax3 j;obtain n|n:=step53 k 42;exact q0 Kw 6 ζ x h.q.hv.1 h.b0 h.cz l um ut hg ie hk hs wax0 wax1 wax3 j n;rcases h.fix with s|⟨s,o,u5⟩;exact q0 Kw 7 ζ x m h.b0 h.so h.cz l ut uv hg ie hk wax0 wax1 wax3 j s;rcases h.cash67 with u2|⟨u2,u4⟩;exact g0 Yj 0 s u2;obtain u1|u1:=h.byT74 0;exact j0 bA 3 ζ x d m h.b0 h.cz um av hk g0x0 wax0 wax1 wax3 j n o u4 u1;exact q0 Kw 8 ζ x d h.b0 h.cz l um hg ie hk wax0 wax1 wax3 j n o u1;exact f0 aS 2 ζ x m h.b0 h.cz l u0 un ur ue ie hk hs g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact j0 bA 4 ζ d m h.q.ha h.b0 h.so h.cz l u0 av ur cm ie hs lmu g0x0 y j;rcases uca nuq with n|⟨n,u3⟩;exact q0 Kw 9 ζ d m h.b0 h.so h.cz l ut uv cm ie hk lmu g0x0 y j n;rcases h.bucket hg with s|⟨s,o⟩|⟨s,o⟩|⟨s,o⟩;exact g0 Yj 2 g0x0 s;exact q0 Kw 10 ζ m h.b0 h.cz l u0 un ur ue ie hk hs g0x0 y n u3 o;exact q0 Kw 11 ζ m h.b0 h.cz l u0 un ur ue ie hk hs y n u3 s o;exact q0 Kw 12 ζ d m h.b0 h.cz l u0 ur cm ie hk hs rv y j n o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have t:=h.q.hc
  have x:=h.q.hv.1
  have o:=h.q.he.1
  have d:=h.q.hL
  have u0:=h.q.hi
  have u2:=h.pay.pos
  have u3:=h.q.ha
  have u6:=h.pay.pole.1
  have v0:=high.w2
  have v1:=h.q.hv.2
  have v2:=h.q.he.2
  have v8:=h.pay.floor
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
   ·exact j1 bD 1 x v1 u3 h.b0 h.so hg hw j wax0
   ·exact j1 bD 2 x v1 u3 h.b0 h.so hg hw j wax0
   ·exact q0 Kw 13 ζ t x h.b0 h.so h.cz u2 u6 av hg ie la hw j wax0 wax1 wax2
   ·obtain n|n:=step53 r 230;obtain l|l:=h.byR74 114;exact FQ.f9 bE 0 v2 x v1 u3 h.b0 h.so hg j wax0 l;exact FQ.f9 bE 1 x u3 h.b0 h.so hg ie j wax0 n l;rcases h.uCases with l|⟨l,u4,u7,v5,v6⟩;rcases h.vCases with s|⟨s,v7,y3,v9,y4,y5⟩;obtain m|m:=h.byR74 115;exact f0 aS 3 ζ t d u0 h.b0 h.so h.cz u2 u6 g0x0 wax0 wax1 n l s m;exact f0 aS 4 ζ t d o u0 h.b0 h.so h.cz u2 u6 g0x0 wax0 wax1 l s m;obtain m|m:=h.byR74 115;exact r0 bG 0 v2 hg j wax0 v7 v9 m;exact q0 Kw 14 ζ t d u0 h.b0 h.cz u6 v8 ie j g0x0 wax0 wax1 l s v7 m;obtain s|s:=step53 k 141;obtain m|m:=step53 e 0;exact FQ.f9 bE 2 x h.b0 h.so hg ie j wax0 u7 s m;exact q0 Kw 15 ζ t d h.b0 h.so h.cz u2 um uv hg j wax0 wax1 u4 u7 s m;rcases h.fix with m|⟨m,v3,y0⟩;exact g0 Yj 0 u4 m;rcases h.cash67 with u8|⟨u8,y1⟩;exact g0 Yj 0 u4 u8;exact q0 Kx 0 ζ t d o u0 h.b0 h.cz u2 um j g0x0 wax0 wax1 u7 s v3 y1
   ·exact q0 Kx 1 ζ t o u0 h.b0 h.cz u2 u6 un av hg ie la j wax0 wax1 wax3
   ·obtain n|n:=h.byR74 89;exact q0 Kx 2 ζ t d x u3 h.b0 h.cz u2 u6 av hg ie la j wax0 wax2 n;rcases h.uCases with l|⟨l,u4,u7,v5,v6⟩;exact f0 aS 5 ζ t d o u0 h.b0 h.so h.cz u2 u6 ie g0x0 wax0 wax2 n l;exact q0 Kx 3 ζ t d o u0 h.b0 h.so h.cz u2 um uv hg j wax0 wax2 u4 u7
   ·rcases h.ubv high with ⟨n,u1⟩|⟨n,u1,u9,u5⟩|⟨n,u1,u9,u5⟩|⟨n,u1,u9,u5,y2⟩|⟨n,u1,u9,u5,y2⟩;rcases h.cash67 with l|⟨l,u4⟩;exact g0 Yj 0 n l;exact q0 Kx 4 ζ t o x h.b0 h.cz v8 av ie lm j v0 g0x0 wax0 wax1 wax2 u4;obtain l|l:=h.byR74 85;obtain s|s:=step53 r 170;exact FQ.f7 Yl 0 x v1 u3 hg lm j u1 s;rcases h.vCases with m|⟨m,v3,y0,y6,y8,y9⟩;obtain u8|u8:=step53 p 798;exact FQ.f9 bE 3 v2 x v1 j g0x0 wax0 u1 u5 l u8;obtain v4|v4:=step53 k 213;exact q0 Kx 5 ζ t h.b0 h.cz ut j g0x0 wax0 wax1 wax2 n u9 l s m u8 v4;exact q0 Kx 6 ζ t v1 u3 h.b0 h.cz ut j g0x0 wax1 wax2 n u5 l s m v4;exact FQ.f7 Yl 1 v2 v1 hg j v0 l m v3;exact q0 Kx 7 ζ t o u0 h.b0 h.cz ut ie j g0x0 wax0 wax1 wax2 n u1 u5 l;rcases h.vCases with l|⟨l,u4,u7,v5,v6,w0⟩;obtain s|s:=step53 i 0;obtain m|m:=step53 k 213;exact j1 bD 3 lm j g0x0 wax0 u1 l s m;exact q0 Kx 8 ζ t u0 u3 h.b0 h.cz ut hg j wax0 wax1 wax2 n u9 u5 l m;exact p0 Y4 1 v2 u1 l s;exact r0 bG 1 v2 u0 v0 u9 l u4;exact q0 Kx 9 ζ t o x h.b0 h.cz ut ie lm j g0x0 wax0 wax1 wax2 n u1 u5;exact q0 Kx 9 ζ t o x h.b0 h.cz ut ie lm j g0x0 wax0 wax1 wax2 n u1 u5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 Kx 10 ζ t d o x h.b0 h.cz v8 ut av ie lm j v0 g0x0 wax0 y7
    ·exact q0 Kx 11 ζ t d o x h.b0 h.cz v8 ut av ie lm j v0 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kx 12 ζ d o u0 x u3 h.b0 h.cz u2 u6 av la j v0 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kx 13 ζ d o u0 x u3 h.b0 h.cz u2 u6 av la j v0 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 Kx 14 ζ d o u0 x u3 h.b0 h.cz u2 u6 av la j v0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofF12863x181
