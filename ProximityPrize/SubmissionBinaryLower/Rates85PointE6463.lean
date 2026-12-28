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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->w0
private def a7:Int:=7234638794
private def a8:Int:=1365321160
private def a9:Int:=391055580
private def ai:Int:=1173166740
private def aj:Int:=4715674896
private def ao:Int:=21603543046
private def al:Int:=1571891632
private def am:Int:=3143783664
private def ak:Int:=227553528
private def ab:Int:=75851176
private def ap:Int:=3143783264
private def aq:Int:=4095963480
private def aw:Int:=9431350992
private def aB:Int:=2357837448
private def aC:Int:=4715675496
private def aA:Int:=709102476
private def aG:Int:=2730642320
private def aH:Int:=6287567328
private def aD:Int:=586583370
private def aF:Int:=113776764
private def aL:Int:=3617319397
private def aM:Int:=7978444255
private def aI:Int:=782111160
private def aJ:Int:=151702352
private def aK:Int:=354551238
private def aN:Int:=20284103134
private def aO:Int:=-1249809187
private def aR:Int:=10801771523
private def aP:Int:=682660580
private def aQ:Int:=785945816
private def aS:Int:=-528432656
private def aT:Int:=1595688851
private def aX:Int:=28787995172
private def aU:Int:=195527790
private def aV:Int:=236367492
private def aY:Int:=2047981740
private def aZ:Int:=1512799959
private def a_:Int:=7943759984
private def aW:Int:=37925588
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseF32x60x1109p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[_c [Y1l,Y1m] [1,1]]
private theorem Ka:FQ.YKv 1 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[_c [X1,Xdx,Xdy,Y2I,VZC] [4,4,4,1,4],_c [Xw,VZD,Xbq,VZE,VZF,Xek,Xk9] [10,12,-6,1,10,-6,2]]
private theorem K9:FQ.YKv 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[_c [Xw,X7,X5,VUv,Xnv,Xmf,VZV,W_O,VVQ] [7,5,2,2,6,-3,1,1,3]]
private theorem Kb:FQ.YKv 9 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[_c [V5Q,X3,X9,Xd,Xg,X6,Xe,X4,Xk,X1z,Xm,X2e,Xj,X18,X2d] [3,aY,25489628958,4835132687,2417572042,aX,aL,30,2044944672,aB,5560872213,-264216328,aD,aF,aC],_c [V5Q,X3,X9,X5,Xd,Xg,Xe,X4,X8,X2,X1z,X2e,Xj,X18,Xjp] [1,aP,6642918915,53868742202,20803707677,12255479809,aR,10,59091873,aZ,aQ,-9684070500,aU,aW,aX],_c [V5Q,X3,X9,Xg,X6,X4,X8,X2,X1z,Xf,X2e,Xj,X18,Xj9,Xi] [1,aP,7442754284,1453708286,aR,10,59091873,aZ,aQ,799835369,317865654,aU,aW,2817484028,8542380829],_c [V5Q,X3,X9,X1,X6,X4,X8,X1z,X2e,Xj,X18,Xp7,X1j,Xr4,Xo,X5c] [1,aP,6642918915,799835369,aR,10,1571891832,aQ,-6116937771,aU,aW,aL,10142051567,aL,3025599918,8688347080],_c [V5Q,X3,X9,Xd,X6,X4,X8,X2,X1z,Xm,Xf,X2e,Xj,X18,Xe8,Xmv] [2,a8,20610405369,5634968056,ao,20,208112491,2935671173,al,89928745,a7,635738906,a9,ab,5634975654,2817487827],_c [V5Q,X3,X5w,X9,Xd,Xg,X6,X4,Xk,X2,X1z,Xm,Xf,X7u,Xx] [2,a8,a9,20610405369,5634968056,2817487827,ao,20,416224982,am,al,89928745,a7,567148603,ab],_c [V5Q,X3,X5w,X9,Xd,X6,X4,Xk,X2,X1w,X1z,X4i,X2i,X2s,Y9S] [4,aG,aI,26571675660,17084769256,43207086092,40,3200294066,aH,2727559082,ap,11741718506,5814833144,aJ,902683437],_c [V5Q,X3,X5w,X9,Xd,X6,Xe,X4,X1w,X1z,X2s,Xrv,Xvx,Xi,X2d] [6,aq,ai,49763202164,15721465210,63627190180,1183438958,60,18153599508,aj,ak,9905688674,1122397013,40397088360,aw],_c [V5Q,X3,X5w,X9,X5,Xd,Xe,X4,X8,X2,X20,X2s,Xrv,Xvx,Xp7,Xjp] [1,aP,aU,20470290356,53868742202,20803707677,aR,10,59091873,aZ,aQ,aW,13827371441,3231172001,aQ,29573940988],_c [V5Q,X3,X5w,X9,X1,X6,X4,X8,X2,X1z,X2s,Xrv,X2o,Xi,Xj9] [1,aP,aU,7545602352,799835369,aR,10,59091873,aZ,aQ,aW,902683437,551024849,10142051567,4168344246],_c [V5Q,X3,X5w,X9,Xd,X6,Xe,X4,X8,X2,X20,Xja,X2s,Xi,Xe8,Xmv] [6,aq,ai,39857513490,6526482110,59147881976,5662747162,60,aK,9076799754,aj,7308111823,ak,31674838644,42917018444,23816346670],_c [V5Q,X3,X5w,X9,X1,X6,X4,X8,X1z,Xja,X2s,X2o,X1j,Xel,Xo] [4,aG,aI,26571675660,3199341476,43207086092,40,aH,ap,902683437,aJ,15956888510,40568206268,10142055366,12102399672],_c [V5Q,X3,X5w,X9,X6,X4,Xk,X2,X1z,X2i,Xja,X2s,X65,Xhc,YDB] [2,a8,a9,1544119324,ao,20,aV,am,al,1599670738,3386771345,ab,a7,aN,11741718506],_c [V5Q,X3,X5w,X9,X1,X6,X4,Xk,X2,Xr,X1z,X2s,Xvx,X65,Yv5] [2,a8,a9,23427893196,1599670738,ao,20,20520470626,am,aN,al,ab,2084172123,a7,10142055366]]
private theorem K0:FQ.YKv 15 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[_c [Xkr,Xe5,X9,X5,X6,Xe,Xj,Xk,X2,X6z,X1z,Xts,Xg0,Xh,Xxv,VW2,VYo] [5,977638950,17129027549,1788358307,46223193972,7785663643,50,16402100562,7859459160,5270393944,3929729080,3413302900,13381532188,16085567626,189627940,4513417185,5270393944],_c [Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xja,Xxv,Y6w] [6,ai,a_,6286600342,57575990344,a7,60,aA,aw,aj,aq,24490468936,31913754226,5343247283,ak,15956888510],_c [Xkr,Xe5,X9,X1,X0,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xja,Xxv,VYo] [4,aI,13806180528,2063481760,6382755404,36256408428,6950677664,40,472734984,aH,ap,aG,7816638752,12765495612,902683437,aJ,6382755404],_c [Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xmo,VVd,VW2] [3,aD,3971879992,3143300171,aX,aL,30,aK,aC,aB,aY,12245234468,15956877113,66054082,aF,aM],_c [Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X6z,X1z,Xts,Xg0,Xh,Xjn,VVd,W_A] [2,a9,8143027050,1743245010,19103924672,60317229,20,8346919911,am,2703517473,al,a8,2932598918,7582112165,2439301145,ab,2703517473],_c [Xkr,X3,X9,X6k,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X3o,Xly,VYd,Y37] [6,aq,27769676794,1208786021,59993562386,4817066752,60,aA,aw,aj,12087837416,aS,14748102489,11519271564,ai,ak],_c [Xkr,X3,Xc,X5,Xe,Xj,Xk,X2,X1z,Xg0,Xh,X9a,X7k,Xfl,Xvf,X18,VV1] [6,aq,11431852998,176146695504,15788709902,60,aA,aw,aj,37502647672,75800326826,24510959618,74684132560,-24510959618,16400407199,ai,ak],_c [Xkr,X3,Xe5,X5,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,X9a,Xfl,Xuo,VVe,YwU] [4,aG,aI,86946189008,7621235332,7985394824,40,472734984,aH,ap,19920941560,40371904108,13800227968,-13800227968,-878647683,aJ,37087362820],_c [Xkr,X3,Xe5,Xc,X6,Xj,Xk,X2,X6z,X1z,Xg0,X9a,Xfl,Xuo,VVe,Yub,YwV] [2,a8,a9,17976268674,20003872308,20,51490652466,am,17084761658,al,31929436866,799835369,-17884597027,4830040926,ab,32061942113,22719729714],_c [Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xuo,VVe,YtJ,VXf] [2,a8,a9,10378429096,21883773872,ao,20,aV,am,a7,aN,a7,18309034776,aO,ab,17376694160,5662747162],_c [Xkr,X3,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,Xeh,Xg0,Xh,Xfl,Xuo,VVe,Xgu] [2,a8,a9,6903090264,1031740880,18128204214,3475338832,20,aV,am,3191377702,2542998216,6382747806,-3191377702,487860229,ab,4763269334],_c [Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xfl,VTL,X18,Xp3] [2,a8,7934831144,2159636822,18128204214,3475338832,20,3331590132,am,1031740880,al,2542998216,5351006926,-3191377702,487860229,a9,ab],_c [Xkr,X3,Xe5,X5,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,X9a,Xfl,Xgz,Xww,VVW] [3,aY,aD,106362325702,4083737285,30,89517044082,aC,29720830948,aB,82003603398,34089545747,14160788642,-43881619590,7247549183,aF,65157588395],_c [Xkr,X3,Xe5,X6,Xe,Xj,X6z,X20,Xh,Xfl,Xly,Xgz,Xww,Xzj,VU8,Xi,X2d] [3,aY,aD,28565407682,3839906887,30,3025599918,aB,5280307667,-667762470,4424110842,45239663,aF,21513956243,14648449438,6760619568,aC],_c [Xkr,X3,Xe5,X1,X6,Xj,Xk,X2,X1z,Xfl,Xly,Xgz,Xww,Xzj,VU8,Xi,Xt4] [2,a8,a9,1599670738,ao,20,aV,am,al,a7,18309034776,aO,ab,30662532230,13285838070,aN,a7],_c [Xkr,X3,Xe5,Xc,X5,Xe,Xj,X8,X2,X20,Xg0,Xh,Xfl,Xgz,Xww,VU8,Xry] [1,aP,aU,59481299177,53868742202,aR,10,59091873,aZ,aQ,55656111750,20803707677,-28787995172,4775981168,aW,45320510535,29573940988]]
private theorem K1:FQ.YKv 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[_c [Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,Xyd,VXf] [2,a8,a9,10378429096,21883773872,ao,20,aV,am,a7,aN,a7,18309034776,aO,ab,17376694160,5662747162],_c [Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,Xh,Xly,Xgz,Xww,Xyd,Yt7,Xgu] [2,a8,a9,3143790302,21883773872,ao,20,aV,am,aN,3839757188,aO,ab,10142055366,a7,al],_c [Xkr,X3,Xe5,X5,X6,Xe,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,Xyd,V_8] [4,aG,aI,207472955984,1333668804,41873417288,40,472734984,aH,ap,80547493100,ap,13967080904,-10136599115,aJ,53975816960,114294757540],_c [Xkr,X3,Xe5,X1,X6,Xe,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,Y2J,YtK] [4,aG,aI,22772752552,39707953560,3499132532,40,472734984,aH,ap,26571676140,ap,13967080904,3357355125,aJ,15601532204,16429628932],_c [Xkr,X3,X7,X6,Xj,X6z,X1z,X20,Xh,Xqm,Xfl,Xu,Xly,Xfe,X18,Xrk,X2d] [42,28671744360,190958825848,644633229814,420,42358398852,14923951150,18085773122,333565780754,54563181284,139416918122,12510496552,141216012056,-26245992927,8212167180,1592874696,66019456944],_c [Xkr,X3,X5,X0,X6,Xj,X8,X2,X1z,Xh,Xfl,Xu,Xly,Xfe,X18,Xrk,VZj] [2,a8,18443979838,830911948,ao,20,118183746,3025599918,al,6465880004,-830911948,8065550742,2177933292,aO,a9,ab,6819958066],_c [Xkr,X3,X9,X1,X6,Xj,X8,X2,X1z,Xfl,Xly,Xfe,X18,Xrk,Xkc,Xzl,Xi] [2,a8,16193254642,1599670738,ao,20,118183746,3025599918,al,aL,11074395982,aO,a9,ab,aL,6524735969,aN],_c [Xkr,X3,X1,X6,Xj,X8,X1z,Xh,Xfl,Xly,Xfe,X18,Xrk,Xzl,X1j,Xr4,Xo] [2,a8,32262202968,ao,20,am,al,30662532230,a7,18309034776,aO,a9,ab,17376694160,-10378429096,a7,6051199836],_c [Xkr,X3,X1,X6,Xj,X8,X2,X20,Xh,Xfl,Xu,Xly,Xfe,X18,Xrk,X34,Y0w] [12,8191926960,29332542119,129621258276,120,aA,18153599508,9431349792,4810566541,8654444444,35530293668,40347432016,-7498855122,2346333480,455107056,24450217061,776905348],_c [Xkr,X3,X9,X1,X6,Xj,X8,X2,X20,Xh,Xqm,Xfl,Xly,Xfe,X18,Xrk,VUd] [6,aq,14923951150,12355881114,64810629138,60,aK,9076799754,aj,60852309402,17765146834,39857515890,20173716008,-3749427561,ai,ak,18153599508],_c [Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X1z,Xh,Xqm,Xfl,Xu,Xly,Xzk,Y3C] [6,aq,ai,18221425894,9058406370,64810629138,60,aA,aw,aj,25963310538,4327222222,12981666666,8722249716,20173716008,3749427561,ak],_c [Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X1z,Xh,Xqm,Xfl,Xu,Xly,VVd,VVa] [6,aq,ai,18221425894,9058406370,64810629138,60,aA,aw,aj,25963310538,4327222222,12981666666,8722249716,20173716008,ak,3749427561],_c [Xkr,Xe5,X9,X5,X0,X6,Xe,Xj,Xk,X2,X1z,Xh,Xfl,Xu,W_C,VUF,Xfd] [3,aD,12390106945,1867410283,2835625637,28655887008,3749427561,30,aK,aC,aB,7538650160,-2835625637,2439301145,-1959597232,-2047981740,aF],_c [Xkr,Xe5,X9,X5,X0,X6,Xe,Xj,Xk,X2,X1z,Xh,Xfl,Xu,VST,VSU,Xfd] [3,aD,12390106945,1867410283,2835625637,28655887008,3749427561,30,aK,aC,aB,7538650160,-2835625637,2439301145,-1276936652,aP,aF],_c [Xkr,Xe5,X9,X5,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,X9a,Xfl,Xu,VUc,Xfd] [3,aD,15225732582,1867410283,25820261371,913801924,30,aK,aC,aB,88384508,7538650160,2835625637,-2835625637,2439301145,1959597232,aF]]
private theorem K2:FQ.YKv 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[_c [Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,X18,VTf,VXi,VSA] [4,aG,15869662288,4319273644,36256408428,6950677664,40,6663180264,aH,2063481760,ap,5085996432,10702013852,3902881832,aI,aT,aJ,aT],_c [Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,X18,VTf,VXi,Xxh] [6,aq,a_,6286600342,57575990344,a7,60,aA,aw,aj,20394505456,31913754226,aS,ai,aM,ak,aM],_c [Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,VTg,V9g,Xp3,VSA] [4,aG,15869662288,4319273644,36256408428,6950677664,40,6663180264,aH,2063481760,ap,5085996432,10702013852,3902881832,aT,aI,aJ,aT],_c [Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,VTg,V9g,Xp3,Xxh] [6,aq,a_,6286600342,57575990344,a7,60,aA,aw,aj,20394505456,31913754226,aS,aM,ai,ak,aM],_c [Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,Xye,V9g,Xxw,VSA] [4,aG,15869662288,4319273644,36256408428,6950677664,40,6663180264,aH,2063481760,ap,5085996432,10702013852,3902881832,aT,aI,aJ,aT],_c [Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,Xye,V9g,Xxw,Xxh] [6,aq,a_,6286600342,57575990344,a7,60,aA,aw,aj,20394505456,31913754226,aS,aM,ai,ak,aM],_c [Xkr,X9,X0,X6k,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,X1d,X3o,VSB,Xw9,Xwx,VSA] [3,10583572032,4621868760,10145895,28676178798,3729135771,30,aK,aC,aB,aY,9345185073,1408514756,265183760,aD,5532083478,aF,1155467190],_c [Xkr,X9,X1,Xg,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,VSB,Xw9,Xwx,Xxh,VUF] [3,3971879992,8810810046,5667509875,aX,aL,30,aK,aC,aB,15956877113,-264216328,aD,910214718,aF,1155467190,-2047981740],_c [Xkr,X5,X7,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,VSB,Xwx,Xxh,VST,VSU,W_D] [6,a_,14230360326,71806350670,a7,60,aA,aw,aj,39857514210,aS,ai,ak,aM,-455108276,a8,5667509875],_c [Xkr,X9,X6k,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X3o,Xwx,VST,VSU,VX1,VYe] [6,27769676794,1208786021,59993562386,4817066752,60,aA,aw,aj,12087837416,aS,14748102489,ak,-455108276,a8,ai,1137767640],_c [Xkr,X9,Xg,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,Xv,X3o,VSB,Xwx,Xxh,VUc] [3,12782690038,1262104852,aX,aL,30,aK,aC,aB,1137767022,7146067067,-264216328,4405405023,aD,aF,1155467190,910214718]]
private theorem K5:FQ.YKv 17 C6=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kfa:Rules53 .f 32 ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.hc
  have l:=h.q.he.1
  have m:=h.q.hv.2
  have n:=h.pay.pole.1
  have o:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)<= -32\/0<=4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨t,x⟩|⟨t,x⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩
   ·exact w0 K0 0 ζ j l m h.q.hr h.bi h.so h.cz un yn ezr t0 l0 y0 t
   ·obtain u1|u1:=step53 k (-1)
    ·exact w0 K0 1 ζ j l h.q.hv.1 m h.q.hr h.so h.cz n ut yn t0 l0 y0 u1
    ·rcases h.vCases with d|⟨d,u6,v1,v2,v3,u8⟩
     ·exact w0 K0 2 ζ j l h.q.hr h.bi h.cz n ut yn erz t0 l0 y0 u1 d
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      exact w0 K0 3 ζ j l h.q.hi h.bi h.cz n yn t0 l0 y0 x d u6 u8 vr
   ·exact w0 K0 4 ζ j l m h.bi h.cz n ut yn ezr erz t0 l0 y0 x u0
   ·exact w0 K0 4 ζ j l m h.bi h.cz n ut yn ezr erz t0 l0 y0 x u0
   ·exact w0 K0 4 ζ j l m h.bi h.cz n ut yn ezr erz t0 l0 y0 x u0
   ·exact w0 K0 4 ζ j l m h.bi h.cz n ut yn ezr erz t0 l0 y0 x u0
   ·exact w0 K0 4 ζ j l m h.bi h.cz n ut yn ezr erz t0 l0 y0 x u0
  ·exact w0 K0 5 ζ j o l m h.q.hr h.bi h.cz un ut yn ezr erz t0 y0
  ·have tf:4*(k-r+w)<= -32:=by clear ζ;omega
   obtain t|t:=h.byR74 3
   ·exact FQ.f6 K9 0 h.q.hv.1 ez kwz tf t
   ·obtain u1|u1:=ubV hb0 (by decide) (-2)
    ·exact w0 K0 6 ζ j o l m h.bi h.cz un ut uk yn kz kwz y0 u1
    ·rcases h.neg hz with d|⟨d,u6⟩
     ·rcases h.vCases with s|⟨s,v4,v5,u9,v6,v0⟩
      ·rcases h.ucJ with ⟨u3,y⟩|⟨u3,y⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩;exact w0 K0 7 ζ j o l m h.bi h.so h.cz uk yn y0 t u1 s u3;obtain u7|u7:=step53 k (-1);exact w0 K0 8 ζ j o l h.q.hv.1 m h.so h.cz n ut ay y0 t u1 y u7;exact w0 K0 9 ζ j o l h.q.hi h.bi h.cz n ut yn y0 t d s u7;exact w0 K0 10 ζ j o l m h.bi h.so h.cz n ut ay tf y0 s y u2;exact w0 K0 10 ζ j o l m h.bi h.so h.cz n ut ay tf y0 s y u2;exact w0 K0 10 ζ j o l m h.bi h.so h.cz n ut ay tf y0 s y u2;exact w0 K0 10 ζ j o l m h.bi h.so h.cz n ut ay tf y0 s y u2;exact w0 K0 10 ζ j o l m h.bi h.so h.cz n ut ay tf y0 s y u2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       exact w0 K0 11 ζ j o l h.q.hi h.bi h.cz n yn tf y0 d s u9 v0
     ·obtain s|s:=h.byR74 4;exact w0 K0 12 ζ j o l h.bi h.cz un ut yn kwz tf y0 d u6 s;exact w0 K0 13 ζ j o l h.q.hi h.bi h.cz un ut uv yn y0 u1 d s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,j⟩|⟨n,j⟩;rcases hf with m|m;rcases more (by clear ζ;omega) with l|l;exact q0 K1 0 ζ s t h.q.hv.1 h.bi h.so h.cz un ut av yn cm hg ie j m l;exact q0 K1 1 ζ s t h.q.hi h.bi h.so h.cz un ut yn cm hg ie n j l;rcases more (by clear ζ;omega) with l|l;exact q0 K1 2 ζ s t h.q.hi h.q.ha h.bi h.so h.cz un ut yn cm hg ie n j l;exact q0 K1 1 ζ s t h.q.hi h.bi h.so h.cz un ut yn cm hg ie n j l;rcases hf with m|m;exact q0 K1 3 ζ s t h.q.hi h.bi h.so h.cz un ut yn cm hg ie n j m;exact q0 K1 4 ζ s t h.q.hi h.bi h.so h.cz un ut av yn cm hg ie ef j m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.1
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact FQ.f17 K5 0 ζ s l h.q.ha h.bi h.so h.cz un ut av yn hg ie hk hL wax0 wax1 j;exact FQ.f17 K5 1 ζ s l h.q.hi h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 j;rcases nu with j|j;exact FQ.f17 K5 2 ζ s l h.q.ha h.bi h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 j;exact FQ.f17 K5 3 ζ s l h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 j;rcases nu with j|j;exact FQ.f17 K5 4 ζ s l h.q.ha h.bi h.so h.cz un ut av yn hg ie hk wax0 wax1 wax3 j;exact FQ.f17 K5 5 ζ s l h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 j;exact q0 K1 5 ζ s l h.q.hs h.bi h.so h.cz un ut yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact FQ.f17 K5 6 ζ l h.q.ha h.q.hs h.bi h.so h.cz un ut yn cm ie hs rv lmu g0x0 y j;rcases h.bucket hg with m|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;exact FQ.f1 Ka 0 g0x0 m;exact FQ.f17 K5 7 ζ l h.q.hi h.q.hr h.bi h.so h.cz un ut yn ie hk lmu g0x0 y j n;rcases uca nuq with x|⟨x,o⟩;exact FQ.f17 K5 8 ζ h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn ie hk lmu y j m n x;exact FQ.f17 K5 9 ζ l h.q.hs h.bi h.so h.cz un ut yn ie hk rv y m n x o;exact FQ.f17 K5 10 ζ l h.q.hr h.bi h.so h.cz un ut yn cm ie hk rv lmu y j n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have n:=h.q.hL
  have x:=h.q.he.1
  have o:=h.q.hi
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=h.q.he.2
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
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u4 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u4 h.b0 h.so hg hw j wax0
   ·exact q0 K1 6 ζ m u6 u0 h.so h.cz un ut yn hg ie la hw j wax0 wax1 wax2
   ·obtain s|s:=h.byR74 14;obtain l|l:=step53 k 17;exact q0 K1 7 ζ m n u0 h.bi h.so h.cz un ut yn hg ie la j wax0 wax1 l;exact q0 K1 8 ζ m n u6 h.bi h.cz un ut av yn hg la j wax0 wax1 s l;obtain l|l:=ubS (ubj a) (by decide) 0;exact q0 K1 9 ζ m n x o h.bi h.cz un ut ay ie j g0x0 wax0 wax1 s l;exact q0 K1 10 ζ m n x o h.bi h.so h.cz un ut ya hg ie j wax0 wax1 l
   ·exact q0 K1 11 ζ m x u4 h.bi h.so h.cz un ut av yn hg ie j wax0 wax1 wax3
   ·obtain s|s:=step53 r 22;exact q0 K1 12 ζ m n u0 h.so h.cz un ut av yn hg ie la j wax0 wax2 s;obtain l|l:=h.byR74 11;rcases h.vCases with d|⟨d,u7,v3,v0,v4,v1⟩;rcases h.ueM high with ⟨t,u8⟩|t|⟨t,u8,v2,v5⟩|⟨t,u8,v2,v5⟩;exact q0 K1 13 ζ m n h.bi h.so h.cz av ay ie j g0x0 wax0 wax2 s l d t;exact q0 K1 14 ζ m n o h.bi h.cz un ut yn j g0x0 wax0 wax2 s l d t;exact q0 K1 15 ζ m n u6 u0 h.so h.cz u3 ut ay hg ie j wax0 wax2 l u8;exact FQ.f9 Kb 0 u6 u0 h.b0 h.so hg j wax0 l v2;exact FQ.f6 K9 1 u6 hg j wax0 l u7 v0;obtain d|d:=step53 w 42;obtain t|t:=ubS (ubj a) (by decide) 0;exact q0 K2 0 ζ m n x o h.bi h.cz un ut ay ie j g0x0 wax0 wax2 l t;exact q0 K2 1 ζ m n x o h.bi h.cz un ut ie g0x0 wax0 wax2 l d t;obtain t|t:=step53 k 21;exact q0 K2 2 ζ m n u0 h.bi h.so h.cz un ut ay ie j g0x0 wax0 wax2 l t;exact q0 K2 3 ζ m n o h.bi h.so h.cz un ut ay ie j g0x0 wax0 wax2 d t
   ·rcases h.ubv high with ⟨s,u1⟩|⟨s,u1,u5,u9⟩|⟨s,u1,u5,u9⟩|⟨s,u1,u5,u9,v6⟩|⟨s,u1,u5,u9,v6⟩;exact q0 K2 4 ζ m h.b0 h.bi h.cz av yn ay ie lm j u2 g0x0 wax0 wax1 wax2 s;obtain l|l:=h.byR74 10;exact q0 K2 5 ζ m u0 u4 h.bi h.cz u3 ut yn ie j u2 g0x0 wax0 wax1 wax2 l;rcases h.vCases with d|⟨d,u7,v3,v0,v4,v1⟩;exact q0 K2 6 ζ m x o h.bi h.cz u3 ut yn j g0x0 wax0 wax1 wax2 u1 l d;exact q0 K2 7 ζ m o h.bi h.cz u3 yn ie j g0x0 wax0 wax1 wax2 l d u7 v1;exact q0 K2 8 ζ m o h.bi h.cz u3 ut ay ie j u2 g0x0 wax0 wax1 wax2 u1 u5;exact q0 K2 9 ζ m x o h.bi h.cz u3 ut ay ie lm j g0x0 wax0 wax1 wax2 u1;exact q0 K2 9 ζ m x o h.bi h.cz u3 ut ay ie lm j g0x0 wax0 wax1 wax2 u1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact q0 K2 10 ζ m n x o h.bi h.cz un ut yn ie lm j u2 g0x0 wax0 y7
    ·exact q0 K2 11 ζ m n x o h.bi h.cz un ut yn ie lm j u2 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K2 12 ζ n x u0 u4 h.bi h.so h.cz un ut yn ie j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K2 13 ζ n x u0 u4 h.bi h.so h.cz un ut yn ie j u2 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K2 14 ζ n x u0 h.bi h.so h.cz un ut yn cm ie la j u2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseF32x60x1109p0r0
