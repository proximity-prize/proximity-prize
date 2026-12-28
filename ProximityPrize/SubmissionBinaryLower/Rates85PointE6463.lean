import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → w0
private def qA1:Int:=7234638794
private def qA2:Int:=1365321160
private def qA4:Int:=391055580
private def qA5:Int:=1173166740
private def qA6:Int:=4715674896
private def qA8:Int:=21603543046
private def qB1:Int:=1571891632
private def qB2:Int:=3143783664
private def qB3:Int:=227553528
private def qB7:Int:=75851176
private def qB8:Int:=3143783264
private def qB9:Int:=4095963480
private def qC0:Int:=9431350992
private def qC2:Int:=2357837448
private def qC3:Int:=4715675496
private def qC7:Int:=709102476
private def qC8:Int:=2730642320
private def qC9:Int:=6287567328
private def qD1:Int:=586583370
private def qD2:Int:=113776764
private def qD6:Int:=3617319397
private def qD7:Int:=7978444255
private def qE4:Int:=782111160
private def qE5:Int:=151702352
private def qE6:Int:=354551238
private def qE7:Int:=20284103134
private def qE8:Int:=-1249809187
private def qF4:Int:=10801771523
private def qF8:Int:=682660580
private def qF9:Int:=785945816
private def qG4:Int:=-528432656
private def qG5:Int:=1595688851
private def qH0:Int:=28787995172
private def qH4:Int:=195527790
private def qH5:Int:=236367492
private def qH8:Int:=2047981740
private def qH9:Int:=1512799959
private def qI0:Int:=7943759984
private def qI3:Int:=37925588
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71ScoreCaseF32x60x1109p0r0
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[X1ct,X1cu],[1,1]⟩]
private theorem Ka:FQ.allOk 1 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[X1,Xdx,Xdy,X1oq,X1cv],[4,4,4,1,4]⟩,⟨[Xw,X1cw,Xbq,X1cx,X1cy,Xek,Xk9],[10,12,-6,1,10,-6,2]⟩]
private theorem K9:FQ.allOk 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[Xw,X7,X5,X1dw,Xnv,Xmf,X1f8,X2be,X1kz],[7,5,2,2,6,-3,1,1,3]⟩]
private theorem Kb:FQ.allOk 9 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[X13m,X3,X9,Xd,Xg,X6,Xe,X4,Xk,X1z,Xm,X2e,Xj,X18,X2d],[3,qH8,25489628958,4835132687,2417572042,qH0,qD6,30,2044944672,qC2,5560872213,-264216328,qD1,qD2,qC3]⟩,⟨[X13m,X3,X9,X5,Xd,Xg,Xe,X4,X8,X2,X1z,X2e,Xj,X18,Xjp],[1,qF8,6642918915,53868742202,20803707677,12255479809,qF4,10,59091873,qH9,qF9,-9684070500,qH4,qI3,qH0]⟩,⟨[X13m,X3,X9,Xg,X6,X4,X8,X2,X1z,Xf,X2e,Xj,X18,Xj9,Xi],[1,qF8,7442754284,1453708286,qF4,10,59091873,qH9,qF9,799835369,317865654,qH4,qI3,2817484028,8542380829]⟩,⟨[X13m,X3,X9,X1,X6,X4,X8,X1z,X2e,Xj,X18,Xp7,X1j,Xr4,Xo,X5c],[1,qF8,6642918915,799835369,qF4,10,1571891832,qF9,-6116937771,qH4,qI3,qD6,10142051567,qD6,3025599918,8688347080]⟩,⟨[X13m,X3,X9,Xd,X6,X4,X8,X2,X1z,Xm,Xf,X2e,Xj,X18,Xe8,Xmv],[2,qA2,20610405369,5634968056,qA8,20,208112491,2935671173,qB1,89928745,qA1,635738906,qA4,qB7,5634975654,2817487827]⟩,⟨[X13m,X3,X5w,X9,Xd,Xg,X6,X4,Xk,X2,X1z,Xm,Xf,X7u,Xx],[2,qA2,qA4,20610405369,5634968056,2817487827,qA8,20,416224982,qB2,qB1,89928745,qA1,567148603,qB7]⟩,⟨[X13m,X3,X5w,X9,Xd,X6,X4,Xk,X2,X1w,X1z,X4i,X2i,X2s,X1ga],[4,qC8,qE4,26571675660,17084769256,43207086092,40,3200294066,qC9,2727559082,qB8,11741718506,5814833144,qE5,902683437]⟩,⟨[X13m,X3,X5w,X9,Xd,X6,Xe,X4,X1w,X1z,X2s,Xrv,Xvx,Xi,X2d],[6,qB9,qA5,49763202164,15721465210,63627190180,1183438958,60,18153599508,qA6,qB3,9905688674,1122397013,40397088360,qC0]⟩,⟨[X13m,X3,X5w,X9,X5,Xd,Xe,X4,X8,X2,X20,X2s,Xrv,Xvx,Xp7,Xjp],[1,qF8,qH4,20470290356,53868742202,20803707677,qF4,10,59091873,qH9,qF9,qI3,13827371441,3231172001,qF9,29573940988]⟩,⟨[X13m,X3,X5w,X9,X1,X6,X4,X8,X2,X1z,X2s,Xrv,X2o,Xi,Xj9],[1,qF8,qH4,7545602352,799835369,qF4,10,59091873,qH9,qF9,qI3,902683437,551024849,10142051567,4168344246]⟩,⟨[X13m,X3,X5w,X9,Xd,X6,Xe,X4,X8,X2,X20,Xja,X2s,Xi,Xe8,Xmv],[6,qB9,qA5,39857513490,6526482110,59147881976,5662747162,60,qE6,9076799754,qA6,7308111823,qB3,31674838644,42917018444,23816346670]⟩,⟨[X13m,X3,X5w,X9,X1,X6,X4,X8,X1z,Xja,X2s,X2o,X1j,Xel,Xo],[4,qC8,qE4,26571675660,3199341476,43207086092,40,qC9,qB8,902683437,qE5,15956888510,40568206268,10142055366,12102399672]⟩,⟨[X13m,X3,X5w,X9,X6,X4,Xk,X2,X1z,X2i,Xja,X2s,X65,Xhc,X3x3],[2,qA2,qA4,1544119324,qA8,20,qH5,qB2,qB1,1599670738,3386771345,qB7,qA1,qE7,11741718506]⟩,⟨[X13m,X3,X5w,X9,X1,X6,X4,Xk,X2,Xr,X1z,X2s,Xvx,X65,X290],[2,qA2,qA4,23427893196,1599670738,qA8,20,20520470626,qB2,qE7,qB1,qB7,2084172123,qA1,10142055366]⟩]
private theorem K0:FQ.allOk 15 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xkr,Xe5,X9,X5,X6,Xe,Xj,Xk,X2,X6z,X1z,Xts,Xg0,Xh,Xxv,X1se,X20a],[5,977638950,17129027549,1788358307,46223193972,7785663643,50,16402100562,7859459160,5270393944,3929729080,3413302900,13381532188,16085567626,189627940,4513417185,5270393944]⟩,⟨[Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xja,Xxv,X2pd],[6,qA5,qI0,6286600342,57575990344,qA1,60,qC7,qC0,qA6,qB9,24490468936,31913754226,5343247283,qB3,15956888510]⟩,⟨[Xkr,Xe5,X9,X1,X0,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xja,Xxv,X20a],[4,qE4,13806180528,2063481760,6382755404,36256408428,6950677664,40,472734984,qC9,qB8,qC8,7816638752,12765495612,902683437,qE5,6382755404]⟩,⟨[Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xts,Xg0,Xh,Xmo,X18y,X1se],[3,qD1,3971879992,3143300171,qH0,qD6,30,qE6,qC3,qC2,qH8,12245234468,15956877113,66054082,qD2,qD7]⟩,⟨[Xkr,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,X6z,X1z,Xts,Xg0,Xh,Xjn,X18y,X293],[2,qA4,8143027050,1743245010,19103924672,60317229,20,8346919911,qB2,2703517473,qB1,qA2,2932598918,7582112165,2439301145,qB7,2703517473]⟩,⟨[Xkr,X3,X9,X6k,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X3o,Xly,X1xu,X1tw],[6,qB9,27769676794,1208786021,59993562386,4817066752,60,qC7,qC0,qA6,12087837416,qG4,14748102489,11519271564,qA5,qB3]⟩,⟨[Xkr,X3,Xc,X5,Xe,Xj,Xk,X2,X1z,Xg0,Xh,X9a,X7k,Xfl,Xvf,X18,X13t],[6,qB9,11431852998,176146695504,15788709902,60,qC7,qC0,qA6,37502647672,75800326826,24510959618,74684132560,-24510959618,16400407199,qA5,qB3]⟩,⟨[Xkr,X3,Xe5,X5,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,X9a,Xfl,Xuo,X18z,X2p4],[4,qC8,qE4,86946189008,7621235332,7985394824,40,472734984,qC9,qB8,19920941560,40371904108,13800227968,-13800227968,-878647683,qE5,37087362820]⟩,⟨[Xkr,X3,Xe5,Xc,X6,Xj,Xk,X2,X6z,X1z,Xg0,X9a,Xfl,Xuo,X18z,X1tx,X2p5],[2,qA2,qA4,17976268674,20003872308,20,51490652466,qB2,17084761658,qB1,31929436866,799835369,-17884597027,4830040926,qB7,32061942113,22719729714]⟩,⟨[Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xuo,X18z,X1os,X1en],[2,qA2,qA4,10378429096,21883773872,qA8,20,qH5,qB2,qA1,qE7,qA1,18309034776,qE8,qB7,17376694160,5662747162]⟩,⟨[Xkr,X3,Xe5,X9,X1,X6,Xe,Xj,Xk,X2,Xeh,Xg0,Xh,Xfl,Xuo,X18z,Xgu],[2,qA2,qA4,6903090264,1031740880,18128204214,3475338832,20,qH5,qB2,3191377702,2542998216,6382747806,-3191377702,487860229,qB7,4763269334]⟩,⟨[Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xfl,X13v,X18,Xp3],[2,qA2,7934831144,2159636822,18128204214,3475338832,20,3331590132,qB2,1031740880,qB1,2542998216,5351006926,-3191377702,487860229,qA4,qB7]⟩,⟨[Xkr,X3,Xe5,X5,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,X9a,Xfl,Xgz,Xww,X1na],[3,qH8,qD1,106362325702,4083737285,30,89517044082,qC3,29720830948,qC2,82003603398,34089545747,14160788642,-43881619590,7247549183,qD2,65157588395]⟩,⟨[Xkr,X3,Xe5,X6,Xe,Xj,X6z,X20,Xh,Xfl,Xly,Xgz,Xww,Xzj,X124,Xi,X2d],[3,qH8,qD1,28565407682,3839906887,30,3025599918,qC2,5280307667,-667762470,4424110842,45239663,qD2,21513956243,14648449438,6760619568,qC3]⟩,⟨[Xkr,X3,Xe5,X1,X6,Xj,Xk,X2,X1z,Xfl,Xly,Xgz,Xww,Xzj,X124,Xi,Xt4],[2,qA2,qA4,1599670738,qA8,20,qH5,qB2,qB1,qA1,18309034776,qE8,qB7,30662532230,13285838070,qE7,qA1]⟩,⟨[Xkr,X3,Xe5,Xc,X5,Xe,Xj,X8,X2,X20,Xg0,Xh,Xfl,Xgz,Xww,X124,Xry],[1,qF8,qH4,59481299177,53868742202,qF4,10,59091873,qH9,qF9,55656111750,20803707677,-28787995172,4775981168,qI3,45320510535,29573940988]⟩]
private theorem K1:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,Xyd,X1en],[2,qA2,qA4,10378429096,21883773872,qA8,20,qH5,qB2,qA1,qE7,qA1,18309034776,qE8,qB7,17376694160,5662747162]⟩,⟨[Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,Xh,Xly,Xgz,Xww,Xyd,X1kx,Xgu],[2,qA2,qA4,3143790302,21883773872,qA8,20,qH5,qB2,qE7,3839757188,qE8,qB7,10142055366,qA1,qB1]⟩,⟨[Xkr,X3,Xe5,X5,X6,Xe,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,Xyd,X1jk],[4,qC8,qE4,207472955984,1333668804,41873417288,40,472734984,qC9,qB8,80547493100,qB8,13967080904,-10136599115,qE5,53975816960,114294757540]⟩,⟨[Xkr,X3,Xe5,X1,X6,Xe,Xj,Xk,X2,X20,Xh,Xfl,Xly,Xgz,Xww,X1ot,X1ou],[4,qC8,qE4,22772752552,39707953560,3499132532,40,472734984,qC9,qB8,26571676140,qB8,13967080904,3357355125,qE5,15601532204,16429628932]⟩,⟨[Xkr,X3,X7,X6,Xj,X6z,X1z,X20,Xh,Xqm,Xfl,Xu,Xly,Xfe,X18,Xrk,X2d],[42,28671744360,190958825848,644633229814,420,42358398852,14923951150,18085773122,333565780754,54563181284,139416918122,12510496552,141216012056,-26245992927,8212167180,1592874696,66019456944]⟩,⟨[Xkr,X3,X5,X0,X6,Xj,X8,X2,X1z,Xh,Xfl,Xu,Xly,Xfe,X18,Xrk,X180],[2,qA2,18443979838,830911948,qA8,20,118183746,3025599918,qB1,6465880004,-830911948,8065550742,2177933292,qE8,qA4,qB7,6819958066]⟩,⟨[Xkr,X3,X9,X1,X6,Xj,X8,X2,X1z,Xfl,Xly,Xfe,X18,Xrk,Xkc,Xzl,Xi],[2,qA2,16193254642,1599670738,qA8,20,118183746,3025599918,qB1,qD6,11074395982,qE8,qA4,qB7,qD6,6524735969,qE7]⟩,⟨[Xkr,X3,X1,X6,Xj,X8,X1z,Xh,Xfl,Xly,Xfe,X18,Xrk,Xzl,X1j,Xr4,Xo],[2,qA2,32262202968,qA8,20,qB2,qB1,30662532230,qA1,18309034776,qE8,qA4,qB7,17376694160,-10378429096,qA1,6051199836]⟩,⟨[Xkr,X3,X1,X6,Xj,X8,X2,X20,Xh,Xfl,Xu,Xly,Xfe,X18,Xrk,X34,X15i],[12,8191926960,29332542119,129621258276,120,qC7,18153599508,9431349792,4810566541,8654444444,35530293668,40347432016,-7498855122,2346333480,455107056,24450217061,776905348]⟩,⟨[Xkr,X3,X9,X1,X6,Xj,X8,X2,X20,Xh,Xqm,Xfl,Xly,Xfe,X18,Xrk,X13x],[6,qB9,14923951150,12355881114,64810629138,60,qE6,9076799754,qA6,60852309402,17765146834,39857515890,20173716008,-3749427561,qA5,qB3,18153599508]⟩,⟨[Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X1z,Xh,Xqm,Xfl,Xu,Xly,Xzk,X204],[6,qB9,qA5,18221425894,9058406370,64810629138,60,qC7,qC0,qA6,25963310538,4327222222,12981666666,8722249716,20173716008,3749427561,qB3]⟩,⟨[Xkr,X3,Xe5,X9,X1,X6,Xj,Xk,X2,X1z,Xh,Xqm,Xfl,Xu,Xly,X18y,X17z],[6,qB9,qA5,18221425894,9058406370,64810629138,60,qC7,qC0,qA6,25963310538,4327222222,12981666666,8722249716,20173716008,qB3,3749427561]⟩,⟨[Xkr,Xe5,X9,X5,X0,X6,Xe,Xj,Xk,X2,X1z,Xh,Xfl,Xu,X295,X1nb,Xfd],[3,qD1,12390106945,1867410283,2835625637,28655887008,3749427561,30,qE6,qC3,qC2,7538650160,-2835625637,2439301145,-1959597232,-2047981740,qD2]⟩,⟨[Xkr,Xe5,X9,X5,X0,X6,Xe,Xj,Xk,X2,X1z,Xh,Xfl,Xu,X1ad,X1ae,Xfd],[3,qD1,12390106945,1867410283,2835625637,28655887008,3749427561,30,qE6,qC3,qC2,7538650160,-2835625637,2439301145,-1276936652,qF8,qD2]⟩,⟨[Xkr,Xe5,X9,X5,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,X9a,Xfl,Xu,X13w,Xfd],[3,qD1,15225732582,1867410283,25820261371,913801924,30,qE6,qC3,qC2,88384508,7538650160,2835625637,-2835625637,2439301145,1959597232,qD2]⟩]
private theorem K2:FQ.allOk 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,X18,X120,X1gb,X15u],[4,qC8,15869662288,4319273644,36256408428,6950677664,40,6663180264,qC9,2063481760,qB8,5085996432,10702013852,3902881832,qE4,qG5,qE5,qG5]⟩,⟨[Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,X18,X120,X1gb,Xxh],[6,qB9,qI0,6286600342,57575990344,qA1,60,qC7,qC0,qA6,20394505456,31913754226,qG4,qA5,qD7,qB3,qD7]⟩,⟨[Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,X121,X13y,Xp3,X15u],[4,qC8,15869662288,4319273644,36256408428,6950677664,40,6663180264,qC9,2063481760,qB8,5085996432,10702013852,3902881832,qG5,qE4,qE5,qG5]⟩,⟨[Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,X121,X13y,Xp3,Xxh],[6,qB9,qI0,6286600342,57575990344,qA1,60,qC7,qC0,qA6,20394505456,31913754226,qG4,qD7,qA5,qB3,qD7]⟩,⟨[Xkr,X3,X9,X0,X6,Xe,Xj,Xk,X2,X6z,X1z,Xg0,Xh,Xv,Xye,X13y,Xxw,X15u],[4,qC8,15869662288,4319273644,36256408428,6950677664,40,6663180264,qC9,2063481760,qB8,5085996432,10702013852,3902881832,qG5,qE4,qE5,qG5]⟩,⟨[Xkr,X3,X9,X1,X6,Xe,Xj,Xk,X2,X1z,Xg0,Xh,Xv,Xye,X13y,Xxw,Xxh],[6,qB9,qI0,6286600342,57575990344,qA1,60,qC7,qC0,qA6,20394505456,31913754226,qG4,qD7,qA5,qB3,qD7]⟩,⟨[Xkr,X9,X0,X6k,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,X1d,X3o,X15v,Xw9,Xwx,X15u],[3,10583572032,4621868760,10145895,28676178798,3729135771,30,qE6,qC3,qC2,qH8,9345185073,1408514756,265183760,qD1,5532083478,qD2,1155467190]⟩,⟨[Xkr,X9,X1,Xg,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X15v,Xw9,Xwx,Xxh,X1nb],[3,3971879992,8810810046,5667509875,qH0,qD6,30,qE6,qC3,qC2,15956877113,-264216328,qD1,910214718,qD2,1155467190,-2047981740]⟩,⟨[Xkr,X5,X7,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X15v,Xwx,Xxh,X1ad,X1ae,X296],[6,qI0,14230360326,71806350670,qA1,60,qC7,qC0,qA6,39857514210,qG4,qA5,qB3,qD7,-455108276,qA2,5667509875]⟩,⟨[Xkr,X9,X6k,X6,Xe,Xj,Xk,X2,X1z,Xh,Xv,X3o,Xwx,X1ad,X1ae,X1af,X1xv],[6,27769676794,1208786021,59993562386,4817066752,60,qC7,qC0,qA6,12087837416,qG4,14748102489,qB3,-455108276,qA2,qA5,1137767640]⟩,⟨[Xkr,X9,Xg,X6,Xe,Xj,Xk,X2,X1z,Xts,Xh,Xv,X3o,X15v,Xwx,Xxh,X13w],[3,12782690038,1262104852,qH0,qD6,30,qE6,qC3,qC2,1137767022,7146067067,-264216328,4405405023,qD1,qD2,1155467190,910214718]⟩]
private theorem K5:FQ.allOk 17 C6=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgn:Rules53 .f 32 ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩:=by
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
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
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
  ·have tf:4*(k-r+w)≤ -32:=by clear ζ;omega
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
  have rv:2*v≤r:=h.twoV73 hv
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
  have hw:r+1≤w:=high.hw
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
