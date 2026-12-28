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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->w0
private def a9:Int:=4609478866
private def ab:Int:=2212549876
private def a7:Int:=368758310
private def ak:Int:=14339272906
private def a8:Int:=990002256
private def ai:Int:=357350754
private def aj:Int:=104678360
private def al:Int:=1106274930
private def am:Int:=6637649628
private def ao:Int:=1072052262
private def ap:Int:=13828436598
private def aq:Int:=13353164954
private def aw:Int:=4296910179
private def aA:Int:=2970006768
private def aF:Int:=36152936348
private def aC:Int:=6864882370
private def aG:Int:=3432441185
private def aH:Int:=1485003384
private def aI:Int:=1980004912
private def aD:Int:=314035080
private def aK:Int:=6914218299
private def aL:Int:=3318824814
private def aM:Int:=2970007368
private def aN:Int:=5940014736
private def aJ:Int:=157017540
private def aB:Int:=52339180
private def aR:Int:=2304739433
private def aS:Int:=1106274938
private def aW:Int:=12890730537
private def aO:Int:=536026131
private def aP:Int:=553137465
private def aQ:Int:=462435617
private def aX:Int:=18076468174
private def aT:Int:=495001128
private def aU:Int:=178675377
private def aV:Int:=184379155
private def aY:Int:=23047394330
private def aZ:Int:=11062749380
private def a_:Int:=43017818718
private def b7:Int:=1786753770
private def b9:Int:=4950011280
private def ba:Int:=1843791550
private def be:Int:=1832384091
private def bf:Int:=8593820358
private def bl:Int:=-4717720816
private def bj:Int:=990002456
private def bm:Int:=6676582477
private def bq:Int:=26957388832
private def bt:Int:=-2060682263
private def bu:Int:=18788797458
private def bx:Int:=40436076648
private def bA:Int:=12514124751
private def bo:Int:=523391800
private def bB:Int:=4717720816
private def bC:Int:=6262932726
private def bD:Int:=2316905267
private def bE:Int:=6950715801
private def bF:Int:=4633810534
private def bG:Int:=2212549860
private def bH:Int:=2507571151
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofA6463x266gen71br14
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[_c [X25,Xho,Xtf] [2,1,1],_c [Xw,Xho,Xq9] [1,1,1],_c [V_a,VXI,VXJ] [1,1,1]]
private theorem Kc:FQ.YKv 2 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[_c [Xw,W_g,YDU,YDV,YDW] [16,1,4,4,6],_c [Xw,X7,X7y,X7z,X7f,X60] [2,1,1,1,-3,1]]
private theorem Kh:FQ.YKv 6 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[_c [Xw,X7,VT6,YDX,YDY,VT7,YDZ,YE0] [8,12,3,6,-1,6,5,4]]
private theorem Ki:FQ.YKv 7 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[_c [X1,X1y,X5,X1f,X3k,Xkd,Xnl,Xqa,Xou,VTC] [14,6,1,2,2,2,2,5,-1,1],_c [X1,X1y,X5,X1f,X3k,Xkd,Xnl,Xqa,Xou,VTD] [14,6,1,2,2,1,2,5,-1,1],_c [X1,VWM,Xe7,YE1,YE2,YE3,YE4,Xek,Yzc,YE5] [40,13,8,40,-4,-1,20,-40,-24,8]]
private theorem Kf:FQ.YKv 9 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[_c [X1,X7,X5,VUv,Xkd,Xnl,VUn,YE6,YyS,YE7,Xli] [16,56,8,8,13,8,24,-4,-1,20,24]]
private theorem Kj:FQ.YKv 10 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[_c [Xi5,X3,X9,Xd,X6,Xe,Xj,X4,Xr,X6z,X1w,X20,Xm,X18,X1i,X2d,Xdn] [2,a9,1066603638,6149155852,13623552388,715720518,ab,aj,2296275924,a8,bB,a8,7329536364,ai,a7,10004632851,8024627939],_c [Xi5,X3,X9,X5,Xd,X6,Xe,Xj,X4,Xk,X1z,Xm,X2e,X18,X1i,X52] [3,aK,3958765865,6864884770,6864873370,aX,aG,aL,aJ,19755614107,aH,aq,-2358860408,aO,aP,aM],_c [Xi5,X3,X5,Xd,Xg,Xe,Xj,X4,X2,X1z,Xl,X2e,X18,X1i,Xb,Xjp] [2,a9,59078242604,22415607086,20953088752,ak,ab,aj,aw,a8,bC,-13623552388,ai,a7,bD,aF],_c [Xi5,X3,Xg,X6,Xj,X4,X1e,X2,X1r,X1z,X2e,X18,X1i,Xb,Xj9,Xi] [2,a9,350883120,ak,ab,aj,6262926726,4296907179,6000,a8,715720518,ai,a7,2316902267,aC,bq],_c [Xi5,X3,X1,X6,Xj,X4,X8,X1z,X2e,X18,X1i,Xp7,X1j,Xr4,Xo,X3z,X5c] [1,aR,3000,7169636453,aS,aB,bj,aT,-6507022111,aU,aV,aG,13478694416,aG,aw,3131466363,10171790293],_c [Xi5,X3,Xd,X6,Xe,Xj,X4,X8,Xk,X6z,X1z,Xm,X2e,X18,X1i,Xe8,Xmv] [9,20742654897,21296384750,53878522202,10648205875,9956474442,471052620,8910022104,20852143803,1052646960,4455010152,28183197267,14921602366,1608078393,1659412395,21296418950,10121885995],_c [Xi5,X3,X9,Xd,X6,Xj,X4,X8,X2,X6z,X1z,Xf,X2e,X18,X1i,Xe8,Xmv] [8,18437915464,8770546298,33822253202,57357091624,8850199504,418713440,276500515,7643519133,6362747722,3960009024,33822277202,9225636194,1429403016,1475033240,33822283602,13729767940],_c [Xi5,X3,X9,Xd,X6,Xe,Xj,X4,X8,Xk,X1z,Xm,X2e,X18,X1i,Xe8,Xmv] [3,aK,526323480,6864873370,aX,aG,aL,aJ,aM,6950714601,aH,9920722569,4506024362,aO,aP,6864884770,3432442385],_c [Xi5,X3,X9,Xd,X6,Xj,X2,X6z,X1z,Xf,X2e,X18,X1i,Xb,Xe8,Xmv,Xwh] [8,18437915464,8665867938,41463773482,57357091624,8850199504,15651413673,1024151362,3960009024,32670815242,25241425274,1429403016,1475033240,7731394025,58212341482,20219826260,209356720],_c [Xi5,X3,X9,Xd,X6,Xe,Xj,X2,X1z,Xf,X2e,X18,X1i,Xb,Xe8,Xmv,Xvk] [6,ap,5663390718,31353867952,42471794680,546024038,am,aW,aA,23667101196,21849330272,ao,al,bE,45485469352,17247120776,aJ]]
private theorem K8:FQ.YKv 16 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[_c [Xi5,X3,X9,Xd,X6,Xe,X4,Xr,X6z,X1w,X20,Xlt,Xm,X18,VSz,Xoi,X2d,Xdn] [2,a9,1066603638,6149155852,13623552388,715720518,aj,2296275924,a8,bB,a8,16,7329536364,ai,ab,a7,10004632851,8024627939],_c [Xi5,X3,X9,X5,Xd,X6,Xe,X4,Xk,X1z,Xlt,Xm,X2e,X18,VSz,Xoi,X52] [3,aK,3958765865,6864884770,6864873370,aX,aG,aJ,19755614107,aH,24,aq,-2358860408,aO,aL,aP,aM],_c [Xi5,X3,X5,Xd,Xg,Xe,X4,X2,X1z,Xlt,Xl,X2e,X18,VSz,Xoi,Xb,Xjp] [2,a9,59078242604,22415607086,20953088752,ak,aj,aw,a8,16,bC,-13623552388,ai,ab,a7,bD,aF],_c [Xi5,X3,Xg,X6,X4,X1e,X2,X1r,X1z,Xlt,X2e,X18,VSz,Xoi,Xb,Xj9,Xi] [2,a9,350883120,ak,aj,6262926726,4296907179,6000,a8,16,715720518,ai,ab,a7,2316902267,aC,bq],_c [Xi5,X3,X1,X6,X4,X8,X1z,Xlt,X2e,X18,VSz,Xoi,Xp7,X1j,Xr4,Xo,X3z,X5c] [1,aR,3000,7169636453,aB,bj,aT,8,-6507022111,aU,aS,aV,aG,13478694416,aG,aw,3131466363,10171790293],_c [Xi5,X3,Xd,X6,Xe,X4,X8,Xk,X6z,X1z,Xlt,Xm,X2e,X18,VSz,Xoi,Xe8,Xmv] [9,20742654897,21296384750,53878522202,10648205875,471052620,8910022104,20852143803,1052646960,4455010152,72,28183197267,14921602366,1608078393,9956474442,1659412395,21296418950,10121885995],_c [Xi5,X3,X9,Xd,X6,X4,X8,X2,X6z,X1z,Xlt,Xf,X2e,X18,VSz,Xoi,Xe8,Xmv] [8,18437915464,8770546298,33822253202,57357091624,418713440,276500515,7643519133,6362747722,3960009024,64,33822277202,9225636194,1429403016,8850199504,1475033240,33822283602,13729767940],_c [Xi5,X3,X9,Xd,X6,Xe,X4,X8,Xk,X1z,Xlt,Xm,X2e,X18,VSz,Xoi,Xe8,Xmv] [3,aK,526323480,6864873370,aX,aG,aJ,aM,6950714601,aH,24,9920722569,4506024362,aO,aL,aP,6864884770,3432442385],_c [Xi5,X3,X9,Xd,X6,X2,X6z,X1z,Xlt,Xf,X2e,X18,VSz,Xoi,Xb,Xe8,Xmv,Xwh] [8,18437915464,8665867938,41463773482,57357091624,15651413673,1024151362,3960009024,64,32670815242,25241425274,1429403016,8850199504,1475033240,7731394025,58212341482,20219826260,209356720],_c [Xi5,X3,X9,Xd,X6,Xe,X2,X1z,Xlt,Xf,X2e,X18,VSz,Xoi,Xb,Xe8,Xmv,Xvk] [6,ap,5663390718,31353867952,42471794680,546024038,aW,aA,48,23667101196,21849330272,ao,am,al,bE,45485469352,17247120776,aJ],_c [Xi5,X3,Xn7,X5,Xd,X6,Xj,X4,X17,X2,X20,Xlt,Xf,Xi8,X16,Xw5,Xha,YE8] [2,a9,ai,168606670329,191632014067,ak,ab,aj,bF,aI,a8,8298726827,1966022547,5286912435,45887957101,-10131110821,a7,aw],_c [Xi5,X3,Xn7,X9,Xd,X6,Xj,Xk,X6z,X1z,Xlt,Xm,Xf,X16,Xw5,Xha,X2d,Xsz] [2,a9,ai,904668605,13145577970,ak,ab,3063635934,bo,a8,751690069,4520248646,2123960885,11021623085,-2584074063,a7,95794432,aj],_c [Xi5,X3,Xn7,X9,Xd,X6,Xj,Y7m,X8,Xk,Xr,X20,Xlt,Xm,Xw5,Xha,YE9,Xp7] [12,27656873196,2144104524,8751407792,64140472044,86035637436,13275299256,44670333084,11880029472,46040938800,7039419852,5940013536,13760680369,45282220548,-24754984333,bG,209356720,53750697420],_c [Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X1z,X20,Xlt,Xf,Xw5,Xha,Xb,YEa] [2,a9,ai,4003996344,2116199438,10109905530,5567032246,ak,ab,aw,466610456,bo,228298269,10005233170,bt,a7,bD,aB],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,Y7m,X8,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Y7n] [2,a9,ai,3179201853,8596511474,5231480449,ak,ab,580173144,1045434642,934570270,a8,228298269,3362339909,5818098770,bt,a7,aB],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X1z,Xlt,Xf,X16,Xw5,Xha,Xb,Xmv,YEb] [2,a9,ai,2160808925,10633297330,4781944546,ak,ab,aw,a8,228298269,8162045751,273012019,bt,a7,bD,785087700,aB]]
private theorem K2:FQ.YKv 17 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[_c [Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X20,Xlt,Xf,Xw5,Xha,Xb,Xwh,Y7o] [70,161331760310,12507276390,184078717920,4075411930,335182275310,232174965090,501874551710,77439245660,150391856265,34650078960,7990439415,322186533590,-72123879205,12906540850,81091684345,233305228,1598566072],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,YEc,YEd] [10,aY,b7,20987973905,45883423090,30508700825,71696364530,aZ,11925015650,b9,1141491345,9559535245,34892225290,-10303411315,ba,2024991090,116652614,145043286],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,Y7p] [110,253521337630,19654291470,224405470295,517580340790,329226164195,788660009830,121690243180,150469202350,54450124080,12556404795,85860857495,396677164990,-113337524465,20281707050,41568932190,1280088828,1598566072],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,Y7q] [110,253521337630,19654291470,216412639935,525573171150,333222579375,788660009830,121690243180,154465617530,54450124080,12556404795,81864442315,396677164990,-113337524465,20281707050,45565347370,480805792,399641518],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xwh,Y7r] [230,530090069590,41095336710,447412809635,0xff5b25b66e,710180607935,1649016384190,254443235740,336416051350,113850259440,26254300935,157728619235,843948309270,-236978460245,42407205650,108715486470,1223307484,399641518],_c [Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,Xj,X2,X20,Xlt,Xf,Xw5,Xha,Xb,Xvk,Y7o] [30,69142182990,5360261310,78474262630,3746364210,144649426110,99836849650,215089093590,33188248140,64453652685,14850033840,3424474035,138413236150,-30910233945,5531374650,34753579005,116652614,668435086],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xvk,Y7p] [50,115236971650,8933768850,96474830195,241082376850,158376134825,358481822650,55313746900,77122970350,24750056400,5707456725,30299784125,186126387850,-51517056575,9218957750,27622847550,640044414,668435086],_c [Xi5,X3,Xn7,X9,Xd,Xg,X6,Xj,X2,X20,Xlt,Xm,Xf,Xw5,Xha,Xb,Xvk,Y7q] [10,aY,b7,19259785245,48216475370,30971611085,71696364530,aZ,14720978190,b9,1141491345,6763572705,36521661690,-10303411315,ba,4820953630,50611136,35180794],_c [Xi5,X3,Xn7,X9,Xd,X6,Xj,X8,Xk,X20,Xlt,Xm,Xf,X16,Xw5,Xha,Xvk,Y7r] [200,460947886600,35735075400,379214969920,964329507400,1433927290600,221254987600,198000491200,650025315800,99000225600,22829826900,754703675800,111001012100,633504539300,-206068226300,36875831000,1223307484,334217543],_c [Xi5,X3,Xn7,X9,X5,Xd,Xg,X6,X2,X1z,VZB,Xlt,Xm,Xf,Xw5,VSz,Xoi] [6,ap,ao,18177617133,36161140636,43100476510,3469679337,a_,3427734096,aA,aj,4586602775,10091066601,26875348710,-5658654989,am,al],_c [Xi5,X3,Xn7,X9,Xd,X6,Xj,X8,Xk,X1z,VZB,Xlt,Xm,Xf,X16,Y5A,Xoi] [6,ap,ao,97046815,43100476510,a_,am,3427734096,83890482,aA,aj,3607608136,13560745938,5325099055,21550249655,5658654989,al],_c [Xi5,X3,Xn7,X9,Xd,X6,Xe,Xj,X4,X1z,Xlt,VSM,Xha,Xi,Xuw,Xo,X52] [6,ap,ao,7917531730,13729746740,aF,aC,am,aD,aA,291,5497152273,al,39682890276,26706329908,13901431602,aN],_c [Xi5,X3,Xn7,X9,X5,Xd,Xe,Xj,X4,X8,X1z,Xlt,VSM,Xha,Xuw,Xo,Xjp] [2,a9,ai,14690156026,59078242604,28678539812,ak,ab,aj,aI,a8,97,be,a7,20953088752,bf,aF],_c [Xi5,X3,Xn7,X9,X6,Xj,X4,X8,X1z,Xlt,X2i,VSM,Xha,Xi,Xuw,Xo,Xj9] [2,a9,ai,350877120,ak,ab,aj,aI,a8,97,6000,be,a7,bq,6613809846,bf,aC],_c [Xi5,X3,Xn7,Xc,X6,Xe,Xj,X4,X8,X20,Xlt,Xl,VSM,Xha,Xi,Xo,Xe8,Xmv] [3,aK,aO,3519527975,18571469302,2937440057,aL,aJ,aM,aH,3957042794,5874871114,6705618785,aP,22811451906,aW,30171337804,15828170594],_c [Xi5,X3,Xn7,X6,Xe,Xj,X4,X8,X20,Xlt,Xl,VSM,Xha,Xi,Xo,Xe8,Xmv,Y7n] [322,742126097426,57533471394,1969874185248,338748752618,356220530036,2775104060,318780790832,159390363216,430588473181,973136889136,725602296215,59370087910,2012007702344,1383605077638,3496488975796,1722353830256,7039055950]]
private theorem K1:FQ.YKv 17 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[_c [Xi5,X3,Xn7,Xd,X6,Xe,Xj,X8,X20,Xlt,Xl,VSM,Xha,Xi,Xo,Xe8,Xmv,Xwh] [1,aR,aU,405722605,6016025834,1153610619,aS,bj,aT,1493478198,3000618413,2409670195,aV,5457910922,aw,11452824068,4927128998,26169590],_c [Xi5,X3,Xn7,Xd,X6,Xe,Xj,X8,X20,Xlt,Xl,VSM,Xha,Xi,Xo,Xe8,Xmv,Xvk] [3,aK,aO,1740559615,17786381602,3722527757,aL,aM,aH,4545858569,9001855239,7294434560,aP,14803557366,aW,34096776304,15043082894,78508770],_c [Xi5,X3,Xn7,Xd,X6,Xj,X1w,X20,Xlt,Xl,VSM,Xha,Xi,Xuw,X41,X2d,Xli,X80] [2,a9,ai,6901724410,ak,ab,13145583970,a8,97,1219292280,be,a7,18836372142,4520248646,5598547212,1561291472,1513394056,aj],_c [Xi5,X3,Xn7,X1,X6,Xj,X4,X8,X1z,Xlt,VSM,Xha,X1j,Xel,Xo,X3z,X2o] [2,a9,ai,6000,ak,ab,aj,aI,a8,97,be,a7,bq,6739349108,bf,bC,aq],_c [Xi5,X3,Xn7,X9,X1,X6,Xj,X4,X8,X1z,Xlt,VSM,Xha,X1j,Xo,X65,Y31] [2,a9,ai,7215765490,6000,ak,ab,aj,aI,a8,97,be,a7,bq,bf,aC,13478698216],_c [Xi5,X3,Xn7,Xd,X6,X4,X2,Xr,X6z,X1w,X20,Xlt,Xl,X4i,X2i,VSM,VSz,Xoi] [2,a9,ai,7215759490,ak,aj,aI,695512384,a8,968291382,a8,1475033353,bC,5896590988,6613815846,be,ab,a7],_c [Xi5,X3,Xn7,Xd,X6,Xj,X4,X2,Xr,X6z,X1w,X20,Xlt,Xl,X4i,X2i,YEe,YEf] [2,a9,ai,7215759490,ak,ab,aj,aI,695512384,a8,968291382,a8,1094867568,bC,5896590988,6613815846,be,a7]]
private theorem Kb:FQ.YKv 17 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[_c [Xio,X3,yRh,Xc,X1,Xd,X6,Xe,X18,X4,X8,X2,X1w,X1z,Xlg,Xzf,Y7s,Y2G] [2,a9,ai,6262932486,10615814544,24094506760,13623552388,715720518,ab,aj,41955141,1938049771,bB,a8,5128394860,7698295474,a7,7329536364],_c [Xio,X3,yRh,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xb3,Y7s,Y7t] [5,11523697165,893376885,15657331215,798771643,20343565586,6191647989,25676391972,10171790293,5531374690,261695900,4950012280,7161516965,2475005640,2879635238,9304386773,1242668989,921895775,aq],_c [Xio,X3,yRh,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xmo,yRC,Y2G] [6,ap,ao,bu,bx,aF,aC,am,aD,aN,bA,aQ,bH,aQ,24820626212,32530328054,1179430204,al,26706329908],_c [Xio,X3,yRh,Xc,X5,Xd,X6,Xe,X18,X4,X8,Xk,X6z,X1z,Xlg,Xzf,YEg,yRC,Y7t] [5,11523697165,893376885,15657331215,6990419632,20343565586,25676391972,10171790293,5531374690,261695900,4950012280,18574943967,aq,2475005640,1636966249,9304386773,1242668989,921895775,aq],_c [Xio,X1,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X20,VSN,Xlg,Xh,Y2H,Y7u,Y7v,X1i,yRC] [3,15860736105,22293790832,aX,aG,aL,aJ,aM,2495705649,aH,aH,aK,772604487,431818643,3526947582,9826217372,-589715102,aO,aP],_c [Xio,yRh,Xc,X1,Xd,X6,X18,X8j,X2,Xr,X6z,X20,VSN,Xlg,Y2H,Y7u,X4r,YEh,yRC] [2,ai,2314450108,21267916370,24512939530,ak,ab,aj,aI,1349768686,1094680616,a8,a9,1904366087,2351298388,3843804018,8121022690,1746647183,a7],_c [Xio,X3,Xg,X6k,X6,X18,X4,X8,X1w,X1z,Xlg,Xh,Xzg,VW8,VW9,Xi,Xo,X2h] [2,a9,6971676105,357860259,ak,ab,aj,aI,bB,a8,412,6864876370,6960777254,ai,a7,20092512462,3876099542,13127808856],_c [Xio,X3,X6,Xe,X18,X4,X8,X1e,X1z,Xlg,Xv,Xzg,VW8,VW9,Xi,Xo,Y15,X32] [1,aR,7169634953,1500,aS,aB,bj,6739346108,aT,206,-3074577926,3480388627,aU,aV,13478688416,aw,3432436685,3607879865],_c [Xio,X3,Xc,X5,Xd,X6,Xe,X18,X4,X8,X1z,Xlg,Xv,Xzg,VW8,VW9,Xo,Y3n] [1,aR,3131466243,6739349908,6739346108,3799961899,3369674554,aS,aB,bj,aT,206,3664768182,3480388627,aU,aV,aw,bm],_c [Xio,X3,Xc,Xd,X6,X18,X1w,X30,X20,Xlg,Xv,Xzg,VW8,VW9,Xi,X41,X2d,Xli,X80] [1,aR,2869770343,6320632668,7169636453,aS,6572791985,2260124323,aT,206,1404643859,3480388627,aU,aV,7158061748,7319522252,780645736,756697028,aB],_c [Xio,X3,Xd,X6,Xe,X18,X4,X8,X1z,Xlg,Xh,Xv,Xzg,VW8,VW9,X1j,Xo,X9y] [3,aK,2906107145,aX,aG,aL,aJ,aM,aH,618,3958766225,-2358860408,10441165881,aO,aP,19841445138,aW,aq],_c [Xio,X3,Xc,X5,Xd,Xe,X18,X4,X2,X6z,X1z,Xlg,Xzf,X9a,X7k,X1p,Y7v,X1i,yRC] [9,20742654897,1387373593,112027871955,75461783966,10935082889,9956474442,471052620,8910022104,bE,4455010152,2317813461,36169579147,26795822594,48554207389,-33746538395,11947645658,1608078393,1659412395],_c [Xio,X3,yRh,Xc,Xd,X6,Xe,X18,X4,X8,X2,X6z,X1z,Xlg,Xzf,X9a,X1p,YEi,W_V] [10,aY,b7,17333823166,40687131172,37371944680,6362741322,aZ,bo,7503709631,2396314929,12725490644,b9,9366005842,18608773546,13980839264,-26706329908,2485337978,ba],_c [Xio,X3,Xc,X1,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,Xzf,X9a,X1p,V_V,X1i,YEj] [15,34571091495,18497025118,7503709631,68534406389,48554207389,2040402352,16594124070,785087700,14850036840,11584526335,7425016920,21298194426,27913160319,28474968527,-40059494862,3728006967,2680130655,2765687325],_c [Xio,X3,yRh,Xc,X5,Xd,X0,X18,X4,X8,X1z,Xlg,Xzf,X9a,X1p,VWa,VTY,Xo,YEk] [12,27656873196,2144104524,25568979556,96362543316,86035601436,44846343216,13275299256,628070160,11880029472,5940013536,3950216479,71945253628,a_,-87864161934,12285166581,bG,51562922148,31009203358],_c [Xio,X3,yRh,Xc,Xd,X6,Xe,X18,X4,X8,X1z,X9a,Xzg,VWa,VTY,YEl,Xi,Xo,YEm] [23,53009006959,4109533671,29208460767,54492947538,134861752598,24453130717,25444323574,1203801140,22770056488,11385025944,2793377552,11178678089,-4753930578,4240720565,2793377552,146530990954,98828934117,34435130166]]
private theorem K4:FQ.YKv 18 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[_c [Xio,X3,yRh,Xc,X1,Xd,X6,Xe,X18,X4,X2,Xr,X20,X1p,Xzg,VWa,VTY,YEn,YEo] [12,27656873196,2144104524,100890277292,63442944420,86942428876,74285877208,11749760228,13275299256,628070160,11880029472,27802863204,5940013536,-25716327652,-9667991780,4565222633,bG,31656341188,19727325629],_c [Xio,X3,yRh,Xc,Xd,X6,X18,X4,X8,X2,X6z,X1z,Xzf,X9a,X1p,VWa,VTY,Y7w,YEp] [16,36875830928,2858806032,18402096460,67644506404,47069628844,17700399008,837426880,553001030,15287038266,12725495444,7920018048,33167499712,33822277202,-46547772646,4612814897,2950066480,1344486235,2120913774],_c [Xio,X3,yRh,Xc,X1,Xd,X6,Xe,X18,X4,X8,X2,X6z,X1z,Xzf,X1p,VWa,VTY,YEq] [2,a9,ai,4847438914,4847497436,11286331384,11119852932,3219419974,ab,aj,1873161061,106843851,2793377552,a8,1456964994,-2793377552,72419524,a7,1415493572],_c [Xio,X3,Xc,Xd,X6,X18,Xr,X6z,X20,Xlg,X64,X1p,Xu,Xzg,VTx,X1i,yRC,X2d,Xsz] [18,41485309794,16990427834,127099634098,129053456154,19912948884,693394206,22409978872,8910020304,5228043432,34665438340,95206882652,23103373078,114399007230,-23256666567,3216156786,3318824790,862149888,942105240],_c [Xio,X3,X6,X18,X2,X1z,Xlg,Xh,X1p,Xzg,VTx,X1i,yRC,Xb,Xkc,Xll,Xp8,YEr,Xi] [4,9218957732,28678545812,4425099752,bf,1980004512,6986972450,15973038320,-302719761,13316114986,-4121364526,714701508,737516620,bF,2646778170,5788279600,aj,9784561131,32153459744],_c [Xio,X3,Xc,Xd,X6,X18,X8,X1z,X20,Xlg,X1p,Xu,Xzg,VTx,X1i,yRC,Xp8,X1j,Xo] [2,a9,6262932486,9677288822,ak,ab,aI,33993748,956008508,231965848,1479400308,7479049262,9919577870,bt,ai,a7,aB,-12636097038,bf],_c [Xio,X3,X5,Xd,X6,X18,X2,X1z,Xh,X1p,Xzg,VTx,X1i,yRC,Xb,Xll,Xp8,Y7w,YEs] [10,aY,790724005312,453257427732,71696364530,aZ,21484550895,b9,304397460350,268318631700,571441149670,-108149022625,b7,ba,11584526335,167856061390,10046257031,66390236780,19569122262],_c [Xio,X3,Xc,X5,Xd,X6,X18,X2,X1z,X1p,Xu,Xzg,VTx,X1i,yRC,Xb,Xll,YEt,YEu] [6,ap,18286664410,20343585386,20594629110,a_,am,aW,aA,251066524,20092514062,21384464810,-4611871389,ao,al,bE,251066524,aD,350886056],_c [Xio,X3,Xc,X5,Xd,X6,X18,X2,X1z,X1p,Xu,Xzg,VTx,X1i,yRC,Xb,Xll,Xp8,YEv] [2,a9,4350915470,10724080022,10633297330,ak,ab,aw,a8,1479400308,6523040754,9919577870,bt,ai,a7,bD,956008508,aB,231965848],_c [Xio,X3,Xc,X0,X6,X18,X2,X1z,Xlg,X64,X1p,Xzg,VTx,X1i,yRC,Xb,X34,Y0d,Xi] [4,9218957732,46867431469,4520248646,28678545812,4425099752,bf,1980004512,463931696,8525832862,20010466340,19839155740,-4121364526,714701508,737516620,bF,12893421653,aj,68901766517],_c [Xio,X3,X5,Xd,X6,X18,X2,X20,Xlg,Xh,X64,X1p,Xzg,VTx,X1i,yRC,Xb,VUd,Xqp] [6,ap,5901342474,43633529524,a_,am,aW,aA,1742681144,43139979446,26726263430,62077862184,38133002410,-7752222189,ao,al,bE,22641110274,aD],_c [Xio,X3,yRh,Xc,X5,Xd,X6,X18,X8j,X2,X6z,X1z,Xlg,X64,X1p,Xu,Xzg,YEw,yRC] [6,ap,ao,12229066640,1962582282,38417913004,a_,am,aD,aN,bF,aA,4235716671,6245695738,14417311760,9945756310,24734172330,5239941549,al],_c [Xio,X3,yRh,Xc,X5,Xd,X6,X18,X8j,X2,X6z,X1z,Xlg,X64,X1p,Xu,Xzg,yRC,YEx] [6,ap,ao,12229066640,1962582282,38417913004,a_,am,aD,aN,bF,aA,9475658220,6245695738,14417311760,9945756310,24734172330,al,5239941549],_c [Xio,yRh,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,X64,X9a,X1p,Xu,YEy,Xke,W_W] [21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,100044302435,1978731243,27925794504,-38207937644,13439903360,-59642167186,-48399528093,3871962255],_c [Xio,yRh,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,VSN,Xlg,X64,X9a,X1p,Xu,VUM,W_W] [21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,48399528093,111286941528,1978731243,27925794504,-38207937644,13439903360,-59642167186,3871962255],_c [Xio,yRh,Xc,Xd,X6,Xe,X18,X4,X2,X6z,X1z,Xlg,X64,X9a,X1p,Xu,Y7x,Y7y,W_W] [21,3752182917,35856265356,83942233535,90353471286,4357305219,23231773698,1099122780,20790051576,16218336869,10395023688,219328636807,1978731243,27925794504,-38207937644,13439903360,11242639093,48399528093,3871962255]]
private theorem K3:FQ.YKv 18 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[_c [Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,VUN,VXK,VTY,VYz] [10,aY,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,aZ,bo,9900024560,14323033930,b9,8244607969,18608773546,9941351912,b7,4889828707,ba,bm],_c [Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,VUN,VXK,VTY,VYA] [6,ap,bu,bx,aF,aC,am,aD,aN,bA,aQ,bH,aQ,16964613240,32530328054,bl,ao,12281112692,al,aq],_c [Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,VXL,W_v,W_V,VYz] [10,aY,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,aZ,bo,9900024560,14323033930,b9,8829116132,18608773546,9941351912,bm,b7,ba,bm],_c [Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,VXL,W_v,W_V,VYA] [6,ap,bu,bx,aF,aC,am,aD,aN,bA,aQ,bH,aQ,7968102670,32530328054,bl,aq,ao,al,aq],_c [Xio,X3,Xc,X5,Xd,X0,X6,Xe,X18,X4,X8,X6z,X1z,Xlg,Xzf,Xv,VUN,VXM,Y7z,VYz] [10,aY,31314662430,1597543286,40687131172,12383295978,51352783944,20343580586,aZ,bo,9900024560,14323033930,b9,15059074505,18608773546,9941351912,b7,4889828707,ba,bm],_c [Xio,X3,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,Xlg,Xzf,Xv,VUN,VXM,Y7z,VYA] [6,ap,bu,bx,aF,aC,am,aD,aN,bA,aQ,bH,aQ,2358862226,32530328054,bl,ao,12281112692,al,aq],_c [Xio,Xc,Xd,X6,Xe,X18,X4,X8,X1e,Xk,X6z,X1z,VSN,Xlg,Xv,X3o,VUN,VUx,VT8,VYz] [3,7056823718,11244342866,15886733426,5622175933,aL,aJ,aM,2337575011,6816882195,6569204244,aH,aK,9560127522,2020609088,66916203,aO,9611460906,aP,1642301061],_c [Xio,Xc,Xd,X6,Xe,X18,X4,X2,Xr,X6z,X1z,X20,VSN,Xlg,Xv,VUN,VUx,VT8,VYA,YEz] [6,bu,bx,aF,aC,am,aD,aN,bA,aQ,bH,aQ,ap,2912000900,bl,ao,6084513324,al,aq,10068562832],_c [Xio,Xc,Xd,X6,Xe,X18,X4,X1e,X2,X6z,X1r,X20,Xlg,Xv,X3o,VUx,VT8,VTZ,VU0,Xke] [6,7943203655,18721158038,aF,aC,am,aD,5854182505,aN,aA,4991411298,aA,7743926928,bl,15860736105,6084513324,al,ao,bG,-13828436598],_c [Xio,Xg,X6k,X6,X18,X4,X8,X1w,X1z,VSN,Xlg,Xh,VT8,VTZ,VU0,VUM,Xi,Xo,X2h] [2,6971676105,357860259,ak,ab,aj,aI,bB,a8,a9,1218,6864876370,a7,ai,737516620,-2028171108,20092512462,3876099542,13127808856],_c [Xio,X6,Xe,X18,X4,X8,X1e,X1z,VSN,Xlg,Xv,VT8,VTZ,VU0,VUM,Xi,Xo,Y15,X32] [1,7169634953,1500,aS,aB,bj,6739346108,aT,aR,609,-3074577926,aV,aU,a7,-1014085554,13478688416,aw,3432436685,3607879865],_c [Xio,Xc,X5,Xd,X6,Xe,X18,X4,X8,X1z,VSN,Xlg,Xv,VT8,VTZ,VU0,VUM,Xo,Y3n] [1,3131466243,6739349908,6739346108,3799961899,3369674554,aS,aB,bj,aT,aR,609,3664768182,aV,aU,a7,-1014085554,aw,bm],_c [Xio,Xc,Xd,X6,X18,X1w,X30,X20,VSN,Xlg,Xv,VT8,VTZ,VU0,VUM,Xi,X41,X2d,Xli,X80] [1,2869770343,6320632668,7169636453,aS,6572791985,2260124323,aT,aR,609,1404643859,aV,aU,a7,-1014085554,7158061748,7319522252,780645736,756697028,aB],_c [Xio,Xd,X6,Xe,X18,X4,X8,X1z,VSN,Xlg,Xh,Xv,VT8,VTZ,VU0,VUM,X1j,Xo,X9y] [3,2906107145,aX,aG,aL,aJ,aM,aH,aK,1827,3958766225,-2358860408,aP,aO,al,-3042256662,19841445138,aW,aq],_c [Xio,Xc,Xd,X6,Xe,X18,X4,X1e,X2,X6z,X1r,X20,VSN,Xlg,Xv,X3o,VT8,VTZ,VU0,Y7y] [6,7943203655,18721158038,aF,aC,am,aD,5854182505,aN,aA,4991411298,aA,7743923274,12169030302,bl,15860736105,al,ao,bG,6084513324]]
private theorem K7:FQ.YKv 19 Cb=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kf5 {P:ℤ} (hp0:64<=P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have bI:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.he.1
  have o:=h.q.hL
  have u0:=h.pay.pos
  have u3:=h.pay.pole.1
  have u6:=h.q.hr
  have v3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bJ:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n,u4,u1⟩|⟨j,n,u4,u1,v0⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n,u4⟩|⟨j,n⟩
  ·rcases h.ucJ with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·obtain s|s:=h.byT74 0;exact FQ.f16 K8 0 ζ m y x h.bi h.so h.cz u0 uv av uk ay ezr n u1 t s;exact FQ.f16 K8 1 ζ m y v3 x h.bi h.so h.cz u0 un yn ezr j n u1 s
   ·obtain s|s:=step53 k (-1)
    ·exact FQ.f16 K8 2 ζ m v3 x u6 h.so h.cz u0 ut yn ez j n u1 t s
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·exact FQ.f16 K8 3 ζ m u6 h.bi h.cz u0 re ut ue yn j n u1 t s l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact FQ.f16 K8 4 ζ m h.q.hi h.bi h.cz u0 u3 yn j n u1 d l v1 v9 ve vr
   ·exact FQ.f16 K8 5 ζ m x h.bi h.so h.cz u0 u3 un av yn ezr j n u1 d u2
   ·exact FQ.f16 K8 6 ζ m y x h.bi h.cz u0 u3 ut av yn erz j n u1 d u2
   ·exact FQ.f16 K8 7 ζ m y x h.bi h.so h.cz u0 u3 un yn ezr j n u1 d u2
   ·exact FQ.f16 K8 8 ζ m y x h.bi h.cz ut av yn erz j n u1 t d u2 u5
   ·exact FQ.f16 K8 9 ζ m y x h.bi h.so h.cz ut yn erz j n u1 t d u2 u5
  ·rcases h.ucJ with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·obtain s|s:=h.byT74 0;exact q0 K2 0 ζ m y x h.bi h.so u0 uv av uk ay bI ezr n u1 v0 t s;exact q0 K2 1 ζ m y v3 x h.bi h.so u0 un yn bI ezr j n u1 v0 s
   ·obtain s|s:=step53 k (-1)
    ·exact q0 K2 2 ζ m v3 x u6 h.so u0 ut yn bI ez j n u1 v0 t s
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·exact q0 K2 3 ζ m u6 h.bi u0 re ut ue yn bI j n u1 v0 t s l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q0 K2 4 ζ m h.q.hi h.bi u0 u3 yn bI j n u1 v0 d l v1 v9 ve vr
   ·exact q0 K2 5 ζ m x h.bi h.so u0 u3 un av yn bI ezr j n u1 v0 d u2
   ·exact q0 K2 6 ζ m y x h.bi u0 u3 ut av yn bI erz j n u1 v0 d u2
   ·exact q0 K2 7 ζ m y x h.bi h.so u0 u3 un yn bI ezr j n u1 v0 d u2
   ·exact q0 K2 8 ζ m y x h.bi ut av yn bI erz j n u1 v0 t d u2 u5
   ·exact q0 K2 9 ζ m y x h.bi h.so ut yn bI erz j n u1 v0 t d u2 u5
  ·rcases h.noGPay with t|⟨t,d⟩|t;exact q0 K2 10 ζ m o v3 x h.bi h.cz u0 um ut ay bI erz az hz.hw j n t;exact q0 K2 11 ζ m o y x h.bi h.cz un av yn bI ezr erz hz.hw j n t d;rcases h.ucJ with ⟨s,u9⟩|⟨s,u9⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩;exact q0 K2 11 ζ m o y x h.bi h.cz un av yn bI ezr erz hz.hw j n s u9;exact q0 K2 12 ζ m o y x h.bi h.cz h.limit u3 un uv ay bI ezr j n t u9;exact q0 K2 13 ζ m o y v3 x u6 h.bi h.cz ut yn ay bI erz j n s u7;exact q0 K2 14 ζ m o y x u6 h.bi h.cz h.limit u3 ut ay bI ezr erz j n u7;exact q0 K2 15 ζ m o y x u6 h.bi h.cz ut yn bI erz hz.hw j n s v7 u7;rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;exact q0 K1 0 ζ m o y v3 x u6 h.bi h.cz ut ay bI erz j n s u7 l;exact q0 K1 1 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s l v1;exact q0 K1 2 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s u7 l;exact q0 K1 3 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s u7 l;exact q0 K1 4 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s u7 l;rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;exact q0 K1 5 ζ m o y v3 x u6 h.bi h.cz ut ay bI erz j n s u7 l;exact q0 K1 1 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s l v1;exact q0 K1 6 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s u7 l;exact q0 K1 7 ζ m o y x u6 h.bi h.cz ut ay bI ezr erz j n s u7 l;exact q0 K1 8 ζ m o y x h.bi h.cz u3 un ay bI ezr erz hz.hw j n u7 l
  ·exact q0 K1 9 ζ m o y v3 x u6 h.bi ut yn rb bI ezr erz j n u4
  ·exact q0 K1 10 ζ m o y x h.bi h.cz u3 un yn rb bI ezr erz hz.hw j n
  ·rcases h.vCases with t|⟨t,d,u2,u5,y4,y2⟩
   ·obtain s|s:=ubV bJ (by decide) (-1);exact FQ.f5 Yn 0 v3 ez kwz s;rcases h.uCases with l|⟨l,v1,v8,y0,y1⟩;rcases h.ucJ with ⟨v2,u8⟩|⟨v2,u8⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩;obtain v6|v6:=h.byT74 0;exact FQ.f2 Kc 0 l v2 v6;exact q0 K1 11 ζ m o y x h.bi h.so h.cz u0 yn bI j u4 t s l v6;obtain v6|v6:=step53 k (-1);exact q0 K1 12 ζ m o y v3 x h.so h.cz u0 u3 yn bI j u4 s l v6;exact q0 K1 13 ζ m o y h.bi h.cz u0 u3 yn bI kwz j u4 t s l v6;exact q0 K1 14 ζ m o h.q.he.2 h.bi h.so h.cz u0 u3 ay bI ez j u4 t l u8 v4;exact q0 K1 15 ζ m o h.bi h.so h.cz u0 u3 ay bI ez j u4 t l u8 v4 v5;exact q0 K1 14 ζ m o h.q.he.2 h.bi h.so h.cz u0 u3 ay bI ez j u4 t l u8 v4;exact q0 Kb 0 ζ m o x h.bi h.so h.cz u3 ay bI ez j u4 t l u8 v4 v5;exact q0 Kb 1 ζ m o x h.bi h.so h.cz u3 ay bI ez j u4 t l u8 v4 v5;rcases h.cash67 with v2|⟨v2,u8⟩;exact FQ.f1 Yx 1 v1 v2;exact q0 Kb 2 ζ m o x h.bi h.cz uk ay bI ez j u4 t s l v1 v8 u8
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv t
    rcases h.neg hz with s|⟨s,u9⟩;exact q0 Kb 3 ζ m o h.q.hi h.bi h.cz u0 u3 yn bI j u4 t u5 y2 ve s;obtain l|l:=ubV bJ (by decide) 0;exact FQ.f4 Y2b 0 t ve u9 l;exact q0 Kb 4 ζ m o y h.q.hi h.bi h.cz u0 u3 yn bI j u4 t y2 s l
  ·exact q0 Kb 5 ζ m o x h.bi u0 ut uv av uk ay bI ez kz kwz j n u4
  ·exact q0 Kb 6 ζ m o x h.bi h.cz u0 ut uv av uk ay bI ez kz kwz j n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have bI:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hv.2
  have t:=h.q.he.2
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bJ:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,bN,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;exact w0 K4 0 ζ h.q.hc h.q.hL t h.q.hi s h.bi h.so h.cz x y ut uk yn bI hg j m;exact w0 K4 1 ζ h.q.hc h.q.hL t h.q.hv.1 s h.q.ha h.bi h.so h.cz x y av yn bI hg l j m;rcases hf with m|m;exact w0 K4 2 ζ h.q.hc h.q.hL t s h.bi h.so h.cz x ut uv av yn ay bI hg l n m;exact w0 K4 3 ζ h.q.hc h.q.hL t h.q.hv.1 s h.bi h.so h.cz x y un av yn bI hg j n m;exact w0 K4 4 ζ h.q.hi s h.bi h.so h.cz x ut uv av ay cm bI ie gr bN l j n;exact w0 K4 5 ζ h.q.hL t h.q.hi s h.bi h.cz h.pay.floor ut uv av ay cm bI gr bN hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have bI:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have s:=h.q.he.2
  have x:=h.q.hv.2
  have o:=h.pay.pole.1
  have u1:=h.q.hc
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f19 K7 0 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn bI hg hk lmu wax0 wax1 j;exact FQ.f19 K7 1 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay bI hg hk lmu wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f19 K7 2 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn bI hg hk wax0 wax1 wax3 j;exact FQ.f19 K7 3 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay bI hg hk wax0 wax1 wax3 j
   ·rcases nu with j|j;exact FQ.f19 K7 4 ζ u1 s u5 x h.q.ha h.bi h.so h.cz m o av yn bI hg hk lmu wax0 wax3 j;exact FQ.f19 K7 5 ζ u1 s x h.bi h.so h.cz m ut uv av yn ay bI hg hk lmu wax0 wax3 j
   ·rcases h.vCases with j|⟨j,v3,v4,v5,v6,u8⟩
    ·rcases h.uCases with l|⟨l,d,u9,v7,v8⟩;obtain n|n:=step53 w 1;obtain u0|u0:=step53 e 0;exact w0 K4 6 ζ u1 h.q.hr h.q.hs h.bi h.cz m o uk yn bI ie g0x0 wax0 wax2 j l u0;exact w0 K4 7 ζ u1 h.bi h.so h.cz m o re yn bI hk g0x0 wax0 wax2 j l n u0;exact w0 K4 8 ζ u1 s u5 x h.bi h.so h.cz m o yn bI hk g0x0 wax0 wax2 l n;rcases h.cash67 with n|⟨n,u3⟩;exact FQ.f1 Yx 1 d n;exact w0 K4 9 ζ u1 s x h.bi h.cz uk ur ay bI hk g0x0 wax0 wax2 j l d u9 u3
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;exact FQ.f2 Kc 1 s vr l;exact w0 K4 10 ζ u1 x h.bi h.so h.cz m o yn bI ie hk g0x0 wax0 wax2 j u8 l
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·exact FQ.f19 K7 6 ζ s x h.bi h.so h.cz m o re un av yn cm bI hk rv lmu g0x0 y j
   ·rcases uca nuq with l|⟨l,d⟩
    ·exact FQ.f19 K7 7 ζ s x h.bi h.so h.cz m ut uv av yn ay cm bI hk lmu g0x0 y j l
    ·rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩
     ·exact FQ.f2 Kc 2 bI g0x0 n
     ·exact FQ.f19 K7 8 ζ s x h.bi h.so h.cz m re ut av ue ay bI hk rv g0x0 y l d u3
     ·rcases h.vCases with u0|⟨u0,v9,y0,y1,y2,v0⟩
      ·rcases h.uCases with u2|⟨u2,u7,v1,y3,y4⟩;obtain u4|u4:=step53 w 1;obtain u6|u6:=step53 e 0;exact FQ.f19 K7 9 ζ h.q.hr h.q.hs h.bi h.cz m o uk yn cm bI ie y l d n u0 u2 u6;exact FQ.f19 K7 10 ζ h.bi h.so h.cz m o re yn cm bI hk y l d n u0 u2 u4 u6;exact FQ.f19 K7 11 ζ s u5 x h.bi h.so h.cz m o yn cm bI hk y l d n u2 u4;rcases h.cash67 with u4|⟨u4,v2⟩;exact FQ.f1 Yx 1 u7 u4;exact FQ.f19 K7 12 ζ s x h.bi h.cz uk ur ay cm bI hk y l d n u0 u2 u7 v1 v2
      ·have vr:=hv u0
       obtain u2|u2:=h.byR74 0;exact FQ.f2 Kc 1 s vr u2;exact FQ.f19 K7 13 ζ x h.bi h.so h.cz m o yn cm bI ie hk y l d n u0 v0 u2
     ·exact FQ.f19 K7 14 ζ s x h.bi h.so h.cz m re ut av ue ay cm bI hk rv y l d u3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have bI:64<=H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hv.2
  have m:=h.q.he.2
  have s:=h.q.hc
  have o:=h.q.hv.1
  have u1:=h.pay.pos
  have u2:=h.q.hL
  have u4:=high.w2
  have u6:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have bJ:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have bM:4∣w-r-a+2*e:=by have:=h.q.hp;have:=j;omega
  have bK:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have bL:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Kf 0 o l h.q.ha h.b0 h.so bI hg hw j wax0
   ·exact FQ.f9 Kf 1 o l h.q.ha h.b0 h.so bI hg hw j wax0
   ·exact w0 K4 11 ζ s m o l h.so h.cz u1 ut av yn bI hg la hw j wax0 wax1 wax2
   ·exact w0 K4 12 ζ s u2 m l h.bi h.so h.cz u1 u6 ut av yn bI hg la j wax0 wax1
   ·exact w0 K4 13 ζ s m h.q.hi l h.bi h.so h.cz u1 ut av yn bI hg la j wax0 wax1 wax3
   ·obtain n|n:=ubV bL (by decide) 11;rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;rcases h.uCases with x|⟨x,v5,v1,v6,v7⟩;obtain u5|u5:=ubV bK (by decide) 2;exact w0 K4 14 ζ s u2 m o l h.q.ha h.cz u1 u6 yn bI hg la j wax0 wax2 x u5;exact w0 K4 15 ζ s u2 m l h.bi h.so h.cz u1 u6 yn la g0x0 wax0 wax2 n t x u5;exact FQ.f10 Kj 0 h.q.he.1 o h.b0 h.so bI hg ie j wax0 n v1;exact FQ.f9 Kf 2 h.q.hi bI hg ie j wax0 n t u7 v0;obtain t|t:=h.byH74 4;exact w0 K3 0 ζ s u2 m h.q.hi l h.bi h.so h.cz u1 ut uv ay j g0x0 wax0 wax2 n t;obtain x|x:=ubV bK (by decide) 5;exact w0 K3 1 ζ s u2 m l h.bi h.cz u1 u6 ut av yn hg la j wax0 wax2 t x;exact w0 K3 2 ζ s u2 m h.q.hi l h.bi h.so h.cz u1 u6 ut av yn hg j wax0 wax2 x
   ·rcases h.ubv high with ⟨n,d⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0,v8⟩|⟨n,d,u3,u0,v8⟩;exact w0 K3 3 ζ s m l h.bi h.cz uv av ay bI lm j u4 g0x0 wax0 wax1 wax2 n d;obtain t|t:=ubV bM (by decide) 11;rcases h.vCases with x|⟨x,v5,v1,v6,v7,v9⟩;exact w0 K3 4 ζ s h.bi h.cz ut yn bI ie j g0x0 wax0 wax1 wax2 n d u3 u0 t x;exact w0 K3 5 ζ s m l h.bi h.cz u6 yn ay bI j u4 g0x0 wax0 wax1 wax2 u0 x v9;obtain x|x:=ubV bL (by decide) 14;exact FQ.f7 Ki 0 m h.q.ha j g0x0 wax0 d t x;obtain u5|u5:=h.byH74 4;exact FQ.f6 Kh 0 m wax0 t x u5;obtain u8|u8:=step53 p 213;exact w0 K3 6 ζ s o l h.bi h.cz ut yn ie j g0x0 wax0 wax1 wax2 n u3 u0 u5 u8;obtain u9|u9:=h.byH74 5;exact w0 K3 7 ζ s m o l h.bi h.cz ut yn j u4 g0x0 wax0 wax1 wax2 n u3 u8 u9;exact w0 K3 8 ζ s m o l h.bi h.cz ut yn j u4 g0x0 wax0 wax1 wax2 n u3 u0 u9;rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;exact w0 K3 9 ζ s m h.q.ha h.bi h.cz ut yn bI lm j g0x0 wax0 wax1 wax2 n d u0 t;exact FQ.f6 Kh 1 m h.q.hi u4 u3 t u7;exact w0 K3 10 ζ s o l h.bi h.cz ut ay bI ie lm j g0x0 wax0 wax1 wax2 n d u0;exact w0 K3 10 ζ s o l h.bi h.cz ut ay bI ie lm j g0x0 wax0 wax1 wax2 n d u0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact w0 K3 11 ζ s u2 m o l h.bi h.cz h.pay.floor ut av yn bI lm j u4 g0x0 wax0 wax1
    ·exact w0 K3 12 ζ s u2 m o l h.bi h.cz h.pay.floor ut av yn bI lm j u4 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w0 K3 13 ζ u2 m l h.bi h.so h.cz u1 ut av yn bI lm la j u4 g0x0 g0x1 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w0 K3 14 ζ u2 m l h.bi h.so h.cz u1 ut av yn cm bI lm la j u4 g0x0 y
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w0 K3 15 ζ u2 m l h.bi h.so h.cz u1 ut av yn bI lm la j u4 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x266gen71br14
