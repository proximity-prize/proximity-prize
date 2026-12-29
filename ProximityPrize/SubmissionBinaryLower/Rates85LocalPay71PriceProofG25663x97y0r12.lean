import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → l0
private def qA0:Int:=2774132604
private def qA1:Int:=5163722600
private def qA2:Int:=1106788540
private def qA3:Int:=3515300500
private def qA4:Int:=15491167800
private def qA5:Int:=10545901500
private def qA6:Int:=38825840264
private def qA7:Int:=45364347156
private def qA8:Int:=3320365620
private def qA9:Int:=-20648814657
private def qB0:Int:=4392470524
private def qB1:Int:=2196235262
private def qB2:Int:=8322397812
private def qB3:Int:=21962352620
private def qB4:Int:=95248590312
private def qB5:Int:=3294352893
private def qB6:Int:=13177411572
private def qB7:Int:=3872791950
private def qB8:Int:=25818613000
private def qB9:Int:=17576502500
private def qC0:Int:=2636475375
private def qC1:Int:=90728695912
private def qC2:Int:=34023260467
private def qC3:Int:=272186083736
private def qC4:Int:=2080599453
private def qC5:Int:=1098117631
private def qC6:Int:=5533942700
private def qC7:Int:=830091405
private def qC8:Int:=4903880169
private def qC9:Int:=140411967216
private def qD0:Int:=136093041468
private def qD1:Int:=116477520792
private def qD2:Int:=3940613889
private def qD3:Int:=19615520676
private def qD4:Int:=90728694312
private def qD5:Int:=32692534460
private def qD6:Int:=6538506892
private def qD7:Int:=3940614289
private def qD8:Int:=1634626723
private def qE0:Int:=10327445200
private def qE1:Int:=13870663020
private def qE3:Int:=20648814657
private def qE4:Int:=51932037771
private def qE5:Int:=131774116520
private def qE6:Int:=272186082936
private def qE7:Int:=2213577080
private def qE8:Int:=7030601000
private def qF0:Int:=263548233840
private def qF1:Int:=108354541084
private def qF6:Int:=226821735780
private def qF7:Int:=194129201320
private def qG1:Int:=-13870663020
private def qG2:Int:=363149959484
private def qG3:Int:=733666204248
private def qG4:Int:=335193857764
private def qG5:Int:=931056663936
private def qH1:Int:=87813877864
private def qH2:Int:=38780842089
private def qH3:Int:=68046520734
private def qH6:Int:=55627768528
private def qH8:Int:=-272186083736
private def qH9:Int:=1093666168248
private def qI0:Int:=5548265208
private def qI3:Int:=7114731640
private def qJ0:Int:=359999956960
private def qJ4:Int:=418542537776
private def qJ5:Int:=181457391824
private def qJ6:Int:=181457387824
private def qJ7:Int:=127833501831
private def qJ8:Int:=226821732580
private def qJ9:Int:=128805998748
private def qK0:Int:=118542578176
open ProximityPrize.SubmissionBinaryLower.LPR
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xw,Xur,Xbq,X348,X349,Xek,Xk9],[10,12,-6,1,10,-6,2]⟩,⟨[Xw,Xur,Xbq,X165,X166,Xek,Xk9],[10,12,-6,1,10,-6,2]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1la,X20u],[5,3,3,3,1,-4,6]⟩,⟨[Xw,X7,X22,X1lb,X1e4,Xl9,X20w],[5,3,3,1,-4,3,6]⟩]
private theorem Ka:FQ.allOk 6 C0=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1e5,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1e6,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1gv,X5u],[1,51,43,2,2,1,4,1,1]⟩,⟨[X1,X1y,X1un,X1uo,X8n,X2s4,X2s5,X2s6],[155,155,6,1,30,60,3,10]⟩,⟨[X1,X1y,X5,X1f,X3k,Xg5,X4l,X40,X143],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xg5,X4l,X40,X144],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem Kb:FQ.allOk 8 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xg,Xd6,Xzp,Xhl,X3wz,X3x0],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[Xw,X7,X22,X1f,Xg,Xd6,Xzp,Xhl,X145,X146],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[Xw,X7,X22,X1f,X4f,Xg5,Xmf,X100,X1vp,Xkw],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem Ke:FQ.allOk 9 C3=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xah,X0,X21,Xc,X5,Xd,X4,X2,X2w,X8z,X15h,X2g,Xx4,Xb,X2s7,X1pz],[12,qB2,qA4,272186079096,404378004500,764377968500,120,162447864612,389248802316,qB0,qA8,272186085336,qA5,248251636512,qF0,60491089711]⟩,⟨[Xah,X0,X21,Xc,Xd,X4a,X4,X2,X15h,Xx4,Xb,X21o,X2p,X21p,Xi,X1h7],[4,qA0,qA1,90728693032,27848345760,90728695112,40,qA7,qA2,qA3,qA6,qB0,51707789452,qD4,92151642240,17160045621]⟩,⟨[Xah,X0,X21,Xc,Xd,X4a,X4,X2,X2w,X15h,X2g,Xx4,Xb,X21o,Xi,X1pz],[4,qA0,qA1,90728693032,27848345760,800,40,qA7,129749599172,qA2,qD4,qA3,qA6,qB0,92151642240,5522127957]⟩,⟨[Xah,X21,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X63,X2w,Xh,X1u,Xpy,X2g,X4z],[12,qA4,qJ0,4268839784,800,800,120,qB6,qD3,qE6,qB2,397571196928,qH1,qD7,qA8,qC3,qA5]⟩,⟨[Xah,X21,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xh,X1u,Xpy,X2g,Xe9,X1s,X4z],[12,qA4,qJ0,4268839784,800,800,120,qB6,qD3,qE6,qH1,qD7,qA8,qC3,397571196928,-8322397812,qA5]⟩,⟨[Xah,X21,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xh,X1u,Xpy,X2g,X9i,X2n,X4z],[12,qA4,qJ0,4268839784,800,800,120,qB6,qD3,qE6,qH1,qD7,qA8,qC3,-394797064324,qA0,qA5]⟩,⟨[Xah,X21,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xh,X1u,Xpy,X2g,Xj0,Xkg,X4z],[12,qA4,qJ0,4268839784,800,800,120,qB6,qD3,qE6,qH1,qD7,qA8,qC3,389248799116,qB2,qA5]⟩,⟨[Xah,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X63,X46,Xn1,X1ld,X34a,Xj,X4z],[12,146800965904,188641045656,800,800,120,qB6,qD3,qH1,359999960800,qB2,146800970544,125385113192,6020482571,qA8,qA4,qA5]⟩,⟨[Xah,X0,Xg,X4,Xa,X1e,X2,X1r,Xv,X1d,X2p,Xjs,X1id,Xs3,Xi,Xb],[3,qC4,1160,30,qB5,20886258360,10443129660,47160261414,qD2,200,qH2,qB7,qC7,qC0,89999990200,5539249491]⟩,⟨[Xah,X0,X1,X4,Xa,X8,Xh,Xv,X1d,X2p,Xjs,X1id,Xs3,X1j,Xo,X9y],[3,qC4,47160262574,30,qB5,qC8,1160,qD2,200,qH2,qB7,qC7,qC0,89999989040,qH3,68046520934]⟩,⟨[Xah,X0,X21,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xh,X2p,Xsk,X7i,X66,X1lc],[12,qB2,qA4,188641050296,800,800,120,qB6,qD3,87813873224,359999956160,4640,155123368356,qD7,qA8,qA5,qC3]⟩,⟨[Xah,X0,X21,X1,X7,Xe,X4,Xa,X8,Xk,Xr,Xh,X2p,Xib,Xfv,Xia,Xyl],[12,qB2,qA4,188641050296,800,800,120,qB6,qD3,87813873224,359999956160,4640,155123368356,qD7,qA8,qA5,qC3]⟩]
private theorem K7:FQ.allOk 16 C9=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xah,X0,Xc,X1,Xd,X4,Xa,X8,Xr,X2w,Xv,X1d,Xj,X34b,X3m,X18a,X66],[3,qC4,68046519774,1067209946,21953469466,30,qB5,qC8,qH3,97312199779,qD2,200,qB7,qC7,qC2,qC2,qC0]⟩,⟨[Xah,X0,Xc,X1,Xd,X4,Xa,X8,Xr,X2w,Xv,X1d,Xgq,X34c,X3m,X18b,Xia],[3,qC4,68046519774,1067209946,21953469466,30,qB5,qC8,qH3,97312199779,qD2,200,qB7,qC7,qC2,qC2,qC0]⟩,⟨[Xah,X0,Xc,X1,Xd,X4,Xa,X8,Xr,Xv,X1d,X2p,Xgq,X1id,X3m,X149,Xia],[3,qC4,68046519774,1067209946,21953469466,30,qB5,qC8,qH3,qD2,200,qH2,qB7,qC7,qC2,qC2,qC0]⟩,⟨[Xah,X0,Xc,Xd,X4,Xa,X1w,X30,Xv,X2p,Xjs,X1id,Xs3,Xi,X28,X41,X7m],[4,qA0,82555559417,14771331976,40,2757843801,98077604180,58036159852,37946687112,51707789452,qA1,qA2,qA3,105228656024,qD8,139767496802,8173133615]⟩,⟨[Xah,X0,Xc,Xd,X4,Xa,X8,Xv,X1d,X2p,Xjs,X1id,X3m,Xs3,X1j,Xo,X149],[3,qC4,68046519774,20886259520,30,qB5,qC8,qD2,200,qH2,qB7,qC7,qC2,qC0,69113730680,qH3,qC2]⟩,⟨[Xah,X0,Xc,Xd,X7,X4,Xa,X8,Xk,Xq,X2w,X39,X7k,Xn,X90,Xj,X3x1,X4z],[60,41611989060,1085898415088,156922681288,550063960784,600,65887057860,98077603380,267917236752,542949217144,860345553292,275031980392,qI3,-817981197536,157219059641,77455839000,16601828100,52729507500]⟩,⟨[Xah,X0,X21,Xc,X1,X7,X4,Xa,X2,Xq,X2w,X39,Xn,Xsk,X7i,X66,Xi,X3x2],[12,qB2,qA4,155303357216,33337682200,77651682928,120,qB6,qD3,77651680528,77831675628,38825841464,-116477521992,23353534621,qA8,qA5,127044917616,78056880416]⟩,⟨[Xah,X0,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X2w,Xh,X39,Xn,X14a,Xj,X4k,Xa9],[20,qE1,qJ4,qI3,qJ5,200,qB3,qD5,90728691912,qJ6,285833220212,qH6,qC1,qH8,qE4,qB8,qC6,qB9]⟩,⟨[Xah,X0,X4,X1g,Xq,Xh,X15,Xn,Xu,X2p,X81,Xj,X4s,X28,Xfp,X1jy,Xi],[12,qB2,120,1506781668,69871260592,26209454320,238535602228,705595477280,12723699376,612171914004,-115779248487,qA4,qA8,11670629904,qA5,27066998940,213024451584]⟩,⟨[Xah,X0,Xc,X5,X4,X1g,Xq,Xh,X15,Xn,Xu,X2p,X81,Xj,X4s,Xfp,X1jz],[12,qB2,657445484592,522225232368,120,qB6,77651680528,442461920896,44025103828,67601042528,90527898736,114225038100,-22414209255,qA4,qA8,qA5,qD3]⟩,⟨[Xah,X0,Xc,X5,X4,X2,Xh,Xn,X2p,X81,Xj,X4s,Xb,X5p,X3u,Xfp,X18c],[20,qE1,3949846896304,6978994759184,200,qF6,6218064276504,2268217369800,4794973686860,-900719257305,qB8,qC6,qF7,1360930422680,90728694712,qB9,159495036804]⟩,⟨[Xah,X0,Xc,Xd,X12,X4,X2,X2w,Xn,Xj,X4s,Xb,X5p,Xfp,X167,Xi,X1bg],[3,qC4,17428019966,3458237794,46677885319,30,34023260367,3956428741,-21368635415,qB7,qC7,29119380198,25309249904,qC0,qB5,61232503302,qD2]⟩,⟨[Xah,X0,Xc,Xd,X12,X4,X2,Xn,X2p,X81,Xj,X4s,Xb,X3u,Xfp,Xi,Xs9],[2,1387066302,45364346516,14680765826,11700997268,20,22682173578,-719820958,24414252810,836724321,2581861300,553394270,19412920132,qC5,1757650250,45319228174,44644526598]⟩,⟨[Xah,X0,Xc,Xd,X4,X8,Xn,Xu,X2p,X81,Xj,X4s,X3u,Xfp,X1j,X75,Xo],[4,qA0,90728693032,88887567116,40,qD6,28323375816,59526035464,qF1,qA9,qA1,qA2,qB1,qA3,-206991720972,6361023196,qD4]⟩,⟨[Xah,X0,Xc,X12,X4,X2,X15,Xn,X2p,X81,Xj,X4s,Xb,X34,X6b,Xfp,Xi],[4,qA0,271885081502,1439641916,40,qA7,51725370352,qE5,qF1,qA9,qA1,qA2,qA6,48344116114,qB1,qA3,212268809354]⟩,⟨[Xah,X0,Xc,X5,X4,X2,Xh,X15,Xn,X2p,X81,Xj,X4s,Xb,X55,X56,Xfp],[12,qB2,qG2,qG3,120,qD0,qH9,qG4,qG5,676461265172,-127833501831,qA4,qA8,qD1,qC9,qB6,qA5]⟩]
private theorem K5:FQ.allOk 17 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xah,X0,X21,Xc,X5,Xd,X4,X1g,Xq,X15,Xn,Xu,X2p,Xg7,Xw2,X28,X4z],[12,qB2,qA4,113636706870,213280781721,267556861535,120,8273531403,74382427082,125756439978,335679825100,57835364276,323457258644,61645250607,qA8,qC8,qA5]⟩,⟨[Xah,X0,X21,Xc,X5,X12,X4,X2,Xh,Xn,X2p,Xg7,Xw2,Xb,X5p,X3u,X4z],[4,qA0,qA1,120090224684,87939650044,53165012268,40,qA7,148413602580,28323375816,qF1,qE3,qA2,qA6,59526035464,qB1,qA3]⟩,⟨[Xah,X0,X21,Xc,X4,X2,Xh,X15,Xn,Xu,X2u,X2p,Xg7,Xw2,Xb,X6b,X4z],[4,qA0,qA1,223540965388,40,qA7,qB4,21706244636,43156381288,17169025732,14289741900,qF1,qE3,qA2,qA6,qB1,qA3]⟩,⟨[Xah,X0,X21,Xc,X5,X4,X2,Xh,X15,Xn,X2p,Xg7,Xw2,Xb,X55,X56,X4z],[12,qB2,qA4,qG2,qG3,120,qD0,qH9,qG4,qG5,676461265172,qJ7,qA8,qD1,qC9,qB6,qA5]⟩,⟨[Xah,X0,X21,Xc,X5,X4,X1g,Xq,Xh,X15,Xn,Xu,X2p,Xpy,Xlm,X28,X4z],[12,qB2,qA4,381193568405,213280781721,120,8273531403,74382427082,267556861535,125756439978,335679825100,57835364276,323457258644,qA8,61645250607,qC8,qA5]⟩,⟨[Xah,X0,X21,X5,Xd,X12,X4,X2,Xh,Xn,X2p,Xpy,Xlm,Xb,X5p,X3u,X4z],[4,qA0,qA1,87939650044,120090224684,53165012268,40,qA7,28323377896,28323375816,qF1,qA2,qE3,qA6,59526035464,qB1,qA3]⟩,⟨[Xah,X0,X21,Xc,X4,X2,Xh,X15,Xn,Xu,X2u,X2p,Xpy,Xlm,Xb,X6b,X4z],[4,qA0,qA1,223540965388,40,qA7,qB4,21706244636,43156381288,17169025732,14289741900,qF1,qA2,qE3,qA6,qB1,qA3]⟩,⟨[Xah,X0,X21,Xc,X5,X4,X2,Xh,X15,Xn,X2p,Xpy,Xlm,Xb,X55,X56,X4z],[12,qB2,qA4,qG2,qG3,120,qD0,qH9,qG4,qG5,676461265172,qA8,qJ7,qD1,qC9,qB6,qA5]⟩,⟨[Xah,X21,Xc,X1,X7,X4,Xa,X8,Xk,Xq,Xh,X39,Xn,X95,X1s,X4k,Xa9,X1nr],[20,qB8,qJ4,qI3,qJ5,200,qB3,qD5,90728691912,qJ6,qH6,qC1,qH8,-299703883232,qG1,qC6,qB9,qE4]⟩,⟨[Xah,Xc,X1,X7,X4,Xa,X8,Xk,Xq,Xh,X39,Xn,X95,X1s,X4k,Xa9,X1ns,Xj],[20,qJ4,qI3,qJ5,200,qB3,qD5,90728691912,qJ6,qH6,qC1,qH8,-299703883232,qG1,qC6,qB9,qE4,qB8]⟩,⟨[Xah,X21,X5,Xd,X4,X1g,Xh,X15,Xn,X95,X1s,X4k,Xa9,Xhf,Xlb,Xo,X20o],[12,qA4,4810276368,329670471536,120,qB6,35139768832,48317176564,158128941264,269790146816,-8322397812,qA8,qA5,22414209255,245831259792,qE6,qD3]⟩,⟨[Xah,X21,Xd,X4,X1g,X17,Xh,Xn,X2u,X95,X1s,X4k,Xa9,Xhf,X28,Xi,Xhq],[20,qB8,15890014307,200,13789219005,371912135410,306067376448,54654887080,120240752376,834941067904,qG1,qC6,qB9,102742084345,8173133615,278042549245,464574449776]⟩,⟨[Xah,X21,Xc,X5,X4,X2,Xh,Xn,X95,X1s,X4k,Xa9,Xhf,Xb,X5p,X3u,X1be],[20,qB8,3949846896304,6978994759184,200,qF6,6218064276504,2268217369800,4781103023840,qG1,qC6,qB9,900719257305,qF7,1360930422680,90728694712,159495036804]⟩,⟨[Xah,X21,X4,X2,Xh,X15,Xn,X95,X1s,X4k,Xa9,Xhf,Xb,X3u,Xlb,Xi,Xs1],[8,qE0,80,qD4,102588974585,14621970427,175698822560,390777077108,-5548265208,qE7,qE8,41297629314,77651680528,qB0,269424390222,137411001415,87908206039]⟩,⟨[Xah,X21,Xc,Xd,X4,X2,Xn,X95,X1s,X4k,Xa9,Xb,X5p,Xv8,Xi,Xi9,X25a],[3,qB7,17428019966,3458237794,30,34023260367,-21368635415,-6037028194,-2080599453,qC7,qC0,29119380198,25309249904,qB5,61232503302,46677885319,qD2]⟩,⟨[Xah,X21,Xc,Xd,X4,X2,Xn,X95,X1s,X4k,Xa9,Xb,X5p,X3u,Xi,Xi9,X199],[2,2581861300,40901816804,19143295538,20,22682173578,395811470,25258451364,-1387066302,553394270,1757650250,19412920132,2231264856,qC5,38625433606,12816629696,41297629314]⟩]
private theorem K4:FQ.allOk 17 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xah,X21,Xc,Xd,X4,X8,Xn,Xu,X95,X1s,X4k,Xa9,Xhf,X3u,X1j,X75,Xo],[4,qA1,90728693032,88887567116,40,qD6,28323375816,59526035464,105580408480,-2774132604,qA2,qA3,qE3,qB1,-206991720972,6361023196,qD4]⟩,⟨[Xah,X21,Xc,X12,X4,X2,X15,Xn,X95,X1s,X4k,Xa9,Xhf,Xb,X6b,Xi,X25],[4,qA1,126852733160,1439641916,40,qA7,51725370352,qE5,105580408480,-2774132604,qA2,qA3,qE3,qA6,qB1,163924693240,96688232228]⟩,⟨[Xah,X21,X5,Xd,X4,X2,Xh,X15,Xn,X95,X1s,X4k,Xa9,Xhf,Xb,X55,X56],[12,qA4,qG3,qG2,120,qD0,730516208764,qG4,qG5,668138867360,-8322397812,qA8,qA5,qJ7,qD1,qC9,qB6]⟩,⟨[Xah,X21,Xc,X5,X4,X2,Xh,X15,Xn,X95,X1s,X4k,Xa9,Xhf,Xb,X55,X56],[12,qA4,qG2,qG3,120,qD0,qH9,qG4,qG5,668138867360,-8322397812,qA8,qA5,qJ7,qD1,qC9,qB6]⟩,⟨[Xah,X21,Xc,X1,X7,X4,Xa,X8,Xk,Xq,Xh,X39,Xn,X9i,X2n,X4k,Xa9,X1su],[20,qB8,qJ4,qI3,qJ5,200,qB3,qD5,90728691912,qJ6,qH6,qC1,qH8,-295080328892,4623554340,qC6,qB9,qE4]⟩,⟨[Xah,Xc,X1,X7,X4,Xa,X8,Xk,Xq,X39,Xn,Xu,X9i,X2n,X4k,Xa9,X1sv,Xj],[28,541457338064,9960624296,187287026320,280,30747293668,45769548244,93643507560,242914789248,93643513160,-336558302408,qH6,-324108030804,6472976076,7747519780,24607103500,56016522321,36146058200]⟩,⟨[Xah,X21,Xc,X5,X4,X1g,X2,Xq,Xh,X15,Xn,Xu,X9i,X2n,X4k,Xa9,X1sw],[12,qA4,657445484592,522225232368,120,qB6,qD3,77651680528,442461920896,44025103828,67601042528,90527898736,108676772892,qA0,qA8,qA5,22414209255]⟩,⟨[Xah,X21,Xc,X1,X4,Xa,X8,X1g,Xk,Xq,X15,Xn,Xu,Xj0,Xkg,X4k,Xa9],[8,qE0,167034606680,2689063402,80,7471403085,13077013784,1313537963,22251729144,67903039256,13109241421,-27261777030,43024234186,3544940840,qI0,qE7,qE8]⟩]
private theorem K8:FQ.allOk 17 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xah,X0,Xc,X1,X12,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,Xj,X34b,X3n,X18d,X66],[10,6935331510,qJ8,21107829512,17550463692,100,10981176310,16346267230,qJ9,qK0,142916610106,13135379630,45364347956,12909306500,2766971350,qC2,qC2,8788251250]⟩,⟨[Xah,X0,Xc,X1,X12,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,Xgq,X34c,X3n,X18e,Xia],[10,6935331510,qJ8,21107829512,17550463692,100,10981176310,16346267230,qJ9,qK0,142916610106,13135379630,45364347956,12909306500,2766971350,qC2,qC2,8788251250]⟩,⟨[Xah,X0,Xc,X1,X12,X4,Xa,X8,Xk,Xq,X2w,Xv,X1d,Xgq,X1id,X3n,X1d8,Xia],[10,6935331510,qJ8,21107829512,17550463692,100,10981176310,16346267230,qJ9,qK0,142916610106,13135379630,45364347956,12909306500,2766971350,qC2,qC2,8788251250]⟩,⟨[Xah,X0,Xc,X1,X4,Xa,X8,X2,Xq,X1r,Xv,X1d,X3o,Xxn,X2p,X1id,X3n,Xs3],[3,qC4,52745577840,16368151680,30,qB5,1767842469,3136037700,qA4,15300941934,qD2,5163722800,26926966000,qB7,7798506489,qC7,qB7,qC0]⟩,⟨[Xah,X0,X4,Xa,X169,X1e,X1r,Xux,Xv,X1d,X2p,Xjs,X1id,Xs3,Xi,X2d,Xo],[3,qC4,30,qB5,580,20886259520,47160260254,580,qD2,200,qH2,qB7,qC7,qC0,89999990200,qC8,20886260480]⟩,⟨[Xah,Xc,X7,Xe,X4,Xa,X8,Xk,Xr,X63,Xh,Xv,X148,Xe9,X1ug,X25b,X3m,X149,X8v],[3,88932779294,200,200,30,qB5,qC8,1067209946,69113730680,qC4,20886259520,qD7,qB7,9843825024,qC0,qC7,31532986252,22387243552,2490274215]⟩,⟨[Xah,Xc,X1,X4,Xa,X2,Xr,X1r,X63,Xv,X1d,X3o,Xe9,X1ug,X25b,X4j,X76,X8v],[3,36589614706,10722807916,30,qB5,qC8,26781855328,31456905068,qC4,qD2,200,31609067436,9843825024,qC0,qC7,qB7,5272950750,2490274215]⟩,⟨[Xah,X0,X21,X1,X7,X4,Xa,X8,Xux,Xya,X39,Xn,X2p,Xib,Xfv,Xia,Xi,X2mm,Xo],[4,qA0,qA1,62880346472,1440,40,qB0,qD6,640,640,720,-1360,51707786732,1313538323,qA2,qA3,119999985120,90728692312,qD4]⟩]
private theorem K9:FQ.allOk 18 Ce=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgm:MixRules62 .psi 512 ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.he.1
  have y:=h.q.hL
  have o:=h.q.hr
  have u0:=h.q.hv.1
  have u1:=h.limit
  have v0:=hz.hw
  have v1:=h.pay.pole.1
  have v3:=h.q.hv.2
  have v6:=h.pay.pos
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,y1,v8⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u5,v2,v4,v5⟩|⟨u5,v2,v4,v5,v9⟩;linarith only[ζ,t,x,h.q.hi,h.b0,h.so,h.cz,v6,un,ut,ue,ezr,n,s,v8,v5];linarith only[ζ,t,x,h.q.hi,h.b0,h.so,v6,un,ut,ue,ezr,n,s,v8,v5,v9]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u5|⟨u5,v2⟩|u5
   ·linarith only[x,u0,v3,h.b0,h.so,az,v0,n,u5]
   ·rcases h.cash67 with m|⟨m,u3⟩;exact l0 Yf 0 u5 m;rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;obtain d|d:=h.byT74 258;linarith only[ζ,t,y,x,u0,o,h.cz,v7,av,ezr,erz,n,s,u3,l,d];linarith only[ζ,t,y,x,u0,v3,o,h.q.ha,h.cz,v7,ezr,erz,n,s,l,d];linarith only[ζ,t,y,x,u0,o,h.q.ha,v7,ez,ezr,erz,n,s,u3,l,u9]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩
    ·rcases h.cash67 with u4|⟨u4,l⟩;exact l0 Yf 0 m u4;rcases fee73 with ⟨d,u8⟩|⟨d,u8,y0⟩;linarith only[ζ,t,y,x,u0,h.cz,av,ez,ezr,erz,az,n,s,u5,l,u8];linarith only[ζ,t,y,x,u0,av,ez,ezr,erz,az,n,s,u5,l,u8,y0]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,n,s,u5,m,u3,l];linarith only[ζ,t,y,x,u0,o,u1,ut,ez,n,s,u5,m,u3,l,u9]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;rcases h.ucM with d|d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;linarith only[ζ,t,y,x,o,h.cz,ut,ezr,erz,n,s,m,u7,u2,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,u8];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u7,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,u1,ut,ez,erz,n,s,m,u2,l,u9]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;rcases h.zero67 with d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,un,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,u6];linarith only[ζ,t,y,x,o,h.cz,ut,ez,ezr,v0,n,s,m,u2,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,u8,j];linarith only[ζ,t,y,x,h.cz,u1,ut,ez,ezr,erz,v0,n,s,m,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,m,l,j,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,d];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,h.cz,u1,ut,ez,ezr,erz,v0,n,s,m,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,m,l,j,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,h.cz,u1,ut,ez,ezr,erz,v0,n,s,m,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,m,l,j,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,v0,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,o,u1,ut,ez,ezr,n,s,u5,m,u2,l,u9]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u7,u2,l];linarith only[ζ,t,y,x,u0,o,ut,ez,erz,n,s,m,u7,u2,l,u9]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;rcases h.zero67 with d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,un,ezr,erz,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,u8,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,d];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,o,u1,ut,ez,ezr,n,s,u5,m,u2,l,u9]
    ·rcases fee73 with ⟨u4,l⟩|⟨u4,l,u9⟩;rcases h.zero67 with d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,un,ezr,erz,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,u8,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,d];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u6⟩|j|j|j;exact l0 Yf 1 m j;exact FQ.f3 Y1f 0 u3 j;linarith only[ζ,t,y,x,o,h.cz,v1,ut,ez,ezr,n,s,u2,l,d,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u6];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,y,x,o,u1,ut,ez,ezr,n,s,u5,m,u2,l,u9]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u5|⟨u5,v2⟩|u5
   ·linarith only[x,u0,v3,h.b0,h.so,az,v0,n,u5]
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact l0 Yf 0 u5 m
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,u0,v3,o,h.cz,v7,ez,ezr,az,v0,n,s,u3,l]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩
    ·rcases h.cash67 with u4|⟨u4,l⟩
     ·exact l0 Yf 0 m u4
     ·rcases fee73 with ⟨d,u8⟩
      ·linarith only[ζ,t,y,x,u0,v3,h.cz,av,ezr,erz,az,n,s,u5,l,u8]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,n,s,u5,m,u3,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,u5,m,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u7,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·rcases h.zero67 with d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u8];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d]
    ·rcases fee73 with ⟨u4,l⟩
     ·rcases h.zero67 with d|d|d|⟨d,u8⟩|d|d|d;exact l0 Yf 1 m d;exact FQ.f3 Y1f 0 u3 d;linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,u8];linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u2,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d];linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,l,d]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u5|⟨u5,v2⟩|u5
   ·linarith only[x,u0,v3,h.b0,h.so,az,v0,n,u5]
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact l0 Yf 0 u5 m
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,v3,o,h.cz,v7,av,ezr,erz,n,s,u3,l]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩|⟨m,u3,u7,u2⟩
    ·rcases h.cash67 with u4|⟨u4,l⟩
     ·exact l0 Yf 0 m u4
     ·rcases fee73 with ⟨d,u8⟩
      ·linarith only[ζ,t,y,x,u0,v3,h.cz,av,ezr,erz,az,n,s,u5,l,u8]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,n,s,u5,m,u3,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,u1,ut,ez,erz,n,s,m,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,u5,m,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,u0,o,h.cz,ut,ez,erz,n,s,m,u7,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,u5,m,u2,l]
    ·rcases fee73 with ⟨u4,l⟩
     ·linarith only[ζ,t,y,x,o,h.cz,u1,ut,ez,ezr,n,s,u5,m,u2,l]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u5,v2,v4⟩|⟨u5,v2,v4⟩|⟨u5,v2⟩;linarith only[ζ,t,y,h.q.hi,h.cz,v6,um,ut,uv,uk,ez,kwz,n,s,v4];linarith only[ζ,t,y,h.q.hi,v6,um,ut,uv,uk,ez,kwz,n,s,v2,v4];linarith only[ζ,t,y,h.q.he.2,h.q.hi,h.cz,v6,ut,uv,uk,ez,kwz,s,u5,v2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  have t:=h.q.hL
  have u0:=h.q.hv.2
  have u4:=h.q.ha
  have u5:=h.pay.floor
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.q.hK
  have v1:=h.q.hi
  have v2:=h.pay.pole.1
  have v8:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,m⟩|⟨n,m⟩|⟨n,m,v7⟩|⟨n,m,v7⟩|⟨n,m⟩
  ·have fee73:=uib.low mix n
   rcases hf with j|j
   ·rcases fee73 with ⟨y,x⟩
    ·rcases h.fix with l|⟨l,o,v3⟩;obtain u3|u3:=step53 p 20429;obtain d|d:=step53 w (-5126);linarith only[u6,u0,u4,u8,u5,ie,u3,d];obtain u9|u9:=ubV hb0 (by decide) (-49);linarith only[ζ,t,s,u6,u0,u4,u8,h.cz,u5,ut,cm,m,j,x,l,d,u9];linarith only[ζ,t,s,u6,u0,u4,u8,h.cz,u5,ut,cm,hg,m,j,x,l,u9];rcases h.bucket hg with d|⟨d,v4⟩|⟨d,v4⟩|⟨d,v4⟩;obtain u9|u9:=step53 w (-5126);obtain v0|v0:=step53 p 20433;obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,t,s,u6,u0,u4,u8,h.cz,u5,ut,m,x,l,d,v0,u1];linarith only[u6,u0,ut,lf,l,u9,v0,u1];obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,t,s,u6,u0,u8,h.cz,ut,lf,m,j,x,l,d,u1];linarith only[ζ,v8,t,s,u6,u0,h.cz,ut,hg,lf,m,j,x,l,u9,u1];rcases h.vCases with v0|⟨v0,y0,y2,y3,y4,y1⟩;obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,t,s,u0,u8,h.cz,ut,m,x,l,u3,d,u9,v0,u1];linarith only[ζ,v8,t,s,u0,u8,h.cz,ut,hg,m,j,x,l,u3,v0,u1];linarith only[ζ,v8,t,s,u0,h.cz,u5,uk,hg,lf,m,j,x,l,v0,y0,y1];linarith only[ζ,t,s,u6,u0,u4,u8,h.cz,u5,ut,lf,m,j,x,l,d,v4];linarith only[ζ,t,s,u6,u0,u4,u8,h.cz,u5,ut,lf,m,j,x,l,d,v4];linarith only[ζ,t,s,u6,u0,u4,u8,h.cz,u5,ut,lf,m,j,x,l,d,v4];linarith only[ζ,t,s,u6,u0,h.cz,u7,u5,um,av,uk,cm,hg,m,j,x,v3]
   ·rcases fee73 with ⟨y,x⟩
    ·linarith only[ζ,t,s,v1,u4,h.b0,h.so,h.cz,u7,v2,un,av,cm,hg,n,m,j,x]
  ·have fee73:=uib.one mix n (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more n with y|y
    ·rcases fee73 with ⟨l,o,v3⟩
     ·linarith only[ζ,t,s,v1,h.b0,h.so,h.cz,u7,v2,uv,cm,hg,ie,n,m,j,v3]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact l0 Yf 2 y l
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,h.b0,h.so,h.cz,u7,v2,uv,ie,n,m,j,y,o,u2]
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,h.b0,h.so,h.cz,u7,v2,uv,ie,n,m,j,l,o,u2]
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,h.b0,h.so,h.cz,u7,v2,uv,ie,n,m,j,l,o,u2]
   ·rcases h.far1 hg more n with y|y
    ·rcases fee73 with ⟨l,o,v3⟩
     ·linarith only[ζ,t,s,v1,u4,h.b0,h.so,h.cz,u7,v2,un,av,cm,hg,n,m,j,v3]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact l0 Yf 2 y l
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,u4,h.b0,h.so,h.cz,u7,v2,un,av,n,m,j,y,o,u2]
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,u4,h.b0,h.so,h.cz,u7,v2,un,av,n,m,j,l,o,u2]
     ·rcases fee73 with ⟨u3,v5,u2⟩
      ·linarith only[ζ,t,s,v1,u4,h.b0,h.so,h.cz,u7,v2,un,av,n,m,j,l,o,u2]
  ·have fee73:=uib.middle mix n (by decide) hp
   rcases id hp with j|⟨j,v6⟩|j;exact FQ.f3 Y1f 1 n j;rcases fee73 with ⟨y,x,v9⟩|⟨y,x⟩;linarith only[ζ,s,v1,h.b0,h.so,h.cz,u7,v2,un,uv,cm,gr,her,n,v7,v6,v9];exact FQ.f3 Y1f 2 j y;rcases fee73 with ⟨y,x,v9⟩|⟨y,x⟩;exact FQ.f3 Y1f 3 j y;linarith only[ζ,t,s,h.cz,u5,um,ut,uv,av,cm,ie,gr,her,hw,v7,j,x]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,v6⟩
   ·linarith only[ζ,t,s,h.cz,u5,um,ut,uv,av,cm,ie,gr,her,hw,n,v7,v6]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,v6⟩
   ·linarith only[ζ,t,s,h.cz,u5,um,ut,uv,av,cm,ie,gr,her,hw,n,m,v6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.he.2
  have o:=h.pay.pole.1
  have d:=h.q.hi
  have u0:=h.q.hc
  have u9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7⟩:=mixCell
     linarith only[ζ,u0,x,d,h.q.ha,h.cz,s,o,un,av,hg,hk,hs,hL,wax1,j,l,u7]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3⟩:=mixCell
      linarith only[ζ,u0,x,d,u9,h.cz,s,o,uv,hg,hk,hs,hL,wax1,j,n,u3]
     ·have l:=j
      obtain ⟨n,u3⟩:=mixCell
      exact FQ.f2 Y22 0 hg u2 n
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1,v0⟩:=mixCell
     linarith only[ζ,u0,x,d,h.q.ha,h.cz,s,o,un,av,hg,hk,hs,wax1,wax3,j,l,v0]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3,u8,u5⟩:=mixCell
      linarith only[ζ,u0,x,d,u9,h.cz,s,o,uv,hg,hk,hs,wax1,wax3,j,n,u5]
     ·have l:=j
      obtain ⟨n,u3,u8,u5⟩:=mixCell
      exact FQ.f2 Y22 1 hg u2 n
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1,v0⟩:=mixCell
     linarith only[ζ,u0,x,d,h.q.ha,h.cz,s,o,un,av,hg,hk,hs,wax1,wax3,j,l,v0]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3,u8,u5⟩:=mixCell
      linarith only[ζ,u0,x,d,u9,h.cz,s,o,uv,hk,hs,g0x0,wax1,wax3,j,m,u5]
     ·have l:=j
      obtain ⟨n,u3,u8,u5⟩:=mixCell
      exact FQ.f2 Y22 2 hg u2 n
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1⟩:=mixCell
     linarith only[ζ,u0,x,d,h.cz,s,o,ut,av,ue,hk,hs,rv,lmu,g0x0,wax2,j,u1]
    ·have m:=j
     obtain ⟨l,u7,u1⟩:=mixCell
     rcases h.vCases with n|⟨n,u3,u8,u5,v4,v1⟩
     ·rcases h.cash67 with u6|⟨u6,v2⟩;linarith only[ζ,u0,h.q.hr,h.cz,s,re,ut,ue,hk,hs,g0x0,wax0,wax2,u1,n,u6];rcases h.uCases with u4|⟨u4,v5,v3,v6,v7⟩;linarith only[ζ,u0,h.cz,s,h.oddLimit,re,ue,yn,hk,hs,g0x0,wax0,wax2,u1,n,u6,u4];linarith only[ζ,u0,x,u9,h.cz,s,uk,ur,hk,g0x0,wax0,wax2,u1,n,v2,u4,v3]
     ·have vr:=hv n
      rcases uca nuq with u6|⟨u6,v2⟩;linarith only[ζ,u0,x,u9,h.cz,s,o,hk,hs,g0x0,wax0,wax2,j,u1,n,v1,u6];obtain u4|u4:=h.byR74 0;exact FQ.f2 Y22 3 x vr u4;linarith only[ζ,u0,d,h.cz,s,o,ie,hk,hs,g0x0,wax0,wax2,u1,n,v1,u4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,x,d,h.q.ha,h.cz,s,o,un,av,cm,hk,hs,hL,lmu2,g0x0,y2,y,j,m];linarith only[ζ,x,d,h.cz,s,o,un,uv,av,cm,hk,hs,rv,lmu2,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,u2⟩;rcases nu with l|l;linarith only[ζ,x,d,h.cz,s,o,un,av,cm,ie,hk,hs,lmu,g0x0,y2,y,j,m,l];linarith only[ζ,x,h.b0,h.so,h.cz,s,o,un,uv,cm,ie,hk,lmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,x,d,h.cz,s,o,un,av,ue,cm,hk,hs,rv,lmu,g0x0,y2,y,u2,l];linarith only[ζ,x,d,h.cz,s,ut,uv,ue,cm,hk,hs,rv,g0x0,y2,y,m,u2,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have n:=h.q.he.2
  have d:=h.q.hL
  have u1:=h.q.hv.1
  have u3:=h.q.hc
  have u5:=h.q.hv.2
  have u8:=high.w2
  have v0:=h.q.ha
  have v1:=h.pay.pole.1
  have v2:=h.q.hi
  have v4:=h.pay.pos
  have v6:=h.pay.floor
  have v8:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact XF (FQ.f8 Kb 4 u1 u5 v0 h.b0 h.so hg hw l wax0)
   ·exact XF (FQ.f8 Kb 5 u1 u5 v0 h.b0 h.so hg hw l wax0)
   ·rcases fee73 with ⟨j,t,u2⟩
    ·exact LB fun ζ=>j0 K5 5 ζ u3 n u5 h.b0 h.cz v4 v1 un av hg la hw l wax0 wax1 wax2 u2
   ·rcases fee73 with ⟨j,t⟩
    ·obtain m|m:=ubS v8 (by decide) 230;rcases h.vCases with o|⟨o,u7,v7,v9,y5,y6⟩;obtain x|x:=ubS v8 (by decide) 229;exact XF (FQ.f9 Ke 0 n u1 u5 v0 h.b0 h.so hg l wax0 x);exact LB fun ζ=>j0 K5 6 ζ u3 d n v2 h.b0 h.cz v4 ut av hg la l wax0 wax1 t o x;exact XF (FQ.f6 Ka 0 n hg l wax0 m u7 v9);exact LB fun ζ=>q0 K7 10 ζ u3 d v2 h.b0 h.so h.cz v4 v1 un uv ie g0x0 wax0 wax1 t m
   ·rcases fee73 with ⟨j,t,u2,u0⟩
    ·exact LB fun ζ=>j0 K5 7 ζ u3 n v2 h.b0 h.cz v4 v1 un av hg ie la l wax0 wax1 wax3 u0
   ·rcases fee73 with ⟨j,t,u2⟩
    ·obtain m|m:=ubS v8 (by decide) 179;rcases h.vCases with o|⟨o,u7,v7,v9,y5,y6⟩;obtain x|x:=ubS v8 (by decide) 178;exact XF (FQ.f9 Ke 1 n u1 u5 v0 h.b0 h.so hg l wax0 x);rcases h.uCases with u4|⟨u4,y3,y4,y8,y0⟩;exact LB fun ζ=>FQ.f18 K9 7 ζ u3 d v2 h.b0 h.cz v4 v1 yn ya la l g0x0 wax0 wax2 u2 o x u4;exact XF (FQ.f9 Ke 2 n u1 u5 h.b0 h.so hg l wax0 m y4);exact XF (FQ.f6 Ka 1 n hg l wax0 m u7 v9);exact LB fun ζ=>q0 K7 11 ζ u3 d v2 h.b0 h.so h.cz v4 v1 un uv ie g0x0 wax0 wax2 u2 m
   ·rcases h.ubv high with ⟨j,t⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0,y1⟩|⟨j,t,u2,u0,y1⟩
    ·rcases h.cash67 with m|⟨m,s⟩
     ·exact XF (l0 Yf 0 j m)
     ·rcases fee73 with ⟨o,u7,v7,_⟩
      ·obtain x|x:=h.byT74 174;rcases h.vCases with u4|⟨u4,y3,y4,y8,y0,y9⟩;exact LB fun ζ=>j0 K5 8 ζ u3 h.cz v6 av ie lm l u8 g0x0 wax0 wax1 wax2 s v7 x u4;exact XF (l0 Yf 0 j y0);exact LB fun ζ=>j0 K5 9 ζ u3 n u1 h.cz v6 av ie lm l u8 g0x0 wax0 wax1 wax2 v7 x
    ·rcases fee73 with ⟨m,s,u6,_⟩
     ·obtain o|o:=step53 p 1653;exact LB fun ζ=>j0 K5 10 ζ u3 n u1 h.cz ut ie l g0x0 wax0 wax1 wax2 j u2 u0 u6 o;rcases h.vCases with x|⟨x,w0,w6,w7,w8,w1⟩;obtain u4|u4:=step53 k 426;exact LB fun ζ=>j0 K5 11 ζ u3 n u5 v0 h.cz ut hg l wax1 wax2 j u2 u6 o x u4;exact LB fun ζ=>j0 K5 12 ζ u3 n u5 v0 h.cz ut l g0x0 wax0 wax1 wax2 j u0 u6 x u4;exact LB fun ζ=>j0 K5 13 ζ u3 n u5 h.cz v1 l u8 g0x0 wax0 wax1 wax2 u0 u6 x w0 w1
    ·rcases fee73 with ⟨m,s,u6,_⟩
     ·rcases h.vCases with o|⟨o,u7,v7,v9,y5,y6⟩;exact LB fun ζ=>j0 K5 14 ζ u3 n v0 h.cz ut lm l g0x0 wax0 wax1 wax2 j t u0 u6 o;exact XF (FQ.f6 Ka 2 n v2 u8 u2 o u7)
    ·rcases fee73 with ⟨m,s,u6,_⟩
     ·exact LB fun ζ=>j0 K5 15 ζ u3 n u1 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j t u0 u6
    ·rcases fee73 with ⟨m,s,u6,_⟩
     ·exact LB fun ζ=>j0 K5 15 ζ u3 n u1 h.cz ut ie lm l g0x0 wax0 wax1 wax2 j t u0 u6
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,t⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0,y1⟩|⟨j,t,u2,u0,y1⟩
     ·rcases h.cash67 with m|⟨m,s⟩
      ·exact XF (l0 Yf 0 j m)
      ·rcases fee73 with ⟨o,u7⟩
       ·exact LB fun ζ=>j0 K4 0 ζ u3 d n u1 u5 h.cz v6 av lm l u8 g0x0 wax0 y7 s u7
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 1 ζ u3 d n u1 v0 h.cz ut ie l g0x0 wax0 y7 j u2 u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 2 ζ u3 d n h.cz ut ie lm l u8 high.w5 g0x0 wax0 y7 j u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 3 ζ u3 d n u1 h.cz ut ie lm l g0x0 wax0 y7 j t u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 3 ζ u3 d n u1 h.cz ut ie lm l g0x0 wax0 y7 j t u0 s
    ·rcases h.ubv high with ⟨j,t⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0⟩|⟨j,t,u2,u0,y1⟩|⟨j,t,u2,u0,y1⟩
     ·rcases h.cash67 with m|⟨m,s⟩
      ·exact XF (l0 Yf 0 j m)
      ·rcases fee73 with ⟨o,u7⟩
       ·exact LB fun ζ=>j0 K4 4 ζ u3 d n u1 h.cz v6 av ie lm l u8 g0x0 wax1 ge8 s u7
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 5 ζ u3 d u1 u5 v0 h.cz ut ie l g0x0 wax1 ge8 j u2 u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 6 ζ u3 d n h.cz ut ie lm l u8 high.w5 g0x0 wax1 ge8 j u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 7 ζ u3 d n u1 h.cz ut ie lm l g0x0 wax1 ge8 j t u0 s
     ·rcases fee73 with ⟨m,s⟩
      ·exact LB fun ζ=>j0 K4 7 ζ u3 d n u1 h.cz ut ie lm l g0x0 wax1 ge8 j t u0 s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,t⟩|j;exact LB fun ζ=>j0 K4 8 ζ d n v2 h.b0 h.cz v4 v1 un av ie la l g0x0 g0x1 y y2 j;exact LB fun ζ=>j0 K4 9 ζ n v2 h.b0 h.cz v4 v1 un av ie la l g0x0 g0x1 y y2 j t;rcases h.ubv high with ⟨m,s⟩|⟨m,s,u6,v3⟩|⟨m,s,u6,v3⟩|⟨m,s,u6,v3,w3⟩|⟨m,s,u6,v3,w3⟩;rcases h.cash67 with o|⟨o,u7⟩;exact XF (l0 Yf 0 m o);obtain x|x:=ubS v8 (by decide) 340;exact XF (FQ.f6 Ka 3 n u1 u5 v0 lm g0x0 x);rcases h.vCases with u4|⟨u4,y3,y4,y8,y0,y9⟩;rcases h.uCases with v5|⟨v5,w9,w4,k0,k1⟩;obtain u9|u9:=step53 T 355;linarith only[d,h.cz,v6,ie,lm,l,g0x0,g0x1,y,y2,j,u7,x,u4,v5,u9];exact LB fun ζ=>j0 K4 10 ζ d u1 u5 h.cz v6 ie lm l g0x0 g0x1 y y2 j x v5 u9;obtain u9|u9:=ubS v8 (by decide) 341;exact XF (FQ.f6 Ka 4 n u1 u5 lm g0x0 w4 u9);exact LB fun ζ=>j0 K4 11 ζ d u5 h.cz v6 um ie l high.w5 g0x0 g0x1 y y2 j u7 u4 u9;exact XF (l0 Yf 0 m y0);obtain o|o:=ubS v8 (by decide) 340;exact XF (FQ.f6 Ka 3 n u1 u5 v0 lm g0x0 o);obtain x|x:=step53 p 798;exact LB fun ζ=>j0 K4 12 ζ d n u1 h.cz ut ie l g0x0 g0x1 y y2 j m u6 v3 x;rcases h.vCases with u4|⟨u4,y3,y4,y8,y0,y9⟩;obtain v5|v5:=step53 a 0;exact LB fun ζ=>j0 K4 13 ζ d h.cz ut ie lm l g0x0 g0x1 y y2 j m v3 o u4 v5;obtain u9|u9:=step53 k 725;exact LB fun ζ=>j0 K4 14 ζ d n u5 h.cz ut l g0x0 g0x1 y y2 m u6 x u4 v5 u9;exact LB fun ζ=>j0 K4 15 ζ d n u5 h.cz ut l g0x0 g0x1 y y2 m u6 v3 u4 v5 u9;exact LB fun ζ=>j0 K8 0 ζ d n u5 h.cz v1 l u8 g0x0 g0x1 y y2 j v3 u4 y3 y9;rcases h.vCases with o|⟨o,u7,v7,v9,y5,y6⟩;obtain x|x:=step53 i 0;exact LB fun ζ=>j0 K8 1 ζ d n v0 h.cz ut lm l g0x0 g0x1 y y2 j m v3 o x;exact XF (FQ.f3 Y1f 4 n s o x);exact XF (FQ.f6 Ka 2 n v2 u8 u6 o u7);exact LB fun ζ=>j0 K8 2 ζ d u1 u5 h.cz ut ie lm l g0x0 g0x1 y y2 j m s v3;exact LB fun ζ=>j0 K8 3 ζ d n u1 h.cz ut ie lm l g0x0 g0x1 y y2 j m s v3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,t,u2⟩|j;exact LB fun ζ=>j0 K8 4 ζ d n v2 h.b0 h.cz v4 v1 un av ie la l g0x0 g0x1 y y2 j;exact LB fun ζ=>j0 K8 5 ζ n v2 h.b0 h.cz v4 v1 un av la l u8 g0x0 g0x1 y y2 j t;exact LB fun ζ=>j0 K8 6 ζ d n u1 h.cz v6 ut av ie lm l u8 g0x0 g0x1 y y2 j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact LB fun ζ=>j0 K8 7 ζ d n v2 h.cz v4 v1 v6 un av lm l u8 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
