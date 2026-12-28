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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → j0
private def qA0:Int:=17335421147
private def qA1:Int:=19519663708
private def qA2:Int:=2964106506
private def qA3:Int:=31154791156
private def qA4:Int:=535476374
private def qA5:Int:=101636010
private def qA6:Int:=681854540
private def qA7:Int:=73944709760
private def qB1:Int:=8892319518
private def qB2:Int:=1606429122
private def qB3:Int:=2045563620
private def qB4:Int:=643144284
private def qB9:Int:=5050392862
private def qC1:Int:=304908030
private def qC2:Int:=1929432852
private def qC4:Int:=-17335421147
private def qC6:Int:=34670842294
private def qD0:Int:=1482053253
private def qD1:Int:=22044860139
private def qD2:Int:=1338690935
private def qD3:Int:=7410266265
private def qD4:Int:=1704636350
private def qD7:Int:=5050368862
private def qD8:Int:=3408135612
private def qE1:Int:=321572142
private def qE3:Int:=267738187
private def qE4:Int:=340927270
private def qE5:Int:=254090025
private def qE6:Int:=15625520000
private def qE7:Int:=55842117751
private def qE8:Int:=18467939901
private def qE9:Int:=12625982155
private def qF1:Int:=-19933881074
private def qF3:Int:=3045717783
private def qF8:Int:=50818005
private def qF9:Int:=-3045717783
private def qG0:Int:=16202727393
private def qG1:Int:=-1607860710
private def qG2:Int:=12000
private def qG7:Int:=2525196431
private def qG8:Int:=9759831854
private def qH3:Int:=51154785158
private def qH4:Int:=15577395578
private def qH5:Int:=13944589754
private def qI1:Int:=5574935954
private def qI2:Int:=2490714020
private def qI3:Int:=2525184431
private def qI4:Int:=4823090282
private def qJ3:Int:=126633906642
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71ScoreCaseP32x60x824
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[X25,Xho,Xtf],[2,1,1]⟩,⟨[Xw,Xho,Xq9],[1,1,1]⟩]
private theorem Kb:FQ.allOk 2 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[X3ob,Xek,X10u,X10t,X2bd],[1,-4,4,4,4]⟩,⟨[X2pk,X3oc,X1u1,X3od,X7f,X1u2],[12,1,6,10,-6,2]⟩]
private theorem Ke:FQ.allOk 5 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[X1,Xdx,Xdy,X2pl,X16f],[4,4,4,1,4]⟩,⟨[Xw,X1cw,Xbq,X1cx,X1cy,Xek,Xk9],[10,12,-6,1,10,-6,2]⟩,⟨[Xw,X7,X22,X1f,Xgp,X3oe,X2pm],[5,3,3,3,1,-4,6]⟩]
private theorem Kc:FQ.allOk 6 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xw,Xqn,Xe6,X1p0,X3of,X1j,X60,X3og],[3,1,-1,1,-2,-5,-1,3]⟩]
private theorem Kg:FQ.allOk 7 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X7,X5,X1dw,Xnv,Xmf,X1f8,X2be,X1kz],[7,5,2,2,6,-3,1,1,3]⟩,⟨[Xw,X7,X22,X1f,X4f,Xnv,Xmf,X1f8,X2be,Xkw],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem Kf:FQ.allOk 9 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xua,X0,X9,X5,Xd,X6,Xe,X8,Xm,X2e,X3,X4,Xj,Xjq,Xzn],[6,qC2,15920188294,5575145954,qI1,qA7,qA1,qB1,qC6,qI2,qB2,qC1,qB3,27095289001,27095253001]⟩,⟨[Xua,X0,X5,Xd,Xg,Xe,X8,X1e,Xm,X2e,X3,X4,Xj,X5h,Xjp],[2,qB4,131684275504,qH3,29954966018,qA3,qA2,3725033569,qI3,-23817998580,qA4,qA5,qA6,qG2,qA7]⟩,⟨[Xua,X0,X9,Xg,X6,X8,X1w,Xm,Xf,X3,X4,Xj,X5h,Xj9,Xi],[1,qE1,851378359,2217105360,qH4,qD0,1909002289,308091071,3668396288,qE3,qF8,qE4,6000,4182433277,16617046852]⟩,⟨[Xua,X0,X5,Xd,Xg,Xe,X8,Xa,Xk,Xm,X2e,X3,X4,Xj,Xjp],[1,qE1,69567171321,25577392579,14977483009,qH4,qD0,6000,3725021569,3125109000,-11908999290,qE3,qF8,qE4,36972354880]⟩,⟨[Xua,X0,X9,X1,Xg,X6,X8,X19,Xf,X3,X4,Xj,X3t,Xj9,Xi],[2,qB4,1086574576,3818004578,qB9,qA3,qA2,qG7,7336792576,qA4,qA5,qA6,qI3,12182871132,34466457988]⟩,⟨[Xua,X0,X9,Xg,X6,Xe,Xk,X19,Xl,Xm,X2e,X3,X4,Xft,X1p1],[6,qC2,18707551271,2787572977,qA7,qA1,48615432048,36000,qI1,31883269317,qI2,qB2,qC1,qB1,qB3]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,X8,Xk,X19,Xl,Xm,Xf,X16,X9h,X2pn],[2,qB4,qA4,qA5,22502236847,qA3,qA2,5050416862,qG2,8364866554,qB9,15337195431,4182468277,qF9,qA6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,Xk,X19,Xl,Xm,Xf,X16,X9h,Xft,X1p1],[2,qB4,qA4,qA5,22502236847,qA3,5050416862,qG2,8364866554,qB9,15337195431,4182468277,qF9,qA2,qA6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xg,X6,X8,X19,Xl,Xm,Xf,X1jh,X2po],[2,qB4,qA4,qA5,24159496693,3314519692,2525208431,qA3,qA2,qG2,8364866554,qI3,qA1,qF3,qA6]⟩,⟨[Xua,X0,Xl0,X9,X6,X8,X19,Xr,X1w,Xl,X4i,X2i,Xql,X33,X3s],[12,3858865704,3212858244,42990248496,186928746936,17784639036,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,609816060,4091127240]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X6,X19,Xr,X1w,Xl,X4i,X2i,Xql,Xft,X1p1],[12,3858865704,3212858244,609816060,42990248496,186928746936,72000,13572388064,16729825108,80491556496,100388157140,30302357172,18580778157,17784639036,4091127240]⟩,⟨[Xua,X0,Xl0,Xlo,Xd,X6,Xe,X8,X19,X1w,Xl,X2i,Xvy,Xi,X2pp],[4,1286288568,1070952748,203272020,14330082832,52663385748,9646196564,5928213012,24000,10100737724,12500436000,19746982288,1363709080,32864781192,4829883639]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xvy,Xec,X1p2,Xo,X5h,Xjp],[2,qB4,qA4,qA5,29954966018,qJ3,qH3,qA3,qA2,qA6,36205184018,6636354185,qD7,qG2,qA7]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,Xe,X8,X11z,Xvy,Xi,Xec,Xo,X5h,Xj9],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,1704774639,1363709080,88681485176,12500436000,10100737724,24000,31840376588]⟩,⟨[Xua,X0,Xl0,Xlo,X9,X5,Xd,Xe,X8,Xa,Xvy,Xec,X1p2,Xo,Xjp],[2,qB4,qA4,qA5,29954966018,qJ3,qH3,qA3,qA2,qG2,qA6,36205184018,6636354185,qB9,qA7]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,Xe,X8,Xa,X11z,Xvy,Xi,Xec,Xo,Xj9],[4,1286288568,1070952748,203272020,17510293756,59909932036,2399650276,5928213012,24000,1704774639,1363709080,88681485176,12500436000,10100785724,31840376588]⟩]
private theorem K4:FQ.allOk 14 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xua,X0,Xl0,Xlo,Xd,X6,X8,X1w,Xl,X11z,Xvy,Xi,Xec,X41,Xjq],[1,qE1,qE3,qF8,3582520708,qH4,qD0,qG8,599912569,576171802,qE4,20387588293,qG7,7234635423,6000]⟩,⟨[Xua,X0,Xl0,Xlo,X1,X6,X8,Xa,X11z,Xvy,X1j,Xel,Xo,X3z,X2o],[4,1286288568,1070952748,203272020,22309594308,62309582312,5928213012,24000,4829883639,1363709080,98280086280,24570056570,10100785724,12500436000,qC6]⟩,⟨[Xua,X0,Xl0,Xlo,X9,Xd,X6,X8,Xa,X4i,Xvy,X1j,Xo,X65,X2bf],[1,qE1,qE3,qF8,1704774639,1877746069,qH4,qD0,6000,7455144646,qE4,7781986209,qG7,2304687208,4829883639]⟩]
private theorem Kd:FQ.allOk 14 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xua,X0,X1,X6,X8,Xa,X2e,X3,X4,Xj,Xd0,X1j,Xgb,Xo,X3z,X5c],[1,qE1,5577398577,qH4,qD0,6000,-15851267420,qE3,qF8,qE4,qG8,24570021570,qG8,qG7,3125109000,qD1]⟩,⟨[Xua,X0,X9,Xd,X6,Xe,X8,Xa,Xk,Xm,X2e,X3,X4,Xj,Xqz,X7v],[6,qC2,13132615317,qI1,qA7,qA1,qB1,36000,48615360048,31883269317,8065859974,qB2,qC1,qB3,5575145954,2787572977]⟩,⟨[Xua,X0,Xl0,Xlo,Xc,X6,Xe,X8,Xa,Xl,X11z,Xvy,Xi,Xo,Xqz,X7v],[3,964716426,803214561,152454015,6587859023,36972354880,qG8,4446159759,18000,2787467977,7956268016,1022781810,31883269317,7575589293,qC6,qA0]⟩,⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X1w,Xr1,Xft,X20f,Xvv],[1,qE3,qF8,3125104000,8643643030,15351272738,13272708370,2304687208,qD0,320585799,6000,2845770230,qE1,6712375034,qE4,4829883639]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,Xr,Xr1,Xft,X1ji,Xlh,Xvv],[6,qB2,qC1,18750624000,54190368002,qH5,87889299514,qA1,qB1,36000,15151106586,qC2,51657331124,622678505,qB3,qC6]⟩,⟨[Xi2,X3s,Xc,Xd,X7,X6,Xe,X3,X19,Xr,Xr1,Xft,Xvf,X4,Xlh,Xvv],[6,qC1,18750624000,54190368002,qH5,87889299514,qA1,qB1,36000,15151106586,qC2,51657331124,622678505,qB2,qB3,qC6]⟩,⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,X3,X19,Xr,Xr1,Xjn,Xxr,X4r,X1sb,Xlh],[1,qE3,qF8,2702908187,24666865025,20356053887,15155199765,qD0,6000,qI3,qE1,422195813,2947392244,8071048602,1311760985,qE4]⟩,⟨[Xi2,X0,X6,Xe,X3,X1e,X19,X1w,Xh,Xv,X1d,Xow,X1jm,X1u3,X12v,Xi],[1,qE1,13206603873,2370791705,qD0,4936745572,6000,qI3,1811641572,1175332275,40757436,3268964386,qE3,qF8,qE4,13112183434]⟩,⟨[Xi2,X0,X1,X6,Xe,X3,Xa,Xh,Xv,Xow,X1jm,X1u3,X12v,X1j,Xo,X9y],[3,964716426,5172641170,36972354880,qG8,4446159759,18000,7960109147,1245357010,9806893158,803214561,152454015,1022781810,26710628147,7575589293,qA0]⟩,⟨[Xi2,X0,X33,X1,X6,Xe,X3,Xk,X19,Xr,Xh,Xow,Xgz,Xj,Xxx,Xyd],[6,qC2,qB2,10345282340,qA7,qA1,qB1,38270149708,36000,53421256294,15920218294,19613786316,622678505,qC1,qB3,qC6]⟩,⟨[Xi2,X0,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,Xow,Xfe,X4,Xxx],[2,qB4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,16184109336,qF9,qA4,qA6]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,Xow,Xlh,X17z],[2,qB4,qA4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,16184109336,qA6,qF3]⟩,⟨[Xi2,X9,X6,Xe,X3,Xh,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,X5h,Xg8],[6,10345282340,qA7,qA1,qB1,qI1,18327497748,qB4,qB3,622678505,qB2,qC1,63766538634,15151106586,36000,qC6]⟩,⟨[Xi2,X9,X6,Xe,X3,Xa,Xh,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,Xg8],[6,10345282340,qA7,qA1,qB1,36000,qI1,18327497748,qB4,qB3,622678505,qB2,qC1,63766538634,15151178586,qC6]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,X3,X19,Xr,Xu,X7x,X116,Xs0,X74,X2pq],[2,qA4,qA5,1427117718,14241922266,5877055712,37031846868,qA2,qG2,qD7,7461938003,2411545141,15755346480,214381428,qA6,qF3]⟩]
private theorem K0:FQ.allOk 15 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xi2,X33,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X10,Xr1,Xft,Xb3,X20f,Xbd],[5,qD2,qE5,qE6,1132518754,17335246147,qE7,qD1,qD3,39380341286,30000,qA0,1607860710,19933881074,1703499262,qD4,qA0]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,Xk,X19,Xr,X10,Xr1,Xft,X1ji,Xlh,Xbd],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,40512860040,30000,1132518754,qA0,1607860710,19933881074,qD8,qD4,qA0]⟩,⟨[Xi2,X3s,X1i,X6,X3,X19,X10,Xr1,Xh,Xjn,X1a9,X4r,Xvf,X4,Xlh,Xbd,Xi],[6,qC1,3791807870,81283780884,qB1,36000,qD7,qC2,3077386290,12180592584,9647417706,18678797520,-3046857057,qB2,qB3,8842176732,90570003932]⟩,⟨[Xi2,X3s,Xc,X1,Xd,X6,Xe,X3,Xk,X19,X10,Xr1,Xvf,X4,Xlh,Xbd,X20g],[6,qC1,18750624000,37240008438,48709728880,70997317516,22467055952,qB1,11375423610,36000,8842176732,qC2,2096374627,qB2,qB3,8842176732,19933881074]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X4,X5w,X205,X88,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qB2,qC1,qA0,qB3,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X207,Xw9,Xj,X20h,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qA0,qB2,qC1,qB3,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,Xft,Xh,Xv,X208,Xw9,Xn4,X12v,Xiu],[6,qC2,58996402248,qA7,qA1,qB1,qH5,36000,29095696340,49727898272,40245778248,qI2,qA0,qB2,qC1,qB3,qA0]⟩,⟨[Xi2,Xc,Xd,X6,Xe,X3,X19,Xr,X1r,Xr1,Xv,X3o,X1u4,X1l1,X1p3,X2pr,Xiu],[3,7194981061,10970263308,36972354880,qG8,4446159759,18000,5395222354,2180330939,964716426,1245357010,9152625816,803214561,152454015,3162752052,1022781810,3001232196]⟩,⟨[Xi2,X0,X3s,X5,Xd,Xe,X3,X19,X10,Xft,Xh,X5e,X7k,X36,Xvf,X4,Xlh],[9,2894149278,457362045,281883690192,110550247716,41681745872,13338479277,54000,7575553293,84245241442,21131471165,49257407165,128146011967,-56832960458,31763846495,2409643683,3068345430]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,X10,Xft,X5e,X36,Xuo,X1ds],[15,4823582130,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,5113909050]⟩,⟨[Xi2,X0,Xc,Xd,X7,X6,Xe,X3,X19,X10,Xft,X5e,X36,X13v,X4,X5w,X74],[15,4823582130,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,54978061092,39380341286,-52006263441,10224406836,4016072805,762270075,5113909050]⟩,⟨[Xi2,X0,X33,X5,Xd,X1i,X3,Xa,Xft,Xh,X5e,X36,Xgz,Xj,Xxx,Xo,X1na],[1,qE1,qE3,16584766587,5336403212,5817563724,qD0,6000,23943558640,4663593789,7788697789,-13606261513,2371490003,qF8,qE4,qG7,16898628806]⟩,⟨[Xi2,X0,X33,Xc,X1,X6,X3,Xa,X36,Xow,Xgz,Xj,Xxx,Xi,Xo,Xzj,X2c],[2,qB4,qA4,6250208000,11154797154,qA3,qA2,qG2,qA1,45577256188,qF9,qA5,qA6,49140043140,qB9,44089720278,qA1]⟩,⟨[Xi2,X0,X33,Xc,X5,Xd,Xe,X3,Xa,Xft,X36,Xgz,Xj,Xxx,X124,Xo,Xxy],[2,qB4,qA4,117934443502,qJ3,qH3,qA3,qA2,qG2,141351490748,-73944709760,12531677795,qA5,qA6,111684235502,qB9,qA7]⟩,⟨[Xi2,X0,X33,X3s,Xd,X6,X3,X19,X10,Xh,X4p,X36,Xu,Xow,Xzk,Xlh,Xi],[6,qC2,qB2,qC1,29375952816,93464373468,qB1,36000,qD7,769015708,19519639708,53508550262,5050440862,48552328008,9137153349,qB3,92023028586]⟩,⟨[Xi2,X0,X33,X3s,Xc,Xd,X6,X3,Xa,X36,Xu,Xow,Xzk,Xlh,X1j,X6t,Xo],[2,qB4,qA4,qA5,6250208000,3541776272,qA3,qA2,qG2,qI4,14696573426,16184109336,qF3,qA6,-13188026836,qI4,qB9]⟩]
private theorem K5:FQ.allOk 16 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xi2,X33,X3s,Xd,X6,Xe,X3,Xa,Xh,X5e,X36,X190,X5r,X74,Xi,Xo,X2bg],[5,qD2,qE5,14492826246,38506696604,4709438992,qD3,30000,1709901147,qA0,qC4,qF1,qG1,qD4,qE8,qE9,qD8]⟩,⟨[Xi2,X3s,Xd,X6,Xe,X3,Xa,Xh,X5e,X36,X190,X5r,X74,Xi,Xo,X2bh,X4],[5,qE5,14492826246,38506696604,4709438992,qD3,30000,1709901147,qA0,qC4,qF1,qG1,qD4,qE8,qE9,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,X3,Xa,X4p,X36,Xu,X190,X5r,X74,Xi,Xo,X2bi],[2,qA4,qA5,1427117718,8364866554,qA3,qA2,qG2,qI4,14469270846,qB9,15540965052,-643144284,qA6,20573605138,qB9,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,X17,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bg],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,qF1,qG1,qD4,qE8,30000,qA0,qD8]⟩,⟨[Xi2,X3s,Xc,Xd,X6,Xe,X3,X17,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bh,X4],[5,qE5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,qF1,qG1,qD4,qE8,30000,qA0,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xd,X6,X3,X17,Xh,X4p,X36,X190,X5r,X74,Xi,Xjq,X6i,X2bi],[2,qA4,qA5,9791984272,qA3,qA2,qB9,1098078713,7348286713,qA1,15540965052,-643144284,qA6,38249980155,qG2,qG7,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,Xa,X36,X190,X5r,X74,X1j,X6t,Xo,X2bg],[5,qD2,qE5,qE6,qG0,qE7,qD1,qD3,30000,qC4,qF1,qG1,qD4,qE8,qC4,qE9,qD8]⟩,⟨[Xi2,X3s,Xc,Xd,X6,Xe,X3,Xa,X36,X190,X5r,X74,X1j,X6t,Xo,X2bh,X4],[5,qE5,qE6,qG0,qE7,qD1,qD3,30000,qC4,qF1,qG1,qD4,qE8,qC4,qE9,qD8,qD2]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,X3,Xa,X36,Xu,X190,X5r,X74,X1j,X6t,Xo,X2bi],[2,qA4,qA5,6250208000,3541776272,qA3,qA2,qG2,qI4,14696573426,15540965052,-643144284,qA6,-13188026836,qI4,qB9,qF3]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X7,X6,Xe,X3,X19,X10,X5e,X36,X116,Xs0,X74,X2ps],[15,4016072805,762270075,7496218714,91386079727,42777897548,170923909515,26754239131,22230798795,90000,12625922155,39380341286,-52006263441,-58193782512,1607860710,5113909050,10224406836]⟩,⟨[Xi2,X1,X3,Xa,X4p,X5e,X36,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xo,X34,X2m],[9,62920557521,13338479277,54000,14128316976,22726767879,19658183049,10294344816,964716426,3068345430,-2342346084,2409643683,457362045,133132838899,22726767879,2909716285,94743024444]⟩,⟨[Xi2,X5,Xd,X6,Xe,X3,Xa,Xh,X36,X116,Xs0,X74,X1l0,X4,X5w,Xo,Xam],[2,117427856298,19665467416,1534341724,29620449432,qA2,qG2,28420634294,-34670842294,-63232518672,214381428,qA6,11764506933,qA4,qA5,qB9,qC6]⟩,⟨[Xi2,Xc,Xd,X6,Xe,X3,X17,X36,X116,Xs0,X74,X1l0,X4,X5w,Xi,Xjq,X6i],[5,qE6,qG0,qE7,qD1,qD3,qE9,qC4,-19397927504,535953570,qD4,qD8,qD2,qE5,qE8,30000,qA0]⟩,⟨[Xi2,X1,X6,X3,Xa,Xh,X36,X116,Xs0,X74,X1l0,X4,X5w,X1j,X6t,Xo,X2bj],[2,48994309432,qA3,qA2,qG2,37839512278,qA1,45148493332,214381428,qA6,qF9,qA4,qA5,11300530862,qA1,qB9,44089720278]⟩,⟨[Xi2,X33,X3s,Xc,Xd,X6,Xe,X3,X19,X10,X4p,X5e,X36,Xu,X2pt,X123,X74],[21,5622501927,1067178105,46691424646,59495875541,245216674545,46011514293,31123118313,126000,17676291017,987200204,17948559150,-32663249555,45739498160,627047820,6753014982,7159472670]⟩]
private theorem K6:FQ.allOk 16 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,X4,X5w,X120,X88,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,5354763740,1016360100,qA0,6818545400,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,X121,Xw9,Xj,X20h,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,qA0,5354763740,1016360100,6818545400,qA0]⟩,⟨[Xi2,X0,Xc,X6,Xe,X3,Xk,X19,Xr,X10,Xft,Xh,Xv,Xye,Xw9,Xn4,X12v,X16m],[20,6431442840,127312989572,223368471004,88179440556,29641065060,162051440160,120000,4530075016,69341684588,73304081456,64810909572,54530169792,qA0,5354763740,1016360100,6818545400,qA0]⟩,⟨[Xi2,Xc,Xd,X7,X6,Xe,X3,Xk,X19,X10,Xr1,Xv,X4,X5w,X2bk,X1p3,X2pu,X16m],[20,62502080000,69340984588,4530075016,227898546020,88179440556,29641065060,157521365144,120000,69341684588,6431442840,54530169792,1656433393,1016360100,3698330347,79735524296,6818545400,qA0]⟩,⟨[Xi2,X0,X33,Xc,X1,X6,X3,Xnd,X36,Xow,Xgz,Xj,Xxx,Xi,Xo,Xzj,X5h,Xpp],[2,qB4,qA4,6250208000,11154797154,qA3,qA2,qA1,qA1,45577256188,qF9,qA5,qA6,49140043140,qD7,44089720278,qG2,qA1]⟩,⟨[Xi2,X0,X33,Xc,X5,Xd,Xe,X3,X1p4,Xft,X36,Xgz,Xj,Xxx,X124,Xo,X5h,X20i],[2,qB4,qA4,117934443502,qJ3,qH3,qA3,qA2,qA7,141351490748,-73944709760,12531677795,qA5,qA6,111684235502,qD7,qG2,qA7]⟩]
private theorem K8:FQ.allOk 17 Cg=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgo:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have o:=h.q.hL
  have d:=h.q.he.1
  have u0:=h.q.hX
  have u1:=h.pay.pole.1
  have u4:=h.q.hv.2
  have v1:=h.q.hv.1
  have v2:=h.q.hr
  have v5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j,t,u2⟩|⟨l,j,t,u2,v9⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j,t⟩|⟨l,j⟩
  ·rcases h.ucJ with ⟨n,u3⟩|⟨n,u3⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩
   ·obtain s|s:=h.byT74 0
    ·exact j0 K4 0 ζ m d v1 u4 h.bi h.so h.cz ezr l j t u2 n s
    ·obtain x|x:=step53 k (-1)
     ·exact j0 K4 1 ζ m v1 u4 v2 h.so h.cz re ezr l j t u2 s x
     ·rcases h.vCases with y|⟨y,v6,y0,y1,v7,y5⟩
      ·exact j0 K4 2 ζ m d v2 h.bi h.cz uk ezr erz j t u2 s x y
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact FQ.f1 Yv 0 n v7
   ·obtain s|s:=step53 k (-1)
    ·exact j0 K4 3 ζ m v1 u4 v2 h.so h.cz u1 un ezr l j t u2 s
    ·rcases h.vCases with x|⟨x,y2,y6,y7,y8,y3⟩
     ·exact j0 K4 4 ζ m d h.q.hi v2 h.bi h.cz ut erz j t u2 n s x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      exact w0 K0 0 ζ m h.q.hi h.bi h.cz u1 l j t u2 u3 x y2 y3 ve vr
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
   ·exact w0 K0 1 ζ m d u4 h.bi h.so h.cz u1 un ezr l j t u2 u3 u6
  ·exact j0 K4 5 ζ m d v2 h.bi h.so un ut ez ezr l j t u2 v9
  ·exact j0 K4 6 ζ m o u0 d h.bi h.cz un ut ez ezr erz hz.hw l j
  ·exact j0 K4 7 ζ m o u0 d h.bi un ut ez ezr erz hz.hw l j t
  ·exact j0 K4 8 ζ m o u0 d v1 v2 h.bi h.cz ut ez ezr erz l j
  ·exact j0 K4 9 ζ m o d h.bi h.cz ut uv uk ez kz kwz l j t
  ·exact j0 K4 10 ζ m o u0 d h.bi ut uv uk ez kz kwz l j t
  ·rcases h.vCases with n|⟨n,u3,u6,v0,y9,v8⟩
   ·obtain s|s:=h.byR74 7;exact FQ.f6 Kc 0 v1 ez kwz l s;obtain x|x:=ubV hb0 (by decide) (-3);exact j0 K4 11 ζ m o u0 u4 h.bi h.so h.cz ut uk ez kwz j n x;rcases h.uCases with y|⟨y,v6,y0,y1,v7⟩;rcases h.ucJ with ⟨u9,u5⟩|⟨u9,u5⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩;obtain u8|u8:=h.byT74 0;exact FQ.f2 Kb 0 y u9 u8;obtain v4|v4:=step53 k (-1);exact j0 K4 12 ζ m o u0 d v1 u4 h.so h.cz j s x y u8 v4;exact j0 K4 13 ζ m o u0 h.q.hi h.bi h.so h.cz l j n s y u8 v4;obtain u8|u8:=step53 k (-1);exact j0 K4 14 ζ m o u0 d v1 u4 h.so h.cz u1 j s x y u8;exact j0 K4 15 ζ m o u0 h.q.hi h.bi h.so h.cz u1 l j n s y u8;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact w0 K0 2 ζ m o u0 v5 h.bi h.so h.cz u1 ez l j n y u5 u7;exact j0 Kd 0 ζ m o u0 u4 h.bi h.cz uk ez l j n s y v6
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
    rcases h.neg hz with s|⟨s,y4⟩;exact j0 Kd 1 ζ m o u0 h.q.hi h.bi h.cz u1 l j n v0 v8 ve s;obtain x|x:=h.byR74 8;exact FQ.f5 Ke 0 l n ve y4 x;exact j0 Kd 2 ζ m o u0 d u4 h.bi h.cz u1 kz j n v8 s x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;exact w0 K0 3 ζ h.q.hL s t h.q.hi x h.bi h.so h.cz un ut uk cm hg l j;exact q0 K5 0 ζ h.q.hL s t h.q.hi x h.bi h.so h.cz un ut av cm hg m l j;rcases hf with j|j;exact w0 K0 4 ζ h.q.hL s t x h.b0 h.bi h.so h.cz ut uv cm hg l n j;exact q0 K5 1 ζ h.q.hL s t x h.bi h.so h.cz un ut uv av cm hg l n j;rcases hf with j|j;exact w0 K0 5 ζ s t x h.b0 h.bi h.so h.cz ut uv cm hg m l n j;obtain y|y:=step53 r 33;rcases h.vCases with o|⟨o,d,u1,u0,u2,u3⟩;exact q0 K5 2 ζ s h.q.ha h.bi h.cz ut av cm ie ef her hw m l n j o;exact FQ.f5 Ke 1 hg m j y d u0;exact q0 K5 3 ζ s t h.q.hi x h.bi h.so h.cz un ut av cm m l n j y;exact w0 K0 6 ζ h.q.hL s t h.q.hi x h.bi h.cz ut uv cm ef gr hw m l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f17 K8 0 ζ m l h.bi h.so h.cz un ut uv av hg ie hk hL hX wax0 wax1 j;exact q0 K5 4 ζ m l h.bi h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f17 K8 1 ζ m l h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K5 5 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact FQ.f17 K8 2 ζ m l h.bi h.so h.cz un ut uv av hg ie hk wax0 wax1 wax2 wax3 j;exact q0 K5 6 ζ m l h.bi h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,x,o,d,u0,s⟩
    ·exact w0 K0 7 ζ m h.bi h.so h.cz re ut uk ie hk hs g0x0 wax0 wax1 wax2 j
    ·have vr:=hv j
     obtain n|n:=h.byR74 0;exact FQ.f2 Kb 1 l vr n;exact w0 K0 8 ζ m h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 j s n
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact FQ.f17 K8 3 ζ l h.q.hv.2 h.b0 h.bi h.so h.cz un ut av cm hk hL hX lmu g0x0 y j;exact q0 K5 7 ζ l h.q.hv.2 h.bi h.so h.cz ut uv ue cm hk rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have s:=h.q.he.2
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pole.1
  have u2:=h.q.hc
  have u3:=h.q.hv.1
  have u9:=high.w2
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
   ·exact FQ.f8 Y2 0 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y2 1 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·exact q0 K5 8 ζ u2 d u3 n h.so h.cz ut av hg ie la hw m wax0 wax1 wax2
   ·exact q0 K5 9 ζ u2 x d s n h.b0 h.bi h.so h.cz ut av hg la m wax0 wax1
   ·exact q0 K5 10 ζ u2 s n h.b0 h.bi h.so h.cz ut av hg la m wax0 wax1 wax2 wax3
   ·obtain j|j:=h.byR74 11;rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;obtain u5|u5:=step53 r 22;exact q0 K5 11 ζ u2 x u3 n h.q.ha h.cz u0 hg ie la m wax0 wax1 wax2 l u5;rcases h.ueM high with ⟨o,v5⟩|o|⟨o,v5,y1,y4⟩|⟨o,v5,y1,y4⟩;obtain u7|u7:=h.byT74 0;exact FQ.f2 Kb 0 l o u7;obtain v6|v6:=ubS (ubj a) (by decide) 0;exact FQ.f17 K8 4 ζ u2 x s h.q.hi h.bi h.cz ay m g0x0 wax0 wax1 wax2 t l u5 u7 v6;exact FQ.f17 K8 5 ζ u2 x s u3 n h.so h.cz ya hg m wax0 wax1 wax2 j l u7 v6;exact q0 K5 12 ζ u2 x s h.q.hi h.bi h.cz u0 m g0x0 wax0 wax1 wax2 t l u5 o;exact q0 K5 13 ζ u2 x s u3 n h.so h.cz u0 hg m wax0 wax1 wax2 j l v5;exact FQ.f9 Kf 0 s u3 h.b0 h.so hg m wax0 j y1;exact FQ.f9 Kf 1 s u3 n h.b0 h.so hg m wax0 j v4;exact FQ.f6 Kc 1 s hg m wax0 j u4 v3;exact w0 K0 9 ζ u2 x h.q.hi h.bi h.so h.cz un ut uv ie g0x0 wax0 wax1 wax2 j
   ·exact w0 K0 10 ζ u2 d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;exact q0 K5 14 ζ u2 x d n h.bi h.cz ut av ie lm m u9 g0x0 wax0 wax1 j;exact q0 K5 15 ζ u2 x d s n h.bi h.cz u0 m u9 g0x0 wax0 wax1 j u1 v2
    ·exact w0 K0 11 ζ u2 x d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;rcases h.uCases with t|⟨t,u4,v1,v3,v9⟩;rcases hb2 g0x0 with l|⟨l,v0⟩|l;exact q0 K6 0 ζ x d n h.bi h.so h.cz u0 ie la m g0x0 g0x1 y j t l;exact q0 K6 1 ζ d n h.bi h.so h.cz u0 ie la m g0x0 g0x1 y j t l v0;exact q0 K6 2 ζ x d s n h.bi h.cz u0 lm m u9 g0x0 g0x1 y j t l;rcases hb2 g0x0 with l|⟨l,v0⟩|l;exact q0 K6 3 ζ x d s n h.bi h.so h.cz um m g0x0 g0x1 y j u4 v1 l;exact q0 K6 4 ζ d s n h.bi h.so h.cz um m g0x0 g0x1 y j u4 v1 l v0;exact q0 K6 5 ζ x d n h.bi h.cz um ie lm m g0x0 g0x1 y j u4 v1 l;rcases hb2 g0x0 with t|⟨t,u4⟩|t;exact q0 K6 6 ζ x d s n h.bi h.so h.cz u0 m g0x0 g0x1 y j u1 v2 t;exact q0 K6 7 ζ d s n h.bi h.so h.cz u0 m g0x0 g0x1 y j u1 v2 t u4;exact q0 K6 8 ζ x d s n h.bi h.cz u0 m u9 g0x0 g0x1 y j u1 v2 t
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,u1,u6⟩|j;exact q0 K6 9 ζ x d s n h.b0 h.bi h.so h.cz ut av la m g0x0 g0x1 y j;rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;rcases h.ubv high with ⟨u5,u8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8,y8⟩|⟨u5,u8,v7,v8,y8⟩;obtain o|o:=h.byT74 0;exact FQ.f2 Kb 0 l u5 o;obtain u7|u7:=h.byR74 31;exact FQ.f6 Kc 2 s u3 n h.q.ha lm g0x0 u7;exact w0 K0 12 ζ h.q.he.1 h.bi h.so h.cz ie g0x0 g0x1 y j u1 u6 t l o u7;obtain o|o:=h.byR74 31;exact FQ.f6 Kc 2 s u3 n h.q.ha lm g0x0 o;exact w0 K0 13 ζ h.q.he.1 h.bi h.so h.cz u0 ie g0x0 g0x1 y j u1 u6 t l o;obtain o|o:=step53 b 0;exact q0 K6 10 ζ h.q.hi h.cz u0 lm la m g0x0 g0x1 y j u1 u6 t l u8 o;exact FQ.f4 Yc 0 s h.bi t u8 o;exact q0 K6 11 ζ u3 n h.bi h.so h.cz u0 ie m g0x0 g0x1 y j u1 u6 l u8;exact q0 K6 11 ζ u3 n h.bi h.so h.cz u0 ie m g0x0 g0x1 y j u1 u6 l u8;exact q0 K6 12 ζ s n h.bi h.so h.cz um m g0x0 g0x1 y j u1 u6 t v0 v4;obtain l|l:=h.byR74 32;exact FQ.f7 Kg 0 s n m u9 g0x0 t u4 l;exact q0 K6 13 ζ h.q.hi h.bi h.cz u0 ie m g0x0 g0x1 y j u1 u6 t u4 y0 l;exact w0 K0 14 ζ x d s n h.b0 h.bi h.cz ut uv u9 high.w5 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q0 K6 14 ζ x d s n h.bi h.so h.cz ut av lm la m u9 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseP32x60x824
