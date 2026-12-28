import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → t0
private def qA2:Int:=623132920
private def qA4:Int:=13980826816
private def qB0:Int:=2207306919
private def qB1:Int:=7287424693
private def qB2:Int:=4747365606
private def qB4:Int:=1875515905
private def qB9:Int:=55144036734
private def qC0:Int:=21862274079
private def qC2:Int:=2499249947
private def qC4:Int:=623734042
private def qC8:Int:=1246265840
private def qC9:Int:=1247468084
private def qD0:Int:=5346388494
private def qD1:Int:=2019024548
private def qD4:Int:=623746042
private def qD7:Int:=1557936553
private def qD8:Int:=3115664600
private def qD9:Int:=6621920757
private def qE4:Int:=14242096818
private def qE6:Int:=6057073644
private def qF2:Int:=10692776988
private def qF3:Int:=41942480448
private def qF4:Int:=35132163131
private def qF8:Int:=5556563966
private def qF9:Int:=1009512274
private def qG1:Int:=26731942470
private def qG8:Int:=3115873106
private def qG9:Int:=9383633670
private def qH0:Int:=4673809659
private def qH1:Int:=3124832317
private def qH2:Int:=1871202126
private def qH3:Int:=3749800605
private def qH9:Int:=14997351051
private def qI0:Int:=27770407641
private def qI1:Int:=27062319708
private def qI2:Int:=84245152278
private def qI3:Int:=65061410482
private def qJ1:Int:=106927769880
private def qJ8:Int:=2499867070
private def qJ9:Int:=1869398760
private def qK0:Int:=3127877890
private def qK1:Int:=6255718779
private def qK7:Int:=12000
private def qK8:Int:=11113127932
private def qK9:Int:=12462658400
private def qL0:Int:=31158731060
private def qL6:Int:=623116919
private def qM2:Int:=1252361985
private def qM3:Int:=2115383502
private def qM4:Int:=1871238126
private def qM5:Int:=5626547715
private def qM6:Int:=4875787512
private def qM7:Int:=3760819612
private def qM8:Int:=7991660618
private def qM9:Int:=6246622102
private def qN0:Int:=6990413408
private def qN1:Int:=2373682803
private def qN6:Int:=165432110202
private def qN7:Int:=115611037442
private def qN8:Int:=155748683402
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofE6463x98
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xw,X39i,X48o],[1,1,1]⟩]
private theorem K1r:FQ.allOk 2 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[X1,X1y,X1ro,Xeo,X26r],[2,2,2,2,1]⟩,⟨[X1,X1y,X1ro,X1d2,X26r],[2,2,2,2,1]⟩,⟨[Xp4,X1jn,X1d2,Xsf,X26r],[2,2,2,-2,1]⟩,⟨[Xp4,X1jn,X1wl,Xsf,X26r],[2,2,2,-2,1]⟩,⟨[X1,X7,Xpq,X48p,X39j,Xi],[4,1,1,1,2,3]⟩]
private theorem K13:FQ.allOk 5 Cb=true:=by decide +kernel
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xw,X1nz,X2hy,Xo,Xrw,X1g5,X48q],[19,8,2,3,3,6,12]⟩,⟨[Xw,X15q,Xo,X19b,Xrw,X48r,X48s],[19,2,5,8,5,8,10]⟩,⟨[Xw,X7,X22,X1f,Xgp,X48t,X26s],[5,3,3,3,1,-4,6]⟩]
private theorem K1e:FQ.allOk 6 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[Xw,X7,X22,X1f,X4f,X48u,X48v,X48w],[2,7,3,1,1,1,2,3]⟩,⟨[X1,X1y,Xba,Xoe,X39k,X12n,X48x,X48y],[10,4,6,2,5,8,2,10]⟩,⟨[X1,X1y,Xba,Xoe,X39k,X12n,X16t,X48z],[10,4,6,2,5,8,10,2]⟩,⟨[Xw,X1nz,Xbq,X17n,X2h,X14e,X1kw,X490],[11,12,-10,2,5,5,10,18]⟩,⟨[Xw,X15q,Xo,X491,X19b,Xrw,X492,X16t],[9,2,5,5,8,5,2,10]⟩,⟨[Xw,X1nz,Xbq,X17n,X2h,X14e,X493,X1kw],[29,12,-10,2,5,5,18,10]⟩,⟨[X1,X1y,X2n0,Xrx,X15w,X1ag,X1ah,X2d4],[6,4,2,2,2,3,3,3]⟩,⟨[Xw,X7,X22,X39l,X1uq,X494,X39m,X1ee],[5,3,3,3,4,1,3,6]⟩,⟨[X1,Xgc,Xtc,Xz3,X11c,X11d,X21s,X21t],[3,3,4,3,1,3,2,8]⟩,⟨[X1,X1y,Xba,Xki,Xkj,X495,X496,X497],[3,2,1,1,3,2,3,3]⟩]
private theorem K6:FQ.allOk 7 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xw,X7,X22,X39n,X1uq,X498,X10v,X39o,X1ee],[10,12,6,6,8,2,9,9,12]⟩,⟨[Xw,Xiz,Xkf,X2h,X499,X19b,Xyu,X2a8],[7,2,6,3,3,4,3,6]⟩,⟨[X1,X1y,X1y9,Xtt,X39p,X29p,X49a,X39q,X49b],[3,2,3,1,1,6,8,6,3]⟩]
private theorem K1f:FQ.allOk 8 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xw,X7,X5,X1f,X1fv,Xwd,Xwe,X49c,X49d,X4b],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[X6p,Xsg,X2h,X49e,X217,X1ne,X49f,X49g,X49h,X49i],[1170,114,894,580,2796,314,29,1874,58,1460]⟩,⟨[Xw,X8g,Xo,X19b,X49j,X49k,X49l,X39r,X49m,X1kv],[23,20,21,40,1,1,20,40,2,30]⟩]
private theorem K1g:FQ.allOk 9 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xhw,Xx5,Xzb,X4b,X49n,X2d3,X181,X49o,X49p,X49q,X1yt],[1460,1170,114,894,580,2796,314,29,1874,58,1460]⟩]
private theorem K1s:FQ.allOk 10 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xcq,X0,Xc,X1,X4a,X6,Xe,Xk,X19,Xrs,Xi,X49r],[2,qC8,6255755780,2362361982,6255829782,1868405022,qC9,1247492084,qK7,qK7,5702904652,qB4]⟩,⟨[Xcq,X0,X5,X7,Xe,Xk,X19,X1r,Xrs,X8n,X25,X49s],[2,qC8,19320118468,4387350758,7503223864,7503247864,qK7,6255755780,qK7,12511437558,14536426334,qM2]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,X1e,Xk,X19,Xrs,X5l,X1rp],[1,qA2,2085239593,1319100862,108435786,1666372339,1042638297,qD4,6000,6000,qM3,416438804]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xrs,Xi,Xn0,Xvi,X1rp],[2,qC8,7503223864,qK8,qG8,1247492084,qK7,qK7,qF2,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X9y,Xlj,X25],[1,qA2,qM2,4650611294,941313394,qC2,qD4,6000,6000,qB4,2498632824,383249322]⟩,⟨[Xcq,X0,Xc,X6,Xk,X19,Xrs,Xi,Xn0,X9y,X2hz,X5l],[1,qA2,qM2,qD7,qD4,6000,6000,qD0,qJ8,qB4,qC2,qF8]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X16,Xlj,X2i0],[3,qJ9,qG9,4916772974,565174955,5238984614,qM4,18000,18000,qM5,2978368018,3367782488]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xrs,X16,Xi,X1rq,X1ai],[1,qA2,3751611932,3057314019,qD7,qD4,6000,6000,qC2,qD0,qJ8,qC4]⟩,⟨[Xcq,X0,Xc,X5,X7,Xe,Xk,X19,Xrs,X16,X186,X1fc],[1,qA2,1443986646,3884112650,749688733,2307625286,qD4,6000,6000,191624661,qM3,1683891244]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1j,X15x,Xel,Xlj],[1,qA2,qK0,qF8,qD7,6000,qC4,6000,qD0,qB4,qC2,2498632824]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1j,X15x,X65,X1rq],[1,qA2,qK0,qF8,qD7,6000,qC4,6000,qD0,qB4,qC2,qJ8]⟩,⟨[Xcq,X0,Xc,X1,X7,Xe,Xa,Xk,Xrs,X1j,X1rp,X49t],[2,qC8,6255755780,1102852113,1259509869,4375382975,qK7,qC9,qK7,-6808754912,qB4,3127914891]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,Xyh,Xvi,X1rp],[2,qC8,7503223864,qK8,qG8,11940269072,qK7,qF2,qK7,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X16,Xvi,X39s],[1,qA2,3751611932,557446949,qD7,5970134536,6000,qD0,6000,4999117017,qC4,1249933535]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xrs,X16,Xyh,Xi],[1,qA2,qK0,2433579977,934202511,qC4,qD4,6000,6000,qB4,1252398986,2851452326]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,Xyh,X1j,Xel,X1rp],[2,qC8,6255755780,qK8,qG8,qK7,qC9,qK7,6255829782,qF2,qC9,qB4]⟩]
private theorem Kb:FQ.allOk 11 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X1jp,X1ai,X1rp],[2,qC8,7503223864,qK8,qG8,11940269072,qK7,qF2,qK7,9998234034,qC9,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X19,Xr,Xrs,X16,X1ai,X39s],[1,qA2,3751611932,557446949,qD7,5970134536,6000,qD0,6000,4999117017,qC4,1249933535]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xrs,X16,X1jp,Xi],[1,qA2,qK0,2433579977,934202511,qC4,qD4,6000,6000,qB4,1252398986,2851452326]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,X1fc,X1kv,X1j,Xel],[1,qA2,qM2,qF8,qD7,6000,qC4,6000,qB4,2498632824,qD0,qC2]⟩,⟨[Xcq,X0,Xc,X1,X6,Xe,Xk,X19,Xr,Xrs,X16,X1kw],[1,qA2,qK0,2433579977,934202511,qC4,3475198368,6000,2851452326,6000,qB4,1252398986]⟩,⟨[Xcq,Xc,X1,X5,X7,Xe,Xk,X19,X1wm,Xrs,X39t,X49u],[1,2085239593,qM3,1319100862,108435786,1666372339,qD4,6000,qA2,623138920,416438804,1042638297]⟩,⟨[Xcq,X0,Xc,X6,X7x,Xi,Xt0,Xop,Xjq,Xzn,Xhq,Xqw],[10,6231329200,4176735524,15579365530,qK8,53463884940,15286570095,44452451728,3118730210,3118670210,qM6,5574469490]⟩,⟨[Xcq,X0,Xc,X1,X6,X7x,Xi,Xt0,Xop,Xjq,Xzn,Xi0],[2,qC8,qM7,qM6,qG8,qC9,qF2,619420263,4989860336,qD4,qC4,3760893614]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xop,X5h,Xak,Xvu,X1q1],[5,qD8,11260309819,23076252860,3118730210,qC2,qG1,9996969788,30000,15286570095,12499335350,619420263]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xop,X5h,Xi0,X1q1,X49v],[5,qD8,17374937857,7789682765,3118730210,qF8,qG1,22226225864,30000,12499335350,12848676339,15286570095]⟩,⟨[Xcq,X0,Xc,X6,Xk,X7x,Xi,Xt0,Xop,X5h,Xi0,Xak],[2,qC8,qM7,qM8,1247492084,qC9,qF2,619420263,4989860336,qK7,3760893614,qM6]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X7x,Xi,Xt0,Xop,X5h,X39u],[2,qC8,qM7,qM6,qG8,1247492084,qC9,qF2,619420263,4989860336,qK7,3760893614]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,X7x,Xi,Xt0,Xop,X39u],[2,qC8,qM7,qM6,qG8,qK7,qC9,qC9,qF2,619420263,4989860336,3760893614]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xrs,Xi,Xhq,Xi0,X39v],[1,qA2,qM2,qF8,qD7,6000,qC4,6000,qD0,qB4,qJ8,qC2]⟩,⟨[Xcq,X0,X6,Xa,Xk,X7x,Xi,Xop,Xso,X1aw,Xvu,X1q1],[10,6231329200,15579365530,60000,6237340420,4998499894,38177314845,19993939576,15286570095,23339090647,24998670700,24577931173]⟩,⟨[Xcq,X0,Xc,X6,Xa,Xk,X7x,Xi,Xt0,Xop,Xak,X1q2],[5,qD8,3760708609,10576917510,30000,3118670210,4999117017,qG1,6249667675,19996438068,2787234745,1880446807]⟩]
private theorem K0:FQ.allOk 11 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xcq,X0,Xa,Xk,X7x,Xi,Xt0,Xop,Xso,X1aw,X2m,Xqw],[11,6854462120,66000,6861074462,15087745777,57399885022,23973489734,60350917108,1410388412,8226671315,17137302083,20448441698]⟩,⟨[Xcq,X0,X1,Xa,Xk,X7x,Xi,Xt0,Xop,Xso,X2m,Xi0],[6,3738797520,16453342630,36000,3742404252,3742404252,28317511352,1858260789,14969581008,qM7,9347619318,11282680842]⟩,⟨[Xcq,X1,X6,Xe,Xk,X19,Xi,X1f0,Xs0,X49w,X1wn,X49x],[6,25854353286,5605104063,3742515255,3742476252,36000,17108269944,-2492567680,qC8,18767156337,18767267340,3757085955]⟩,⟨[Xcq,Xc,X5,Xe,Xk,X19,X7x,X1f0,Xs0,X39j,X5l,X39w],[15,41270287986,13280365770,23369048295,9356190630,90000,2823940182,5064341528,qD8,9240090540,22490661990,16836977847]⟩,⟨[Xcq,X1,X6,Xk,X19,X7x,Xi,X1f0,Xs0,X2i1,X49y,X49z],[15,45859710285,23369048295,9356190630,90000,7497749841,80195827410,23759580164,qD8,37498006050,33780929457,31922668668]⟩,⟨[Xcq,Xc,X1,X6,Xk,X19,Xi,X1f0,Xs0,X2i1,X4a0,X4a1],[3,qG9,16669691898,qH0,qM4,18000,16039165482,-1246283840,qA2,7499601210,qM5,7497749841]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xk,X19,X7x,Xi,X1f0,Xs0,X4a2],[12,26281439250,8547624177,3696036216,14999202420,7484952504,72000,qM5,4159852248,17521055500,2492531680,13140941631]⟩]
private theorem Kr:FQ.allOk 11 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xcq,Xc,X3,X7,Xk,X19,X1wm,Xrs,X1ff,Xhx,Xi,X5l,X4a3],[1,1877944355,625582370,941930517,qD4,6000,qA2,4374170730,1249933535,-1875515905,346654354,2114766379,qH1]⟩,⟨[Xcq,X0,Xc,Xk,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xnn,Xqw,X2m],[1,qA2,1380111759,qD4,2371500173,7114500519,qD0,2307625286,4742994346,6000,qC4,qM3,qD7]⟩,⟨[Xcq,X0,Xc,X6,Xk,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xnn,Xak],[1,qA2,2085239593,qM3,qD4,1666372339,4999117017,qD0,1249933535,3332738678,6000,qC4,557446949]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,Xr6,Xhx,Xi,Xop,X5h,Xnn,Xi0],[3,qJ9,8755585849,9171942057,qH0,qM4,qC2,7497749841,16039165482,4998481894,18000,qH2,7499601210]⟩,⟨[Xcq,X0,X1,X3,X6,Xa,Xk,Xr6,Xhx,Xi,Xt0,Xop,X1yc],[9,5608196280,3127442056,1889580485,14021428977,54000,5613606378,9365366314,35599285805,38724729098,11249401815,33737052354,9392767348]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xr6,Xhx,Xi,Xop,X29q,Xi0],[1,qA2,2398750248,3369181040,qD7,6000,qC4,729127642,qC2,qD0,2081983326,311867021,qJ8]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,Xhx,Xi,Xt0,Xop,X34,X2me,X1yc],[9,5608196280,12492808370,14021428977,54000,5613606378,16868553177,29359362784,11249401815,33737052354,9365366314,11254946799,28123499976]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xk,X19,Xr6,X1ff,Xhx,Xi,X39x,X5r],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,qH1,1878598479,7495898472,2079926124,-1246365844,-3738797520]⟩,⟨[Xcq,Xc,X1,X5,X7,Xe,Xk,X19,X1ff,Xhx,X1f0,Xs0,X4a4],[15,37534423677,12963263184,32298172494,14138196354,18739755303,9356190630,90000,9383744673,-9383744673,-24998908546,qD8,9374496951]⟩,⟨[Xcq,Xc,X6,Xk,X19,Xr6,Xhx,Xi,X1f0,Xs0,X39q,X2i1,X4a5],[3,14870213887,qH0,qM4,18000,qF8,16669691898,16039165482,9866844092,qA2,9171942057,7499601210,11043144183]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xk,X19,X1wm,Xr6,X1ff,Xhx,Xi,Xoj],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,2492431676,qH1,1878598479,7495898472,2079926124,1246365844]⟩,⟨[Xcq,Xc,X1,X7,Xe,Xa,Xk,X1wm,Xrs,Xhx,X1j,X1no,X39t],[5,15639389450,7449002619,1584817227,9374499992,30000,3118670210,qD8,9371524382,-3127914891,-10766057498,-3127914891,qH1]⟩,⟨[Xcq,X0,Xc,X1,X6,Xa,Xk,Xhx,Xu,X1j,X1no,Xt0,Xop],[3,qJ9,qG9,7295191906,qH0,18000,qH2,5622851059,9374499992,-21458834486,5622851059,qH3,11245684118]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,Xhx,Xu,X1j,X1no,X39x,X5r],[3,qG9,6045258371,924009054,qH3,18000,qH2,qL6,qH1,-11459366206,qL6,-623182922,-1869398760]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,Xhx,Xu,X1j,X1no,X1f0,Xs0],[3,qG9,6045258371,924009054,qH3,18000,qH2,qL6,qH1,-11459366206,qL6,-50002,qA2]⟩,⟨[Xcq,Xc,X1,X6,Xe,Xa,Xk,X1wm,Xhx,Xu,X1j,X1no,Xoj],[3,qG9,6045258371,924009054,qH3,18000,qH2,1246215838,qL6,qH1,-11459366206,qL6,623182922]⟩]
private theorem K3:FQ.allOk 12 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xcq,X0,X1,X6,X10x,Xr6,Xhx,Xi,Xt0,Xop,Xjq,Xzn,Xhq,X160],[5,qD8,9042953524,7789682765,qK1,qM9,24995585085,qG1,6249667675,25004651762,1559365105,1559335105,9392767348,qK1]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,Xr6,Xhx,Xi,Xop,X39y,Xnn,X4a6,Xi0],[3,qJ9,8755585849,9172090557,qH0,1871247126,2499272447,7497839841,16039165482,4998571894,4500,1871247126,4500,7499781210]⟩,⟨[Xcq,X0,X1,X6,Xk,X10x,Xr6,Xhx,Xi,Xt0,Xop,X5h,Xhq,X160],[5,qD8,9042953524,7789682765,3118730210,qK1,qM9,24995585085,qG1,6249667675,25004651762,30000,9392767348,qK1]⟩,⟨[Xcq,X0,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X5h,Xhq,X1yd,Xqw,X2m],[20,qK9,12474920840,5170883794,-5170883794,28458002076,qJ1,43567063823,103490120716,120000,5641553648,5170883794,37136786246,qL0]⟩,⟨[Xcq,X0,Xc,X6,Xk,Xhx,X7x,Xi,Xop,X39y,X4a7,Xak,Xvu,X1q1],[5,qD8,11260279819,23076500360,3118745210,37500,2499272447,qG1,9997134788,7500,7500,15286817595,12499635350,619472763]⟩,⟨[Xcq,X0,Xc,X1,X6,Xk,X1d6,Xrs,Xhx,Xi,X5h,X1yd,Xi0,X39v],[1,qA2,qK0,qF8,qD7,qD4,qB4,3751037810,-1875515905,qD0,6000,qB4,qJ8,4374765852]⟩,⟨[Xcq,X0,X1,X6,Xk,X10x,Xhx,X7x,Xi,Xop,X5h,Xi0,X1q2,X39z],[7,4361930440,32661507952,10905555871,4366222294,11260309819,11260309819,1246887962,37424719458,27508129486,42000,17499069490,19401369306,11260309819]⟩,⟨[Xcq,X0,Xc,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X5h,X26t,X26u,X2m],[20,qK9,5641553648,12474920840,qM8,-7991660618,28458002076,qJ1,42156675411,97848567068,120000,qM8,34316009422,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xhx,Xi,Xt0,Xop,X34,X1q2,X39z],[3,qJ9,29162936102,qH0,18000,qH2,qH9,qH9,22285787584,qH3,29994684102,qM9,28123499976,qH9]⟩,⟨[Xcq,X0,Xa,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X1q2,X26t,X26u,X2m],[20,qK9,120000,12474680840,5170883794,-5170883794,28458002076,qJ1,43567063823,103490120716,5641553648,5170883794,37136786246,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xhx,Xi,Xt0,Xop,X34,Xhq,X160],[3,qJ9,29162936102,qH0,18000,qH2,qH9,qH9,22285787584,qH3,29994684102,qM9,28123499976,qH9]⟩,⟨[Xcq,X0,Xc,Xa,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X26t,X26u,X2m],[20,qK9,5641553648,120000,12474680840,qM8,-7991660618,28458002076,qJ1,42156675411,97848567068,qM8,34316009422,qL0]⟩,⟨[Xcq,X0,X1,X6,Xa,Xk,X10x,Xr6,Xhx,Xi,Xt0,Xop,X160,Xhq],[5,qD8,9042953524,7789682765,30000,3118670210,qK1,qM9,24995585085,qG1,6249667675,25004651762,qK1,9392767348]⟩,⟨[Xcq,X0,Xa,Xk,Xh,Xhx,X7x,Xi,Xt0,Xop,X4a8,X1aw,X4a9,X2m],[35,21809652200,210000,21830691470,113520537002,12339405235,62140510636,73603060288,93105294665,273240643014,2467881047,15631008696,2467881047,54527779355]⟩,⟨[Xcq,Xc,X6,Xe,Xk,X19,X1d6,Xhx,Xi,X1f0,Xs0,X4aa,X5l,X4ab],[3,qG9,924009054,qH3,qM4,18000,qM5,-5626547715,1039963062,-12499379270,qA2,qM5,9170090688,9374496951]⟩]
private theorem K2:FQ.allOk 13 Cl=true:=by decide +kernel
@[reducible] private noncomputable def Cm:List FQ.C:=[⟨[Xcq,X0,Xc,Xk,X1d6,Xhx,X7x,Xi,Xt0,Xop,X29r,X26t,X26u,X4ac,X2m],[20,qK9,5640827648,12474980840,7991654618,-7991504618,28458290076,qJ1,42157173411,97850031068,30000,7991654618,34315805422,30000,qL0]⟩]
private theorem K1t:FQ.allOk 14 Cm=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgd:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with j|j|j;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,j];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,j];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.he.2
  have x:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.pay.pole.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain o|o:=step53 k 2;rcases h.vCases with t|⟨t,u7,u2,u4,u8,u9⟩;obtain n|n:=step53 k 0;obtain l|l:=step53 i 0;obtain j|j:=ubV hb0 (by decide) (-1);exact l0 Kb 0 ζ m s x h.q.hK h.bi h.so un ut hg t j;exact l0 Kb 1 ζ m d h.b0 h.so un ut ue hg n l j;obtain j|j:=ubV hb0 (by decide) 0;exact l0 Kb 2 ζ m s d h.b0 h.so re un ut hg l j;exact FQ.f5 K13 0 d u3 hw n j;obtain l|l:=h.byR74 0;obtain j|j:=ubV hb0 (by decide) 0;exact l0 Kb 3 ζ m s x h.bi un ut hg t n l j;exact FQ.f5 K13 1 d u3 hw o j;obtain j|j:=step53 k 1;obtain y|y:=step53 w 3;obtain u0|u0:=step53 i 0;exact l0 Kb 4 ζ m s d h.b0 h.so un ut hg l j u0;exact l0 Kb 5 ζ m s h.bi un ut hg t n l y u0;exact l0 Kb 6 ζ m s d h.b0 h.so un ut hg hw j y;obtain y|y:=h.byR74 1;exact l0 Kb 7 ζ m s x h.bi un ut hg hw t j y;exact l0 Kb 8 ζ m s d h.b0 h.so un ut hg hw o y;obtain n|n:=ubV hb0 (by decide) 0;obtain l|l:=step53 w (-1);obtain j|j:=step53 k 1;exact l0 Kb 9 ζ m s x h.bi u1 un hg t u2 u4 j;exact l0 Kb 10 ζ m s x h.bi u1 un hg t u2 l j;exact l0 Kb 11 ζ m s x h.b0 h.so u1 un hg t n l;exact FQ.f5 K13 2 u3 hw o t n;obtain t|t:=h.byR74 0;obtain n|n:=ubV hb0 (by decide) 0;exact l0 Kb 12 ζ m s x h.bi un ut uv hg o t n;exact l0 Kb 13 ζ m s x h.bi un ut uv hg hw t n;obtain n|n:=step53 k 3;rcases h.vCases with l|⟨l,v0,v1,u5,v2,v3⟩;exact l0 Kb 14 ζ m s x h.bi h.so un ut hg hw o l;obtain j|j:=ubV hb0 (by decide) 0;exact l0 Kb 15 ζ m s x h.bi u1 un hg o l u5 j;exact FQ.f5 K13 3 u3 hw n l j;obtain l|l:=h.byR74 1;obtain j|j:=ubV hb0 (by decide) 0;exact l0 K0 0 ζ m s x h.bi un ut uv hg n l j;exact l0 K0 1 ζ m s x h.bi un ut uv hg hw l j;obtain j|j:=step53 k 4;rcases h.vCases with y|⟨y,v4,v5,u6,v6,v7⟩;exact l0 K0 2 ζ m s x h.bi h.so un ut hg hw n y;exact l0 K0 3 ζ m s x h.bi u1 un hg l j y u6;exact l0 K0 4 ζ m s x h.bi h.so un ut uv hg hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have y:=h.q.hc
  have o:=high.eq
  have u0:=high.w5
  have u3:=h.q.hi
  have u5:=h.pay.pole.1
  have u9:=h.q.hv.1
  have v2:=h.q.hp
  have v3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.vCases with l|⟨l,v6,y3,y4,y5,y6⟩
  ·obtain n|n:=ubV hb0 (by decide) 2
   ·obtain j|j:=ubS v2 (by decide) 409;obtain u8|u8:=step53 i 0;exact t0 K1g 0 m u9 h.q.ha h.b0 hg la o n j u8;obtain s|s:=step53 w 1229;exact p0 K3 0 ζ m h.q.ha h.b0 un ut cm hg la o l u8 s;exact f0 K6 0 m u9 v3 h.b0 h.so n j s;exact l0 K0 5 ζ m u3 u9 h.b0 h.so un ut cm hg n j
   ·rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩
    ·rcases h.ubv high.toHigh53 with ⟨u8,u7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7,y2⟩|⟨u8,u7,v4,v7,y2⟩
     ·obtain s|s:=h.byT74 0;obtain x|x:=ubS v2 (by decide) 341;exact r0 K1f 0 m u9 v3 av hg lm u8 s x;obtain d|d:=ubS (ubj a) (by decide) 1;exact j0 K2 0 ζ y u3 h.bi ay lm o l n j u8 s x d;obtain u4|u4:=step53 k 853;exact l0 K0 6 ζ y m h.bi u0 l n j u8 s x u4;exact l0 K0 7 ζ y m u3 h.bi u0 l n j u8 s u4;rcases h.cash67 with x|⟨x,y0⟩;exact FQ.f1 Y8 0 u8 x;obtain d|d:=ubS v2 (by decide) 341;obtain u4|u4:=step53 p 6802;obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 b 0;exact p0 K3 1 ζ y m un lm o l n j s d u2 u1;exact p0 K3 2 ζ y m h.bi un lm o l n j s d u1;exact j0 K2 1 ζ y m u3 h.bi un lm o l j y0 d u4 u2;obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 b 0;exact p0 K3 1 ζ y m un lm o l n j s d u2 u1;exact p0 K3 2 ζ y m h.bi un lm o l n j s d u1;exact p0 K3 3 ζ y m u3 h.bi un lm o l j s d u2;obtain u4|u4:=ubS (ubj a) (by decide) 1;exact j0 K2 2 ζ y u3 h.bi un ay lm o l n j s d u4;obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 p 6784;obtain t|t:=step53 b 0;exact j0 K2 3 ζ y un ya o u0 l n j s d u4 u2 t;obtain u6|u6:=step53 k 852;exact f0 K6 1 u9 v3 ie u0 n j d u6;obtain v1|v1:=ubS v2 (by decide) 342;exact j0 K2 4 ζ y m h.bi un o u0 l j y0 u1 t u6 v1;exact f0 K6 2 u9 v3 ie u0 n j u2 v1;obtain t|t:=step53 b 0;exact j0 K2 3 ζ y un ya o u0 l n j s d u4 u2 t;obtain u6|u6:=step53 k 852;exact f0 K6 1 u9 v3 ie u0 n j d u6;obtain v1|v1:=ubS v2 (by decide) 342;exact l0 K0 8 ζ y m h.bi un u0 l j s t u6 v1;exact f0 K6 2 u9 v3 ie u0 n j u2 v1;obtain u1|u1:=ubS v2 (by decide) 342;obtain t|t:=step53 w 1367;exact j0 K2 5 ζ y m u3 h.bi un ya hg o l s u4 u2 t;exact l0 K0 9 ζ y m h.bi un u0 l j s u2 u1 t;obtain t|t:=ubS (ubj a) (by decide) 3;exact j0 K2 6 ζ y u3 h.bi un ay o u0 l j s u2 u1 t;obtain u6|u6:=step53 k 854;obtain v1|v1:=step53 p 6790;obtain v5|v5:=step53 b 0;exact q0 K1t 0 ζ y m un ya o u0 l n j y0 t u6 v1 v5;exact l0 K0 10 ζ y m h.bi un u0 l n j s u2 v5;obtain v5|v5:=step53 b 0;exact j0 K2 7 ζ y m un ya o u0 l n j s t u6 v5;exact l0 K0 10 ζ y m h.bi un u0 l n j s u2 v5;exact l0 K0 11 ζ y m u3 h.bi un u0 l n j s u6
     ·exact p0 K3 4 ζ y u3 h.q.ha h.bi u5 un lm o l n j v4
     ·rcases h.ueM high.toHigh53 with ⟨s,v8⟩|s|⟨s,v8,y1,v9⟩|⟨s,v8,y1,v9⟩;exact FQ.f1 Y8 1 u8 s;obtain x|x:=step53 k 853;exact r0 K1f 1 m lm o l n j u7 x;exact p0 K3 5 ζ y m u3 h.bi u5 un lm o l j s x;exact p0 K3 6 ζ y u3 h.bi u5 un o l n j u7 v8 y1;obtain x|x:=ubS v2 (by decide) 341;exact g0 K1e 0 m hg lm l u7 v8 x;obtain d|d:=step53 p 3352;obtain u4|u4:=ubS (ubj a) (by decide) 1;exact FQ.f10 K1s 0 ay o u0 l n j u7 v9 x d u4;obtain u2|u2:=step53 a 4;exact t0 K1g 1 o u0 l n j u7 v9 x d u2;obtain u1|u1:=step53 r 685;exact f0 K6 3 m hg o u0 l u7 u2 u1;obtain t|t:=ubS v2 (by decide) 342;exact FQ.f2 K1r 0 m u1 t;obtain u6|u6:=ubS (ubj a) (by decide) 3;exact j0 K2 8 ζ y u3 h.bi u5 un ay o l n j u7 t u6;obtain v1|v1:=step53 k 854;obtain v5|v5:=step53 b 0;exact j0 K2 9 ζ y u5 un ya o u0 l n j t u6 v1 v5;exact FQ.f4 Yc 0 m h.bi l u7 v5;exact l0 K0 12 ζ y m u3 h.bi u5 un u0 l n j v1;obtain u4|u4:=ubS (ubj a) (by decide) 1;exact j0 K2 10 ζ y u3 h.bi u5 un ay o l n j u7 x u4;obtain u2|u2:=step53 k 853;exact f0 K6 4 m u0 l n j u7 x u2;obtain u1|u1:=ubS v2 (by decide) 342;obtain t|t:=step53 p 3356;obtain u6|u6:=step53 a 4;exact t0 K1g 2 m o l j u7 v9 x u2 t u6;exact f0 K6 5 m hg o u0 l u7 u1 u6;obtain u6|u6:=step53 w 1367;exact l0 K0 13 ζ y m u3 h.bi u5 un hg l x u2 u6;exact g0 K1e 1 m u0 l j u7 u1 u6;obtain t|t:=ubS (ubj a) (by decide) 3;exact j0 K2 8 ζ y u3 h.bi u5 un ay o l n j u7 u1 t;obtain u6|u6:=step53 k 854;obtain v1|v1:=step53 b 0;exact j0 K2 11 ζ y m u5 un ya o u0 l n j t u6 v1;exact FQ.f4 Yc 0 m h.bi l u7 v1;exact l0 K0 12 ζ y m u3 h.bi u5 un u0 l n j u6
     ·obtain s|s:=ubS (ubj a) (by decide) 1;obtain x|x:=ubS v2 (by decide) 341;exact f0 K6 6 u9 v3 hg ie lm o u7 x;exact j0 K2 12 ζ y u3 h.bi u5 un ay lm o l n j s x;obtain x|x:=ubS v2 (by decide) 341;exact f0 K6 7 m u9 v3 ya hg lm s x;obtain d|d:=step53 r 684;exact f0 K6 8 u9 ya hg ie lm s x d;obtain u4|u4:=step53 k 852;exact f0 K6 1 u9 v3 ie u0 n j x u4;obtain u2|u2:=step53 p 6777;obtain u1|u1:=step53 b 0;exact j0 K2 13 ζ y u5 un ie o u0 l n j v7 d u2 u1;obtain t|t:=ubS v2 (by decide) 342;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t;obtain u1|u1:=step53 b 0;obtain t|t:=step53 k 853;exact l0 Kr 0 ζ y u5 un u0 l n j v4 d u1 t;exact l0 Kr 1 ζ y u3 u5 un u0 l n j v4 u1 t;obtain t|t:=ubS v2 (by decide) 342;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t
     ·obtain s|s:=ubS (ubj a) (by decide) 1;obtain x|x:=ubS v2 (by decide) 341;exact f0 K6 6 u9 v3 hg ie lm o u7 x;exact j0 K2 12 ζ y u3 h.bi u5 un ay lm o l n j s x;obtain x|x:=ubS v2 (by decide) 341;exact f0 K6 7 m u9 v3 ya hg lm s x;obtain d|d:=step53 r 684;exact f0 K6 8 u9 ya hg ie lm s x d;obtain u4|u4:=step53 k 852;exact f0 K6 1 u9 v3 ie u0 n j x u4;obtain u2|u2:=step53 p 6777;obtain u1|u1:=step53 b 0;exact j0 K2 13 ζ y u5 un ie o u0 l n j v7 d u2 u1;obtain t|t:=ubS v2 (by decide) 342;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t;obtain u1|u1:=step53 b 0;obtain t|t:=step53 k 853;exact l0 Kr 0 ζ y u5 un u0 l n j v4 d u1 t;exact l0 Kr 1 ζ y u3 u5 un u0 l n j v4 u1 t;obtain t|t:=ubS v2 (by decide) 342;exact l0 K0 14 ζ y h.bi u5 un u0 l j v4 d u4 t;exact l0 K0 15 ζ y m h.bi u5 un u0 l n j u1 t
    ·exact p0 K3 7 ζ m u3 h.b0 h.so un ut lm la o l j v0
    ·obtain u8|u8:=step53 w 4096;obtain s|s:=ubS v2 (by decide) 1023;exact g0 K1e 2 m u9 v3 h.q.ha lm j s;obtain x|x:=ubV hb0 (by decide) 7;exact p0 K3 8 ζ m u3 u9 h.b0 h.so un ut la o j v0 x;exact l0 Kr 2 ζ u3 h.bi h.so un ut l j v0 u8 s x;obtain s|s:=step53 k 2048;obtain x|x:=ubS (ubj a) (by decide) 0;exact r0 K1f 2 u9 v3 ay ie lm o j u8 x;obtain d|d:=step53 i 0;exact FQ.f5 K13 4 u9 h.b0 h.so u8 s d;obtain u4|u4:=step53 w 4097;exact j0 K2 14 ζ m h.bi h.so un ut ya o l j v0 x d u4;obtain u2|u2:=step53 r 2049;exact f0 K6 9 u9 v3 ie lm o j u4 u2;exact l0 Kr 3 ζ m u9 h.so un ut u0 j v0 s d u2;obtain x|x:=step53 r 2050;obtain d|d:=ubS v2 (by decide) 1024;exact p0 K3 9 ζ m h.bi un ut lm o l j v0 u8 s d;exact l0 Kr 4 ζ u3 h.bi un ut u0 l j v0 s x d;obtain d|d:=step53 w 4098;exact l0 Kr 5 ζ m u3 h.bi un ut l j v0 s x d;exact l0 Kr 6 ζ m u3 h.bi h.so un ut u0 l j v0 d
    ·exact p0 K3 10 ζ m u3 h.b0 h.so un ut cm lm la o l v0
  ·obtain n|n:=ubV hb0 (by decide) 2;exact p0 K3 11 ζ m u3 h.b0 h.so u5 un cm hg o l v6 n;rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩;exact p0 K3 12 ζ y m u3 h.bi u5 un o high.w2 l v6 n j;exact p0 K3 13 ζ m u3 h.bi h.so u5 un o high.w2 l v6 j v0;exact p0 K3 14 ζ m u3 h.bi h.so u5 un o high.w2 l v6 j v0;exact p0 K3 15 ζ m u3 h.bi h.so u5 un cm o high.w2 l v6 v0
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x98

section ProofsLocalPay72PriceProofE6463x494tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cn:List FQ.C:=[⟨[X5l,X2m,Xl6],[1,1,1]⟩,⟨[X3d,X2m,Xof],[1,2,1]⟩,⟨[Xhw,X3d,Xl6],[1,1,1]⟩]
private theorem K1h:FQ.allOk 2 Cn=true:=by decide +kernel
@[reducible] private noncomputable def Co:List FQ.C:=[⟨[X1,Xnj,X107,X115,X132,X11a],[2,2,-1,1,1,4]⟩,⟨[X6p,X11i,X2i2,X3a0,X3a1,X3a2],[2,4,1,2,2,4]⟩]
private theorem K1n:FQ.allOk 5 Co=true:=by decide +kernel
@[reducible] private noncomputable def Cp:List FQ.C:=[⟨[Xw,X7,X22,Xhp,Xrg,Xl9,Xz2],[5,3,3,4,1,3,6]⟩,⟨[Xw,X7,X22,X1f,Xs4,Xqu,X11b],[5,3,3,3,4,1,6]⟩,⟨[X6p,X3a3,X132,X11i,X151,X4ad],[1,1,1,2,2,1]⟩,⟨[Xw,X7,X1jt,X26k,X4ae,Xz2,X4af],[4,2,4,-2,2,4,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X3a4,X2i3],[5,3,3,3,1,-4,6]⟩,⟨[Xw,Xnj,X2hy,Xrw,Xo,X1g5,X4ag],[19,8,2,3,3,6,12]⟩,⟨[Xw,X15q,Xrw,Xo,Xvm,X4ah,X4ai],[19,2,5,5,8,8,10]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Ks:FQ.allOk 6 Cp=true:=by decide +kernel
@[reducible] private noncomputable def Cq:List FQ.C:=[⟨[Xw,Xiz,Xkf,Xyu,X2h,X26v,Xvm,Xlj],[7,2,12,3,3,12,16,6]⟩,⟨[X1,X1y,X4aj,X4ak,X1mg,X4al,X4am,X4an],[4,6,2,2,8,2,10,5]⟩]
private theorem K1o:FQ.allOk 7 Cq=true:=by decide +kernel
@[reducible] private noncomputable def Cr:List FQ.C:=[⟨[X6p,Xsg,X1ne,X2h,X11i,X4ao,X26w,Xo,X3a5],[-6,12,8,8,36,27,54,44,6]⟩,⟨[X1,Xi3,Xqv,Xwz,Xx0,X26x,X1mh],[3,1,3,1,2,2,1]⟩]
private theorem K1i:FQ.allOk 8 Cr=true:=by decide +kernel
@[reducible] private noncomputable def Cs:List FQ.C:=[⟨[Xw,X7,X22,Xe6,Xj7,Xka,Xkt,Xu0,X4ap,X16o],[20,42,42,25,15,1,50,5,20,2]⟩,⟨[Xw,X7,X5,X1f,X2i4,X9g,Xmf,X2i5,X4aq,X2i6],[4,1,2,1,1,4,-2,2,1,1]⟩,⟨[Xw,X7,X22,X1f,X4f,X9g,Xmf,X3a6,X4ar,X2i6],[4,8,2,2,2,4,-2,2,2,1]⟩,⟨[Xw,X7,X5,X4as,X4at,X4au,X26v,X4av,X4aw,X2i6],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[X1,Xi3,Xn6,X1eh,X4b,Xkt,X4ax,X4ay,X3a7,X4az],[8,6,6,4,4,12,3,6,6,12]⟩]
private theorem K14:FQ.allOk 9 Cs=true:=by decide +kernel
@[reducible] private noncomputable def Ct:List FQ.C:=[⟨[X13q,X3,X5,X6,Xe,X4,X6z,X20,Xl,Xm,Xi8,X2e,X2d,Xdn],[1,qN0,40979183389,18381346378,9190671989,qF9,2373681503,qN1,18381343578,11730733676,1300,9360570742,16394909390,11647543584]⟩,⟨[X13q,X3,X5,X6,Xe,X4,Xk,X1z,Xl,Xm,Xf,X2e,X52],[1,qN0,38605501886,18381346378,9190671989,qF9,25668769071,qN1,18381343578,11730731076,2600,9360570742,4747365806]⟩,⟨[X13q,X3,X9,X5,Xg,Xe,X4,X8,X2,X20,Xl,X2e,Xp7,Xjp],[2,qA4,50063912960,250864220404,69718886120,qB9,qD1,qB0,qB1,qB2,110288067468,-27536277284,qB2,115035438674]⟩,⟨[X13q,X3,X1,X6,X4,X8,X1e,Xk,X1z,Xm,X2e,Xeo,Xj9],[1,qN0,3000,27572018367,qF9,4747365806,10112078754,32712572307,qN1,19999998500,18551245331,27572018167,27572018567]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xp7,Xj8,X1en],[2,qA4,10336240762,qB9,qD1,qB0,qB1,25031956880,30112074254,30112080254,-43073503352,25031956880,55144031934,20284591274]⟩,⟨[X13q,X3,X5,Xd,X6,Xe,X4,X8,X2,X20,X2e,Xp7,X2h,X9y],[6,qF3,62380029168,100793325056,115035438674,50396671528,qE6,qD9,qC0,qE4,32426606822,qE4,86551243838,94121219686]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,Xl,Xf,X2e,Xj8,Xgu,X32],[2,qA4,85432111402,qB9,qD1,qB0,qB1,55144031134,55144037134,-18041546472,5080118174,qB2,50063913760]⟩,⟨[X13q,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,X8n],[2,qA4,100672481524,25031956480,30112080254,qD1,qB0,qB1,qB2,60224154508,86869538476,84626493674,44686929640,39939569234]⟩,⟨[X13q,X3,Xc,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xn0],[6,qF3,20672481524,qN6,qE6,qD9,qC0,qE4,79999982000,80000000000,90272374666,73206999498,43724548158,71190014584]⟩,⟨[X13q,X3,X5,X6,X4,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xn0],[2,qA4,10336240762,qB9,qD1,qB0,qB1,qB2,30112074254,30112080254,26645377968,24402333166,14574849386,20284591274]⟩,⟨[X13q,X3,X6,Xe,X8,X2,X20,Xl,Xf,X2e,Xe8,Xmv,Xwh,Xn0],[6,qF3,146997251155,18434859047,qD9,qC0,qE4,164799013016,730766398,248547203755,231218190472,1588670765,3028536822,155725407485]⟩,⟨[X13q,X3,X5,X6,Xe,X4,X8,X2,X20,Xl,X2e,Xe8,Xmv,Xvk],[402,2810146190016,12327134077992,6908583006478,4175368377056,246065657212,443668690719,1464772363293,954220486806,11705659363768,17181200249038,15651979874518,5507330334282,79879138468]⟩,⟨[X13q,X3,X5,Xd,X6,X8j,X17,X2,X20,X1cp,Xl,Xi8,X16,X2i7],[54,377482324032,2126058915316,2698715043961,1488888991818,38708462361,196909435074,129916150044,128178871362,5268400145,1587343709355,166887333723,1935719892204,503762729716]⟩,⟨[X13q,X3,Xc,X5,X6,Xe,X4,X8,X2,X1z,Xl,X2i,X2i8],[6,qF3,15600,161248614460,110288073068,55144037134,qE6,qD9,qC0,qE4,180672447924,70384391656,63273913254]⟩]
private theorem K4:FQ.allOk 13 Ct=true:=by decide +kernel
@[reducible] private noncomputable def Cu:List FQ.C:=[⟨[Xk2,X3,X5,X6,Xe,X4,X8,X1e,X2,X1w,X1z,Xe2,Xh,X1mi],[2,qA4,20576137976,40000003120,15144033614,qD1,7063275065,20224151788,2431456547,9711936292,qB2,400,39999997520,10979228524]⟩,⟨[Xk2,X3,X5,Xd,X6,X4,X8,X8j,X2,X6z,X1z,Xe2,Xh,X16,X2i9],[8,55923307264,124101348192,354837704916,220576146936,2995980018,16449404937,5080118174,21529521511,5080118174,18989462424,1600,84183501102,281537566624,56403565640]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xe2,Xh,X9a,X1p,X52,Xt5],[5,146104577326,30736367284,44983799786,22491900393,5047561370,11036534595,11868414015,34952067040,105336459696,84631810158,35192195828,-35192195828,23736829030,qF4]⟩,⟨[Xk2,X3,X9,X1,X6,Xk,X20,Xh,X64,X1p,X6f,X52,Xem,Xg4,X80],[1,qN0,2778556863,7735078318,27572018367,4226331467,qN1,39999997000,22227673533,74104264772,2807698047,709316710,24700632098,70528627400,qF9]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,X1f1,Xke],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-13980829616,-41942480448]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,Xoz,Xfk],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-2800,qA4]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xh,X64,X9a,X1p,X52,Xfm],[6,qI0,43910073367,117218453379,5910982593,qE6,13243841514,qE4,27961650832,qN7,qF4,21151337115,qI2,28484194836,13980829616]⟩,⟨[Xk2,X3,X5,Xd,Xe,X4,X20,Xe2,Xh,X1p,X2d,X41,Xli,X80,Xt5],[50,349520670400,4347381615364,138141659629,1378600918350,10387615893,118684140150,703843926560,694836132335,-351921958280,77016299072,36508743420,671046087465,40087997807,351321631310]⟩,⟨[Xk2,X3,X9,X6,Xr,X20,Xh,X64,X1p,X6f,X2d,X41,X80,Xg4,Xem],[1,qN0,10513635181,27572018367,7735078318,qN1,32264918682,22227673533,74104264772,2807698047,709316710,10542776365,qF9,70528627400,24700632098]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,X1f1,Xke],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-181750785008,-545252245824]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,Xoz,Xfk],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-36400,181750748608]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xuj,Xh,X64,X1p,X2d,X41,Xli,X80,Xfm],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,363501460816,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,181750785008]⟩,⟨[Xk2,X3,X5,Xd,X6,Xe,X4,X8,X2,X1z,Xe2,Xh,X9a,X1p,Xt5],[10,69904134080,292209154652,61472734568,89967599572,44983800786,10095122740,11036534595,36437123465,23736828030,140768785312,169263620316,70384391656,-70384391656,70264326262]⟩,⟨[Xk2,X3,Xc,X6,X8,X2,X1z,X1p,Xkc,Xll,Xg4,Xi,X6q,Xem,X4b0],[2,qA4,7796163835,qB9,qB0,qB1,qB2,27572018567,27572015567,3000,qB9,79999991000,32652136741,9020773236,qD1]⟩,⟨[Xk2,X3,Xd,X0,X6,X8,X8j,X2,X1z,Xh,X1p,Xg4,Xi,X26y,Xt5],[4,27961653632,81589769416,1042069078,110288073468,4414613838,4038049096,14574849386,9494731212,43589740560,2995980018,5991959236,34820478024,qN8,43680598845]⟩,⟨[Xk2,X3,X1,X5,X6,X8,X2,X20,Xh,X1p,Xp8,Xg4,X9k,X1en,Xem],[2,qA4,133125019626,95524535134,qB9,qB0,qB1,85429405354,175524529134,95524528094,qF9,191049055788,qN8,80682039748,29211018716]⟩]
private theorem Kc:FQ.allOk 14 Cu=true:=by decide +kernel
@[reducible] private noncomputable def Cv:List FQ.C:=[⟨[Xk2,X3,Xd,X6,X8,X8j,X2,Xeh,Xh,X1p,Xg4,Xi,X26y,Xgu,Xt5],[4,27961653632,81589769416,110288073468,4414613838,4038049096,14574849386,1042069078,43589740560,2995980018,5991959236,34820478024,qN8,10536800290,43680598845]⟩,⟨[Xk2,X3,Xd,X6,X8,X2,X20,Xh,X1p,Xkc,Xp8,Xg4,Xi,X9k,Xem],[2,qA4,28239059870,qB9,qB0,qB1,qB2,14160449638,55183508220,40341019874,qF9,110367016040,37600484492,34725623780,29211018716]⟩,⟨[Xk2,X3,Xd,X6,Xe,X4,X8,X1z,Xe2,Xh,X1p,X1j,Xr4,Xo,Xt5],[5,34952067040,65928563112,80175995614,57684096221,5047561370,23736829030,11868414015,70384392656,49439614330,-35192195828,-146104577326,-35192195828,36437123465,qF4]⟩,⟨[Xk2,X3,Xd,X6,X8,X1z,Xh,X1p,Xu,Xp8,Xg4,X1j,Xr4,Xo,Xem],[3,20971240224,111809837365,82716055101,14242097418,7121048409,29663768598,65412450440,77874341701,1514268411,130824900280,-332970981767,50269766330,qC0,43816528074]⟩,⟨[Xk2,Xd,X0,X6,X4,X8,X2,X1z,Xh,X9a,X1p,Xu,Xkc,X1f1,Xke],[30,189995453870,68479820938,556537353930,30285368220,33109603785,109311370395,71210484090,158253734962,135311598540,69904130080,77626081752,273695549558,-69904148080,-209712402240]⟩,⟨[Xk2,X0,X6,Xe,X4,X8,X2,X1z,Xh,X1p,Xu,Xkc,Xoz,Xfk,X177],[60,82275786546,1383697904940,270623197080,60570736440,66219207570,218622740790,142420968180,696498377664,302461786365,155252163504,384737572911,325307024410,139808268160,487960578615]⟩,⟨[Xk2,X5,X6,X4,X8,X2,X1z,Xuj,Xh,X9a,X1p,Xu,Xkc,Xll,Xfm],[6,182477093260,111307470786,qE6,qD9,qC0,qE4,27961650832,159343983502,qI1,13980826016,29221180538,3044054950,37999090774,13980829616]⟩,⟨[Xk2,Xc,X1,X0,X8,X2,X1z,Xuj,Xe2,X1p,X10w,Xi,X2m,Xw1,Xem],[2,20604645228,53125018186,90509523528,qB0,qB1,qB2,qA4,215190119752,-100604646268,qF9,100190239480,qB9,216319419842,29211018716]⟩,⟨[Xk2,X3,Xc,X5,X7,Xe,X8,X8j,X2,X20,Xe2,X1p,X34,X15i,Xt5],[2,qA4,306715304287,150476002213,38535505402,93679542136,qB0,qD1,qB1,qB2,194899904944,-97449952272,40025829905,104216342426,76582670708]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,X1p,X34,Xi,X2m,Xg4,Xry,Xll,Xvl,Xem],[6,qF3,39070773689,qD9,qC0,qE4,130824900880,136631892563,220883191161,qN6,261649800560,69451247560,qN8,3028536822,87633056148]⟩,⟨[Xk2,X3,X1,X8,X2,X20,X1p,X34,Xi,X2m,Xg4,Xax,X9k,Xlu,Xem],[6,qF3,550804603786,qD9,qC0,377429688942,347144320722,195714774614,496285493054,qN6,694288640244,3028536822,648958259526,363187592124,87633056148]⟩,⟨[Xk2,X3,X8,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xax,Xem,X25,X3a8],[54,377482324032,59597286813,196760466711,152075902848,-120492411132,648958259526,247197032632,2952333498592,1488888991818,2354848205040,27256831398,788697505332,1316021741344,23897031486]⟩,⟨[Xk2,X3,X8,X2,Xeh,X1p,X6f,Xi,X2m,Xg4,Xax,Xem,X25,X3a9,X2ia],[14,97865787712,15451148433,51011972851,97904598872,-168570458052,195714774614,701331676360,386008257138,445718179552,7066585918,204477131012,606698745768,247197032632,131136158114]⟩,⟨[Xk2,X3,X8,X2,X1p,X6f,X34,Xi,X2m,Xg4,Xax,Xem,X25,X4b1,X4b2],[30,209712402240,33109603785,109311370395,-151426841100,377429688942,148596566488,1651450158688,827160551010,1206865067568,15142684110,438165280740,793080038944,152075902848,71210484090]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,Xe2,X1p,Xi,X2m,Xax,Xem,X11h,X3aa,X2ib],[2,qA4,1083105008948,qB0,qB1,qB2,541945696528,-270972848064,631440421340,qB9,27572021367,114395119614,892132161924,1088306005294,53125018186]⟩,⟨[Xk2,X3,Xc,X8,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xax,X11h,X2ic],[6,qF3,5122819640,qD9,qC0,qE4,6085966796,33158448326,3208593536,303779311976,qN6,144805725696,3028536822,175266112296,22129238198]⟩]
private theorem K7:FQ.allOk 14 Cv=true:=by decide +kernel
@[reducible] private noncomputable def Cw:List FQ.C:=[⟨[Xk2,X3,X1,X8,X2,X20,Xe2,X1p,Xi,X2m,X1h3,X11h,X3aa,X2id,X2ie],[2,qA4,55144042734,qB0,qB1,qB2,123916909536,-61958454568,79999994000,qB9,19775845732,18041546472,99060945230,qD1,66705820174]⟩,⟨[Xk2,X3,X8,X8j,X2,X20,X1p,X6f,X34,Xi,X2m,Xg4,Xem,X1um,X25],[30,209712402240,33109603785,30285368220,109311370395,71210484090,101495852310,217817824668,379476177518,1579476087518,827160551010,1074262997292,256453071420,375869829018,441822542114]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,X64,X9a,X1p,X34,Xi,X2m,X1f1,Xke],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,-41942488848,-125827441344]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,X64,X9a,X1p,X34,Xi,X2m,Xoz,Xfk],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,-8400,qF3]⟩,⟨[Xk2,X1,Xe,X4,X8,X2,X1z,Xuj,X64,X9a,X1p,X34,Xi,X2m,Xfm],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,83884952496,105396489393,63454011345,252735456834,qN7,510863146946,351655360137,41942488848]⟩,⟨[Xk2,X5,Xd,X7,Xe,X8,X2,X20,Xuj,Xe2,Xh,X1p,X13x,Xqp,Xt5],[2,958741085134,192758500176,95068192746,150212229480,qB0,qB1,qB2,qA4,273489517296,245133661038,-129754345040,144596833386,qD1,100810965284]⟩,⟨[Xk2,X3,X5,Xd,X6,X8,X2,X20,Xh,X64,X1p,X6f,Xqp,Xem,Xg4],[2,qA4,123842537176,47619564270,qB9,qB0,qB1,qB2,156222966906,44455347066,148208529544,5615396094,qD1,49401264196,141057254800]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xh,X64,X1p,Xgu,X1f1,Xke],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,94459700327,qF4,qI2,35393433933,-13980829616,-41942480448]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xh,X64,X1p,Xgu,Xoz,Xfk],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,94459700327,qF4,qI2,35393433933,-2800,qA4]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,X8,X2,Xeh,Xuj,Xh,X64,X1p,Xgu,Xfm],[6,qI0,qI3,138369790494,qI1,qE6,qD9,qC0,21151337115,27961650832,94459700327,qF4,qI2,35393433933,13980829616]⟩,⟨[Xk2,Xc,X5,X7,Xe,X8,X2,X20,Xuj,Xe2,Xh,X1p,X13x,Xqp,Xt5],[2,192758500176,958741085134,95068192746,150212229480,qB0,qB1,qB2,qA4,273489517296,437892161214,-129754345040,144596833386,qD1,100810965284]⟩]
private theorem Kk:FQ.allOk 14 Cw=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgx:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨o,m⟩|⟨o,m⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩;obtain j|j:=h.byT74 0;exact j0 K4 0 ζ n y h.bi h.so s av ay ez ezr az l o j;exact j0 K4 1 ζ n y h.bi h.so s un yn ez ezr erz l j;obtain j|j:=step53 r 0;obtain d|d:=step53 k (-1);exact j0 K4 2 ζ n h.q.he.1 y h.q.hr h.so s x ut ay ez l m d;exact j0 K4 3 ζ n h.q.hi h.bi s x re un yn ezr l j d;obtain d|d:=ubS (ubj a) (by decide) 0;exact j0 K4 4 ζ n y h.bi s x ut ay ez erz l m j d;obtain u1|u1:=step53 e 0;obtain u2|u2:=h.byR74 0;exact FQ.f2 K1h 0 j u1 u2;exact j0 K4 5 ζ n y h.q.hv.2 h.bi h.so s x ut ay l m u1 u2;exact j0 K4 6 ζ n y h.bi s x ut ez erz l j d u1;obtain j|j:=step53 k 0;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 8 ζ n h.q.he.2 h.bi s x ut ay ez erz l m t j;obtain j|j:=step53 k 0;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 9 ζ n y h.bi s x ut ay ez erz l m t j;obtain j|j:=step53 k 0;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 8 ζ n h.q.he.2 h.bi s x ut ay ez erz l m t j;obtain j|j:=step53 k 0;exact j0 K4 7 ζ n y h.bi h.so s x ut ay ez l m t j;exact j0 K4 10 ζ n h.bi h.so x ut ay ez erz l m t u0 j;exact j0 K4 11 ζ n y h.bi h.so s x ut ay ez l m t u0;exact j0 K4 12 ζ n y h.q.hv.2 h.bi h.pay.floor um ut ay rb ez az hz.hw l;exact j0 K4 13 ζ n h.q.he.2 y h.bi h.so s x ut yn ez kwz l
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain j|j:=ubV hb0 (by decide) 0;exact LB fun ζ=>q0 Kc 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie j;exact LB fun ζ=>q0 Kc 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  have o:=h.q.hv.2
  have d:=h.q.hc
  have u0:=h.q.he.2
  have u1:=h.pay.pos
  have v5:=h.q.hi
  have v6:=high.w5
  have y3:=h.q.ha
  have y4:=h.q.hp
  have y6:=h.pay.floor
  have y7:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.ubv high.toHigh53 with ⟨u7,t⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9,w6⟩|⟨u7,t,v1,u9,w6⟩
  ·rcases h.uCases with m|⟨m,w1,y2,w7,w8⟩;obtain l|l:=h.byT74 0;exact FQ.f2 K1h 1 u7 m l;obtain s|s:=ubV hb0 (by decide) 2;exact q0 Kc 2 ζ y o h.bi h.so u1 un yn cm hg ie la j l s;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.cash67 with u2|⟨u2,v8⟩;exact FQ.f1 Y8 0 u7 u2;exact q0 Kc 3 ζ d h.q.he.1 v5 h.bi un ay ie lm j v6 l s n v8;exact q0 Kc 4 ζ y o h.bi u1 un yn ay ie lm la j l n u3;exact q0 Kc 5 ζ y o h.bi u1 un yn ay ie lm la j l n u3;exact q0 Kc 6 ζ y o h.bi h.so u1 un yn cm ie lm la j l u3;rcases h.cash67 with l|⟨l,v2⟩;exact FQ.f1 Y8 0 u7 l;obtain s|s:=ubS y4 (by decide) 85;exact g0 Ks 0 u0 y o hg lm y2 s;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;obtain u2|u2:=ubV hb0 (by decide) 2;exact q0 Kc 7 ζ d y o h.so u1 ay hg ie j u7 m y2 v2 u2;exact q0 Kc 8 ζ d h.q.he.1 h.bi uv ay ie lm j v6 u7 m v2 n u2;exact q0 Kc 9 ζ y h.bi h.so u1 ay ie lm j u7 m y2 v2 n u3;exact q0 Kc 10 ζ y h.bi h.so u1 ay ie lm j u7 m y2 v2 n u3;exact q0 Kc 11 ζ y h.bi h.so u1 ay cm ie lm j u7 m y2 v2 u3
  ·obtain m|m:=ubS y4 (by decide) 84;exact g0 Ks 1 u0 y o y3 hg lm m;rcases h.bucket hg with l|⟨l,v2⟩|⟨l,v2⟩|⟨l,v2⟩;rcases h.vCases with s|⟨s,u5,w9,k0,k1,w3⟩;obtain n|n:=step53 k 170;obtain u2|u2:=ubV hb0 (by decide) 2;exact q0 Kc 12 ζ d y o h.bi h.so u1 x ut yn hg ie la j u2;exact g0 Ks 2 j t m l n u2;obtain u2|u2:=step53 r 170;exact FQ.f5 K1n 0 y3 hg j t m u2;obtain v0|v0:=ubS y4 (by decide) 85;obtain u8|u8:=ubV hb0 (by decide) 2;exact g0 Ks 3 u0 y3 hg j n v0 u8;obtain u4|u4:=step53 p 798;exact t0 K14 0 u0 y o j t u9 l v0 u8 u4;exact q0 Kc 13 ζ d u0 h.bi x ut yn j t v1 l s u2 u8 u4;obtain u8|u8:=ubS (ubj a) (by decide) 0;obtain u4|u4:=ubV hb0 (by decide) 2;exact q0 Kc 14 ζ d o y3 h.bi x y6 ut yn ie j l s n u4;exact q0 Kc 15 ζ d v5 y h.bi x ut ay ie j u9 l v0 u8 u4;obtain u4|u4:=ubV hb0 (by decide) 2;exact q0 K7 0 ζ d o h.bi x y6 ut ya ie j l s n u8 u4;exact q0 K7 1 ζ d o h.bi x ut ay ie j t u9 l s v0 u4;obtain n|n:=ubV hb0 (by decide) 2;exact q0 K7 2 ζ d o h.bi h.so u1 x yn hg ie j s u5 w3 n;exact q0 K7 3 ζ d o h.bi x yn ie j y7 u9 l s u5 w3 n;exact q0 K7 4 ζ o y3 h.bi u1 x ut yn ie la j y7 t l v2;obtain s|s:=ubS y4 (by decide) 255;exact g0 Ks 4 u0 y o y3 lm l s;exact q0 K7 5 ζ y3 h.bi h.so u1 x ut yn ie j y7 t l v2 s;exact q0 K7 6 ζ y h.bi u1 x ut yn cm ie la j y7 t v1 v2
  ·rcases h.vCases with m|⟨m,w1,y2,w7,w8,k2⟩;obtain l|l:=step53 b 0;obtain s|s:=step53 w 341;obtain n|n:=ubV hb0 (by decide) 2;exact t0 K14 1 u0 v5 y h.b0 h.so hg j v1 s n;exact q0 K7 7 ζ u0 v5 y3 x ut yn cm hg j u9 m l s n;rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.ueM high.toHigh53 with ⟨u2,v8⟩|u2|⟨u2,v8,w4,v7⟩|⟨u2,v8,w4,v7⟩;exact FQ.f1 Y8 1 u7 u2;exact f0 K1o 0 u0 lm j t m s n u2;obtain v0|v0:=ubV hb0 (by decide) 2;exact q0 K7 8 ζ d u0 y h.b0 h.so x y6 ut ay hg j t v1 v0;exact q0 K7 9 ζ d u0 x ut ay j t m l n v8 w4 v7 v0;obtain v0|v0:=ubS (ubj a) (by decide) 0;exact FQ.f2 K1h 2 ay v8 v0;obtain u8|u8:=ubS y4 (by decide) 85;exact g0 Ks 5 u0 hg lm t m v8 u8;obtain u4|u4:=step53 k 171;obtain v9|v9:=ubV hb0 (by decide) 2;exact t0 K14 2 u0 y o h.b0 h.so hg j v1 u4 v9;exact f0 K1o 1 y o v6 t n u8 u4 v9;obtain v9|v9:=ubS (ubj a) (by decide) 1;obtain u6|u6:=ubV hb0 (by decide) 2;exact t0 K14 3 u0 v5 h.b0 h.so ay v1 s u4 v9 u6;exact q0 K7 10 ζ d v5 x ut ay j t m l n v7 u8 v9 u6;obtain u6|u6:=ubV hb0 (by decide) 2;exact q0 K7 8 ζ d u0 y h.b0 h.so x y6 ut ay hg j t v1 u6;obtain y5|y5:=ubS y4 (by decide) 104;obtain v3|v3:=step53 k 220;obtain v4|v4:=step53 i 0;obtain y0|y0:=step53 a 61;obtain y1|y1:=step53 r 204;obtain y8|y8:=ubS (ubj a) (by decide) 29;obtain y9|y9:=ubS y4 (by decide) 101;obtain w0|w0:=ubS (ubj a) (by decide) 28;exact q0 K7 11 ζ d x ut ay j v6 t m l n v7 u6 v4 w0;exact q0 K7 12 ζ d x ut ya j v6 m l n v7 u6 v4 y9 w0;exact t0 K14 4 v5 ay j t m n u6 v3 y8 y9;exact q0 K7 13 ζ d x ut j v6 t m l n v7 u6 v4 y1 y8;exact FQ.f5 K1n 1 j n u6 v3 y0 y1;exact r0 K1i 0 j v6 t m n u6 v3 v4 y0;exact FQ.f3 Yt 0 u0 t m v4;obtain v4|v4:=step53 w 372;obtain y0|y0:=step53 p 324;exact q0 K7 14 ζ d u0 x ut ay hg j m l v7 u6 v3 v4 y0;obtain y1|y1:=step53 a 68;exact q0 K7 15 ζ d u0 x ut ay j v6 t m l n v7 v3 y1;exact q0 Kk 0 ζ d v5 x ut ay hg j m l y5 v3 v4 y0 y1;exact g0 Ks 6 u0 v6 t m n y5 v4;obtain v3|v3:=step53 i 0;exact q0 Kk 1 ζ d x y6 ut ay j v6 t m l n u6 y5 v3;exact FQ.f3 Yt 0 u0 t m v3;exact q0 Kk 2 ζ v5 h.so u1 x ut yn lm la j t m l n u3;exact q0 Kk 3 ζ v5 h.so u1 x ut yn lm la j t m l n u3;exact q0 Kk 4 ζ v5 h.so u1 x ut yn cm lm la j t m l u3;exact FQ.f4 Y1i 0 u0 h.bi t m l;exact g0 Ks 7 u0 v5 y7 v1 m w1
  ·obtain m|m:=ubS (ubj a) (by decide) 0;exact r0 K1i 1 y ay ie lm j t m;obtain l|l:=ubV hb0 (by decide) 2;exact q0 Kk 5 ζ y o h.b0 h.so x ut ay cm hg ie j t u9 l;rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;exact q0 Kk 6 ζ d y o h.bi x ut ay ie lm j v6 u9 l s;exact q0 Kk 7 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 8 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 9 ζ y o h.bi h.so u1 x ut ya cm ie lm j m u5
  ·obtain m|m:=ubS (ubj a) (by decide) 0;exact r0 K1i 1 y ay ie lm j t m;obtain l|l:=ubV hb0 (by decide) 2;exact q0 Kk 10 ζ u0 y h.b0 h.so x ut ay cm hg ie j t u9 l;rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;exact q0 Kk 6 ζ d y o h.bi x ut ay ie lm j v6 u9 l s;exact q0 Kk 7 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 8 ζ y o h.bi h.so u1 x ut ya ie lm j m s u5;exact q0 Kk 9 ζ y o h.bi h.so u1 x ut ya cm ie lm j m u5
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofE6463x494tr1
