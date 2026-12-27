import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236
set_option linter.all false
set_option Elab.async false
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → w0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → j0
private def qA0:Int:=41897426
private def qA1:Int:=59784228
private def qA2:Int:=15903982
private def qA3:Int:=36138596
private def qA4:Int:=120180148
private def qA5:Int:=83740404
private def qA6:Int:=125610606
private def qA7:Int:=425136313
private def qA8:Int:=30368460
private def qA9:Int:=72870360
private def qB0:Int:=251221212
private def qB1:Int:=83445440
private def qB2:Int:=1535244753
private def qB3:Int:=360540444
private def qB4:Int:=218611080
private def qB5:Int:=297144680
private def qB6:Int:=179352684
private def qB7:Int:=108415788
private def qB8:Int:=27914468
private def qB9:Int:=41870202
private def qC0:Int:=250336320
private def qC1:Int:=91105380
private def qC2:Int:=15352307540
private def qC3:Int:=13957234
private def qC4:Int:=47711946
private def qC5:Int:=125692278
private def qC6:Int:=-491588661
private def qC7:Int:=89143404
private def qC8:Int:=139572340
private def qC9:Int:=2560439952
private def qD0:Int:=4605734259
private def qD1:Int:=1275408939
private def qD2:Int:=29714468
private def qD3:Int:=1802702220
private def qD4:Int:=1093055400
private def qD5:Int:=20935101
private def qD6:Int:=1621116361
private def qD7:Int:=6978617
private def qD8:Int:=20948713
private def qD9:Int:=29892114
private def qE0:Int:=18069298
private def qE1:Int:=769145656
private def qE3:Int:=126501492
private def qE4:Int:=125168160
private def qE5:Int:=180270222
private def qE6:Int:=109305540
private def qE7:Int:=455526900
private def qE8:Int:=268214822
private def qE9:Int:=279144680
private def qF0:Int:=59428936
private def qF1:Int:=1239733080
private def qF2:Int:=1713383838
private def qF3:Int:=1617909003
private def qF4:Int:=853479984
private def qF5:Int:=417227200
private def qF6:Int:=151842300
private def qF7:Int:=364351800
private def qF8:Int:=45552690
private def qF9:Int:=7951991
private def qG0:Int:=518381248
private def qG1:Int:=600900740
private def qG2:Int:=1251681600
private def qG3:Int:=1112670608
private def qG4:Int:=6697666856
private def qG5:Int:=421671640
private def qG6:Int:=6830754748
private def qG7:Int:=-237327722
private def qG8:Int:=-118663861
private def qG9:Int:=2151879874
private def qH0:Int:=3362551760
private def qH1:Int:=8792988462
private def qH2:Int:=-1474765983
private def qH3:Int:=891434040
private def qH4:Int:=-19453396332
private def qH5:Int:=980190533
private def qH6:Int:=209487130
private def qH7:Int:=298921140
private def qH8:Int:=180692980
private def qH9:Int:=539303001
private def qI0:Int:=333007866
private def qI1:Int:=19190153
private def qI2:Int:=1265014920
private def qI3:Int:=1785285792
private def qI4:Int:=3639532164
private def qI5:Int:=2844933280
private def qI6:Int:=8331060796
private def qI7:Int:=7750471708
private def qI8:Int:=2307436968
private def qI9:Int:=1484048344
private def qJ0:Int:=2285839412
private def qJ1:Int:=6041992308
private def qJ2:Int:=1474765983
private def qJ3:Int:=3729868464
private def qJ4:Int:=2220272882
private def qJ5:Int:=8451715233
private def qJ6:Int:=1350190097
private def qJ7:Int:=5972022550
private def qJ8:Int:=83743404
private def qJ9:Int:=34294982848
private def qK0:Int:=23808226856
private def qK1:Int:=11761939772
private def qK2:Int:=457721337
private def qK3:Int:=583331943
private def qK4:Int:=430019960
private def qK5:Int:=41871702
private def qK6:Int:=79519910
private def qK7:Int:=966283664
private def qK8:Int:=516994312
private def qK9:Int:=1256106060
private def qL0:Int:=4512514096
private def qL1:Int:=1540453372
private def qL2:Int:=7691456560
private def qL3:Int:=3734536857
private def qL4:Int:=4168262196
private def qL5:Int:=1246288370
private def qL6:Int:=1130700186
private def qL7:Int:=14857234
private def qL8:Int:=21083582
private def qL9:Int:=98460827
set_option linter.all false
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofG25663x799
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C0:List FQ.C:=[⟨[Xw,X7,X14l,Xrw,Xo,X4w4],[11,6,2,3,3,4]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem Kg:FQ.allOk 6 C0=true:=by decide +kernel
@[reducible] private noncomputable def C1:List FQ.C:=[⟨[Xw,X7,X1ve,X1yk,X29w,X14e,X2h,X4w5],[7,6,8,8,2,3,3,12]⟩,⟨[Xw,X8g,X15f,X179,X4w6,X4w7,X4w8],[20,13,6,-1,13,4,10]⟩,⟨[X6p,Xc5,Xhj,X4w9,X4wa,X2e4],[2,4,1,2,4,10]⟩,⟨[Xw,X7,X14l,X1ax,X1dn,Xyu,X1t9],[80,24,7,14,3,12,17]⟩]
private theorem Kc:FQ.allOk 7 C1=true:=by decide +kernel
@[reducible] private noncomputable def C2:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X1bp,X12i],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X339,X12i],[1,51,43,2,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X33a,X12i],[1,51,43,2,2,3,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[X1,X7,X4wb,X1ax,X4wc,X1kk,X4wd,X4we,X4wf,X4wg],[107,29,4,83,17,150,-25,68,125,100]⟩]
private theorem Ka:FQ.allOk 9 C2=true:=by decide +kernel
@[reducible] private noncomputable def C3:List FQ.C:=[⟨[Xoa,X0,X1,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2i,X2e,X4,Xj,X18],[1,20861360,340439429,qD5,100,qL7,qL8,128991907,297716085,129007907,340896385,16000,-194427981,30045037,7592115,18217590]⟩]
private theorem Kj:FQ.allOk 15 C3=true:=by decide +kernel
@[reducible] private noncomputable def C4:List FQ.C:=[⟨[Xoa,X0,X5j,X51,X1,X6,X3,Xa,X2,Xr,X1w,X4e,Xl,X4i,X2i,Xyq,X7c],[3,62584080,90135111,22776345,2937155697,62805303,300,44571702,63250746,259541093,894177391,130248186,2302861131,128511764,1280219976,265935987,54652770]⟩]
private theorem Kk:FQ.allOk 16 C4=true:=by decide +kernel
@[reducible] private noncomputable def C5:List FQ.C:=[⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X12,X6,X3,X1g,X4e,Xm,Xf,Xes,Xjf,X28],[4,qB1,qA4,qA8,910088538,650832850,3914379228,383844838,143763264,qA5,400,38345354,9572001,748062074,3088744708,-481970509,qA9,qL8]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,Xq,X30,X4e,Xf,Xes,Xjf,X4v,X28],[12,qC0,qB3,qC1,1483058596,125174892,9986776272,648108582,qB0,1200,qH3,907035162,182097419,10186522620,-1599292943,qB4,38345354,63250746]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2k,X2,X4e,Xf,Xes,Xjf,Xb,Xj1],[4,qB1,qA4,qA8,224544452,413244360,1939383544,qG0,qA5,400,qB5,qF4,qI1,3146453620,qC6,qA9,qE1,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X6,X3,X2k,X2,X4e,Xm,Xf,X16,Xes,Xjf,Xb,Xju],[4,qB1,qA4,qA8,592003740,413244360,qA5,400,qB5,335098736,qI1,qG0,1658380600,1488073020,qC6,qA9,250764408,qD2]⟩,⟨[Xoa,Xa,X0,X5j,X51,X9,X5,X12,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X7g,Xit],[3940,3332689360,82193758400,118377445780,29912933100,884582043520,1693607093960,602284930920,82484297940,394000,840677784240,2238853905,2698226457460,-467551384285,71777304600,757608471160,3763120968,23839285332]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,X6,X3,X2,X4e,Xm,Xf,Xes,Xjf,Xb,X12l,Xju],[4,qB1,qA4,qA8,2080076760,710389040,2976146040,qA5,400,335098736,qI1,qG0,3146453620,qC6,qA9,250764408,qB5,qD2]⟩,⟨[Xoa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2,X1r,X4e,Xf,Xes,Xjf,Xb,X12l,Xkx],[4,qB1,qA4,qA8,489216472,156515464,891498040,qA5,400,742893700,221172568,qI1,1957874900,qC6,qA9,658559372,qB5,qD2]⟩,⟨[Xoa,X0,X5j,X51,X1,X5,Xg,X12,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X7g,Xit],[500,10430680000,15022518500,3796057500,65161930960,66837831080,134862687680,17727524280,10467550500,50000,106684998000,2398769125,268371061540,-61448582625,9108795000,96143207000,1561695512,2152612988]⟩,⟨[Xoa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2,X1r,X4e,Xf,Xes,Xjf,Xb,X12l,Xic],[12,qC0,qB3,qC1,1467649416,469546392,2971638800,qB0,1200,2377253440,366373024,57570459,5873624700,qH2,qB4,2124250456,594289360,qL7]⟩,⟨[Xoa,Xa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X12l,Xhy],[180,113958168,3755044800,5408106660,1366580700,26965730168,21832992200,51209759040,3768318180,18000,38406599280,293766045,95499268660,-21551698905,3279166200,34611554520,4267239920,106680998]⟩,⟨[Xoa,X0,X5j,X51,X5,X12,X6,X3,X1e,X2,X1r,X4e,Xf,Xes,Xjf,Xb,X96,Xj2],[4,qB1,qA4,qA8,751060824,128000,qA5,400,253645228,646921804,413116360,qI1,2255147580,qC6,qA9,562587476,445653020,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2k,X2,X4e,Xf,Xes,Xjf,Xb,Xju],[4,qB1,qA4,qA8,1561695512,413244360,1939383544,qG0,qA5,400,qB5,qF4,qI1,3146453620,qC6,qA9,qE1,qD2]⟩,⟨[Xoa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X2,X1r,X4e,Xf,Xes,Xjf,Xb,Xkx],[4,qB1,qA4,qA8,192071792,156515464,891498040,qA5,400,qB5,742893700,221172568,qI1,1957874900,qC6,qA9,658559372,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X6h,Xit],[44,917899840,1321981628,334053060,2469988972,5437122000,6475984984,12239376688,921144444,4400,9388279824,211091683,23913781340,-5407475271,801573960,8460602216,qC7,237715744]⟩,⟨[Xoa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X2,X1r,X4e,Xf,Xes,Xjf,Xb,Xic],[12,qC0,qB3,qC1,873360056,469546392,2971638800,qB0,1200,594289360,2377253440,366373024,57570459,5873624700,qH2,qB4,2124250456,qL7]⟩,⟨[Xoa,Xa,X0,X5j,X51,X1,X5,Xg,X6,X3,X2k,X2,X4e,Xf,Xes,Xjf,Xb,Xhy],[180,113958168,3755044800,5408106660,1366580700,22698490248,21832992200,51209759040,3768318180,18000,4267239920,38406599280,293766045,95499268660,-21551698905,3279166200,34611554520,106680998]⟩]
private theorem K0:FQ.allOk 17 C5=true:=by decide +kernel
@[reducible] private noncomputable def C6:List FQ.C:=[⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2,X4e,Xf,Xes,Xjf,Xb,X6w,Xit],[20,qF5,qG1,qF6,1345580770,2066221800,3754024120,5563353040,418702020,2000,4267399920,95950765,11275097900,-2457943305,qF7,3845728280,44571702,104000638]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X1g,Xq,X4e,Xm,Xf,Xu6,X10k,X28],[4,qB1,qA4,qA8,694443642,650832850,3626852700,599489734,qA5,400,38345354,143763264,200061070,532417178,3088744708,-481970509,qA9,qL8]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X12,X6,X3,Xq,X4e,Xl,Xm,Xf,Xu6,X10k,X4v,Xb4],[108,2253026880,3244863996,819948420,22207396228,94089990116,2412800752,2260990908,10800,5610105608,2259111418,14049634788,13996293696,73968494700,-11441935007,1967499720,492693260,qE3]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xu6,X10k,X4v,Xh2],[6,qE4,qE5,qF8,487304330,2029272180,qA6,600,3382529370,qE3,777571872,1945924576,2300839680,1669005912,-1545872249,qE6,qD2,3828246390]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X2k,X2,X4e,Xf,Xu6,X10k,Xb,Xj1],[4,qB1,qA4,qA8,224544452,413244360,1939383544,qG0,qA5,400,qB5,qF4,219297374,3146453620,qC6,qA9,qE1,qD2]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X5,X6,X3,X2k,X8,Xk,X4e,Xm,Xf,Xu6,X10k,X7g],[4,qB1,qA4,qA8,445653020,1007533720,1193277960,qA5,400,qH3,84334328,1706959968,219297374,1706959968,769296180,qC6,qA9,qD2]⟩,⟨[Xoa,X0,X5j,X51,X5,X12,X6,X3,X2,X1r,X4e,Xm,Xf,Xu6,X10k,Xb,X96,Xj2],[4,qB1,qA4,qA8,1258351280,128000,qA5,400,393276576,413116360,219297374,253645228,2255147580,qC6,qA9,308942248,445653020,qD2]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xu6,X10k,X4v,X6h],[60,qG2,qD3,qE7,4235002235,31777460970,qK9,6000,29997047310,qI2,7775718720,2870178070,23008396800,16690059120,-7164188645,qD4,41928254,382824639]⟩,⟨[Xoa,X0,X5j,X51,Xc,X1,X6,X3,X2k,X8,Xk,X4e,Xl,Xm,Xf,Xu6,X10k,X6w],[4,qB1,qA4,qA8,450352260,1597123840,qA5,400,2080012760,84334328,qG0,219297374,1183879480,qG3,175006820,qC6,qA9,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X1,X5,Xg,X6,X3,X1g,Xq,X4e,Xm,Xf,X253,X1ly,X28],[4,qB1,qA4,qA8,694443642,650832850,3626852700,599489734,qA5,400,38345354,143763264,390550139,532417178,3088744708,481970509,qA9,qL8]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X12,X6,X3,X8,Xq,X4e,Xl,Xm,Xf,X253,X1ly,X4v],[12,qC0,qB3,qC1,1731905720,9250336552,221236568,qB0,1200,253002984,670197472,366779745,1434569040,1555143744,7656492780,1177621303,qB4,qF0]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xw5,Xtb,X2g],[12,qC0,qB3,qC1,9211384524,2127294880,702480944,1112364328,1363585540,1200,178286808,253002984,5120879904,6021480213,9286025204,qL9,qB4,6484465444]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X8,Xr,Xqr,X6a,Xh,X46,X1ap,X2fe,X33e],[12,qB3,qC1,6861969388,8611760324,1112364328,1363585540,1200,178286808,253002984,5120879904,qC0,94387182,702480944,3432569364,3051896080,557372413,qB4]⟩,⟨[Xhv,X0,X1,X6,X4,Xa,X8,Xk,X1w,X1r,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X4b],[1,20861360,211431522,qD5,100,qL7,qL8,340896385,21000,767615377,5996,-194422981,306908807,30045037,7592115,18217590,939808584,340875385]⟩,⟨[Xhv,X0,Xc,X5,X7,Xe,X4,Xa,X8,X1e,X6a,X1d,X8h,X14f,X12m,X17e,X92,Xo],[6,qE4,3999886000,2361172496,qK2,qK3,600,qC7,qE3,605806262,35976,1416674057,1841452842,qE5,qF8,qE6,3954639690,qC9]⟩,⟨[Xhv,X0,Xc,X1,X6,X4,Xa,X1w,X30,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X41,X2d],[1,20861360,767615377,211431522,qD5,100,qL7,340896385,426739992,5996,146452404,306908807,30045037,7592115,18217590,939808584,767636377,qL8]⟩]
private theorem K3:FQ.allOk 17 C6=true:=by decide +kernel
@[reducible] private noncomputable def C7:List FQ.C:=[⟨[Xhv,X0,Xc,X1,X7,Xe,X4,Xa,X8,X6a,X1d,X8h,X14f,X12m,X17e,X1j,Xo,X9y],[6,qE4,1363459540,3954639690,qK2,qK3,600,qC7,qE3,35976,qL9,1841452842,qE5,qF8,qE6,2911680424,qC9,3242232722]⟩]
private theorem Kl:FQ.allOk 17 C7=true:=by decide +kernel
@[reducible] private noncomputable def C8:List FQ.C:=[⟨[Xoa,X0,X5j,X51,Xc,X6,X3,X2k,X8,X169,Xk,Xre,X4e,Xl,Xm,Xes,Xjf,X4v,Xh2],[6,qE4,qE5,qF8,487304330,qA6,600,1353257190,qE3,2029272180,777571872,2029272180,837274487,2300839680,1669005912,-1545872249,qE6,qD2,3828246390]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xkx],[4,qB1,qA4,qA8,478253680,1555367960,qA5,400,qB5,206622180,154053736,206622180,qI1,699426248,1957874900,qC6,qA9,69719408,qD2]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xic],[12,qC0,qB3,qC1,1731905720,4666103880,qB0,1200,594289360,619866540,462161208,619866540,57570459,2098278744,5873624700,qH2,qB4,209158224,qL7]⟩,⟨[Xoa,X0,X5j,X51,X9,X5,X6,X3,X2k,X169,X2,Xux,X4e,Xm,Xf,Xes,Xjf,Xb,Xhy],[12,qC0,qB3,qC1,2326195080,5854682600,qB0,1200,qB5,619866540,462161208,619866540,57570459,2098278744,6467914060,qH2,qB4,209158224,7428617]⟩,⟨[Xhv,X0,X6s,X5m,Xc,Xd,X1,X4a,X7,Xe,X4,X5y,X2f,X1w,X6a,Xbb,X1r1,X2g,Xbi],[2,41722720,60090074,15184230,1463349122,1234898832,893022827,582327648,101338974,143209176,200,19172677,71881632,532417178,276826956,804507650,36435180,709162632,10541791]⟩,⟨[Xhv,X0,X6s,X5m,Xc,Xd,X1,X4a,X6,X4,X5y,X2f,X1w,X6a,Xbb,X8z,X1r1,X2g,Xb],[2,41722720,60090074,15184230,1515063591,1859450005,1002516267,283577111,qB9,200,20167163,20167163,831167715,22232156,549912850,3182435,36435180,581865232,34211276]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xb3,X1r1,X9v],[20,qF5,qG1,qF6,qC2,qG4,qI3,qI4,4015429028,4434131048,2000,qB5,qG5,qI5,1553947808,qG6,151790219,qF7,6484465444]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X5,X3i,X7,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xw5,Xtb,X9v],[20,qF5,qG1,qF6,qC2,qG4,qI3,qI4,4015429028,4434131048,2000,qB5,qG5,qI5,309102189,qG6,1244845619,qF7,6484465444]⟩,⟨[Xhv,X6s,X5m,Xc,X1,Xd,X6,X4,X8,X5y,Xr,X2f,Xqr,X6a,X46,X1ap,X4r,X33f,Xha],[4,qA4,qA8,2685978136,4245106820,2171132240,qA5,400,84334328,qF0,1528673160,qF0,qB1,1335719753,1144189788,325054436,2076732772,313301853,qA9]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X6,X4,X8,X5y,Xr,X2f,Xqr,X6a,Xh,X46,X1ap,X4r,Xzw,Xtb],[4,qA4,qA8,4857110376,4245106820,qA5,400,84334328,qF0,1528673160,qF0,qB1,1379360579,2171132240,1144189788,325054436,2076732772,313301853,qA9]⟩,⟨[Xhv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xh,X1d,Xwq,Xu3,X1da,X33g,X8v],[6,qE4,4956932734,1063647440,qK2,qK3,600,qC7,qE3,qC9,2429815851,4643012602,351240472,qL9,qE5,qF8,1395293449,qE6,qD6]⟩,⟨[Xhv,X0,Xc,X1,Xd,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,X1d,X1db,X1fp,X18,X33h,X8v],[6,qE4,4605692262,1063647440,351240472,qK2,qK3,600,qC7,qE3,qC9,1979931404,4643012602,qL9,qD6,qE5,qF8,qE6,qD6]⟩,⟨[Xhv,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xr,X6a,Xbb,Xh,X1d,Xwq,Xu3,X1fq,X17e,X8v],[6,qE4,4956932734,1063647440,qK2,qK3,600,qC7,qE3,qC9,1169506513,4643012602,351240472,qL9,qE5,qF8,1395293449,qE6,qD6]⟩,⟨[Xhv,Xc,X1,X7,Xe,X4,Xa,X2,Xr,X1r,Xqr,X6a,X1d,X3o,Xwq,Xu3,X1k5,X33i,X8v],[6,3383937642,1625406006,qK2,qK3,600,qC7,qE3,1085682348,1221754620,qE4,272886510,qL9,912999038,qE5,qF8,498673446,qE6,553739532]⟩,⟨[Xhv,X0,X5m,Xc,X5,X7,Xe,X4,Xa,X2,X2f,X6a,Xbb,X8r,X7k,X29,X1k6,Xj,X2a1],[84,1752354240,637737660,46346763828,19647217008,38330154076,3822846880,8400,1248007656,1771020888,10768039184,3184493382,32021594260,18132927840,qI6,-28900967024,6894563759,2523783108,1530277560]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X3i,X7,X4,Xa,X8,X2f,X6a,Xbb,X8r,X29,X1fr,Xoi,Xo],[20,qF5,qG1,qF6,10918176492,2263535808,990686908,8449560076,2000,qB5,qG5,1059647488,5521751,qG6,4434131048,-6484465444,1244845619,qF7,5355857376]⟩]
private theorem K4:FQ.allOk 18 C8=true:=by decide +kernel
@[reducible] private noncomputable def C9:List FQ.C:=[⟨[Xhv,X0,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X17,Xr,X6a,Xbb,X29,X1fr,Xoi,X2d,Xra],[20,qF5,qG1,qF6,qC2,qG4,4015429028,4434131048,2000,qB5,7475152352,1059647488,5521751,qG6,-6484465444,1244845619,qF7,qG5,6484465444]⟩,⟨[Xhv,X0,Xc,X1,X5,X7,Xe,X4,Xa,X2,Xq,Xsx,Xzu,X39,Xn,X1t2,Xj,X14g,X254],[60,qG2,qJ9,qI6,qL0,qK0,qL1,6000,qH3,qI2,qL2,1819423716,20492264244,qK1,qH4,qL3,qD3,qE7,qD4]⟩,⟨[Xhv,X0,X6s,Xc,X1,X5,X7,Xe,X4,Xa,X2,X2f,X6a,Xbb,X8r,X29,Xsl,X18,Xrf],[60,qG2,qD3,qJ9,qI6,qL0,qK0,qL1,6000,qH3,qI2,qL2,16877739,20492264244,qK1,qH4,qL3,qE7,qD4]⟩,⟨[Xhv,X0,X5m,Xc,X1,X6,X4,X5y,Xr,X2f,X6a,X49,X29,Xu,X8h,Xf2,Xj,Xha,Xbi],[60,qG2,qE7,31150798282,6797006352,qK9,6000,575180310,7076056146,5121935358,111164030,12749675378,35283539736,11047630884,37982906380,-7229557635,qD3,qD4,316253730]⟩,⟨[Xhv,X0,X5m,Xc,X5,X3i,X6,X4,X2,X6a,X29,Xu,X8h,Xf2,Xj,Xha,Xb,Xhh,Xal],[12,qC0,qC1,4447220420,4066889908,qF1,qB0,1200,qC9,41469110,2033783012,3240627716,qI7,qH2,qB3,qB4,qI8,2382082052,qC7]⟩,⟨[Xhv,X0,X5m,Xc,X1,X6,X4,X2,X49,X29,X8h,Xf2,Xj,Xha,Xb,Xil,Xi,X4wh,X33u],[6,qE4,qF8,4635656464,619866540,qA6,600,1280219976,1721799150,4330894494,3616045230,-690728795,qE5,qE6,1153718484,44571702,6530285544,186616786,202169150]⟩,⟨[Xhv,X0,X5m,Xc,X1,X6,X4,X2,X49,X29,X8h,Xf2,Xj,Xha,Xb,Xil,Xi,X2a0,X2ff],[12,qC0,qC1,7778378640,qF1,qB0,1200,qC9,3443598300,8920979612,qI7,qH2,qB3,qB4,qI8,qC7,13060571088,qG0,41469110]⟩,⟨[Xhv,X0,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xf2,Xj,Xha,Xb,Xff,Xfg],[4,qB1,qA8,qK4,qI9,qA5,400,qF4,211919490,2705205952,qJ0,qJ1,qL4,-788733341,qA4,qA9,qE1,qG3,qF0]⟩,⟨[Xhv,X0,X5m,Xc,X5,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xf2,Xj,Xha,Xb,Xff,Xfg],[4,qB1,qA8,qI9,qK4,qA5,400,qF4,211919490,4189254296,qJ0,qJ1,qL4,-788733341,qA4,qA9,qE1,qG3,qF0]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X6,X4,X5y,Xr,X2f,X6a,X49,X29,Xu,X8h,Xzw,X1em,Xbi],[60,qG2,qD3,qE7,31150798282,6797006352,qK9,6000,575180310,7076056146,5121935358,1165797845,12749675378,35283539736,11047630884,37982906380,7229557635,qD4,316253730]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X5,X3i,X6,X4,X2,X6a,X29,Xu,X8h,Xzw,X1em,Xb,Xhh,Xal],[12,qC0,qB3,qC1,4447220420,4066889908,qF1,qB0,1200,qC9,281250329,2033783012,3240627716,qI7,qJ2,qB4,qI8,2382082052,qC7]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X6,X4,X2,Xr,X6a,X29,Xu,X2u,X8h,Xzw,X1em,Xb,Xil],[12,qC0,qB3,qC1,9851903632,qF1,qB0,1200,2065658948,989562008,281250329,-891434040,3017752270,1462608526,qI7,qJ2,qB4,1812655964,qC7]⟩,⟨[Xhv,X0,X6s,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xzw,X1em,Xb,Xff,Xfg],[4,qB1,qA4,qA8,qK4,qI9,qA5,400,qF4,588991243,2705205952,qJ0,qJ1,qL4,788733341,qA9,qE1,qG3,qF0]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X5,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xzw,X1em,Xb,Xff,Xfg],[4,qB1,qA4,qA8,qI9,qK4,qA5,400,qF4,588991243,4189254296,qJ0,qJ1,qL4,788733341,qA9,qE1,qG3,qF0]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X1,X6,X4,X5y,Xr,X2f,X6a,X49,X29,Xu,X8h,Xtb,X14h,Xbi],[60,qG2,qD3,qE7,31150798282,6797006352,qK9,6000,575180310,7076056146,5121935358,4023133880,12749675378,35283539736,11047630884,37982906380,qD4,7229557635,316253730]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X5,X3i,X6,X4,X2,X6a,X29,Xu,X8h,Xtb,X14h,Xb,Xhh,Xal],[12,qC0,qB3,qC1,4447220420,4066889908,qF1,qB0,1200,qC9,881571992,2033783012,3240627716,qI7,qB4,qJ2,qI8,2382082052,qC7]⟩]
private theorem K5:FQ.allOk 18 C9=true:=by decide +kernel
@[reducible] private noncomputable def Ca:List FQ.C:=[⟨[Xhv,X0,X6s,X5m,Xc,X1,X6,X4,X2,Xr,X6a,X29,Xu,X2u,X8h,Xtb,X14h,Xb,Xil],[12,qC0,qB3,qC1,9851903632,qF1,qB0,1200,2065658948,989562008,881571992,-891434040,3017752270,1462608526,qI7,qB4,qJ2,1812655964,qC7]⟩,⟨[Xhv,X0,X6s,X5m,Xc,X5,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xtb,X14h,Xb,Xff,Xfg],[4,qB1,qA4,qA8,qI9,qK4,qA5,400,qF4,1086243144,4189254296,qJ0,qJ1,qL4,qA9,788733341,qE1,qG3,qF0]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X5,X7,Xe,X4,Xa,X2,X2f,X6a,X8r,X29,Xn2,X1s,Xky,X2fg],[60,qD3,qE7,qJ9,qI6,qL0,qK0,qL1,6000,qH3,qI2,qL2,3884137755,qK1,qH4,-21743945844,-1251681600,qD4,qL3]⟩,⟨[Xhv,X5m,Xc,X1,X5,X7,Xe,X4,Xa,X2,X2f,X6a,X8r,X29,Xn2,X1s,Xky,X2fh,Xj],[60,qE7,qJ9,qI6,qL0,qK0,qL1,6000,qH3,qI2,qL2,1952303118,qK1,qH4,-21743945844,-1251681600,qD4,qL3,qD3]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X6,X4,X5y,Xr,X2f,X6a,X49,X29,Xu,Xn2,X1s,Xky,Xw6,Xbi],[60,qD3,qE7,31150798282,6797006352,qK9,6000,575180310,7076056146,5121935358,69762205,12749675378,35283539736,11047630884,36731224780,-1251681600,qD4,7229557635,316253730]⟩,⟨[Xhv,X6s,X5m,Xc,X5,X3i,X6,X4,X2,X6a,X29,Xu,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal],[12,qB3,qC1,4447220420,4066889908,qF1,qB0,1200,qC9,23570593,2033783012,3240627716,7500135388,-250336320,qB4,qJ2,qI8,2382082052,qC7]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X6,X4,X2,X6a,X49,X29,Xn2,X1s,Xky,Xw6,Xb,Xil,Xi,X2a0],[12,qB3,qC1,7778378640,qF1,qB0,1200,qC9,23570593,3443598300,8920979612,7500135388,-250336320,qB4,qJ2,qI8,qC7,13060571088,qG0]⟩,⟨[Xhv,X6s,X5m,Xc,X5,X6,X4,X2,X6a,Xh,X49,X29,Xn2,X1s,Xky,Xw6,Xb,Xff,Xfg],[4,qA4,qA8,qI9,qK4,qA5,400,qF4,106905091,4189254296,qJ0,qJ1,4084816756,-83445440,qA9,788733341,qE1,qG3,qF0]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X5,X7,Xe,X4,Xa,X2,X2f,Xqr,X6a,X8r,X29,X18m,Xky,X2fi],[60,qD3,qE7,qJ9,qI6,qL0,qK0,qL1,6000,qH3,qI2,qL2,qG2,1969180857,qK1,qH4,-21743945844,qD4,qL3]⟩,⟨[Xhv,Xc,X1,X7,Xe,X4,Xa,X2,Xq,X1ka,Xsx,X15,X39,Xn,X2fj,X254,X2fk,Xj,X14g],[36,20351364004,5675513592,13269620442,585833466,3600,534860424,759008952,4614873936,751008960,295723872,564064262,6718725306,-9641406456,-11241361868,655833240,1902283557,1081621332,273316140]⟩,⟨[Xhv,X6s,X5m,Xc,Xd,X6,X4,X5y,X2,Xr,X2f,Xqr,X6a,X49,X29,Xu,X18m,Xky,X2fl],[12,qB3,qC1,7245631104,1188252640,qB0,1200,178286808,253002984,540079320,1358264872,qC0,586834359,1787466612,4182421772,2047776544,4647546460,qB4,939905559]⟩,⟨[Xhv,X6s,X5m,Xc,X1,X7,Xe,X4,Xa,X2,X2f,X6a,X49,X8r,X29,Xu,X2a2,X1ny,Xky],[6,qE5,qF8,3814623680,2214107970,943414369,97638911,600,qC7,qE3,qE1,131274154,305375550,485693032,-338712038,634094519,57473434,qE4,qE6]⟩]
private theorem K8:FQ.allOk 18 Ca=true:=by decide +kernel
@[reducible] private noncomputable def Cb:List FQ.C:=[⟨[Xhv,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,Xsx,Xzu,X1d,X14g,X1aq,X1k7,X340,Xqs],[20,qF5,qC2,qG4,qI3,qI4,1525737790,1944439810,2000,qB5,qG5,qI5,3236037087,qG6,2489691238,qF6,qG1,1020215621,qF7,qD6]⟩,⟨[Xhv,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,Xsx,Xzu,X1d,X1k8,X1ft,X18,X255,Xqs],[20,qF5,qC2,qG4,qI3,qI4,1525737790,1944439810,2000,qB5,qG5,qI5,5519027106,qG6,2489691238,qD6,qG1,qF6,qF7,qD6]⟩,⟨[Xhv,X0,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,Xsx,Xzu,X1d,X1aq,X1fs,X1k9,X342,Xqs],[20,qF5,qC2,qG4,qI3,qI4,1525737790,1944439810,2000,qB5,qG5,qI5,6600215645,qG6,2489691238,qG1,qF6,868373321,qF7,qD6]⟩,⟨[Xhv,Xc,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X1ka,Xsx,X1d,Xj,X14g,X1aq,X1yp,X343,Xqs],[20,qC2,qG4,qI3,qI4,1525737790,1944439810,2000,qB5,qG5,qI5,qF5,12305778035,2489691238,72839779,qF6,528060961,7247981948,qF7,qD6]⟩]
private theorem Kd:FQ.allOk 19 Cb=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x799 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hi
  have u3:=h.q.he.1
  have u4:=h.q.hr
  have u5:=h.limit
  have u7:=h.pay.pole.1
  have u8:=h.q.ha
  have v0:=h.pay.pos
  have v1:=h.q.he.2
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,v4,v5⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩;exact FQ.f15 Kj 0 ζ s d h.bi h.cz v0 u7 un ue ezr erz kwz l m v4 v5;rcases h.noGPay with u1|⟨u1,v3⟩|u1;exact FQ.f9 Ka 0 u3 y h.q.hv.2 h.b0 h.so hmin az hz.hw l u1;rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;exact q0 K0 0 ζ s t x u3 d y u4 u8 h.bi h.cz v6 hmin ezr erz l m o;rcases h.zeros60 with ⟨j,o⟩|⟨j,o⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩;rcases h.cash67 with n|⟨n,u9⟩;exact FQ.f1 Y8 0 j n;exact q0 K0 1 ζ s t x u3 d y u4 h.bi h.cz av ur hmin erz l m u1 u9;exact w0 K4 0 ζ s t x v1 h.bi h.cz u5 u7 h.oddLimit un ay hmin ez ezr l m u1 o;exact q0 K0 2 ζ s t x u3 d y u4 h.bi h.cz u5 ut hmin erz l m j u2;rcases h.zero66 with n|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;rcases h.zero67 with u0|u0|u0|⟨u0,v2⟩|u0|u0|u0;exact FQ.f1 Y8 1 j u0;exact FQ.f3 Y1 0 o u0;exact q0 K0 3 ζ s t x u3 d h.bi h.cz u5 ut hmin ezr erz hz.hw l m j u0;exact w0 K4 1 ζ s t x u3 y h.bi h.cz u5 h.oddLimit ut yn hmin ezr erz l m j v2;exact q0 K0 4 ζ v0 s t x u3 y u8 h.bi h.cz ut hmin erz l m j u2 u0;exact w0 K4 2 ζ s t x u3 y h.bi h.cz u5 h.oddLimit ut yn hmin ezr erz l m j u0;exact w0 K4 3 ζ s t x u3 y h.bi h.cz u5 h.oddLimit ut yn hmin ezr erz l m j u0;rcases h.zero67 with u0|u0|u0|⟨u0,v2⟩|u0|u0|u0;exact FQ.f1 Y8 1 j u0;exact FQ.f3 Y1 0 o u0;exact q0 K0 5 ζ s t x u3 d y h.bi h.cz ut hmin ezr erz l m j n u0;exact q0 K0 6 ζ s t x d y u4 h.bi h.cz ut ue hmin erz l m j n v2;exact q0 K0 7 ζ s t x d y u4 u8 h.bi h.cz ut hmin erz l m j u2 u0;exact q0 K0 8 ζ s t x d y u4 h.bi h.cz ut ue hmin erz l m j n u0;exact q0 K0 9 ζ v0 s t x d y u4 h.bi h.cz ut hmin erz l m j n u0;exact q0 K0 10 ζ s t x y u8 h.bi h.cz re ut ue hmin erz l m j u6 u2;rcases h.zero67 with n|n|n|⟨n,u9⟩|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;exact q0 K0 11 ζ s t x u3 d y u4 h.bi h.cz u5 ut hmin erz l m j n;exact q0 K0 12 ζ s t x d y u4 h.bi h.cz u5 ut ue hmin erz l m j u9;exact q0 K0 13 ζ s t x u3 d y u4 h.bi h.cz ut hmin erz l m j u2 n;exact q0 K0 14 ζ s t x d y u4 h.bi h.cz u5 ut ue hmin erz l m j n;exact q0 K0 15 ζ v0 s t x d y u4 h.bi h.cz u5 ut hmin erz l m j n;rcases h.zero67 with n|n|n|⟨n,u9⟩|n|n|n;exact FQ.f1 Y8 1 j n;exact FQ.f3 Y1 0 o n;exact q0 K0 11 ζ s t x u3 d y u4 h.bi h.cz u5 ut hmin erz l m j n;exact q0 K0 12 ζ s t x d y u4 h.bi h.cz u5 ut ue hmin erz l m j u9;exact q0 K3 0 ζ s t x u3 d y u4 h.bi h.cz ut hmin erz l m j u2 n;exact q0 K0 14 ζ s t x d y u4 h.bi h.cz u5 ut ue hmin erz l m j n;exact q0 K0 15 ζ v0 s t x d y u4 h.bi h.cz u5 ut hmin erz l m j n;rcases h.noGPay with u1|⟨u1,v3⟩|u1;exact FQ.f9 Ka 1 u3 y h.q.hv.2 h.b0 h.so hmin az hz.hw l u1;rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;exact q0 K3 1 ζ s t x u3 d y u4 h.bi h.cz v6 av hmin ezr erz l m o;rcases h.zeros60 with ⟨j,o⟩|⟨j,o⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩|⟨j,o,u6,u2⟩;exact q0 K3 2 ζ s t x u3 y u8 h.bi h.cz av hmin ez ezr erz l m u1 o;exact q0 K3 3 ζ s t x v1 d h.bi h.cz u5 u7 un hmin ez ezr l m u1 o;exact q0 K3 4 ζ s t x u3 d y u4 h.bi h.cz u5 ut hmin erz l m j u2;exact q0 K3 5 ζ s t x v1 d y h.bi h.cz u5 u7 un hmin ezr erz l m u2;exact q0 K3 6 ζ s t x y u8 h.bi h.cz ut ue hmin ezr erz l m j u6 u2;exact q0 K3 7 ζ s t x v1 d h.bi h.cz u5 u7 un hmin ez ezr l m u1 u2;exact q0 K3 8 ζ s t x v1 d h.bi h.cz u5 u7 un hmin ez ezr erz l m u2;rcases h.noGPay with u1|⟨u1,v3⟩|u1;exact FQ.f9 Ka 2 u3 y h.q.hv.2 h.b0 h.so hmin az hz.hw l u1;rcases h.cash67 with j|⟨j,o⟩;exact FQ.f1 Y8 0 u1 j;exact q0 K3 9 ζ s t x u3 d y u4 h.bi h.cz v6 av hmin ezr erz l m o;exact q0 K3 10 ζ s t x u3 y u8 h.bi h.cz u7 av hmin ez ezr erz l m u1;exact j0 Kk 0 ζ s t x d h.bi h.cz v0 ut uv uk hmin ez kz kwz l m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.pay.pole.1
  have d:=h.q.hv.2
  have u0:=h.pay.floor
  have u1:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,o⟩|⟨j,l,o⟩|⟨j,l⟩
  ·rcases hf with m|m
   ·by_cases tt:0<T
    ·exact LB fun ζ=>w0 K4 4 ζ h.q.hc n s t d x h.q.hK h.b0 h.so h.cz u0 av uk hmin hg l m (h.pay.fixed67 tt)
    ·exact LB fun ζ=>w0 K4 5 ζ h.q.hc n s t d x h.q.hK h.bi h.cz u0 av uk hmin hg lf l m (le_of_not_gt tt)
   ·exact LB fun ζ=>w0 K4 6 ζ h.q.hc n s t x h.q.hv.1 h.q.ha h.b0 h.so h.cz u1 y av hmin hg j l m
  ·rcases hf with m|m;exact LB fun ζ=>q0 K3 11 ζ h.q.hc n s t x d h.b0 h.so h.cz u1 y uv hmin hg j l m;exact LB fun ζ=>w0 K4 7 ζ h.q.hc n s t x h.q.hv.1 h.q.ha h.b0 h.so h.cz u1 y av hmin hg j l m
  ·exact LB fun ζ=>q0 K3 12 ζ n s t x h.b0 h.so h.cz u1 y uv cm hmin ie gr her j o
  ·exact LB fun ζ=>w0 K4 8 ζ n s t x d h.bi h.cz y u0 uv av cm hmin gr her hw j o
  ·exact LB fun ζ=>w0 K4 9 ζ n s t x h.bi h.cz y u0 uv av cm hmin ie gr her hw j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have n:=h.q.hi
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact FQ.f19 Kd 0 ζ s l n d h.q.ha h.b0 h.so h.cz m x av hmin hg hs hX lmu wax0 wax1 j;exact w0 K4 10 ζ s l n h.b0 h.so h.cz m x uv hmin hg ie hs lmu xmu wax0 wax1 j
   ·rcases nu with j|j;exact FQ.f19 Kd 1 ζ s l n d h.q.ha h.b0 h.so h.cz m x av hmin hg hs wax0 wax1 wax2 wax3 j;exact w0 K4 11 ζ s l n h.q.hv.2 h.b0 h.so h.cz m x uv hmin hg hs wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact FQ.f19 Kd 2 ζ s l n d h.q.ha h.b0 h.so h.cz m x av hmin hg hs lmu xmu wax0 wax3 j;exact w0 K4 12 ζ s l n h.b0 h.so h.cz m x uv hmin hg ie hs lmu xmu wax0 wax3 j
   ·rcases h.vCases with j|⟨j,u3,u4,u5,u6,u1⟩
    ·rcases step53 w 0 with o|o;exact q0 K3 13 ζ s n h.bi h.cz m x un uk ue hmin hk g0x0 wax0 wax1 wax2 j o;rcases h.uCases with u0|⟨u0,u2,u7,u8,u9⟩;exact q0 K3 14 ζ s l d h.b0 h.so h.cz m x re hmin hs g0x0 wax0 wax1 wax2 o u0;exact q0 K3 15 ζ s l n h.bi h.cz m uk ur hmin hk g0x0 wax0 wax1 wax2 j u0 u2
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact FQ.f2 Y23 0 l vr o;exact q0 Kl 0 ζ s l n h.b0 h.so h.cz m x hmin hs g0x0 wax0 wax1 wax2 j u1 o
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact FQ.f19 Kd 3 ζ l n d h.q.ha h.b0 h.so h.cz m x av cm hmin hs hL hX lmu g0x0 y j;exact w0 K4 13 ζ l n h.b0 h.so h.cz m ut uv ue cm hmin hs rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have s:=h.q.hX
  have o:=h.q.hL
  have d:=h.q.hc
  have u1:=h.q.hi
  have u2:=h.q.hv.1
  have u4:=high.w2
  have u5:=h.q.ha
  have u7:=h.pay.pos
  have v4:=h.q.hv.2
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f9 Ka 3 u2 v4 u5 h.b0 h.so hmin hg hw l wax0
   ·exact FQ.f9 Ka 4 u2 v4 u5 h.b0 h.so hmin hg hw l wax0
   ·exact w0 K4 14 ζ d s m u2 h.b0 h.so h.cz u7 ut av hmin hg la hw l wax0 wax1 wax2
   ·rcases h.uCases with j|⟨j,n,u0,t,v1⟩;exact w0 K4 15 ζ d o s m u1 u5 h.b0 h.cz u7 h.pay.pole.1 av hmin hg la l wax0 wax1 j;exact w0 K5 0 ζ d o s m u1 h.b0 h.so h.cz u7 um uv hmin hg l wax0 wax1 n u0
   ·exact w0 K5 1 ζ d m u1 u2 h.b0 h.so h.cz u7 ut av hmin hg la l wax0 wax1 wax2 wax3
   ·exact w0 K5 2 ζ d o m u1 u2 h.b0 h.so h.cz u7 ut av hmin hg la l wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;exact w0 K5 3 ζ d s m u1 h.bi h.cz v5 uv av hmin lm l u4 g0x0 wax0 wax1 wax2 u3;exact w0 K5 4 ζ d s m u2 u5 h.bi h.cz ut hmin l u4 g0x0 wax0 wax1 wax2 j u0 t;rcases h.vCases with x|⟨x,u3,v2,u8,v9,y2⟩;rcases step53 r 1365 with u6|u6;exact FQ.f7 Kc 0 m u5 hmin hg lm n x u6;rcases splitMultiple53 hkpe (by decide) 427 with u9|u9;exact FQ.f9 Ka 5 u1 u5 lm l u4 g0x0 wax0 n u6 u9;rcases splitMultiple53 hgap (by decide) 342 with v3|v3;exact w0 K5 5 ζ d s m u1 h.bi h.cz ut lm l g0x0 wax0 wax1 wax2 j t x u9 v3;rcases splitMultiple53 hwke (by decide) 2226 with v6|v6;rcases splitMultiple53 htri (by decide) (-1) with v0|v0;exact FQ.f6 Kg 0 m u5 lm n x v0;exact FQ.f7 Kc 1 m l g0x0 wax0 v3 v6 v0;rcases splitMultiple53 hgre (by decide) 1 with v0|v0;rcases splitMultiple53 h.hd (by decide) 128 with v7|v7;exact FQ.f7 Kc 2 l g0x0 wax0 v3 v6 v7;exact w0 K5 6 ζ d s m u1 h.bi h.cz ut lm l g0x0 wax0 wax1 wax2 j t x v0 v7;exact FQ.f7 Kc 3 m u5 lm l u4 n v0;exact FQ.f6 Kg 1 m u1 u4 u0 x u3;exact w0 K5 7 ζ d s u2 v4 h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 wax2 j n t;exact w0 K5 8 ζ d s m u2 h.bi h.cz ut hmin ie lm l g0x0 wax0 wax1 wax2 j n t
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;exact w0 K5 9 ζ d o s m u1 h.bi h.cz v5 uv av hmin lm l u4 g0x0 wax0 y7 u3;exact w0 K5 10 ζ d o s m u2 u5 h.bi h.cz ut hmin l u4 g0x0 wax0 y7 j u0 t;exact w0 K5 11 ζ d o s m u1 h.bi h.cz ut uv hmin l u4 high.w5 g0x0 wax0 y7 j t;exact w0 K5 12 ζ d o s u2 v4 h.bi h.cz ut hmin ie lm l g0x0 wax0 y7 j n t;exact w0 K5 13 ζ d o s m u2 h.bi h.cz ut hmin ie lm l g0x0 wax0 y7 j n t
    ·rcases h.mains60 high with ⟨j,n⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t⟩|⟨j,n,u0,t,v1⟩|⟨j,n,u0,t,v1⟩;rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 j x;exact w0 K5 14 ζ d o s m u1 h.bi h.cz v5 uv av hmin lm l u4 g0x0 wax1 ge8 u3;exact w0 K5 15 ζ d o s m u2 u5 h.bi h.cz ut hmin l u4 g0x0 wax1 ge8 j u0 t;exact w0 K8 0 ζ d o s m u1 h.bi h.cz ut uv hmin l u4 high.w5 g0x0 wax1 ge8 j t;exact w0 K8 1 ζ d o s m u2 h.bi h.cz ut hmin ie lm l g0x0 wax1 ge8 j n t;exact w0 K8 1 ζ d o s m u2 h.bi h.cz ut hmin ie lm l g0x0 wax1 ge8 j n t
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with j|⟨j,n⟩|j;exact w0 K8 2 ζ o s m u1 u2 h.b0 h.so h.cz u7 ut av hmin la l g0x0 g0x1 y j;exact w0 K8 3 ζ s m u1 u2 h.b0 h.so h.cz u7 ut av hmin la l g0x0 g0x1 y j n;rcases h.mains60 high with ⟨x,u3⟩|⟨x,u3,v2,u8⟩|⟨x,u3,v2,u8⟩|⟨x,u3,v2,u8,v9⟩|⟨x,u3,v2,u8,v9⟩;rcases h.cash67 with u6|⟨u6,v8⟩;exact FQ.f1 Y8 0 x u6;exact w0 K8 4 ζ o s m u1 h.bi h.cz v5 uv av hmin lm l u4 g0x0 g0x1 y j v8;exact w0 K8 5 ζ o s m u2 u5 h.bi h.cz ut hmin l u4 g0x0 g0x1 y j x v2 u8;rcases h.vCases with u6|⟨u6,v8,y3,y4,y5,y6⟩;rcases splitMultiple53 hgre (by decide) 1 with u9|u9;exact w0 K8 6 ζ o s m u1 h.bi h.cz ut hmin lm l g0x0 g0x1 y j x u8 u6 u9;exact FQ.f7 Kc 3 m u5 lm l u4 u3 u9;exact FQ.f6 Kg 1 m u1 u4 v2 u6 v8;exact w0 K8 7 ζ o s m u2 h.bi h.cz ut hmin ie lm l g0x0 g0x1 y j x u3 u8;exact w0 K8 7 ζ o s m u2 h.bi h.cz ut hmin ie lm l g0x0 g0x1 y j x u3 u8
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,n,u0⟩|j;exact w0 K8 8 ζ o s m u1 u2 h.b0 h.so h.cz u7 ut av cm hmin la l g0x0 y j;exact w0 K8 9 ζ m u1 h.b0 h.so h.cz u7 ut av cm hmin lm la l g0x0 y j n u0;exact w0 K8 10 ζ o s m v4 h.bi h.cz v5 ut uv av cm hmin lm l u4 g0x0 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w0 K8 11 ζ o s m u1 h.b0 h.so h.cz u7 ut av hmin lm la l u4 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x799

section ProofsLocalPay72PriceProofG25663x789
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cc:List FQ.C:=[⟨[Xw,X7,X22,X1f,X1fv,Xqu,X1kd],[5,3,3,3,4,1,6]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩,⟨[Xw,X7,X14l,X2rv,Xrw,Xo,X2rw],[7,6,2,-8,3,3,12]⟩]
private theorem Ke:FQ.allOk 6 Cc=true:=by decide +kernel
@[reducible] private noncomputable def Cd:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,X5s,X5t,X1li,X5u],[1,51,43,2,2,1,4,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xqb,X4l,X40,X1as],[14,6,1,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xqb,X4l,X40,X1at],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Xw,Xiz,Xkf,X19b,X1lh,Xxl,X4b,X16t],[14,4,12,8,-3,6,6,12]⟩]
private theorem Kf:FQ.allOk 8 Cd=true:=by decide +kernel
@[reducible] private noncomputable def Ce:List FQ.C:=[⟨[Xpo,X0,X1,X6,X3,Xa,X8,Xk,X1r,Xm,Xf,X2i,X2e,X4,Xj,X18],[1,qD8,338835750,qD5,100,qC3,qH5,127388228,297716085,127404228,342500064,16000,-195494764,qD9,qF9,qE0]⟩,⟨[Xpo,X0,X1n,X3c,X9,X5,Xg,X6,X3,X8,X2,X8l,Xl,Xf,Xgd,Xn5],[6,qC5,qB6,qC4,1306349812,4003089034,875949798,qA6,600,3768300219,1442895747,qB8,2182203610,qJ3,572410826,qB7]⟩,⟨[Xpo,X0,X1n,X3c,Xc,X1,X6,X3,Xa,X8,X2,Xl,X4i,X2i,Xo0,X7c],[4,83794852,119568456,31807964,2051247684,1864959912,qA5,400,55828936,3070489506,850272626,1019233824,1370000256,1700545252,355294037,72277192]⟩]
private theorem Kh:FQ.allOk 15 Ce=true:=by decide +kernel
@[reducible] private noncomputable def Cf:List FQ.C:=[⟨[Xpo,X0,X1n,X3c,X9,X5,Xd,Xg,X6,X3,X10,Xm,Xf,X2r,X5q,X2d,Xf0],[2,qA0,qA1,qA2,1040405257,3533834924,401732410,215777803,qB9,200,qC8,76205463,2359868208,-376900062,qA3,1457920642,qB8]⟩,⟨[Xpo,X0,X1n,X3c,X1,X6,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,X2r,X5q,X5o],[6,qC5,qB6,qC4,1547568854,qA6,600,qJ3,4722839739,488356227,157179444,qB8,3729772464,875949798,-1504877942,qB7,qJ3]⟩,⟨[Xpo,X0,X1n,X3c,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X2r,X5q,X72],[2,qA0,qA1,qA2,56979584,qE8,886106488,291983266,qB9,200,qC8,qB2,qA7,1522434168,qG7,qA3,qC3]⟩,⟨[Xpo,X0,X1n,X3c,X9,X1,Xg,X6,X3,Xs,X8,X2,Xf,X16,X2r,X5q,X54],[2,qA0,qA1,qA2,242001870,qE8,291983266,qB9,200,qC8,qB2,qA7,1079380924,443053244,qG7,qA3,qC3]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X2r,X5q,X2h,X57],[2,qA0,qA1,qA2,qE8,48672448,571127946,qB9,200,qC8,qB2,qA7,964144808,qG7,qA3,152378926,qC3]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,X8,X2,Xf,X2r,X5q,X2v,X2h,X4m],[2,qA0,qA1,qA2,407787162,48672448,710700286,qB9,200,qB2,qA7,964144808,qG7,qA3,qD7,187272011,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X2r,X5q,X2h,X4u],[6,qC5,qB6,qC4,804644466,146017344,qF2,qA6,600,qE9,qD0,qD1,2892434424,-711983166,qB7,317564438,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X2r,X5q,X2h,X59],[12,251384556,358705368,95423892,1609288932,1408613408,3426767676,qB0,1200,qE9,9211468518,2550817878,6343158208,-1423966332,216831576,76839516,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,X6,X3,X8,Xk,Xm,Xf,X2r,X5q,X2v,X83,X54],[17,356128121,508165938,135183847,7374344397,6633390390,355896717,1700,16663239061,5552705241,6390011281,5124383388,-2017285637,307178066,97703838,3140441650,20932651]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X2r,X5q,X83,X57],[1,qD8,qD9,qF9,127704118,24336224,209374510,qD5,100,805717108,174473425,76189463,482072404,qG8,qE0,69786170,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X1i,X6,X3,X8,X2,Xf,X2r,X5q,X2v,X4m],[250,5237178250,7473028500,1987997750,35991634370,36047577760,62619454210,11236320660,5233775250,25000,191905594125,53142039125,135499861880,-29665965250,4517324500,685055114,1059599136]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X2r,X5q,X83,X4u],[6,qC5,qB6,qC4,766224708,146017344,1395819400,qA6,600,4764516478,1116626720,317564438,2892434424,-711983166,qB7,qE9,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,X8,X2,X1r,Xf,X2r,X5q,X83,X59],[12,251384556,358705368,95423892,1811594096,1408613408,3349928160,qB0,1200,9249888276,2512398120,76839516,6343158208,-1423966332,216831576,qE9,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X5,X1i,X6,X3,X8,X1e,X2,X1r,Xf,X2r,X5q,X2z,X73],[1,qD8,qD9,qF9,163972564,32000,qD5,100,834660082,46761307,145530451,134075411,551890574,qG8,qE0,104663255,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,X2r,X5q,X54],[2,qA0,qA1,qA2,685055114,qE8,886106488,291983266,qB9,200,qC8,qB2,qA7,1522434168,qG7,qA3,qC3]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X2r,X5q,X57],[1,qD8,qD9,qF9,57917948,24336224,209374510,qD5,100,69786170,805717108,174473425,76189463,482072404,qG8,qE0,qD7]⟩]
private theorem K1:FQ.allOk 16 Cf=true:=by decide +kernel
@[reducible] private noncomputable def Cg:List FQ.C:=[⟨[Xpo,X0,X1n,X3c,X9,X1,X5,Xg,X6,X3,X8,X2,Xf,X2r,X5q,X2t,X4m],[22,460871686,657626508,174943802,626775424,3369080062,2768554368,6282407406,460572222,2200,16887692283,4676499443,11722171608,-2610604942,397524556,qK5,111657872]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X2r,X5q,X4u],[6,qC5,qB6,qC4,487080028,146017344,1395819400,qA6,600,qE9,4764516478,1116626720,317564438,2892434424,-711983166,qB7,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X1,X5,Xg,X6,X3,Xs,X8,X2,X1r,Xf,X2r,X5q,X59],[12,251384556,358705368,95423892,1532449416,1408613408,3349928160,qB0,1200,qE9,9249888276,2512398120,76839516,6343158208,-1423966332,216831576,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X9,X1,X5,Xg,X6,X3,X8,X2,Xf,X2r,X5q,X2y,X4m],[10,qH6,qH7,qK6,389577175,1341074110,1639085640,2855639730,209351010,1000,7676223765,2125681565,5518585740,-1186638610,qH8,20935851,48850319]⟩,⟨[Xpo,X0,X1n,X3c,X9,X5,Xd,Xg,X6,X3,X10,Xm,Xf,Xca,Xro,X2d,Xf0],[2,qA0,qA1,qA2,1040405257,3533834924,401732410,215777803,qB9,200,qC8,76205463,2359868208,-376900062,qA3,1457920642,qB8]⟩,⟨[Xpo,X0,X1n,X3c,X1,X6,X3,Xs,X8,X2,Xr,X8l,Xl,Xm,Xca,Xro,X5o],[6,qC5,qB6,qC4,1547568854,qA6,600,qJ3,4722839739,488356227,157179444,qB8,3729772464,875949798,-1504877942,qB7,qJ3]⟩,⟨[Xpo,X0,X1n,X3c,X9,X1,X5,Xg,X6,X3,Xs,X8,X2,Xf,Xca,Xro,X72],[2,qA0,qA1,qA2,56979584,qE8,886106488,291983266,qB9,200,qC8,qB2,qA7,1522434168,qG7,qA3,qC3]⟩,⟨[Xpo,X0,X1n,X3c,Xc,X1,X5,X6,X3,Xs,X8,Xk,Xm,Xf,Xca,Xro,X2v],[1,qD8,qD9,qF9,104663255,273679751,316319490,qD5,100,209358510,qH5,qA7,qA7,202927724,qG8,qE0,qD7]⟩,⟨[Xpo,X0,X1n,X3c,X5,X1i,X6,X3,X8,X1e,X2,X1r,Xf,Xca,Xro,X2z,X73],[1,qD8,qD9,qF9,163972564,32000,qD5,100,834660082,46761307,145530451,134075411,551890574,qG8,qE0,104663255,qD7]⟩,⟨[Xpo,X0,X1n,X3c,Xc,X1,X6,X3,Xs,X8,Xk,X8l,Xl,Xm,Xca,Xro,X2t],[25,523717825,747302850,198799775,1676253440,13526780263,523377525,2500,12432894880,24199895501,2735187353,12702826,9979185510,6758014545,-2903082395,451732450,155411186]⟩,⟨[Xpo,X0,X1n,X3c,Xc,X1,X6,X3,Xs,X8,Xk,Xl,Xm,Xf,Xca,Xro,X2y],[1,qD8,qD9,qF9,141838065,376077281,qD5,100,488503190,qH5,145991633,241969870,285563973,63355384,qG8,qE0,qD7]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X1,Xd,X4a,X6,X4,X8,X2,X8z,X1f7,X1wn,X31,X2lb],[6,qC5,qB6,qC4,3729742464,3456647894,5638851504,qJ3,qA6,600,3768300219,1442895747,qB8,qB7,875949798,1836252666,34808926]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X7,Xe,X4,Xa,X8,X2,X7s,X43,Xh,X2r,X9l,X2g],[2,qA1,qA2,2501514418,1202683534,186463174,228333376,200,qB8,qB2,qA7,qA0,1587025208,qK7,16411306,qA3,1078606002]⟩,⟨[Xfy,X3a,X3w,Xc,X1,Xd,X7,Xe,X4,Xa,X8,X2,X7s,X46,Xpt,X1ed,X17v],[2,qA1,qA2,1026811548,2281289536,qK7,186463174,228333376,200,qB8,qB2,qA7,qA0,570186796,508419206,92004482,qA3]⟩,⟨[Xfy,X0,X1,X6,X4,Xa,X8,Xk,X1w,X1r,Xv,X31,Xmr,Xtd,X11y,Xi,X4b],[1,qD8,211431522,qD5,100,qC3,qH5,342500064,21000,767615377,-195489764,306042111,qD9,qF9,qE0,939808584,342479064]⟩,⟨[Xfy,X0,Xc,X5,X7,Xe,X4,Xa,X8,X2,X1d,X31,Xmr,Xtd,X11y,X92,X25],[2,qA0,1535230754,1190928340,153640562,195510764,200,qB8,qB2,qA7,572125613,612084222,qA1,qA2,qA3,qF3,302903131]⟩]
private theorem K2:FQ.allOk 16 Cg=true:=by decide +kernel
@[reducible] private noncomputable def Ch:List FQ.C:=[⟨[Xfy,X0,Xc,X7,Xe,X4,Xa,X8,X1e,X2,X1d,X31,Xmr,Xtd,X11y,Xi,X5l],[2,qA0,456624752,153640562,195510764,200,qB8,qB2,1078606002,qA7,32822612,612084222,qA1,qA2,qA3,qK7,1315005872]⟩,⟨[Xfy,X0,Xc,X1,X7,Xe,X4,Xa,X8,X1d,X31,Xmr,Xtd,X11y,X1j,Xo,X9y],[1,qD8,228312376,657502936,76820281,97755382,100,qC3,qH5,16411306,306042111,qD9,qF9,qE0,483141832,qA7,qH9]⟩]
private theorem Ki:FQ.allOk 16 Ch=true:=by decide +kernel
@[reducible] private noncomputable def Ci:List FQ.C:=[⟨[Xfy,X3a,X3w,Xc,X12,X6,X4,X8,X1g,Xk,X1w,X7s,X43,Xh,X8z,X1f7,X2g,X1mz],[2,qA1,qA2,4478132689,17404463,qB9,200,1876301026,17404463,211741138,1104053784,qA0,2732101012,1879617168,3503335,qA3,1651143904,1080689230]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X1,Xd,X6,X4,X8,X1g,Xk,Xq,X1w,X1f7,X1wn,X31,X1n0],[1,qD8,qD9,qF9,384350766,962258123,925851350,qD5,100,qH5,qC3,126722261,qC3,509986872,qE0,369307377,306042111,3503335]⟩,⟨[Xfy,X3a,X3w,Xc,X1,Xd,X4a,X6,X4,X8,X1g,X2,Xq,X8z,X1f7,X2g,Xno,X1s],[4,119568456,31807964,3035652582,2126569534,3724425410,2208107568,qA5,400,2912502795,34808926,840099257,34808926,7006670,72277192,1140909348,-1141445104,-83794852]⟩,⟨[Xfy,X3a,X3w,Xc,X1,Xd,X4a,X6,X4,X8,X1g,X2,Xq,X8z,X1f7,X2g,Xj3,X2n],[12,358705368,95423892,9106957746,6379708602,11173276230,6624322704,qB0,1200,8737508385,104426778,2520297771,104426778,21020010,216831576,3422728044,-3340540460,83794852]⟩,⟨[Xfy,X3a,X3w,Xc,X1,Xd,X6,X4,X8,X1g,Xk,Xq,X1w,X8z,X1f7,X2g,Xrh,Xoj],[2,qA1,qA2,1517826291,1063284767,1862212705,qB9,200,1876301026,17404463,263954527,17404463,1104053784,3503335,qA3,570454674,528825126,qA0]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X7s,X43,Xb3,X1f7,X6j],[10,qH7,qK6,7676153770,3339211354,2718823694,2010921872,qJ4,1000,qC8,qJ5,qJ6,qK8,qH6,3620702032,79280591,qH8,3235818006]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X7s,X43,X2r,X9l,X6j],[10,qH7,qK6,7676153770,3339211354,2718823694,2010921872,qJ4,1000,qC8,qJ5,qJ6,qK8,qH6,3620702032,621359531,qH8,3235818006]⟩,⟨[Xfy,X3a,X3w,Xc,X1,Xd,X6,X4,X8,X1g,X2,Xq,X7s,X46,Xpt,X4r,X1lk,X9r],[2,qA1,qA2,1338888328,2944489990,1851702700,qB9,200,1577116455,qB8,383264611,qB8,qA0,570186796,168427958,1019973744,153584318,qA3]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X6,X4,X8,X1g,X2,Xq,X7s,Xh,X46,Xpt,X4r,Xg9,X9l],[2,qA1,qA2,3190591028,2944489990,qB9,200,1577116455,qB8,383264611,qB8,qA0,1851702700,570186796,168427958,1019973744,153584318,qA3]⟩,⟨[Xfy,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X43,X1d,Xj,Xte,X1dk,X28k,X3m],[2,qA0,1535230754,236399870,153640562,195510764,200,qB8,1960381066,116011038,qK7,1545127782,32822612,qA1,qA2,qH9,qA3,qH9]⟩,⟨[Xfy,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X43,X1d,X1dl,Xla,X18,X28l,X3m],[2,qA0,1535230754,236399870,153640562,195510764,200,qB8,1960381066,116011038,qK7,1545127782,32822612,qH9,qA1,qA2,qA3,qH9]⟩,⟨[Xfy,X0,Xc,X1,X7,Xe,X4,Xa,X8,Xk,Xr,X43,X1d,X1o7,Xla,X16b,X11y,X3m],[2,qA0,1535230754,236399870,153640562,195510764,200,qB8,1960381066,116011038,qK7,1545127782,32822612,qH9,qA1,qA2,qA3,qH9]⟩,⟨[Xfy,Xc,X1,X7,Xe,X4,Xa,X8,X2,X1r,X7s,X1d,X3o,X18q,Xs6,Xh3,X4wi,X3m],[1,653987290,359770851,76820281,97755382,100,qC3,824436420,155754113,113628087,qD8,16411306,241570916,qD9,qF9,83114598,qE0,92051999]⟩,⟨[Xfy,X0,X3w,Xc,X5,X12,X7,X4,Xa,X8,X2,X43,X39,X7k,Xn,Xca,Xj,X14k],[2,qA0,qA2,1035229254,120388832,175135563,958132798,200,qB8,qB2,qA7,738189904,500001500,139867309,-675137063,152245368,qA1,qA3]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X5,X12,X7,X4,Xa,X8,X2,X43,X39,Xn,Xsm,X7t,X2c1],[2,qA0,qA1,qA2,1314963872,120388832,315002872,958132798,200,qB8,qB2,qA7,1017924522,500001500,-815004372,152245368,qA3,279734618]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X1,X7,X4,Xa,X8,X2,Xq,X43,X39,Xn,Xsm,X7t,X2c2],[2,qA0,qA1,qA2,1024702736,290261136,813002230,200,qB8,1790053209,170327857,169872304,582532818,427436216,-597308520,115962726,qA3,83091802]⟩]
private theorem K6:FQ.allOk 17 Ci=true:=by decide +kernel
@[reducible] private noncomputable def Cj:List FQ.C:=[⟨[Xfy,X0,Xc,X1,X12,X7,X4,Xa,X8,X2,Xq,X43,X39,Xn,X1av,Xj,Xte,Xdt],[10,qH6,5455880888,1118938472,498550812,4231194754,1000,qC8,qJ5,qJ6,qK8,3411214902,qJ4,-3235818006,621359531,qH7,qK6,qH8]⟩,⟨[Xfy,X0,X3a,Xc,X1,X12,X7,X4,Xa,X8,X2,Xq,X43,X39,Xn,Xu4,X18,Xsn],[10,qH6,qH7,5455880888,1118938472,498550812,4231194754,1000,qC8,qJ5,qJ6,qK8,3411214902,qJ4,-3235818006,621359531,qK6,qH8]⟩,⟨[Xfy,X0,X3w,Xc,X6,X4,Xr,Xq,Xh,X15,Xn,Xu,X31,X50,Xj,X9r,X2d,Xb4],[3,62846139,23855973,1662143765,62805303,300,237600603,206363772,599603877,1030947733,3095837937,443964375,2986011275,-565350093,89676342,54207894,2186880963,qK5]⟩,⟨[Xfy,X0,X3w,X6,X4,X8,X2,X15,Xn,X31,X50,Xj,X9r,X3u,Xlb,Xi,Xqw,Xs1],[24,502769112,190847784,502442424,2400,18422937036,5101635756,5487727880,21178804628,27751708400,-4412765357,717410736,433663152,167486808,12935041168,22555406016,6259330772,3040752908]⟩,⟨[Xfy,X0,X3w,Xc,X6,X4,X8,X2,Xn,X31,X50,Xj,X9r,X6c,X5p,X3u,Xi,Xi9],[2,qA0,qA2,403520213,qB9,200,qB2,qA7,317102074,qL5,qG7,qA1,qA3,240221429,685965985,qC3,1193651183,748657680]⟩,⟨[Xfy,X0,X3w,Xc,X1,X12,X6,X4,X8,X2,Xn,X31,Xj,X9r,X5p,X3u,Xi,Xi0],[6,qC5,qC4,2845811330,2355914978,1296662152,qA6,600,qD0,qD1,1995334,1840243334,qB6,qB7,879940466,qK5,4758911038,2847932664]⟩,⟨[Xfy,X0,X3w,Xc,X1,X6,X4,X8,Xn,Xu,X31,X50,Xj,X9r,X3u,X1j,X75,Xo],[1,qD8,qF9,767615377,222872278,qD5,100,qH5,158551037,463093707,623144185,qG8,qD9,qE0,qD7,-912566244,88764867,qA7]⟩,⟨[Xfy,X0,X3w,Xc,X1,X12,X6,X4,X8,X2,Xn,X31,X50,Xj,X9r,X6b,Xi,Xi0],[8,167589704,63615928,8374080456,7720885320,583966532,167480808,800,6140979012,1700545252,-1142255892,163825104,858687253,239136912,144554384,55828936,8635047392,7231992564]⟩,⟨[Xfy,X0,X3w,Xc,X5,X6,X4,X8,X2,Xh,X15,Xn,X31,X50,Xj,X9r,X55,X56],[6,qC5,qC4,qG9,qI0,qA6,600,qD0,qD1,5971859370,qH0,qH1,qJ7,-1130700186,qB6,qB7,qF2,qJ8]⟩,⟨[Xfy,X0,X3w,X5,Xd,X6,X4,X8,X2,Xh,X15,Xn,X31,X50,Xj,X9r,X55,X56],[6,qC5,qC4,qI0,qG9,qA6,600,qD0,qD1,3819979496,qH0,qH1,qJ7,-1130700186,qB6,qB7,qF2,qJ8]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X6,X4,Xr,Xq,Xh,X15,Xn,Xu,X31,Xg9,X1cs,X2d,Xb4],[3,62846139,89676342,23855973,1662143765,62805303,300,237600603,206363772,599603877,1030947733,3095837937,443964375,2986011275,565350093,54207894,2186880963,qK5]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X5,X12,X6,X4,X8,X2,Xn,Xu,X31,Xg9,X1cs,X5p,X3u],[2,qA0,qA1,qA2,643741642,487898820,qE8,qB9,200,qB2,qA7,317102074,480442858,qL5,237327722,qA3,445744556,qC3]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X1,X6,X4,X8,X2,Xr,Xn,Xu,X2u,X31,Xg9,X1cs,X6b],[2,qA0,qA1,qA2,1636845700,qE8,qB9,200,1573984731,386396335,77479956,-139572340,520320473,228337207,qL5,237327722,qA3,qC3]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X5,X6,X4,X8,X2,Xh,X15,Xn,X31,Xg9,X1cs,X55,X56],[6,qC5,qB6,qC4,qG9,qI0,qA6,600,qD0,qD1,5971859370,qH0,qH1,qJ7,qL6,qB7,qF2,qJ8]⟩,⟨[Xfy,X0,X3a,X3w,X5,Xd,X6,X4,X8,X2,Xh,X15,Xn,X31,Xg9,X1cs,X55,X56],[6,qC5,qB6,qC4,qI0,qG9,qA6,600,qD0,qD1,3819979496,qH0,qH1,qJ7,qL6,qB7,qF2,qJ8]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X6,X4,Xr,Xq,Xh,X15,Xn,Xu,X31,X9l,Xo1,X2d,Xb4],[3,62846139,89676342,23855973,1662143765,62805303,300,237600603,206363772,599603877,1030947733,3095837937,443964375,2986011275,54207894,565350093,2186880963,qK5]⟩]
private theorem K7:FQ.allOk 17 Cj=true:=by decide +kernel
@[reducible] private noncomputable def Ck:List FQ.C:=[⟨[Xfy,X0,X3a,X3w,Xc,X5,X12,X6,X4,X8,X2,Xn,Xu,X31,X9l,Xo1,X5p,X3u],[2,qA0,qA1,qA2,643741642,487898820,qE8,qB9,200,qB2,qA7,317102074,480442858,qL5,qA3,237327722,445744556,qC3]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X1,X6,X4,X8,X2,Xr,Xn,Xu,X2u,X31,X9l,Xo1,X6b],[2,qA0,qA1,qA2,1636845700,qE8,qB9,200,1573984731,386396335,77479956,-139572340,520320473,228337207,qL5,qA3,237327722,qC3]⟩,⟨[Xfy,X0,X3a,X3w,X5,Xd,X6,X4,X8,X2,Xh,X15,Xn,X31,X9l,Xo1,X55,X56],[6,qC5,qB6,qC4,qI0,qG9,qA6,600,qD0,qD1,3819979496,qH0,qH1,qJ7,qB7,qL6,qF2,qJ8]⟩,⟨[Xfy,X0,X3a,X3w,Xc,X5,X6,X4,X8,X2,Xh,X15,Xn,X31,X9l,Xo1,X55,X56],[6,qC5,qB6,qC4,qG9,qI0,qA6,600,qD0,qD1,5971859370,qH0,qH1,qJ7,qB7,qL6,qF2,qJ8]⟩,⟨[Xfy,X3w,Xc,X1,X12,X7,X4,Xa,X8,X2,Xq,X39,Xn,Xno,X1s,Xdt,X219,Xj],[10,qK6,5455880888,1118938472,498550812,4231194754,1000,qC8,qJ5,qJ6,qK8,qJ4,-3235818006,-3620702032,-209487130,qH8,621359531,qH7]⟩,⟨[Xfy,X3a,X3w,Xc,X6,X4,Xr,Xq,Xh,X15,Xn,Xu,Xno,X1s,Xdt,Xz9,X2d,Xb4],[3,89676342,23855973,1662143765,62805303,300,237600603,206363772,599603877,1030947733,3095837937,443964375,2923165136,-62846139,54207894,565350093,2186880963,qK5]⟩,⟨[Xfy,X3a,X3w,Xc,X5,X12,X6,X4,X8,X2,Xn,Xu,Xno,X1s,Xdt,Xz9,X5p,X3u],[2,qA1,qA2,643741642,487898820,qE8,qB9,200,qB2,qA7,317102074,480442858,1204390944,-41897426,qA3,237327722,445744556,qC3]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X6,X4,X8,X2,X15,Xn,Xno,X1s,Xdt,Xz9,X6b,Xi,X2rz],[6,qB6,qC4,4618553834,804644466,qA6,600,qD0,qD1,1662006508,4567302504,4197139364,-125692278,qB7,711983166,qK5,6476285544,875949798]⟩,⟨[Xfy,X3a,X3w,X5,Xd,X6,X4,X8,X2,Xh,X15,Xn,Xno,X1s,Xdt,Xz9,X55,X56],[6,qB6,qC4,qI0,qG9,qA6,600,qD0,qD1,3819979496,qH0,qH1,5846330272,-125692278,qB7,qL6,qF2,qJ8]⟩,⟨[Xfy,Xc,X1,X12,X7,X4,Xa,X8,X2,Xq,X39,Xn,Xj3,X2n,Xdt,X2c7,Xj,Xte],[30,16367642664,3356815416,1495652436,12693584262,3000,418717020,25355145699,4050570291,1550982936,6660818646,-9707454018,-10652618966,qH6,542078940,1864078593,896763420,238559730]⟩,⟨[Xfy,X3a,X3w,Xc,X5,X12,X6,X4,X8,X1g,X2,X15,Xn,Xu,Xj3,X2n,Xdt,X2c8],[6,qB6,qC4,4022149230,1477000440,302184042,qA6,600,qD0,qJ8,qD1,499799628,1280958246,1778962986,2315175794,qA0,qB7,460752954]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X7,X4,Xa,X8,X2,Xq,X15,X39,Xn,Xu,Xrh,Xoj,Xdt],[42,1255468788,333983622,26095182616,14839251216,7332177846,4200,586203828,39086769825,2081232561,4564420008,2038937174,4105726044,-2553334530,4621159086,408649094,879845946,758910516]⟩]
private theorem K9:FQ.allOk 17 Ck=true:=by decide +kernel
@[reducible] private noncomputable def Cl:List FQ.C:=[⟨[Xfy,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X43,X1d,Xj,Xte,X1fy,X28k,X3n],[20,418974260,qC2,6678422708,5437647388,1536405620,1955107640,2000,qE9,16903430466,2700380194,1033988624,6822429804,2485438124,597842280,159039820,qF3,361385960,qF3]⟩,⟨[Xfy,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X43,X1d,X1fz,Xla,X18,X28l,X3n],[20,418974260,qC2,6678422708,5437647388,1536405620,1955107640,2000,qE9,16903430466,2700380194,1033988624,6822429804,2485438124,qF3,597842280,159039820,361385960,qF3]⟩,⟨[Xfy,X0,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X43,X1d,X1kj,Xla,X16b,X11y,X3n],[20,418974260,qC2,6678422708,5437647388,1536405620,1955107640,2000,qE9,16903430466,2700380194,1033988624,6822429804,2485438124,qF3,597842280,159039820,361385960,qF3]⟩,⟨[Xfy,Xc,X1,X12,X7,Xe,X4,Xa,X8,X2,Xq,X7s,X1d,Xj,Xte,Xyt,Xh3,X1s7,X3n],[20,qC2,6678422708,5437647388,1536405620,1955107640,2000,qE9,16903430466,2700380194,1033988624,418974260,2485438124,64091157,159039820,533751123,7241404064,361385960,qF3]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X7,X4,Xa,X8,X2,Xq,Xux,Xya,X39,Xn,Xno,X1s,Xdt,X218],[10,qH7,qK6,5455880888,1118938472,4231194754,1000,qC8,qJ5,qJ6,qK8,498550812,498550812,qJ4,-3235818006,-3620702032,-209487130,qH8,621359531]⟩,⟨[Xfy,X3a,X3w,Xc,X1,X7,X4,Xa,X8,X2,Xq,Xux,Xya,X39,Xn,Xj3,X2n,Xdt,X2c6],[30,896763420,238559730,16367642664,3356815416,12693584262,3000,418717020,25355145699,4050570291,1550982936,1495652436,1495652436,6660818646,-9707454018,-10652618966,qH6,542078940,1864078593]⟩]
private theorem Kb:FQ.allOk 18 Cl=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x789:Rules53 .g 1024 ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hX
  have y:=h.pay.pole.1
  have o:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u4:=h.limit
  have u6:=h.q.he.1
  have u9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,v0,v1⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩;exact FQ.f15 Kh 0 ζ n o h.bi h.cz h.pay.pos y un ue ezr erz kwz j l v0 v1;rcases h.zeros60 with ⟨u2,u0⟩|⟨u2,u0⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩;exact j0 K1 0 ζ n s t u6 d h.q.hv.2 u1 h.bi h.cz av ezr erz j l u2 u0;exact j0 K1 1 ζ n s t o h.bi h.cz u4 y ut uv rb ez ezr j l u0;exact j0 K1 2 ζ n s t u6 o d u1 h.bi h.cz u4 y ut erz j l u3;rcases h.zero66 with x|x|x|x;exact FQ.f1 Ym 0 u2 x;exact FQ.f3 Y1 0 u0 x;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;exact j0 K1 3 ζ n s t u6 o u1 h.bi h.cz u4 y ut erz hz.hw j l m;exact j0 K1 4 ζ n s t o d u1 h.bi h.cz u4 y ut erz j l x u7;exact j0 K1 5 ζ n s t o d u1 h.bi h.cz y ut erz j l u3 x m;exact j0 K1 6 ζ n s t o d u1 h.bi h.cz u4 y ut erz j l x m;exact j0 K1 7 ζ n s t o d u1 h.bi h.cz u4 y ut erz j l x m;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;exact j0 K1 8 ζ n s t o d h.bi h.cz y un ezr erz j l u3 x m;exact j0 K1 9 ζ n s t o d u1 h.bi h.cz y ut ue erz j l x u7;exact j0 K1 10 ζ n s t o d u1 h.q.ha h.bi h.cz y ut erz j l u3 m;exact j0 K1 11 ζ n s t o d u1 h.bi h.cz y ut ue erz j l x m;exact j0 K1 12 ζ n s t o d u1 h.bi h.cz y ut ue erz j l x m;exact j0 K1 13 ζ n s t d h.q.ha h.bi h.cz y re ut ue erz j l u5 u3;rcases h.noGPay with x|⟨x,u8⟩|x;exact FQ.f8 Kf 0 u6 d h.q.hv.2 h.b0 h.so az hz.hw j x;exact FQ.f1 Ym 0 u2 x;rcases h.zero67 with m|m|m|⟨m,u7⟩|m|m|m;exact FQ.f1 Ym 0 u2 m;exact FQ.f3 Y1 0 u0 m;exact j0 K1 14 ζ n s t u6 o d u1 h.bi h.cz u4 y ut erz j l m;exact j0 K1 15 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l u7;exact j0 K2 0 ζ n s t u6 o d u1 h.bi h.cz y ut erz j l u3 m;exact j0 K2 1 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l m;exact j0 K2 2 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l m;rcases h.zero67 with x|x|x|⟨x,u8⟩|x|x|x;exact FQ.f1 Ym 0 u2 x;exact FQ.f3 Y1 0 u0 x;exact j0 K1 14 ζ n s t u6 o d u1 h.bi h.cz u4 y ut erz j l x;exact j0 K1 15 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l u8;exact j0 K2 3 ζ n s t u6 o d u1 h.bi h.cz y ut erz j l u3 x;exact j0 K2 1 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l x;exact j0 K2 2 ζ n s t o d u1 h.bi h.cz u4 y ut ue erz j l x;rcases h.zeros60 with ⟨u2,u0⟩|⟨u2,u0⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩|⟨u2,u0,u5,u3⟩;exact j0 K2 4 ζ n s t u6 d h.q.hv.2 u1 h.bi h.cz av ezr erz j l u2 u0;exact j0 K2 5 ζ n s t o h.bi h.cz u4 y ut uv rb ez ezr j l u0;exact j0 K2 6 ζ n s t u6 o d u1 h.bi h.cz u4 y ut erz j l u3;exact j0 K2 7 ζ n s t u9 o d h.bi h.cz u4 y un ezr erz j l u3;exact j0 K2 8 ζ n s t d h.q.ha h.bi h.cz y re ut ue erz j l u5 u3;exact j0 K2 9 ζ n s t u9 o h.bi h.cz u4 y un rb ez ezr j l u3;exact j0 K2 10 ζ n s t u9 o h.bi h.cz u4 y un ez ezr erz j l u3;exact FQ.f15 Kh 1 ζ n s t u6 d u1 h.bi h.cz y ut rb ez erz j l;exact FQ.f15 Kh 2 ζ n s t u9 o h.bi h.cz h.pay.pos y ut ez kz kwz j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.pay.pole.1
  have y:=h.q.hi
  have d:=h.pay.floor
  have u1:=h.q.hv.2
  have u5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j⟩|⟨l,j⟩|⟨l,j,u3⟩|⟨l,j,u3⟩|⟨l,j⟩;rcases hf with m|m;rcases splitGap53 h.q.hp (by decide) 1023 with u2|u2;exact q0 K6 0 ζ n s t h.q.ha h.bi h.cz x d un uk cm hg ie lf j m u2;rcases h.bucket hg with o|⟨o,u0⟩|⟨o,u0⟩|⟨o,u0⟩;rcases splitMultiple53 hb0 (by decide) (-49) with u4|u4;exact j0 K2 11 ζ h.q.hc n s t y u1 h.q.hK h.bi h.cz x ut lf j u2 o u4;exact q0 K6 1 ζ h.q.hc n s t y u1 h.bi h.cz x d un av uk j u2 o u4;exact q0 K6 2 ζ n s t y u1 h.q.hK h.bi h.cz x d ut av lf j m o u0;exact q0 K6 3 ζ n s t y u1 h.q.hK h.bi h.cz x d ut av lf j m o u0;exact q0 K6 4 ζ n s t y u1 h.bi h.cz x d un av uk lf j m o u0;exact q0 K6 5 ζ n s t y h.q.ha h.b0 h.so h.cz u5 x ut av cm hg l j m;rcases hf with m|m;exact j0 K2 12 ζ n s t y h.b0 h.so h.cz u5 x ut cm hg ie l j m;exact q0 K6 6 ζ n s t y h.q.ha h.b0 h.so h.cz u5 x ut av cm hg l j m;exact j0 K2 13 ζ n s t y u1 h.b0 h.so h.cz u5 x ut cm gr her l u3;exact q0 K6 7 ζ n s t y u1 h.bi h.cz x d ut av cm gr her hw l u3;exact q0 K6 8 ζ n s t y h.bi h.cz x d ut av cm ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;exact w0 Kb 0 ζ s l x h.q.ha h.b0 h.so h.cz m n ut av hg hs hL hX wax0 wax1 j;exact q0 K6 9 ζ s l x h.b0 h.so h.cz m n un uv hg hs hL hX wax0 wax1 j
   ·rcases nu with j|j;exact w0 Kb 1 ζ s l x h.q.ha h.b0 h.so h.cz m n ut av hg hs wax0 wax1 wax2 wax3 j;exact q0 K6 10 ζ s l x h.b0 h.so h.cz m n un uv hg hs wax0 wax1 wax2 wax3 j
   ·rcases nu with j|j;exact w0 Kb 2 ζ s l x h.q.ha h.b0 h.so h.cz m n ut av hg hs wax0 wax1 wax2 wax3 j;exact q0 K6 11 ζ s l x h.b0 h.so h.cz m n un uv hg hs wax0 wax1 wax2 wax3 j
   ·rcases h.vCases with j|⟨j,u1,u2,u3,u4,u0⟩
    ·rcases step53 w 0 with o|o;exact j0 K2 14 ζ s x h.bi h.cz m n un uk ue hk g0x0 wax0 wax1 wax2 j o;rcases step53 i 0 with d|d;exact j0 K2 15 ζ s l h.q.hv.1 h.b0 h.so h.cz m n ut hs g0x0 wax0 wax1 wax2 o d;exact j0 Ki 0 ζ s l h.b0 h.so h.cz m n re ut hs g0x0 wax0 wax1 wax2 j d
    ·have vr:=hv j
     rcases splitGap53 h.q.hp (by decide) 0 with o|o;exact FQ.f2 Y23 0 l vr o;exact j0 Ki 1 ζ s l x h.b0 h.so h.cz m n hs g0x0 wax0 wax1 wax2 j u0 o
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w0 Kb 3 ζ l x h.q.ha h.b0 h.so h.cz m n ut av cm hs hL hX lmu g0x0 y j;exact q0 K6 12 ζ l x h.b0 h.so h.cz m n ut ue cm hs rv lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hX
  have t:=h.pay.pole.1
  have o:=h.q.hc
  have d:=h.q.hL
  have u1:=h.q.hv.1
  have u2:=h.q.ha
  have u3:=h.q.hi
  have u6:=high.w2
  have u8:=h.pay.pos
  have v1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Kf 1 u1 v1 u2 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Kf 2 u1 v1 u2 h.b0 h.so hg hw l wax0
   ·exact q0 K6 13 ζ o n m u1 u2 h.b0 h.cz u8 t ut hg la hw l wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) 460 with j|j;exact q0 K6 14 ζ o d n m u1 u2 h.b0 h.cz u8 t ut hg la l wax0 wax1 j;exact q0 K6 15 ζ o d n m u3 h.b0 h.cz u8 t ut av hg la l wax0 wax1 j
   ·exact q0 K7 0 ζ o m u3 u2 h.b0 h.cz u8 t ut av hg la l wax0 wax1 wax2 wax3
   ·exact q0 K7 1 ζ o d m u3 u2 h.b0 h.cz u8 t ut av hg la l wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;exact q0 K7 2 ζ o n m h.bi h.cz uv av ie lm l u6 g0x0 wax0 wax1 wax2 j s;rcases splitGap53 h.q.hp (by decide) 340 with u4|u4;exact FQ.f6 Ke 0 m u1 v1 u2 hg lm u4;rcases h.vCases with u5|⟨u5,v4,v8,v9,y0,v6⟩;rcases step53 k 853 with v0|v0;rcases step53 a 0 with v5|v5;exact q0 K7 3 ζ o n h.bi h.cz t ut lm l g0x0 wax0 wax1 wax2 x u4 u5 v0 v5;exact q0 K7 4 ζ o n m h.bi h.cz t ut l g0x0 wax0 wax1 wax2 s u0 x u5 v5;exact q0 K7 5 ζ o n m u3 u2 h.bi h.cz t ut l g0x0 wax1 wax2 u0 x u5 v0;exact q0 K7 6 ζ o n m u3 h.bi h.cz t l u6 g0x0 wax0 wax1 wax2 x u5 v4 v6;rcases h.vCases with u4|⟨u4,u7,v2,u9,v7,y1⟩;rcases step53 k 853 with u5|u5;exact FQ.f8 Kf 3 m lm l g0x0 wax0 s u4 u5;exact q0 K7 7 ζ o n m u3 u2 h.bi h.cz t ut l g0x0 wax0 wax1 wax2 x u4 u5;exact FQ.f6 Ke 1 m u3 u6 u0 u4 u7;exact q0 K7 8 ζ o n m u1 h.bi h.cz t ut ie lm l g0x0 wax0 wax1 wax2 s x;exact q0 K7 9 ζ o n u1 v1 h.bi h.cz t ut ie lm l g0x0 wax0 wax1 wax2 s x
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;exact q0 K7 10 ζ o d n m h.bi h.cz uv av ie lm l u6 g0x0 wax0 y7 j s;exact q0 K7 11 ζ o d n m u1 u2 h.bi h.cz t ut l u6 g0x0 wax0 y7 u0 x;exact q0 K7 12 ζ o d n m u3 h.bi h.cz t ut uv l u6 high.w5 g0x0 wax0 y7 x;exact q0 K7 13 ζ o d n m u1 h.bi h.cz t ut ie lm l g0x0 wax0 y7 s x;exact q0 K7 14 ζ o d n u1 v1 h.bi h.cz t ut ie lm l g0x0 wax0 y7 s x
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x⟩|⟨j,s,u0,x,v3⟩|⟨j,s,u0,x,v3⟩;exact q0 K7 15 ζ o d n m h.bi h.cz uv av ie lm l u6 g0x0 wax1 ge8 j s;exact q0 K9 0 ζ o d n m u1 u2 h.bi h.cz t ut l u6 g0x0 wax1 ge8 u0 x;exact q0 K9 1 ζ o d n m u3 h.bi h.cz t ut uv l u6 high.w5 g0x0 wax1 ge8 x;exact q0 K9 2 ζ o d n u1 v1 h.bi h.cz t ut ie lm l g0x0 wax1 ge8 s x;exact q0 K9 3 ζ o d n m u1 h.bi h.cz t ut ie lm l g0x0 wax1 ge8 s x
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with j|⟨j,s⟩|j;exact w0 Kb 4 ζ d n m u3 h.b0 h.cz u8 t ut av yn ya la l g0x0 g0x1 y j;exact q0 K9 4 ζ n m u3 u2 h.b0 h.cz u8 t ut av la l g0x0 g0x1 y j s;rcases h.mains60 high with ⟨u4,u7⟩|⟨u4,u7,v2,u9⟩|⟨u4,u7,v2,u9⟩|⟨u4,u7,v2,u9,v7⟩|⟨u4,u7,v2,u9,v7⟩;exact q0 K9 5 ζ d n m h.bi h.cz uv av ie lm l u6 g0x0 g0x1 y j u4 u7;exact q0 K9 6 ζ d n m u1 u2 h.bi h.cz t ut l u6 g0x0 g0x1 y j v2 u9;rcases h.vCases with u5|⟨u5,v4,v8,v9,y0,v6⟩;rcases step53 r 1365 with v0|v0;exact FQ.f6 Ke 2 m u2 lm g0x0 u7 u5 v0;exact q0 K9 7 ζ d n m u3 h.bi h.cz t ut lm l g0x0 g0x1 y j u9 u5 v0;exact FQ.f6 Ke 1 m u3 u6 v2 u5 v4;exact q0 K9 8 ζ d n u1 v1 h.bi h.cz t ut ie lm l g0x0 g0x1 y j u7 u9;exact q0 K9 8 ζ d n u1 v1 h.bi h.cz t ut ie lm l g0x0 g0x1 y j u7 u9
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,s,u0⟩|j;exact w0 Kb 5 ζ d n m u3 h.b0 h.cz u8 t ut av yn ya la l g0x0 g0x1 y j;exact q0 K9 9 ζ m u3 u2 h.b0 h.cz u8 t ut av la l g0x0 g0x1 y j s u0;exact q0 K9 10 ζ d n m u1 u2 h.bi h.cz t h.pay.floor ut lm l u6 g0x0 g0x1 y j
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q0 K9 11 ζ d n m u3 h.b0 h.cz u8 t ut av lm la l u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x789

section ProofsLocalPay71PriceProofG25663x624
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x624
