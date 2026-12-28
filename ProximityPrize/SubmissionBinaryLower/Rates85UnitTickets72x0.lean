import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoX
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def Af1:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3042049818) (.sub xv0 xv1)) (.mul (2657061153) xv1)) (.mul (-2556555489) xv2)) (.mul (916938091) xv3)) (.mul (1175308079) (.sub xv4 xv5))) (.mul (-2092230170) xv6)) (.mul (-573584606) (.sub xv7 xv5))) (.mul (40516876) xv8)) (.mul (1326370706) xv6)) (.mul (6000) xv9)) (.mul (-613732856) YKw)) (.mul (100) YKz)) (.mul (55980389) YKy)) (.mul (43313034) YKx)) xk0
def Af2:FQ.R:=.eq YKw (.k 32)
def Af3:FQ.R:=.eq YKw (.mul (2) (.k 32))
def Af4:FQ.R:=.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Agi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3042049818) (.sub xv0 xv1)) (.mul (2657061153) xv1)) (.mul (-2556555489) xv2)) (.mul (916938091) xv3)) (.mul (1175308079) (.sub xv4 xv5))) (.mul (-2092230170) xv6)) (.mul (-573584606) (.sub xv7 xv5))) (.mul (40516876) xv8)) (.mul (6000) xv9)) (.mul (100) YKw)) (.mul (55980389) YKz)) (.mul (43313034) YKy)) xk0
def Agm:FQ.R:=.le (.sub YKw (.k 32)) xv8
def Agn:FQ.R:=.le (.k 32) YKw
def Ago:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) YKx
def Agr:FQ.R:=.le (.mul (2) (.k 32)) YKw
def Ags:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 32))) YKx
def Agt:FQ.R:=.le (.mul (-5) (.k 32)) YKx
def Agw:FQ.R:=.le (.mul (9) (.k 32)) YKx
def AgE:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 32))
def AgF:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 32))
def AgH:FQ.R:=.le (.add (.k 45) xk1) xv3
def AgL:FQ.R:=.eq YKw (.mul (3) (.k 32))
def Aha:Int:=223921556
def Ahb:Int:=173252136
def Ahg:Int:=162067504
def Ahh:Int:=1539954660
def Ahj:Int:=1119607780
def Ahk:Int:=866260680
def Ahl:Int:=24000
def Aho:Int:=810337520
def Ahw:Int:=120000
def Ahx:Int:=2580847279
def AhG:Int:=5962090788
def AhI:Int:=2406893892
def AhP:Int:=-13182772464
def Ah0:Int:=916938091
def Ah1:Int:=12034469460
def Ah6:Int:=14331075468
def Aig:Int:=13182772464
def Ait:Int:=-916938091
def Aiu:Int:=2406845892
def Aiv:Int:=15317189280
def Aiw:Int:=6631302168
def Aix:Int:=17847769956
def Aiy:Int:=7699773300
def AiO:Int:=823923279
def AiP:Int:=1203446946
def AiQ:Int:=6193192092
def AiR:Int:=-810337520
def Ai9:Int:=4666153824
def Aja:Int:=3063437856
def Ajb:Int:=1987363596
def Ajc:Int:=549282186
def Ajd:Int:=1203422946
def Aje:Int:=1185065632
def Ajf:Int:=-14901225328
def AjR:Int:=76743707
def AjS:Int:=10226221956
def AjT:Int:=393580996
def AjU:Int:=14332488996
def AjV:Int:=8998280124
def AjW:Int:=2999426708
def AjX:Int:=24125313440
def AjY:Int:=4584690455
def Ak1:Int:=765859464
def Ak2:Int:=2292863920
def Ak3:Int:=202584380
def Ak4:Int:=3829297320
def Ak5:Int:=4461942489
def Ak6:Int:=2551150478
def Ak7:Int:=2292840661
def Ak8:Int:=1657825542
def Ak9:Int:=3582768867
def Ala:Int:=1002852455
def Alb:Int:=216565170
def Alc:Int:=569191893
def Ald:Int:=14090887808
def Ale:Int:=1076074260
def Alf:Int:=6429658616
def Alg:Int:=4825062688
def Alh:Int:=3358823340
def Ali:Int:=2598782040
@[reducible] def Al3:List FQ.C:=[_c [Yp,Y8] [1,1]]
theorem Al4:FQ.YKv 3 Al3=true:=by decide +kernel
@[reducible] def Al5:List FQ.C:=[_c [AJ,Ao,M1,Tb,AN,MR,Ky] [7,6,8,2,3,3,12],_c [AJ,Ao,Bg,Aw,Er,.eq xv5 (.mul (3) (.k 32)),.le (.sub xv4 xv0) (.mul (2) (.k 31))] [5,3,3,3,1,-4,6]]
theorem Al6:FQ.YKv 6 Al5=true:=by decide +kernel
@[reducible] def Al9:List FQ.C:=[_c [An,AV,Av,Aw,Bx,ID,BB,Bu,.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 32))] [14,6,1,2,2,2,5,-1,1],_c [An,AV,Av,Aw,Bx,ID,BB,Bu,.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 32))] [14,6,1,2,2,2,5,-1,1],_c [An,Ao,Av,CU,ID,.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.k 32),U6,AdM,AL] [32,4,8,8,8,-1,4,20,24],_c [AJ,Du,Dr,.eq xv2 (.mul (2) (.k 32)),Bo,.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub xv7 xv1) xv5)),MS,.le xv7 (.k 45)] [14,4,12,8,6,3,6,12]]
theorem Ama:FQ.YKv 8 Al9=true:=by decide +kernel
@[reducible] def Amf:List FQ.C:=[_c [Agi,AA,An,Av,Bn,Af,Ap,AQ,Gs,Ad,Ak,Aa,Aq,Ar] [2,81033752,2333092912,2052370756,769961330,16000,200,601751473,12000,601711473,2980997394,-1833844182,111960778,86626068],_c [Agi,AA,Jx,An,Av,Bn,Ap,Ay,Gs,Ad,Ak,AR,Hd,.le (.mul (-4) (.k 32)) YKy] [4,Ahg,Aha,Ai9,6511619404,Ahh,400,2406941892,Ahl,AhI,5962026788,64000,Ait,Ahb],_c [Agi,AA,Jx,An,Av,Bn,Ap,Ay,Gs,Ad,Ak,AR,He,.le (.mul (-8) (.k 32)) YKy] [4,Ahg,Aha,Ai9,6511619404,Ahh,400,2406941892,Ahl,AhI,5962026788,64000,Ait,Ahb],_c [Agi,AA,Jx,An,Av,Bn,Ap,AQ,Gs,A1,Ad,Ak,Jd,.le (.mul (-12) (.k 32)) YKy] [4,Ahg,Aha,4666089824,4104677512,Ahh,400,1203470946,Ahl,64000,1203358946,AhG,Ah0,Ahb],_c [Agi,AA,Jx,AP,An,Bn,Af,Ap,Gs,AM,Ae,Am,OE,YV] [4,Ahg,Aha,2883025252,7745155360,354873028,1185081632,400,Ahl,Aiu,5485895428,3591975524,655551671,Ahb]]
theorem Amg:FQ.YKv 13 Amf=true:=by decide +kernel
@[reducible] def Amh:List FQ.C:=[_c [Af1,Jy,AP,An,Ag,A3,Bn,Af,Aq,Gs,Ai,Agm,Agn,Ago,GH] [1,55980389,Ak1,2304346207,1739531224,1329038103,331160467,53828198,100,Ae0,601711473,40516876,737887362,43313034,655551671],_c [Af1,Jy,AP,An,Ao,Af,Aq,AO,Gs,Ai,Agm,Agn,Hd,Wx,GH] [4,Aha,Aja,1811850996,447408936,Ajb,400,130078320,Ahl,2276767572,Ahg,6495651056,AjR,Ahb,4394257488],_c [Af1,Jy,AP,An,Ao,Af,Aq,AO,Gs,Ai,Agm,GV,Hd,Wx,Agr] [4,Aha,Aja,6206108484,447408936,Ajb,400,130078320,Ahl,2276767572,Ahg,4394257488,AjR,Ahb,2101393568],_c [Af1,AP,An,Ao,Af,Aq,Gs,Ai,Agm,Bp,GV,HW,I4,Ags,Ar] [4,897005128,6206108484,414889356,1857285276,400,Ahl,Aiu,Ahg,97558740,Ak2,2068873988,459272491,Ahb,Aha],_c [Af1,Jy,AP,An,Bn,Aq,Ay,Gs,Ai,Agm,GV,HW,AT,Ags,Jd] [4,Aha,2949407884,10628244612,Ahh,400,7819376064,Ahl,AjS,Ahg,Ak2,114029972,AhG,Ahb,1436694499],_c [Af1,Jy,AP,An,Ag,Bn,Aq,Gs,Ai,Agm,GV,HW,AT,ZV,WY] [4,Aha,2949407884,18447620676,7819376064,Ahh,400,Ahl,Aiu,Ahg,Ak2,114029972,AhG,Ah0,Ahb],_c [Af1,Jy,AP,An,Ag,Bn,Aq,Gs,Ai,Agm,GV,HW,AT,Ju,Wx] [4,Aha,2949407884,18447620676,7819376064,Ahh,400,Ahl,Aiu,Ahg,Ak2,114029972,AhG,Ah0,Ahb],_c [Af1,AA,An,Ao,Af,Aq,AQ,Gs,A1,Al,Ac,AF,Af2,Jl,Agw] [2,81033752,1995849219,223704468,993681798,200,520731828,12000,96217923,1010987100,153487414,Alc,1227465712,111960778,86626068]]
theorem Ami:FQ.YKv 14 Amh=true:=by decide +kernel
@[reducible] def Amj:List FQ.C:=[_c [Af1,AA,Az,Bn,Aq,Gs,Ah,Td,SZ,Af2,K7,Ar,WY,AK,QG,Pk] [4,Ahg,2787781600,Ahh,400,AiP,147633960,3591959524,8368984680,Alg,Ait,Aha,Ahb,10078587996,Ajd,AhI],_c [Af1,AA,Jy,Az,Bn,Aq,Gs,Ah,Td,SZ,Af2,Ju,Xh,AK,QG,Pk] [4,Ahg,Aha,2787781600,Ahh,400,AiP,147633960,3591959524,8368984680,Alg,Ah0,Ahb,10078587996,Ajd,AhI],_c [Af1,Jy,Az,Bn,Aq,AB,Ah,Td,SZ,Af3,HE,WQ,AK,AN,Af4,Pk] [4,Aha,2787781600,Ahh,400,Ahl,147633960,3591959524,8368984680,4662995184,-162067504,Ahb,10078587996,AhI,Ah0,AhI],_c [Af1,Jy,AP,An,Av,At,Ao,Af,Aq,Gs,Bd,AM,Agm,Agn,Ago,U3] [3,167941167,2297578392,2687926350,1426668673,1382878301,973173612,2128139607,300,18000,583776712,53804283,121550628,2213662086,129939102,1966655013],_c [Af1,Jy,AP,Av,At,Ao,Af,Aq,Gs,Bd,Agm,Agn,Hd,Wx,U3,AU] [20,Ahj,Aiv,10204601912,9171362644,Aiw,Ah6,AeW,Ahw,4011409820,Aho,14901225328,Ahx,Ahk,Aig,Aix],_c [Af1,Jy,AP,An,At,Bn,Aq,Gs,Bd,Agm,Agn,Hd,Wx,U3,.le (.add (.k 14) xk1) xv3,AK] [8,447843112,6126875712,21256489224,802329964,3079909320,800,48000,1604563928,324135008,228059944,1748892685,346504272,AhI,Ah6,18847879984],_c [Af1,Jy,AP,An,Ao,Af,Aq,AB,Agm,Agn,Hd,Wx,U3,Ab,Bq,AN] [20,Ahj,Aiv,Aix,Aiw,Ah6,AeW,Ahw,Aho,14901225328,Ahx,Ahk,Aig,-6193192092,AhP,Ah1],_c [Af1,AA,AP,An,Ao,Af,Aq,AO,Gs,Ai,Agn,Ac,Ar,.le YKt (.k 32),Agt,AaJ] [1,40516876,Ak1,452962749,111852234,496840899,100,32519580,Ae0,Alc,1583395888,AjR,55980389,Ajc,43313034,Ajc],_c [Af1,AA,AP,An,Ao,Af,Aq,AO,Gs,Ai,Agn,Ac,.le YKt (.mul (2) (.k 32)),I6,Yq,AaJ] [1,40516876,Ak1,452962749,111852234,496840899,100,32519580,Ae0,Alc,1583395888,AjR,Ajc,55980389,43313034,Ajc],_c [Af1,AA,AP,An,Ao,Af,Aq,AO,Gs,Ai,Agn,Ac,.le YKt (.mul (3) (.k 32)),I6,Agw,AaJ] [1,40516876,Ak1,452962749,111852234,496840899,100,32519580,Ae0,Alc,1583395888,AjR,Ajc,55980389,43313034,Ajc],_c [Af1,AP,An,Ao,Af,Aq,Gs,Ai,Al,Agm,Bk,AF,.le (.sub YKt (.k 32)) YKy,Agr,.le (.add (.mul (-3) (.k 32)) (.mul (3) YKt)) YKx,AaJ] [6,1623216064,4106188114,440882283,2750814273,600,36000,638328118,2971940720,243101256,230231121,1388411620,335882334,1022771904,259878204,1115516946],_c [Af1,AA,AP,Av,Ao,Af,Aq,Gs,Bd,Agn,Mn,Aj,SZ,He,Ar,.le (.mul (-9) (.k 32)) YKx] [28,1134472528,6868875828,28168694376,27329575124,8958879416,2800,168000,5615973748,23197805856,14575189164,8676407312,-20191162912,5348467653,1567450892,1212764952],_c [Af1,AA,Jy,AP,An,Av,Ao,Aq,AB,Agn,Mn,SZ,Hf,W7,AN,.le xv4 (.k 29)] [2,81033752,111960778,41196231,122008848,848979810,2211068064,200,12000,1753579682,1490522697,-1490522697,286792303,86626068,AiP,287075751],_c [Af1,AA,Jy,AP,An,Ao,Af,Aq,AB,Agn,Mn,SZ,Hf,W7,AN,.le (.add (.k 29) xk1) xv4] [8,324135008,447843112,2711724354,5581914252,5448353016,1697959620,800,48000,1920439868,3415151358,-3415151358,722679307,346504272,4813787784,3096596046],_c [Af1,AA,Jy,AP,An,Av,Ao,Af,Aq,AO,Agn,SZ,Hf,W7,F4,EI] [20,Aho,Ahj,Aiv,Aix,AiQ,Aiw,Ah6,AeW,Ah1,Ald,AhP,Ahx,Ahk,Ahw,Aig],_c [Af1,AA,AP,An,Av,Ao,Af,Aq,Gs,Bd,Agn,Mn,SZ,Hg,Ar,WQ] [20,Aho,6145826636,8676407312,10204601912,15802664812,5159712824,AeW,Ahw,4011409820,Ald,9171362644,AhP,Ahx,Ahj,Ahk],_c [Af1,AA,Jy,AP,An,Av,Ao,Af,Aq,AB,Agn,Mn,SZ,Hh,Xt,AN] [20,Aho,Ahj,2134416816,4664997492,AiQ,19814074632,1148303004,AeW,Ahw,Ald,Aig,AhP,Ahx,Ahk,Ah1],_c [Af1,AA,Jy,AP,An,Av,Ao,Af,Aq,AO,Agn,SZ,Hh,Xt,F4,EI] [20,Aho,Ahj,Aiv,Aix,AiQ,Aiw,Ah6,AeW,Ah1,Ald,AhP,Ahx,Ahk,Ahw,Aig],_c [Af1,AA,AP,An,Bn,Aq,Bd,Td,OV,Af2,K7,Ar,WY,AK,F4,P0] [20,Aho,AjT,AjU,Aiy,AeW,AjV,AjW,AhG,AjX,-4584690455,Ahj,Ahk,42132829656,7480305456,7480185456],_c [Af1,AA,AP,Av,At,Bn,Aq,Bd,Agn,Td,AS,K7,Ar,WY,Jg,Qy] [4,Ahg,1508053248,14424423160,3863871860,Ahh,400,802281964,3766607008,1555384608,AhG,Ait,Aha,Ahb,Ahl,12887504544],_c [Af1,AA,AP,An,Bn,Aq,Td,SZ,Af2,K7,Ar,WY,AK,Jg,FJ,AN] [4,Ahg,Ale,Ai9,Ahh,400,Ajb,AhG,Alf,Ait,Aha,Ahb,AjS,Ahl,AhI,Aiu],_c [Af1,AA,AP,An,Bn,Aq,AO,Td,OV,Af2,K7,Ar,WY,AK,Jg,EI] [20,Aho,AjT,AjU,Aiy,AeW,12034229460,AjW,AhG,AjX,-4584690455,Ahj,Ahk,51131109780,Ahw,AjV],_c [Af1,AA,Av,Ag,At,Bn,Aq,Gs,Agn,Td,K7,Ar,WY,QG,Pn,Ke] [20,Aho,1075669452,22396325292,45727094412,Aiy,AeW,6017234730,8947530176,5305546824,-4584690455,Ahj,Ahk,6017114730,29810453940,49609265424],_c [Af1,AA,An,Bn,Aq,Gs,SZ,Af2,K7,Ar,WY,AK,QG,VS,Pn,ES] [4,Ahg,10190548636,Ahh,400,AiP,2981045394,8417022212,Ait,Aha,Ahb,10007373968,Ajd,2762197406,218847988,5387939286],_c [Af1,AA,AP,An,Bn,Aq,Gs,Td,SZ,Af2,K7,Ar,WY,AK,QG,FJ] [4,Ahg,Ale,Ai9,Ahh,400,AiP,Ajb,AhG,Alf,Ait,Aha,Ahb,AjS,Ajd,AhI],_c [Af1,AA,AP,An,Bn,Aq,AB,SZ,AS,Af2,K7,Ar,WY,Ab,Bq,AN] [4,Ahg,Aja,5851219456,Ahh,400,Ahl,Aje,4777025156,Alg,Ait,Aha,Ahb,-8881878668,Aje,AhI],_c [Af1,AA,Jy,AP,An,Bn,Aq,Bd,Td,OV,Af2,Ju,Xh,AK,F4,P0] [20,Aho,Ahj,AjT,AjU,Aiy,AeW,AjV,AjW,AhG,AjX,AjY,Ahk,42132829656,7480305456,7480185456]]
theorem Amk:FQ.YKv 15 Amj=true:=by decide +kernel
@[reducible] def Aml:List FQ.C:=[_c [Af1,AA,Jy,AP,Av,At,Bn,Aq,Bd,Agn,Td,AS,Ju,Xh,Jg,Qy] [4,Ahg,Aha,1508053248,14424423160,3863871860,Ahh,400,802281964,3766607008,1555384608,AhG,Ah0,Ahb,Ahl,12887504544],_c [Af1,AA,Jy,AP,An,Bn,Aq,Td,SZ,Af2,Ju,Xh,AK,Jg,FJ,AN] [4,Ahg,Aha,Ale,Ai9,Ahh,400,Ajb,AhG,Alf,Ah0,Ahb,AjS,Ahl,AhI,Aiu],_c [Af1,AA,Jy,AP,An,Bn,Aq,AO,Td,OV,Af2,Ju,Xh,AK,Jg,EI] [20,Aho,Ahj,AjT,AjU,Aiy,AeW,12034229460,AjW,AhG,AjX,AjY,Ahk,51131109780,Ahw,AjV],_c [Af1,AA,Jy,Av,Ag,At,Bn,Aq,Gs,Agn,Td,Ju,Xh,QG,Pn,Ke] [20,Aho,Ahj,1075669452,22396325292,45727094412,Aiy,AeW,6017234730,8947530176,5305546824,AjY,Ahk,6017114730,29810453940,49609265424],_c [Af1,AA,Jy,An,Bn,Aq,Gs,SZ,Af2,Ju,Xh,AK,QG,VS,Pn,ES] [4,Ahg,Aha,10190548636,Ahh,400,AiP,2981045394,8417022212,Ah0,Ahb,10007373968,Ajd,2762197406,218847988,5387939286],_c [Af1,AA,Jy,AP,An,Bn,Aq,Gs,Td,SZ,Af2,Ju,Xh,AK,QG,FJ] [4,Ahg,Aha,Ale,Ai9,Ahh,400,AiP,Ajb,AhG,Alf,Ah0,Ahb,AjS,Ajd,AhI],_c [Af1,AA,Jy,AP,An,Bn,Aq,AB,SZ,AS,Af2,Ju,Xh,Ab,Bq,AN] [4,Ahg,Aha,Aja,5851219456,Ahh,400,Ahl,Aje,4777025156,Alg,Ah0,Ahb,-8881878668,Aje,AhI],_c [Af1,AA,Jy,AP,An,Bn,Aq,Gs,Ai,Bd,Td,SZ,AS,Af2,Wx,Jv] [20,Aho,Ahj,8487761368,22426669368,Aiy,AeW,Ahw,9321930204,904099752,6829427912,19584183984,10226269956,AjX,Ahk,AjY],_c [Af1,Jy,AP,An,Av,Ao,Af,Aq,AB,Mn,SZ,Af3,HE,WQ,AN,AgE] [20,Ahj,2134416816,4664997492,AiQ,19814074632,1148303004,AeW,Ahw,Aig,AhP,Ajf,AiR,Ahk,Ah1,Ahx],_c [Af1,AP,An,Av,Ao,Af,Aq,AB,Mn,SZ,Af3,HE,WQ,AN,AgF,Ar] [20,2134416816,4664997492,AiQ,19814074632,1148303004,AeW,Ahw,Aig,AhP,Ajf,AiR,Ahk,Ah1,Ahx,Ahj],_c [Af1,Jy,At,Bn,Aq,Td,SZ,AS,Af3,HE,WQ,AK,AN,Af4,Jg,.le xv3 (.k 45)] [4,Aha,484481424,Ahh,400,Aja,8705832144,1437931044,7450776784,-162067504,Ahb,4474497780,Aiu,1962356191,Ahl,4181672400],_c [Af1,Jy,AP,An,At,Bn,Aq,Td,SZ,Af3,HE,WQ,AK,AN,Jg,AgH] [6,335882334,2846264099,10695688863,1805170419,2309931990,600,1748892685,3441507636,3326740412,-243101256,259878204,15339332934,3610268838,36000,5501628546],_c [Af1,Jy,An,At,Bn,Aq,AB,Td,SZ,Af3,HE,WQ,AK,AN,Af4,Pn] [12,671764668,9713195356,4285266116,4619863980,AeV,72000,6490612456,16536421808,13988985552,-486202512,519756408,29328815312,7220681676,2750814273,1349850556],_c [Af1,Jy,AP,An,At,Bn,Aq,AB,Td,SZ,Af3,HE,WQ,AK,AN,AgH] [6,335882334,2846264099,10695688863,1805170419,2309931990,600,36000,1748892685,3441507636,3326740412,-243101256,259878204,15339332934,3610340838,5501628546],_c [Af1,Jy,AP,An,Av,Ao,Af,Aq,AO,SZ,Af3,HE,WQ,F4,EI,AgE] [20,Ahj,Aiv,Aix,AiQ,Aiw,Ah6,AeW,Ah1,AhP,Ajf,AiR,Ahk,Ahw,Aig,Ahx],_c [Af1,AP,An,Av,Ao,Af,Aq,AO,SZ,Af3,HE,WQ,F4,EI,AgF,Ar] [20,Aiv,Aix,AiQ,Aiw,Ah6,AeW,Ah1,AhP,Ajf,AiR,Ahk,Ahw,Aig,Ahx,Ahj],_c [Af1,Jy,AP,An,Bn,Aq,AO,Td,OV,Af3,HE,WQ,AK,F4,EI,Af4] [20,Ahj,AjT,AjU,Aiy,AeW,Ah1,AjW,AhG,23314975920,AiR,Ahk,51131109780,Ahw,AjV,AjY],_c [Af1,Jy,AP,An,Ao,Af,Aq,AB,SZ,Af3,HE,WQ,Ab,Bq,AN,AgE] [20,Ahj,Aiv,Aix,Aiw,Ah6,AeW,Ahw,AhP,Ajf,AiR,Ahk,-6193192092,AhP,Ah1,Ahx],_c [Af1,AP,An,Ao,Af,Aq,AB,SZ,Af3,HE,WQ,Ab,Bq,AN,AgF,Ar] [20,Aiv,Aix,Aiw,Ah6,AeW,Ahw,AhP,Ajf,AiR,Ahk,-6193192092,AhP,Ah1,Ahx,Ahj],_c [Af1,Jy,AP,An,Bn,Aq,AB,SZ,AS,Af3,HE,WQ,Ab,Bq,AN,Af4] [4,Aha,Aja,5851219456,Ahh,400,Ahl,Aje,4777025156,4662995184,-162067504,Ahb,-8881878668,Aje,AhI,Ah0],_c [Af1,Jy,AP,An,Av,Ao,Af,Aq,Gs,Bd,Mn,SZ,AgL,Ja,WQ,Oz] [60,Alh,18437479908,26029221936,30613805736,47407994436,15479138472,Ae0,360000,12034229460,27514087932,-39548317392,-43893338464,Aho,Ali,7742541837],_c [Af1,An,At,Ao,Af,Aq,AB,Td,AgL,Ja,WQ,Q5,Ar,AK,AN,Gp] [60,81114250572,11977376688,6711134040,29810453940,Ae0,360000,3992458896,19233460736,Aho,Ali,1151155605,Alh,34151513580,36103408380,41959108944],_c [Af1,AP,An,Av,Ao,Af,Aq,AO,SZ,AgL,Ja,WQ,Q5,Ar,F4,EI] [60,45951567840,53543309868,18579576276,19893906504,42993226404,Ae0,36103408380,-39548317392,-43893338464,Aho,Ali,7742541837,Alh,360000,39548317392],_c [Af1,AP,An,Bn,Aq,AB,SZ,AS,AgL,Ja,WQ,Q5,Ar,Ab,Bq,AN] [12,9190313568,17553658368,4619863980,AeV,72000,3555196896,Ah6,14151053056,Ahg,519756408,-2750814273,671764668,-26645636004,3555196896,7220681676],_c [Af1,Jy,AP,An,Bn,Aq,Gs,Ai,Bd,Td,SZ,AS,AgL,Ja,WQ,NS] [60,Alh,25463284104,67280008104,23099319900,Ae0,360000,27965790612,2712299256,20488283736,58752551952,30678809868,70755265280,Aho,Ali,13754071365],_c [Af1,Jy,AP,An,Ao,Af,Aq,Gs,Bd,Td,Mn,SZ,AS,.le (.mul (4) (.k 32)) YKw,Jm,WQ] [12,671764668,4221483518,9869187570,4052910561,2330482551,AeV,72000,Aiu,1797684055,3171145995,-184939722,1566326448,195821392,486202512,519756408]]
theorem Amm:FQ.YKv 15 Aml=true:=by decide +kernel
@[reducible] def Amr:List FQ.C:=[_c [Af1,AA,AP,An,Av,At,Ao,Af,Aq,Gs,Bd,Agn,Ac,Ar,Qa,Agt,ZH] [5,Ak3,Ak4,Ak5,Ak6,Ak7,Ak8,Ak9,500,30000,Ala,3522721952,Ahx,279901945,AiO,Alb,AiO],_c [Af1,AA,AP,An,Av,At,Ao,Af,Aq,Gs,Bd,Agn,Ac,Qd,I6,Yq,ZH] [5,Ak3,Ak4,Ak5,Ak6,Ak7,Ak8,Ak9,500,30000,Ala,3522721952,Ahx,AiO,279901945,Alb,AiO],_c [Af1,AA,AP,An,Av,At,Ao,Af,Aq,Gs,Bd,Agn,Ac,Km,I6,Agw,ZH] [5,Ak3,Ak4,Ak5,Ak6,Ak7,Ak8,Ak9,500,30000,Ala,3522721952,Ahx,AiO,279901945,Alb,AiO],_c [Af1,AP,An,Av,At,Ao,Af,Aq,Gs,Bd,Agm,Ac,Ar,J9,Agr,.le (.add (.mul (-3) (.k 32)) (.mul (3) YJO)) YKx,ZH] [5,Ak4,Ak5,Ak6,Ak7,Ak8,Ak9,500,30000,Ala,Ak3,Ahx,105674176,174227769,3725306332,Alb,AiO]]
theorem Ams:FQ.YKv 16 Amr=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAoX
open ProximityPrize.SubmissionBinaryLower.uAoX
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10->q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11->q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13->q13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14->q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16->q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19->q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2->q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4->q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5->q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7->q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8->q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9->q9
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem K0o:Rules53 .g 32 ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,j,x0,m⟩|⟨s,j⟩|⟨s,j⟩|⟨s,j⟩|⟨s,j⟩;exact q13 Amg 0 J h.q.hc h.q.hi l h.bi h.so h.cz re ut ezr erz s j m;exact q13 Amg 1 J h.q.hc h.q.hL h.q.hi l h.bi h.cz un ut ezr erz hz.hw s j;exact q13 Amg 2 J h.q.hc h.q.hL h.q.hi l h.bi h.cz un ut ezr erz hz.hw s j;exact q13 Amg 3 J h.q.hc h.q.hL h.q.hi l h.bi h.cz re ut ur ezr erz s j;exact q13 Amg 4 J h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz ut uk ez kwz s j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨s,m⟩|⟨s,m⟩|⟨s,m,x0⟩|⟨s,m,x0⟩|⟨s,m⟩;rcases hf with j|j;exact q14 Ami 0 J t n x h.q.hv.2 h.q.hK h.bi h.so h.cz ut uv cm hg m j;exact q15 Amk 3 J t n x h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av uk cm hg m j;rcases h.far1 hg more s with j|j;rcases hf with o|o;exact q14 Ami 1 J t n x h.b0 h.so h.cz um ut uv cm hg s m o;obtain l|l:=step53 k 14;obtain y|y:=step53 i 0;exact q8 Ama 2 h.q.hv.1 h.q.ha h.b0 h.so hg s o l y;exact q15 Amk 4 J t n h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av cm hg s m o y;rcases h.vCases with y|⟨y,o0,q0,p0,o1,d⟩;exact q15 Amk 5 J t n x h.q.ha h.bi h.cz ut av cm hg s m o l y;exact q15 Amk 6 J t n x h.b0 h.so h.cz h.pay.pole.1 cm hg s m o y o0 d;exact q14 Ami 2 J t n x h.b0 h.so h.cz um ut uv cm gr s m j;rcases id hp with j|⟨j,f0⟩|j;exact q3 Al4 0 s j;exact q14 Ami 3 J n x h.b0 h.so h.cz ut uv cm ef gr a7 s x0 f0;exact q14 Ami 4 J t n x h.bi h.cz un ut uv cm gr a7 hw x0 j;exact q14 Ami 5 J t n x h.q.hv.2 h.bi h.cz ut uv cm gr a7 hw s x0;exact q14 Ami 6 J t n x h.q.hv.2 h.bi h.cz ut uv cm gr a7 hw s m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact q16 Ams 0 J n m l s h.q.ha h.b0 h.so h.cz ut av hg hk hL wax0 wax1 j;exact q15 Amk 7 J n m l h.b0 h.so h.cz um ut uv hg hk hL wax0 wax1 j;rcases nu with j|j;exact q16 Ams 1 J n m l s h.q.ha h.b0 h.so h.cz ut av hg hk wax0 wax1 wax3 j;exact q15 Amk 8 J n m l h.b0 h.so h.cz um ut uv hg hk wax0 wax1 wax3 j;rcases nu with j|j;exact q16 Ams 2 J n m l s h.q.ha h.b0 h.so h.cz ut av hg hk wax0 wax1 wax3 j;exact q15 Amk 9 J n m l h.b0 h.so h.cz um ut uv hg hk wax0 wax1 wax3 j;exact q14 Ami 7 J n l h.b0 h.so h.cz re ut ur ue hk rv g0x0 wax0 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact q16 Ams 3 J m l s h.q.ha h.b0 h.so h.cz ut av cm hk hL lmu g0x0 y j;exact q15 Amk 10 J m l h.b0 h.so h.cz ut uv ue cm hs rv lmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have s:=h.q.hi
  have t:=h.q.hL
  have x:=h.q.hc
  have u0:=h.q.hv.1
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=high.w2
  have v2:=h.q.he.1
  have v3:=h.q.hv.2
  have v4:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,a8,a9,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 Ama 0 u0 v3 u4 h.b0 h.so hg hw m wax0
   ·exact q8 Ama 1 u0 v3 u4 h.b0 h.so hg hw m wax0
   ·exact q15 Amk 11 J x n u0 h.b0 h.so h.cz ut av hg la hw m wax0 wax1 wax2
   ·rcases h.uCases with j|⟨j,f0,k0,m0,b1⟩;obtain o|o:=step53 r 29;exact q15 Amk 12 J x t n s u0 h.b0 h.cz u3 hg la m wax0 wax1 j o;exact q15 Amk 13 J x t n s h.b0 h.so h.cz u3 hg la m wax0 wax1 j o;exact q15 Amk 14 J x t n s u0 h.b0 h.so h.cz um hg m wax0 wax1 f0 k0
   ·exact q15 Amk 15 J x n s u0 h.b0 h.so h.cz ut av hg la m wax0 wax1 wax3
   ·rcases h.uCases with j|⟨j,f0,k0,m0,b1⟩;exact q15 Amk 16 J x t n s u0 h.b0 h.so h.cz u3 hg la m wax0 wax2 j;exact q15 Amk 17 J x t n s u0 h.b0 h.so h.cz um hg m wax0 wax2 f0 k0
   ·rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.ubv high with ⟨o,d⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0,z0⟩|⟨o,d,l0,i0,z0⟩;obtain l|l:=h.byT74 0;exact q15 Amk 18 J x n s h.bi h.cz av lm v4 g0x0 wax0 wax1 wax2 j o l;rcases h.cash67 with c0|⟨c0,o0⟩;exact q1 Afw 0 o c0;obtain e0|e0:=step53 r 21;exact q15 Amk 19 J x n u0 u4 h.bi h.cz av hg lm u6 wax0 wax1 wax2 l e0;rcases h.uCases with d0|⟨d0,v0,f1,k1,l1⟩;exact q15 Amk 20 J x n s h.bi h.cz lm m g0x0 wax0 wax1 wax2 j l e0 d0;exact q15 Amk 21 J x n s h.bi h.cz um lm v4 g0x0 wax0 wax1 wax2 j l f1;obtain l|l:=h.byR74 10;exact q15 Amk 22 J x u0 v3 u4 h.bi h.cz ut hg lm wax0 wax1 wax2 o l0 l;exact q15 Amk 23 J x s h.bi h.cz ut m g0x0 wax0 wax1 wax2 j o d l0 l;obtain l|l:=step53 r 21;exact q6 Al6 0 n u4 hg lm j d l;exact q15 Amk 24 J x n s h.bi h.cz ut lm m g0x0 wax0 wax1 wax2 j o l;exact q15 Amk 0 J x v2 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j o d;exact q15 Amk 0 J x v2 h.bi h.cz ut ie lm m g0x0 wax0 wax1 wax2 j o d;exact q15 Amk 25 J x n s h.bi h.cz u3 m u6 g0x0 wax0 wax1 wax2 j f0 h1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.ubv high with ⟨o,d⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0,z0⟩|⟨o,d,l0,i0,z0⟩;obtain l|l:=h.byT74 0;exact q15 Amk 26 J x t n s h.bi h.cz av lm v4 g0x0 wax0 y7 j o l;rcases h.cash67 with c0|⟨c0,o0⟩;exact q1 Afw 0 o c0;obtain e0|e0:=step53 r 21;exact q15 Amm 0 J x t n u0 u4 h.bi h.cz av hg lm u6 wax0 y7 l e0;rcases h.uCases with d0|⟨d0,v0,f1,k1,l1⟩;exact q15 Amm 1 J x t n s h.bi h.cz lm m g0x0 wax0 y7 j l e0 d0;exact q15 Amm 2 J x t n s h.bi h.cz um lm v4 g0x0 wax0 y7 j l f1;obtain l|l:=h.byR74 10;exact q15 Amm 3 J x t u0 v3 u4 h.bi h.cz ut hg lm wax0 y7 o l0 l;exact q15 Amm 4 J x t s h.bi h.cz ut m g0x0 wax0 y7 j o d l0 l;obtain l|l:=step53 r 21;exact q6 Al6 0 n u4 hg lm j d l;exact q15 Amm 5 J x t n s h.bi h.cz ut lm m g0x0 wax0 y7 j o l;exact q15 Amk 1 J x t v2 h.bi h.cz ut ie lm m g0x0 wax0 y7 j o d;exact q15 Amk 1 J x t v2 h.bi h.cz ut ie lm m g0x0 wax0 y7 j o d;exact q15 Amm 6 J x t n s h.bi h.cz u3 m u6 g0x0 wax0 y7 j f0 h1
    ·exact q15 Amm 7 J x t n s h.bi h.cz ut uv av lm m u6 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.uCases with o|⟨o,d,l0,i0,z0⟩;rcases a8 g0x0 with l|⟨l,h0⟩|l;exact q15 Amm 8 J t n s u0 h.b0 h.so h.cz u3 la m g0x0 g0x1 y o l;exact q15 Amm 9 J n s u0 h.b0 h.so h.cz u3 la m g0x0 g0x1 y o l h0;rcases h.ubv high with ⟨c0,o0⟩|⟨c0,o0,q0,p0⟩|⟨c0,o0,q0,p0⟩|⟨c0,o0,q0,p0,o1⟩|⟨c0,o0,q0,p0,o1⟩;obtain e0|e0:=h.byT74 0;exact q2 Afy 0 o c0 e0;rcases h.cash67 with d0|⟨d0,v0⟩;exact q1 Afw 0 c0 d0;obtain j0|j0:=step53 k 45;exact q15 Amm 10 J t u4 h.bi h.cz lm m u6 g0x0 g0x1 y j o l e0 j0;exact q15 Amm 11 J t n s u4 h.bi h.cz lm m g0x0 g0x1 y j o e0 j0;exact q15 Amm 12 J t s u4 h.bi h.cz u3 lm m g0x0 g0x1 y j o l q0;obtain e0|e0:=step53 k 45;exact q8 Ama 3 n lm m g0x0 j l o0 e0;exact q15 Amm 13 J t n s u4 h.bi h.cz u3 lm m g0x0 g0x1 y j o e0;exact q15 Amk 2 J t v2 h.bi h.cz u3 ie lm m g0x0 g0x1 y j o l o0;exact q15 Amk 2 J t v2 h.bi h.cz u3 ie lm m g0x0 g0x1 y j o l o0;rcases a8 g0x0 with l|⟨l,h0⟩|l;exact q15 Amm 14 J t n s u0 h.b0 h.so h.cz um m g0x0 g0x1 y d l0 l;exact q15 Amm 15 J n s u0 h.b0 h.so h.cz um m g0x0 g0x1 y d l0 l h0;exact q15 Amm 16 J t n s h.bi h.cz um lm v4 g0x0 g0x1 y j d l0 l;rcases a8 g0x0 with o|⟨o,d⟩|o;exact q15 Amm 17 J t n s h.b0 h.so h.cz u3 m g0x0 g0x1 y j f0 h1 o;exact q15 Amm 18 J n s h.b0 h.so h.cz u3 m g0x0 g0x1 y j f0 h1 o d;exact q15 Amm 19 J t n s h.bi h.cz u3 m u6 g0x0 g0x1 y j f0 h1 o
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a9 g0x0 with j|⟨j,f0,k0⟩|j;exact q15 Amm 20 J t n s u0 h.b0 h.so h.cz ut av la m g0x0 g0x1 y j;rcases h.vCases with o|⟨o,d,l0,i0,z0,g1⟩;rcases h.uCases with l|⟨l,h0,s0,t0,d1⟩;obtain c0|c0:=h.byR74 31;exact q6 Al6 1 n u0 v3 u4 lm g0x0 c0;exact q15 Amm 21 J s u4 h.b0 h.so h.cz u3 lm g0x0 g0x1 y j f0 o l c0;exact q15 Amm 22 J n s u0 h.b0 h.so h.cz um m g0x0 g0x1 y j f0 h0 s0;exact q15 Amm 23 J n s h.bi h.cz u3 m u6 g0x0 g0x1 y j f0 o d g1;exact q15 Amm 24 J t n s h.bi h.cz ut uv av lm m u6 g0x0 g0x1 y j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q15 Amm 25 J t n s h.b0 h.so h.cz ut av lm la m u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
