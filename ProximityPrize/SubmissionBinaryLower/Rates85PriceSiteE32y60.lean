import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem a7 {a b:ℤ} (u:a<b->False):b<=a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private def Yp:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2369294217 WN) (.mul 1913947999 QI)) (.mul (-1795588002) QJ)) (.mul 760041308 QH)) (.mul 723810389 WD)) (.mul (-1200958026) QF)) (.mul (-865252984) WO)) (.mul 3623412 QcG)) (.mul 223239870 QS)) (.mul 26172840 QP)) (.mul 79303899 Q4)) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2369294217 WN) (.mul 1913947999 QI)) (.mul (-1795588002) QJ)) (.mul 760041308 QH)) (.mul 723810389 WD)) (.mul (-1200958026) QF)) (.mul (-865252984) WO)) (.mul 3623412 QcG)) (.mul 223239870 QS)) (.mul 26172840 QP)) (.mul 79303899 Q4)) (.mul 25022079 QT)) Qn
private def Ya:FQ.R:=.le (.sub QT QK) QS
private def Yw:FQ.R:=.le QgA Zyu
private def Yo:FQ.R:=.le X9 QCF
private abbrev JH:List FQ.C:=[_c [Vi,Zh] [1,1]]
private theorem JD:FQ.YKv 1 JH=true:=by decide +kernel
private abbrev JI:List FQ.C:=[_c [Qc3,QBe,WP,XM] [3,1,1,2]]
private theorem Jy:FQ.YKv 3 JI=true:=by decide +kernel
private abbrev JO:List FQ.C:=[_c [QY9,Qc3,Xfk,.ge (.mul 2 ZVY) (.add (.mul 3 QNF) QJ),WaE,Zh,Vs4,W1x] [(-4),5,3,1,(-4),3,3,6],_c [QY9,Qc3,QT5,VbX,WaE,Zh,.le Qhe (.mul 2 QkT),.le XgC QW] [(-6),7,(-5),1,(-6),5,9,5],_c [QY9,Qc3,QT5,VbX,WaE,Zh,Q2k,.le Qhe (.mul 2 QqQ)] [(-6),7,(-5),1,(-6),5,5,9]]
private theorem Jz:FQ.YKv 7 JO=true:=by decide +kernel
private abbrev JU:List FQ.C:=[_c [Yp,Qa,Qb,Qj,XQ,Qf,Ql,Qe,Qi,QE,Qd,Qu,Wr] [1,430093475,313906450,1172087122,2827,141439768,26172840,86550723,XRE,3623412,XWH,1200958026,(-477150464)]]
private theorem JB:FQ.YKv 13 JU=true:=by decide +kernel
private abbrev JV:List FQ.C:=[_c [Yp,Za,Qa,Qb,Qh,XQ,Qf,Ql,Qe,Qi,QX,Qd,Qu,QcE,.le QK Qh7] [5,(-643066719),1528189694,2191809931,1685662443,586057696,84921159,130864200,432753615,670978855,18117060,1116199350,4319127687,18117060,643066719],_c [Yp,Za,Qa,Qb,Z1,Qh,Qf,Ql,Qe,Qi,QX,Qd,Qu,QcE,.le Qh7 QNC] [1,(-47203965),422849478,321150447,586057696,571555567,XRE,26172840,86550723,XRE,3623412,XWH,629402459,3623412,47203965]]
private theorem Jt:FQ.YKv 14 JV=true:=by decide +kernel
private abbrev JK:List FQ.C:=[_c [Yb,Za,Qa,Qk,Qj,Qh,Qf,Ql,Qe,Qi,Wm,QE,Qd,QcW,Q6q] [1,(-25022079),343677756,86418546,371471054,800635857,541764764,26172840,86550723,534517940,400322169,3623412,XWH,25022079,161744110],_c [Yb,Za,Qb,Qp,Qc,Qh,Qf,Ql,Qi,QE,Qd,Qch,W1u,QcW,WJ,XeY] [440,(-52513530520),35377934032,130161113328,1883466197,526538065243,164974401888,4872293638,40004980180,1594301280,98225542800,1883466197,1586763255,11009714760,338013672480,41503815760],_c [Yb,Za,Qa,Qk,Qj,Qf,Ql,Qe,Qi,QX,Qd,QcW,Qa2,W5,QwI,Zv] [5,(-108957971),1299949551,2051498466,3458643946,1890062422,130864200,432753615,670978855,18117060,1116199350,2527043409,(-1200966507),1219083567,1209042719,4785706563],_c [Yb,Za,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QE,Qd,QcW,Qa2,W5,QwI,Qyw] [2,(-395067618),1164836992,1734942008,2097271664,587529578,52345680,173101446,268391542,7246824,446479740,1538044008,(-743999925),743999925,571488195,439355537],_c [Yb,Za,Qa,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QX,Qd,QcW,Qa2,QwI,Qyl] [1,303297357,747623337,85210742,366639838,794596837,540556960,26172840,86550723,XRE,3623412,XWH,17775255,3623412,160536306,406361189],_c [Yb,Za,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QE,Qd,QcW,Qa2,W5,QwI,XM] [5,(-108957971),2033381406,3458643946,4803823623,1908179482,130864200,432753615,670978855,18117060,1116199350,2527043409,(-1200966507),1200966507,1209042719,1318066611],_c [Yb,Za,Qb,Ql,Qi,QE,Ya,Qch,Qa2,Qa7,QjG,QdM,VH,QqG,Qr,Zv] [252,(-5060994112),114747246936,5238686571,45934435512,913099824,56256447240,145158987,243763911078,48050953134,79186733827,120580043196,300422688236,1211710122,452488176504,121149072860],_c [Yb,Za,Qb,Ql,Zk,QE,Ya,Qa2,QA,Qa7,QdM,VH,QqG,Qr,Zh,Yw] [159,(-19408596577),72400048662,946329948,11577894803,576122508,35495139330,4497863257,9641605706,87438284037,124726316226,319275212771,3215151612,235354174691,142515294050,44111164059],_c [Yb,Za,Qb,Qh,Qi,QX,Ya,Qch,Qa2,Qa7,QjG,QdM,VH,Qr,Zh,WPh] [3,(-66469709),1366038654,1428241987,921891651,10870236,669719610,78518520,3019983351,559624353,976864865,1454136042,3626218807,5386764006,2420946483,259652169],_c [Yb,Za,Qb,Qh,Ql,Qi,QE,Ya,Qa2,QA,QjG,QdM,VH,QqG,XM,Qhu] [6,(-2669584960),2732077308,8010321266,128186799,1093677036,21740472,1339439220,8789398209,2693382003,2881715668,2857128744,4562362052,28850241,145158987,3830539983],_c [Yb,Za,Qb,Ql,Qi,QX,Ya,Qa2,QdM,VH,QqG,Qr,Z4,QeV,XM,Qan] [2,4748013906,910692436,42728933,364559012,3779509669,446479740,3827593404,952376248,7158662910,9616747,3591176004,4826134361,3772262845,3827895998,7179966678],_c [Yb,Za,Qb,Qp,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,Yw,QD] [830,(-93472862950),377937360940,710617338205,6116329241,91807877270,185289092100,457084387980,4590745825,627559702000,1603917150950,15607127959,779720703455,94815309230,209091203172,150728636824],_c [Yb,Za,Qb,Qp,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,XF9] [390,(-25760907070),177585025020,181359887913,75364318412,5597949345,40414629618,87063549300,182086453836,5789112781,240397220160,608367204110,4609458255,518919432867,41827760298,49215466620],_c [Yb,Za,Qb,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,Qaj,Zh] [10,(-193152730),4553462180,3872059318,213644665,966165052,2232398700,3827593404,241915459,4761881240,11860092290,48083735,17955880020,1002399172,1822795060,724233407],_c [Yb,Za,Qb,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,Qr,Qds,Qaj,VbP,XM] [30,382216510,13660386540,15607127959,785185200,2754243951,6697196100,9751765752,918081317,11400619620,27886879270,53867640060,2862946311,9218916510,2596521690,5905367259],_c [Yb,Za,Qb,Qh,Qi,WX,Ya,Qch,Qa7,QjG,QdM,VH,Qr,Qds,WPh,Zh] [30,(-664697090),13660386540,11262436519,9218916510,2911280991,6697196100,785185200,11636210232,708698597,14541360420,36262188070,53867640060,3019983351,2596521690,27229448181],_c [Yb,Za,Qb,Qh,Ql,Qi,WX,Ya,Qa7,QjG,QdM,VH,Qr,Qds,WPh,XM] [30,382216510,13660386540,15607127959,785185200,9218916510,2754243951,6697196100,9751765752,918081317,11400619620,27886879270,53867640060,2862946311,2596521690,5905367259],_c [Yb,Za,Qb,Qp,Qc,Qe,Qi,QE,Ya,Qa2,QA,QdM,VH,QaW,QaD,Qpk] [9,(-670520247),4098115962,2753149057,1951453044,778956507,1207761939,32610708,2009158830,8440951461,1683181662,5775741486,14647545381,2540210392,6674416313,117777780],_c [Yb,Za,Qb,Ql,Qe,Qi,QX,Ya,Qa7,QjG,QdM,VH,Zt,Qqm,Qr,Zv] [420,(-13735277600),191245411560,5266700178,36351303660,56362223820,1521833040,93760745400,170880076260,9035876690,216867600900,543106779700,41687872206,2862946311,853093759266,393187810768],_c [Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qa7,QjG,QdM,VH,Qqm,Qr,Zh,Qij] [5,(-957700157),2276731090,4466830529,432753615,670978855,18117060,1116199350,2410479492,212067980,3208745270,7552336303,65432100,10286582010,3249725605,877783363],_c [Yb,Za,Qb,Ql,Qe,Qi,QX,Ya,Qa2,Qa7,QdM,VH,Qqm,Qr,ZvX,QcV] [157,87165330993,71489356226,252439702,13588463511,21068736047,93522430409,35048659590,74238949519,59326627933,98230204458,346807284777,1928348089,320474278094,92953554725,147031077776],_c [Yb,Za,Qb,Ql,Qe,Qi,Ya,Qa2,Qa7,QdM,VH,Qqm,Qr,ZRM,VuW,QcV] [157,87165330993,71489356226,252439702,13588463511,21068736047,35048659590,74238949519,59326627933,98230204458,346807284777,1928348089,320474278094,568875684,93522430409,147031077776],_c [Yb,Za,Qb,Qe,Qi,QX,Ya,Qch,Qa2,Qa7,QdM,VH,Qr,Z4,Qyl,WkB] [5,5382353361,2276731090,432753615,670978855,4053027865,1116199350,130864200,4183892065,1102589959,2423560070,11536834221,8977940010,4570958302,8239704314,4034910805],_c [Yb,Za,Qa,Qb,Qe,Qi,Ya,Qch,Qa2,QdM,VH,Qr,Z4,Qyl,Zvi,Vc0] [1,2399578623,1102589959,455346218,86550723,XRE,XWH,26172840,1939368372,484712014,3630474795,1795588002,2457817603,3632602789,3623412,1913195532],_c [Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qch,Qa2,Qa7,QdM,VH,Qr,Zh,QBf] [1,108092079,455346218,215583365,86550723,XRE,3623412,XWH,26172840,29796252,381914424,484712014,1338988251,1795588002,806982161,195372973],_c [Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qa2,QA,Qa7,QdM,VH,Qqm,QY,Vn] [3,(-223506749),1366038654,3927706990,259652169,402587313,10870236,669719610,1568112999,2549481757,622768744,1925247162,4882515127,39259260,(-4025977822),1949835363],_c [Yb,Za,Qb,Qp,Ql,Qe,Qi,QX,Ya,Qq,Qa2,QA,Qa7,QdM,VH,QIg] [476,(-52098315548),216744799768,278984660746,3733849214,41198144148,63877186996,1724744112,106262178120,244947550186,45346857242,82691919505,233813332761,355378283824,907774357804,8724422626],_c [Yb,Za,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qch,QA,Qa7,QjG,W5,QdM,.eq QS QT] [488,(-46020346815),38912262375,388253244948,122114635519,7395355272,42236752824,65487536248,1768225056,5376990648,27443810105,51073982750,20786024972,69503290620,15340115605,(-108941056560)],_c [Yb,Za,Qa,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qa7,QjG,W5,QhZ,Yo,Xey] [30,(-2913413445),11316043482,5362851789,25313297662,7910581701,785185200,2596521690,4025873130,108702360,1671619743,1815875318,5556328314,(-5792482070),2232398700,2066290395],_c [Yb,Za,Qa,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qa2,QjG,W5,QhZ,Yo,QLp] [12,(-338849220),5195065290,1810816767,10793966962,3498556629,314074080,1038608676,1610349252,43480944,3343239486,1729321973,1888207377,(-2316992828),892959480,826516158],_c [Yb,Za,Qa,Qh,Qf,Ql,Qe,Qi,QX,Ya,QA,Qa7,QjG,W5,Yo,Vn6] [18,(-1056116856),9649813710,15664676534,4388825568,471111120,1557913014,2415523878,65221416,3874470378,1787617263,1718018751,612827254,1903703178,47949094,547843026],_c [Yb,Za,Qk,Qh,Qf,Ql,Qe,Qi,QX,Ya,Qch,QA,Qa7,QjG,W5,QiI] [732,(-143390727260),94203909525,581373958202,187321328811,11847464823,63355129236,98231304372,2652337584,102051122420,7311054057,21173269410,66803359230,36711538168,120098006145,61360462420]]
private theorem Jw:FQ.YKv 15 JK=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem Kfj:EvenRules53 32 ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0\/H<=2*(k-r+w)\/2*(k-r+w)<= -H at cost
  rcases cost with t|t|t;exact x5v JB 0 h.q.hi h.bi h.q.hv.1 h.q.hs h.so B A un yn h.q.hc erz t;exact x5w Jt 0 lev h.q.hi h.bi h.q.he.2 h.q.hs h.so B A un ay h.q.hc erz az t;exact x5w Jt 1 lev h.q.hi h.bi h.q.hK h.q.he.2 h.so B A un ay h.q.hc erz az t
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·exact x5u Jw 0 lev h.q.hi h.b0 h.q.hv.1 h.q.he.2 h.so h.pay.pos h.pay.pole.1 un ue yn h.q.hc hg s0
  ·exact x5u Jw 1 lev h.bi h.q.hv.2 h.q.ha h.q.he.2 h.so h.pay.pos un yn h.q.hc h.pay.floor rb hg hw s0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  have M:=h.q.hv.2
  have N:=h.q.hp
  have Q:=h.q.hv.1
  have R:=h.b0
  have S:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1<=w:=high.hw
  rcases ubV hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·obtain s1|s1:=step53 e 0;exact x5u Jw 2 lev K R Q J A B un ay S hg high.eq la s0 s1;obtain s2|s2:=step53 i 0;obtain s3|s3:=ubS N (by decide) 12;exact x5u Jw 3 lev R Q D J A B un yn S hg high.eq la s0 s3;exact x5u Jw 4 lev K R Q D J A B un ay S hg high.eq s0 s3;exact x5u Jw 5 lev R Q D J A B un yn S hg high.eq la s0 s2
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.ubv high.toHigh53 with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩;exact a7 fun O=>FQ.f1 JD 0 s2 s3;obtain s4|s4:=step53 e 0;exact x5u Jw 6 lev I A un yn cm F high.eq high.w5 lm s0 s1 s21 s31 s4;obtain s5|s5:=ubS (ubj a) (by decide) 1;obtain s6|s6:=step53 i 0;obtain s7|s7:=h.byT74 2;exact x5u Jw 7 lev I A av yn cm high.eq high.w2 high.w5 s0 s1 s21 s31 s6 s7;exact x5u Jw 8 lev I D un ay cm F high.eq high.w5 lm s0 s1 s31 s6 s7;obtain s7|s7:=ubS N (by decide) 10;exact x5u Jw 9 lev I D A un yn cm high.eq high.w2 lm s0 s1 s21 s6 s7;exact x5u Jw 10 lev I A un ay cm high.eq s0 s1 s21 s31 s4 s5 s6 s7;obtain s6|s6:=h.byT74 2;rcases h.uCases with s7|⟨s70,s71,s72,s73,s74⟩;exact x5u Jw 11 lev I M A ya cm high.w5 lm s0 s1 s21 s31 s5 s6 s7;obtain s8|s8:=h.byT74 1;exact x5u Jw 12 lev I M D A ya cm high.w5 lm s0 s1 s21 s31 s5 s8;obtain s9|s9:=step53 i 0;exact x5u Jw 13 lev I D A ya cm high.w5 lm s0 s1 s21 s31 s5 s70 s9;exact x5u Jw 14 lev I D A ya cm high.w5 lm s0 s1 s31 s5 s70 s8 s9;obtain s7|s7:=step53 i 0;exact x5u Jw 15 lev I D un ya cm F high.w5 lm s0 s1 s31 s5 s6 s7;exact x5u Jw 16 lev I D A un ya cm high.w5 lm s0 s1 s31 s5 s6 s7
    ·exact x5u Jw 17 lev I M h.q.ha B un yn cm high.eq high.w2 s0 s1 s21 s22 s23
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·obtain s4|s4:=step53 e 0;exact x5u Jw 18 lev I A B un ay cm high.w5 lm s0 s1 s21 s23 s3 s4;obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS N (by decide) 12;obtain s7|s7:=ubS (ubj a) (by decide) 2;obtain s8|s8:=ubS N (by decide) 11;exact x5u Jw 19 lev I D B un ay cm high.w5 lm s0 s1 s23 s3 s5 s8;exact x5u Jw 20 lev I A B un ay cm high.eq high.w5 s0 s1 s23 s3 s7 s8;obtain s8|s8:=step53 a 6;obtain s9|s9:=ubS N (by decide) 11;exact a7 fun O=>FQ.f7 Jz 0 lev D ya lm s1 s5 s7 s9;exact x5u Jw 21 lev I A B un cm high.eq high.w5 s0 s1 s23 s3 s7 s8 s9;exact a7 fun O=>FQ.f7 Jz 1 lev D high.eq high.w5 s1 s5 s6 s8;obtain s7|s7:=ubS (ubj a) (by decide) 4;exact x5u Jw 22 lev I B un ay cm F high.eq high.w5 s0 s1 s3 s4 s6 s7;obtain s8|s8:=step53 a 10;exact x5u Jw 23 lev K I B un cm F high.eq s0 s1 s3 s4 s6 s7 s8;obtain s9|s9:=ubS N (by decide) 13;exact a7 fun O=>FQ.f7 Jz 2 lev D high.eq high.w5 s1 s5 s8 s9;exact x5u Jw 24 lev I D B un ay cm F high.eq high.w5 s0 s1 s3 s5 s9;exact a7 fun O=>FQ.f3 Jy 0 D s21 s3 s5
     ·have s36:1<=e:=by have:=K;omega
      exact x5u Jw 25 lev I D B un ay cm high.eq high.w2 high.w5 s0 s1 s23 s3 s31
    ·exact x5u Jw 26 lev I M A B un ay cm ie high.eq high.w2 high.w5 s0 s1 s23
    ·exact x5u Jw 26 lev I M A B un ay cm ie high.eq high.w2 high.w5 s0 s1 s23
   ·exact x5u Jw 27 lev R D J A B un ay F high.w2 high.w5 lm la s0 s11
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (7) with s2|s2
    ·exact x5u Jw 28 lev K R D J A B un ay high.w5 lm la s1 s11 s2
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (8) with s3|s3
     ·exact x5u Jw 29 lev K R D J A B un ay high.eq lm la s1 s11 s3
     ·exact x5u Jw 30 lev K D J A B un ay cm high.w2 high.w5 lm la s11 s3
   ·exact x5u Jw 31 lev R D J A B un ay cm F high.w2 high.w5 lm la s11
