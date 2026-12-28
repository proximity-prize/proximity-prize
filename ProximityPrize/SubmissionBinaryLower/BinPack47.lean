import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.BinPack01
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
import ProximityPrize.SubmissionBinaryLower.BinPack45
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.BinPack24
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
namespace ProximityPrize.SubmissionBinaryLower
private def Yp:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2369294217 WN) (.mul 1913947999 QI)) (.mul (-1795588002) QJ)) (.mul 760041308 QH)) (.mul 723810389 WD)) (.mul (-1200958026) QF)) (.mul (-865252984) WO)) (.mul 3623412 QcG)) (.mul 223239870 QS)) (.mul 26172840 QP)) (.mul 79303899 Q4)) Qn
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2369294217 WN) (.mul 1913947999 QI)) (.mul (-1795588002) QJ)) (.mul 760041308 QH)) (.mul 723810389 WD)) (.mul (-1200958026) QF)) (.mul (-865252984) WO)) (.mul 3623412 QcG)) (.mul 223239870 QS)) (.mul 26172840 QP)) (.mul 79303899 Q4)) (.mul 25022079 QT)) Qn
private def Ya:FQ.R:=.le (.sub QT QK) QS
private def Yw:FQ.R:=.le QgA Zyu
private def Yo:FQ.R:=.le X9 QCF
private abbrev JH:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem JD:FQ.allOk 1 JH=true:=by decide +kernel
private abbrev JI:List FQ.C:=[⟨[Qc3,QBe,WP,XM],[3,1,1,2]⟩]
private theorem Jy:FQ.allOk 3 JI=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[QY9,Qc3,Xfk,.ge (.mul 2 ZVY) (.add (.mul 3 QNF) QJ),WaE,Zh,Vs4,W1x],[(-4),5,3,1,(-4),3,3,6]⟩,⟨[QY9,Qc3,QT5,VbX,WaE,Zh,.le Qhe (.mul 2 QkT),.le XgC QW],[(-6),7,(-5),1,(-6),5,9,5]⟩,⟨[QY9,Qc3,QT5,VbX,WaE,Zh,Q2k,.le Qhe (.mul 2 QqQ)],[(-6),7,(-5),1,(-6),5,5,9]⟩]
private theorem Jz:FQ.allOk 7 JO=true:=by decide +kernel
private abbrev JU:List FQ.C:=[⟨[Yp,Qa,Qb,Qj,XQ,Qf,Ql,Qe,Qi,QE,Qd,Qu,Wr],[1,430093475,313906450,1172087122,2827,141439768,26172840,86550723,XRE,3623412,XWH,1200958026,(-477150464)]⟩]
private theorem JB:FQ.allOk 13 JU=true:=by decide +kernel
private abbrev JV:List FQ.C:=[⟨[Yp,Za,Qa,Qb,Qh,XQ,Qf,Ql,Qe,Qi,QX,Qd,Qu,QcE,.le QK Qh7],[5,(-643066719),1528189694,2191809931,1685662443,586057696,84921159,130864200,432753615,670978855,18117060,1116199350,4319127687,18117060,643066719]⟩,⟨[Yp,Za,Qa,Qb,Z1,Qh,Qf,Ql,Qe,Qi,QX,Qd,Qu,QcE,.le Qh7 QNC],[1,(-47203965),422849478,321150447,586057696,571555567,XRE,26172840,86550723,XRE,3623412,XWH,629402459,3623412,47203965]⟩]
private theorem Jt:FQ.allOk 14 JV=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[Yb,Za,Qa,Qk,Qj,Qh,Qf,Ql,Qe,Qi,Wm,QE,Qd,QcW,Q6q],[1,(-25022079),343677756,86418546,371471054,800635857,541764764,26172840,86550723,534517940,400322169,3623412,XWH,25022079,161744110]⟩,⟨[Yb,Za,Qb,Qp,Qc,Qh,Qf,Ql,Qi,QE,Qd,Qch,W1u,QcW,WJ,XeY],[440,(-52513530520),35377934032,130161113328,1883466197,526538065243,164974401888,4872293638,40004980180,1594301280,98225542800,1883466197,1586763255,11009714760,338013672480,41503815760]⟩,⟨[Yb,Za,Qa,Qk,Qj,Qf,Ql,Qe,Qi,QX,Qd,QcW,Qa2,W5,QwI,Zv],[5,(-108957971),1299949551,2051498466,3458643946,1890062422,130864200,432753615,670978855,18117060,1116199350,2527043409,(-1200966507),1219083567,1209042719,4785706563]⟩,⟨[Yb,Za,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QE,Qd,QcW,Qa2,W5,QwI,Qyw],[2,(-395067618),1164836992,1734942008,2097271664,587529578,52345680,173101446,268391542,7246824,446479740,1538044008,(-743999925),743999925,571488195,439355537]⟩,⟨[Yb,Za,Qa,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QX,Qd,QcW,Qa2,QwI,Qyl],[1,303297357,747623337,85210742,366639838,794596837,540556960,26172840,86550723,XRE,3623412,XWH,17775255,3623412,160536306,406361189]⟩,⟨[Yb,Za,Qk,Qj,Qh,Qf,Ql,Qe,Qi,QE,Qd,QcW,Qa2,W5,QwI,XM],[5,(-108957971),2033381406,3458643946,4803823623,1908179482,130864200,432753615,670978855,18117060,1116199350,2527043409,(-1200966507),1200966507,1209042719,1318066611]⟩,⟨[Yb,Za,Qb,Ql,Qi,QE,Ya,Qch,Qa2,Qa7,QjG,QdM,VH,QqG,Qr,Zv],[252,(-5060994112),114747246936,5238686571,45934435512,913099824,56256447240,145158987,243763911078,48050953134,79186733827,120580043196,300422688236,1211710122,452488176504,121149072860]⟩,⟨[Yb,Za,Qb,Ql,Zk,QE,Ya,Qa2,QA,Qa7,QdM,VH,QqG,Qr,Zh,Yw],[159,(-19408596577),72400048662,946329948,11577894803,576122508,35495139330,4497863257,9641605706,87438284037,124726316226,319275212771,3215151612,235354174691,142515294050,44111164059]⟩,⟨[Yb,Za,Qb,Qh,Qi,QX,Ya,Qch,Qa2,Qa7,QjG,QdM,VH,Qr,Zh,WPh],[3,(-66469709),1366038654,1428241987,921891651,10870236,669719610,78518520,3019983351,559624353,976864865,1454136042,3626218807,5386764006,2420946483,259652169]⟩,⟨[Yb,Za,Qb,Qh,Ql,Qi,QE,Ya,Qa2,QA,QjG,QdM,VH,QqG,XM,Qhu],[6,(-2669584960),2732077308,8010321266,128186799,1093677036,21740472,1339439220,8789398209,2693382003,2881715668,2857128744,4562362052,28850241,145158987,3830539983]⟩,⟨[Yb,Za,Qb,Ql,Qi,QX,Ya,Qa2,QdM,VH,QqG,Qr,Z4,QeV,XM,Qan],[2,4748013906,910692436,42728933,364559012,3779509669,446479740,3827593404,952376248,7158662910,9616747,3591176004,4826134361,3772262845,3827895998,7179966678]⟩,⟨[Yb,Za,Qb,Qp,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,Yw,QD],[830,(-93472862950),377937360940,710617338205,6116329241,91807877270,185289092100,457084387980,4590745825,627559702000,1603917150950,15607127959,779720703455,94815309230,209091203172,150728636824]⟩,⟨[Yb,Za,Qb,Qp,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,XF9],[390,(-25760907070),177585025020,181359887913,75364318412,5597949345,40414629618,87063549300,182086453836,5789112781,240397220160,608367204110,4609458255,518919432867,41827760298,49215466620]⟩,⟨[Yb,Za,Qb,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,QqG,Qr,Qds,Qaj,Zh],[10,(-193152730),4553462180,3872059318,213644665,966165052,2232398700,3827593404,241915459,4761881240,11860092290,48083735,17955880020,1002399172,1822795060,724233407]⟩,⟨[Yb,Za,Qb,Qh,Ql,WX,Ya,Qa7,QjG,QdM,VH,Qr,Qds,Qaj,VbP,XM],[30,382216510,13660386540,15607127959,785185200,2754243951,6697196100,9751765752,918081317,11400619620,27886879270,53867640060,2862946311,9218916510,2596521690,5905367259]⟩,⟨[Yb,Za,Qb,Qh,Qi,WX,Ya,Qch,Qa7,QjG,QdM,VH,Qr,Qds,WPh,Zh],[30,(-664697090),13660386540,11262436519,9218916510,2911280991,6697196100,785185200,11636210232,708698597,14541360420,36262188070,53867640060,3019983351,2596521690,27229448181]⟩,⟨[Yb,Za,Qb,Qh,Ql,Qi,WX,Ya,Qa7,QjG,QdM,VH,Qr,Qds,WPh,XM],[30,382216510,13660386540,15607127959,785185200,9218916510,2754243951,6697196100,9751765752,918081317,11400619620,27886879270,53867640060,2862946311,2596521690,5905367259]⟩,⟨[Yb,Za,Qb,Qp,Qc,Qe,Qi,QE,Ya,Qa2,QA,QdM,VH,QaW,QaD,Qpk],[9,(-670520247),4098115962,2753149057,1951453044,778956507,1207761939,32610708,2009158830,8440951461,1683181662,5775741486,14647545381,2540210392,6674416313,117777780]⟩,⟨[Yb,Za,Qb,Ql,Qe,Qi,QX,Ya,Qa7,QjG,QdM,VH,Zt,Qqm,Qr,Zv],[420,(-13735277600),191245411560,5266700178,36351303660,56362223820,1521833040,93760745400,170880076260,9035876690,216867600900,543106779700,41687872206,2862946311,853093759266,393187810768]⟩,⟨[Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qa7,QjG,QdM,VH,Qqm,Qr,Zh,Qij],[5,(-957700157),2276731090,4466830529,432753615,670978855,18117060,1116199350,2410479492,212067980,3208745270,7552336303,65432100,10286582010,3249725605,877783363]⟩,⟨[Yb,Za,Qb,Ql,Qe,Qi,QX,Ya,Qa2,Qa7,QdM,VH,Qqm,Qr,ZvX,QcV],[157,87165330993,71489356226,252439702,13588463511,21068736047,93522430409,35048659590,74238949519,59326627933,98230204458,346807284777,1928348089,320474278094,92953554725,147031077776]⟩,⟨[Yb,Za,Qb,Ql,Qe,Qi,Ya,Qa2,Qa7,QdM,VH,Qqm,Qr,ZRM,VuW,QcV],[157,87165330993,71489356226,252439702,13588463511,21068736047,35048659590,74238949519,59326627933,98230204458,346807284777,1928348089,320474278094,568875684,93522430409,147031077776]⟩,⟨[Yb,Za,Qb,Qe,Qi,QX,Ya,Qch,Qa2,Qa7,QdM,VH,Qr,Z4,Qyl,WkB],[5,5382353361,2276731090,432753615,670978855,4053027865,1116199350,130864200,4183892065,1102589959,2423560070,11536834221,8977940010,4570958302,8239704314,4034910805]⟩,⟨[Yb,Za,Qa,Qb,Qe,Qi,Ya,Qch,Qa2,QdM,VH,Qr,Z4,Qyl,Zvi,Vc0],[1,2399578623,1102589959,455346218,86550723,XRE,XWH,26172840,1939368372,484712014,3630474795,1795588002,2457817603,3632602789,3623412,1913195532]⟩,⟨[Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qch,Qa2,Qa7,QdM,VH,Qr,Zh,QBf],[1,108092079,455346218,215583365,86550723,XRE,3623412,XWH,26172840,29796252,381914424,484712014,1338988251,1795588002,806982161,195372973]⟩,⟨[Yb,Za,Qb,Qh,Qe,Qi,QX,Ya,Qa2,QA,Qa7,QdM,VH,Qqm,QY,Vn],[3,(-223506749),1366038654,3927706990,259652169,402587313,10870236,669719610,1568112999,2549481757,622768744,1925247162,4882515127,39259260,(-4025977822),1949835363]⟩,⟨[Yb,Za,Qb,Qp,Ql,Qe,Qi,QX,Ya,Qq,Qa2,QA,Qa7,QdM,VH,QIg],[476,(-52098315548),216744799768,278984660746,3733849214,41198144148,63877186996,1724744112,106262178120,244947550186,45346857242,82691919505,233813332761,355378283824,907774357804,8724422626]⟩,⟨[Yb,Za,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qch,QA,Qa7,QjG,W5,QdM,.eq QS QT],[488,(-46020346815),38912262375,388253244948,122114635519,7395355272,42236752824,65487536248,1768225056,5376990648,27443810105,51073982750,20786024972,69503290620,15340115605,(-108941056560)]⟩,⟨[Yb,Za,Qa,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qa7,QjG,W5,QhZ,Yo,Xey],[30,(-2913413445),11316043482,5362851789,25313297662,7910581701,785185200,2596521690,4025873130,108702360,1671619743,1815875318,5556328314,(-5792482070),2232398700,2066290395]⟩,⟨[Yb,Za,Qa,Qk,Qh,Qf,Ql,Qe,Qi,QX,Qa2,QjG,W5,QhZ,Yo,QLp],[12,(-338849220),5195065290,1810816767,10793966962,3498556629,314074080,1038608676,1610349252,43480944,3343239486,1729321973,1888207377,(-2316992828),892959480,826516158]⟩,⟨[Yb,Za,Qa,Qh,Qf,Ql,Qe,Qi,QX,Ya,QA,Qa7,QjG,W5,Yo,Vn6],[18,(-1056116856),9649813710,15664676534,4388825568,471111120,1557913014,2415523878,65221416,3874470378,1787617263,1718018751,612827254,1903703178,47949094,547843026]⟩,⟨[Yb,Za,Qk,Qh,Qf,Ql,Qe,Qi,QX,Ya,Qch,QA,Qa7,QjG,W5,QiI],[732,(-143390727260),94203909525,581373958202,187321328811,11847464823,63355129236,98231304372,2652337584,102051122420,7311054057,21173269410,66803359230,36711538168,120098006145,61360462420]⟩]
private theorem Jw:FQ.allOk 15 JK=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDB9:EvenRules53 32 ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t;exact jnp13 JB 0 h.q.hi h.bi h.q.hv.1 h.q.hs h.so B A un yn h.q.hc erz t;exact jnp14 Jt 0 lev h.q.hi h.bi h.q.he.2 h.q.hs h.so B A un ay h.q.hc erz az t;exact jnp14 Jt 1 lev h.q.hi h.bi h.q.hK h.q.he.2 h.so B A un ay h.q.hc erz az t
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[ubJ] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·exact jnp15 Jw 0 lev h.q.hi h.b0 h.q.hv.1 h.q.he.2 h.so h.pay.pos h.pay.pole.1 un ue yn h.q.hc hg s0
  ·exact jnp15 Jw 1 lev h.bi h.q.hv.2 h.q.ha h.q.he.2 h.so h.pay.pos un yn h.q.hc h.pay.floor rb hg hw s0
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
  have hw:r+1≤w:=high.hw
  rcases ubV hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·obtain s1|s1:=step53 e 0;exact jnp15 Jw 2 lev K R Q J A B un ay S hg high.eq la s0 s1;obtain s2|s2:=step53 i 0;obtain s3|s3:=ubS N (by decide) 12;exact jnp15 Jw 3 lev R Q D J A B un yn S hg high.eq la s0 s3;exact jnp15 Jw 4 lev K R Q D J A B un ay S hg high.eq s0 s3;exact jnp15 Jw 5 lev R Q D J A B un yn S hg high.eq la s0 s2
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.ubv high.toHigh53 with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩;exact jLb fun O=>FQ.f1 JD 0 s2 s3;obtain s4|s4:=step53 e 0;exact jnp15 Jw 6 lev I A un yn cm F high.eq high.w5 lm s0 s1 s21 s31 s4;obtain s5|s5:=ubS (ubj a) (by decide) 1;obtain s6|s6:=step53 i 0;obtain s7|s7:=h.byT74 2;exact jnp15 Jw 7 lev I A av yn cm high.eq high.w2 high.w5 s0 s1 s21 s31 s6 s7;exact jnp15 Jw 8 lev I D un ay cm F high.eq high.w5 lm s0 s1 s31 s6 s7;obtain s7|s7:=ubS N (by decide) 10;exact jnp15 Jw 9 lev I D A un yn cm high.eq high.w2 lm s0 s1 s21 s6 s7;exact jnp15 Jw 10 lev I A un ay cm high.eq s0 s1 s21 s31 s4 s5 s6 s7;obtain s6|s6:=h.byT74 2;rcases h.uCases with s7|⟨s70,s71,s72,s73,s74⟩;exact jnp15 Jw 11 lev I M A ya cm high.w5 lm s0 s1 s21 s31 s5 s6 s7;obtain s8|s8:=h.byT74 1;exact jnp15 Jw 12 lev I M D A ya cm high.w5 lm s0 s1 s21 s31 s5 s8;obtain s9|s9:=step53 i 0;exact jnp15 Jw 13 lev I D A ya cm high.w5 lm s0 s1 s21 s31 s5 s70 s9;exact jnp15 Jw 14 lev I D A ya cm high.w5 lm s0 s1 s31 s5 s70 s8 s9;obtain s7|s7:=step53 i 0;exact jnp15 Jw 15 lev I D un ya cm F high.w5 lm s0 s1 s31 s5 s6 s7;exact jnp15 Jw 16 lev I D A un ya cm high.w5 lm s0 s1 s31 s5 s6 s7
    ·exact jnp15 Jw 17 lev I M h.q.ha B un yn cm high.eq high.w2 s0 s1 s21 s22 s23
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·obtain s4|s4:=step53 e 0;exact jnp15 Jw 18 lev I A B un ay cm high.w5 lm s0 s1 s21 s23 s3 s4;obtain s5|s5:=step53 i 0;obtain s6|s6:=ubS N (by decide) 12;obtain s7|s7:=ubS (ubj a) (by decide) 2;obtain s8|s8:=ubS N (by decide) 11;exact jnp15 Jw 19 lev I D B un ay cm high.w5 lm s0 s1 s23 s3 s5 s8;exact jnp15 Jw 20 lev I A B un ay cm high.eq high.w5 s0 s1 s23 s3 s7 s8;obtain s8|s8:=step53 a 6;obtain s9|s9:=ubS N (by decide) 11;exact jLb fun O=>FQ.f7 Jz 0 lev D ya lm s1 s5 s7 s9;exact jnp15 Jw 21 lev I A B un cm high.eq high.w5 s0 s1 s23 s3 s7 s8 s9;exact jLb fun O=>FQ.f7 Jz 1 lev D high.eq high.w5 s1 s5 s6 s8;obtain s7|s7:=ubS (ubj a) (by decide) 4;exact jnp15 Jw 22 lev I B un ay cm F high.eq high.w5 s0 s1 s3 s4 s6 s7;obtain s8|s8:=step53 a 10;exact jnp15 Jw 23 lev K I B un cm F high.eq s0 s1 s3 s4 s6 s7 s8;obtain s9|s9:=ubS N (by decide) 13;exact jLb fun O=>FQ.f7 Jz 2 lev D high.eq high.w5 s1 s5 s8 s9;exact jnp15 Jw 24 lev I D B un ay cm F high.eq high.w5 s0 s1 s3 s5 s9;exact jLb fun O=>FQ.f3 Jy 0 D s21 s3 s5
     ·have s36:1≤e:=by have:=K;omega
      exact jnp15 Jw 25 lev I D B un ay cm high.eq high.w2 high.w5 s0 s1 s23 s3 s31
    ·exact jnp15 Jw 26 lev I M A B un ay cm ie high.eq high.w2 high.w5 s0 s1 s23
    ·exact jnp15 Jw 26 lev I M A B un ay cm ie high.eq high.w2 high.w5 s0 s1 s23
   ·exact jnp15 Jw 27 lev R D J A B un ay F high.w2 high.w5 lm la s0 s11
   ·rcases ubV hb0 (by have:=h.q.hH;omega) (7) with s2|s2
    ·exact jnp15 Jw 28 lev K R D J A B un ay high.w5 lm la s1 s11 s2
    ·rcases ubV hb0 (by have:=h.q.hH;omega) (8) with s3|s3
     ·exact jnp15 Jw 29 lev K R D J A B un ay high.eq lm la s1 s11 s3
     ·exact jnp15 Jw 30 lev K D J A B un ay cm high.w2 high.w5 lm la s11 s3
   ·exact jnp15 Jw 31 lev R D J A B un ay cm F high.w2 high.w5 lm la s11
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsAuxBill70
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
open FifthJet
def uAZX:Line53:=⟨7115904,3557952,-3368640,1495120,1288880,-2784000,-463920,0,145859,0,0,412480,-1092444,571187,111186,103096,28201⟩
def uAZY:Line53:=⟨1308672,654336,-619520,228152,283848,-512000,-21704,0,116395,369664,0,131072,-287328,67387,20448,1556,16739⟩
theorem uApW {m b ν y z:ℤ} (hr:Trial.Local .aux m b ν y)
 (mr:2≤m→0<ν→2*ν-2≤y) (nr:m=1→b=0→3≤ν→4≤y):
 Info solo70 m b ν y z:=by
 simp only[Trial.Local] at hr
 constructor<;>try simp[solo70]
 all_goals grind
theorem uDbP {db dt δ R z K U y low b v a j c x S k i p L:ℤ}
 (cc:4*c≤4*z+y) (xx:4*x≤8*z+y)
 (hk:2*k=K) (hi:i≤low) (hl:L≤ -16) (db0:0≤db) (dt0:0≤dt) (del:0≤δ)
 (fee:2*S≤3*(4*z+y))
 (hj:j≤y) (band:32255≤y ∨ 320*j≤2097152+133*y) (pair:13520≤y ∨ 448*j≤2097152+199*y)
 (sumHigh:0≤uAZX.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZX.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j)
 (sumJ:0≤uAZY.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-uAZY.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
 u7d R z K U y low b v:=by
 norm_num[uAZX,uAZY,Line53.val,Line53.offset] at sumHigh sumJ
 unfold u7d
 have rat (x y:ℤ) (h:x≤y): (x:ℚ)≤y:=by exact_mod_cast h
 replace cc:=rat _ _ cc
 replace xx:=rat _ _ xx
 replace hi:=rat _ _ hi
 replace hl:=rat _ _ hl
 replace db0:=rat _ _ db0
 replace dt0:=rat _ _ dt0
 replace del:=rat _ _ del
 replace fee:=rat _ _ fee
 replace sumHigh:=rat _ _ sumHigh
 replace sumJ:=rat _ _ sumJ
 replace hj:=rat _ _ hj
 replace hk:=congrArg (Int.cast (R:=ℚ)) hk
 push_cast at *
 rcases band with high|cap
 ·refine Or.inl ⟨by exact_mod_cast high,?_⟩
  linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumHigh]
 ·have band74:(13520:ℚ)≤y ∨ 448*(j:ℚ)≤2097152+199*(y:ℚ):=by
   rcases pair with lo|fee74
   ·exact .inl (by exact_mod_cast lo)
   ·exact .inr (by exact_mod_cast fee74)
  refine Or.inr ⟨(j:ℚ),hj,by exact_mod_cast cap,band74,?_⟩
  linarith only[cc,xx,hk,hi,hl,db0,dt0,del,fee,sumJ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsAuxBill70

section ProofsPEMoveD48
section UnitPointHigh1663
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false

theorem ubf.uD0i:ValidED47 16 3 (um9 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i≤K+w:=by
   clear * - hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by clear * - hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e≤6 ∨ 8≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,hi,hv0,so,vw2,A,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear * - C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,E,I⟩|⟨C,D,E,I⟩|⟨C,D,E⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with B|⟨B,N⟩|⟨B,N⟩|⟨B,N,R⟩
  ·specialize ht B
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E⟩|⟨A,D⟩|⟨A,D,E,O⟩|⟨A,D,E⟩|⟨A,D,E,_⟩|⟨A,D⟩
   ·linarith
   ·linarith
   ·rcases (show w≤16 ∨ 17≤w from by omega) with gap0|gap0
    ·linarith only[B,gap0,ha,hw,hwr]
    ·linarith only[b0,B,gap0,hc,he1u,hv0,hvi,so,A,D,E]
   ·obtain C|C:=ubS hp (by decide) 6
    ·linarith
    ·obtain F|F:=step53 K 8
     ·linarith
     ·rcases (show w≤17 ∨ 18≤w from by omega) with gap0|gap0
      ·linarith only[b0,ext,B,gap0,hL,ha,hc,hi,hwr,ie,A,D]
      ·linarith only[b0,F,ext,B,gap0,hL,hc,hi,hwr,so,A,D]
   ·obtain C|C:=ubS hp (by decide) 5
    ·linarith
    ·obtain F|F:=step53 i 0
     ·obtain I|I:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain C|C:=step53 r 10
    ·linarith
    ·obtain F|F:=step53 w 21
     ·obtain I|I:=ubS hp (by decide) 5
      ·obtain J|J:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with J|⟨J,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain I|I:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain J|J:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 B A with ⟨eq7,y7⟩|ge8
    ·rcases vcase with C|⟨C,P,Q,V⟩
     ·rcases (show w≤21 ∨ 22≤w from by omega) with gap0|gap0
      ·linarith only[C,B,gap0,hL,ha,hc,he1u,hi,hwr,A,y7]
      ·linarith only[C,B,gap0,hL,hc,he0,hi,hwr,hy3,A,y7]
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 B with ⟨C,_⟩|⟨C,P,Q⟩|C
   ·linarith
   ·linarith
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   linarith

theorem ubf.uD0o:ValidED47 16 3 (um9 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=u7u q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[u6D,uzA] at cost
  have vw2:v-i≤K+w:=by
   clear * - hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by clear * - hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨A,B,C,D⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e≤2 ∨ 4≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,A,C]
  ·linarith
  ·rcases (show r-e≤6 ∨ 8≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,A]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,vw2,B]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨va,residual,rG,re⟩:=u0t q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 sv
   omega
  norm_num[u9Y] at hY
  rcases hY with ⟨C,D⟩|⟨C,D⟩
  ·rcases hfar (by clear * - C;omega) with B|B
   ·linarith
   ·linarith
  ·rcases parity with B|⟨B,E⟩|B
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
   ·rcases hcase with A|A
    ·linarith
    ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=u2X q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
  rcases hG with B|⟨B,F⟩|⟨B,F⟩
  ·specialize eqn B
   simp only[um9] at eqn
   rcases eqn with ⟨C,E⟩|⟨C,E,D,I⟩|⟨C,E,D,I⟩|⟨C,E,D⟩
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases nu with A|A
    ·linarith
    ·linarith
   ·rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
    ·rcases (show w≤0 ∨ 1≤w from by omega) with gap1|gap1
     ·linarith only[B,gap0,gap1,hc,hi,hkw,hre,C,D]
     ·rcases (show i≤0 ∨ 1≤ i from by omega) with gap2|gap2
      ·rcases (show r≤1 ∨ 2≤r from by omega) with gap3|gap3
       ·linarith only[gap1,gap2,gap3,hs3,hv0]
       ·linarith only[b0,B,gap0,gap3,hc,he1u,hi,hs3,so,C,D]
      ·linarith only[b0,B,gap0,gap2,hc,he1u,hir,hs3,so,C,D]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
     rcases (show r-e≤0 ∨ 2≤r-e from by clear * - hp;omega) with gap1|gap1
     ·linarith only[gap0,gap1,he1u,hrv]
     ·linarith only[b0,B,gap1,hc,he1u,hi,hs3,ie,so,C,D]
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[um9] at y
   rcases nu with A|A
   ·linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[ufo] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=u0u q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with A|⟨A,C⟩|⟨A,C⟩|⟨A,C,R⟩
  ·specialize ht A
   simp only[Main,um9,uzA] at ht
   rcases ht with ⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F⟩|⟨D,E⟩|⟨D,E,F,P⟩|⟨D,E,F⟩|⟨D,E,F,_⟩|⟨D,E⟩
   ·linarith
   ·linarith
   ·linarith
   ·obtain B|B:=ubS hp (by decide) 6
    ·linarith
    ·obtain I|I:=step53 K 8
     ·linarith
     ·linarith
   ·obtain B|B:=ubS hp (by decide) 5
    ·linarith
    ·obtain I|I:=step53 i 0
     ·obtain J|J:=ubS hp (by decide) 6
      ·linarith
      ·linarith
     ·linarith
   ·obtain B|B:=step53 r 10
    ·linarith
    ·obtain I|I:=step53 w 21
     ·obtain J|J:=ubS hp (by decide) 5
      ·obtain N|N:=step53 i 0
       ·linarith
       ·linarith
      ·rcases vcase with N|⟨N,S,T,U⟩
       ·linarith
       ·linarith
     ·obtain J|J:=step53 (3*r-2*G) 2
      ·linarith
      ·obtain N|N:=ubS hp (by decide) 5
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 A D with ⟨eq7,y7⟩|ge8
    ·rcases vcase with B|⟨B,O,Q,V⟩
     ·linarith
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt2 A with mCase|⟨mCase,mZero⟩|mCase
   ·linarith only[b0,ext,A,C,hL,he1u,hv0,hvi,hwr,mCase,so,y]
   ·linarith only[b0,ext,A,C,he1u,hv0,hvi,hwr,mCase,mZero,so,y]
   ·rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
    ·rcases (show r-e≤20 ∨ 22≤r-e from by clear * - hp;omega) with gap1|gap1
     ·linarith only[A,C,gap1,h2r,hL,ha,he1u,hv0,hy,mCase,y]
     ·linarith only[A,C,gap0,gap1,h5,hL,he1u,hi,mCase,y]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
     linarith only[A,C,gap0,hL,he1u,hi,hwr,hy,mCase,va64,y]
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases hmt3 A with ⟨B,_⟩|⟨B,O,Q⟩|B
   ·linarith
   ·rcases (show r-e≤30 ∨ 32≤r-e from by clear * - hp;omega) with gap0|gap0
    ·linarith only[A,gap0,ha,he1u,hv0,hvi,hy3]
    ·rcases (show v≤0 ∨ 1≤v from by omega) with gap1|gap1
     ·rcases (show w≤64 ∨ 65≤w from by omega) with gap2|gap2
      ·linarith only[B,O,A,C,gap0,gap1,gap2,hi,y]
      ·linarith only[b0,B,O,A,C,gap0,gap2,he1u,hv0,so,y]
     ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap1;omega)
      linarith only[B,O,A,C,gap1,he1u,hi,hwr,hy,va64,y]
   ·linarith
  ·have y:=hmt (by omega)
   simp only[um9] at y
   rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
   ·linarith only[b0,ext,A,C,gap0,hL,ha,he1u,hi,hwr,hy3,y]
   ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
    linarith only[b0,A,C,gap0,h2r,hL,he1u,hi,hy,so,va64,y]
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPointHigh1663

section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem upl {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem uwW.uBTr {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:uwW db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (a0:ℤ) (ra:Rate47 a0) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidD50 t a0 (um9 a0) P Q)
  (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B) (bcz:kind=.zero→bc=0)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G→K-r+w<0→n.leading+2*G≤ K+2*w∨G+n.firstDenominator-n.crossPolynomial≤ K-r+w) →
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  (G=0→b= -1 → -1≤ h) →
  uzt a0 (G/H) n.secondDenominator b 0 S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    uzt a0 (G/H) n.secondDenominator b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  urP (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt≤3*ρ →
  0≤P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0< G→K₀-r₀+w₀<0→n.leading+2*G≤ K₀+2*w₀∨2*G+r₀-δ≤2*K₀+2*w₀:=by
   intro gp neg
   rcases hfar gp neg with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial≤r₀+δ:=by
    unfold r₀ δ
    linarith only[pr.D_eq,pr.uiX,pr.second_factor]
   linarith only[low,h,pr.first_denominator_nonneg]
  exact ubf.uBTu pr j hj b Λ h c t bc V a0 ra S P pzero Q qp val range bc0 bci so hsp neg hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn ⟨qh,fun _ rise => by
   unfold urP at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc≤δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at fresh hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H≤ H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=uAne a0 (0-0+0) ra hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hhneg g0) fresh
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=uAlp K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=um9 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0∨e=1:=pr.second_source_simple
 have hi:δ=0∨δ=1:=sh.low
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have v1:v=1→False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc≤2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAne a0 (K-r+w) ra hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1→e=1:=fun h=> (v1 h).elim
 have far:w≤ r→(2*G-δ≤ r∨2*G+a≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0→a+2*G≤ K+2*w∨2*G+r-δ≤2*K+2*w:=by
   intro neg
   have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   ·left;unfold a K w;linarith only[h]
   right
   linarith only[h,eq,sh.pay,sh.first,pr.first_denominator_nonneg]
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py neg
   (uAuu ra hH (by linarith only[hb,zz]) fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(ukb pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (uATD ra mg (by omega) two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=uATD ra mg bt fresh
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,upj hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=uBFt ra fresh hp b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
end ProximityPrize.SubmissionBinaryLower.ube
end UnitPEMoveD48
end ProofsPEMoveD48
end
