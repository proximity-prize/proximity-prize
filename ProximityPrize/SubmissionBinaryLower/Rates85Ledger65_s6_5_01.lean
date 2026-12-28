import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section UnitLocalA64At256x65
namespace ProximityPrize.SubmissionBinaryLower
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 WN) (.mul 15706420 QI)) (.mul (-16428668) QJ)) (.mul 4985999 QH)) (.mul 8589070 WD)) (.mul (-13574469) QF)) (.mul 4640071 Q9)) (.mul 246974 QQ)) (.mul 3601286 Q8)) (.mul 2269730 Q4)) (.mul 456859 QS)) (.mul 177168 QP)) (.mul 378288 QK)) Qn
private def Yj:FQ.R:=.eq QPR QbP
private def Yi:FQ.R:=.eq QsY QbP
private def Ye:FQ.R:=.eq QPR WbT
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 WN) (.mul 15706420 QI)) (.mul (-16428668) QJ)) (.mul 4985999 QH)) (.mul 8589070 WD)) (.mul (-13574469) QF)) (.mul 4640071 Q9)) QgU) (.mul 246974 QQ)) (.mul 3601286 Q8)) (.mul (-8033214) Q4)) (.mul 2269730 QS)) (.mul 456859 QP)) (.mul 177168 QK)) (.mul 378288 QT)) Qn
private def Yf:FQ.R:=.le (.sub Q4 QbP) Q9
private def Yo:FQ.R:=.le QXb QT
private def Yp:FQ.R:=.le Wf8 QP
private def Yq:FQ.R:=.le QoW QK
private def Yr:FQ.R:=.le Zf2 QT
private def Yl:FQ.R:=.le (.sub Wk QqU) QK
private def Ym:FQ.R:=.le (.add WGn Qao) QT
private def Yu:FQ.R:=.le Wf8 Q9
private def Yg:FQ.R:=.eq QsY QSs
private def Yh:FQ.R:=.eq QsY QyA
private def Yk:FQ.R:=.eq QxG QyA
private def Ys:FQ.R:=.le QQ (.k 834)
private abbrev JE:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩,⟨[VaG,Qmn],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩,⟨[XFI,XEj],[1,1]⟩]
private theorem Jx:FQ.allOk 1 JE=true:=by decide +kernel
private abbrev JF:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,Vr3,Vos],[1,1,1]⟩]
private theorem JA:FQ.allOk 2 JF=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[.le QbP QJ,.eq QH (.sub (.add VE QW) QI),.eq QJW QSs,ZH,QnH,Vcq],[12,(-6),1,(-6),2,10]⟩]
private theorem JB:FQ.allOk 5 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[Qk,QvV,QLb,.eq QpY WbT,VtW],[4,4,4,1,4]⟩,⟨[Qj,Qp,Qk,Qb8,Zc5,ZST,.le (.add (.k 333) Q1) Q3],[14,6,2,2,1,4,6]⟩,⟨[Xo,Qk,Xe,Qi,QM9,QK8,Voy],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩]
private theorem Jy:FQ.allOk 6 JL=true:=by decide +kernel
private abbrev JN:List FQ.C:=[⟨[Qi,Qj,Qp,Qk,QcZ,WPx,WF2,.eq QtR QbP,WOB],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[Qw,Xe,.eq (.mul 4 (.add Qid QF)) QbP,.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub Q3t Qea) Q9) QW)) QlH) QaX) WQV) (.mul 10 (.add (.sub (.sub (.mul 7 Q9) (.mul 12 QF)) QfA) QbK))) XT,.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub Q3t Qea) Q9) QW)) (.mul 40 QH)) Wf1) Zn) (.mul 3 (.add (.add Q3 QkI) Qvm)),.le Q3 (.k 974),Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,XS,QsH,.eq ZU ZfS],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,XS,QsH,.eq ZU (.mul 1 QbP)],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qo,Qk,Qf,Wfi,QsH,Qj4,ZST,Zh],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[Qj,Qp,Qo,Qk,Qf,Wfi,QsH,Qj4,VuB],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,QcZ,Wfi,.eq QF (.sub (.add XT Q9) QW),.eq QtR QSs,ZST,QpJ],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[Qd4,.le ZTz (.mul 2 (.sub Qhn XT)),.eq Q9 (.sub W2c QH),WjV,.eq (.mul 4 (.add Qid Q9)) QyA,QhH,WP,.le QJ Wq8],[14,4,12,8,(-3),6,6,12]⟩]
private theorem Jv:FQ.allOk 8 JN=true:=by decide +kernel
private abbrev JO:List FQ.C:=[⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qe,Qs,Qg0,Z2,Wj1,.le (.add (.k 974) Q1) QQ,Qr,Q50],[1,ZKR,456859,177168,13574469,15706420,2909476,2269730,4294535,378288,693249,4985999,246974,16428668,8589070]⟩]
private theorem JD:FQ.allOk 14 JO=true:=by decide +kernel
private abbrev JP:List FQ.C:=[⟨[Yd,QM,Qa,Qb,Qkt,Qe,Qc,Qg,Qi,Wm,Qz,Qef,Q2b,Qd,Ql,Qv],[1,ZKR,5359986,2909176,300,2269730,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,378288]⟩,⟨[Yd,QM,Qa,Qb,Qkt,Qc,Qg,Qi,Wm,Qz,Qef,Q2b,Qd,Ql,Qjo,Wkd],[1,ZKR,5359986,2909176,300,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,2269730,378288]⟩,⟨[Yd,QM,Qdk,Qgu,Qa,Qb,Qe,ZR,Qg,Qs,QC,Qz,Qg0,Wj1,QCe,.le (.add (.k 975) Q1) QQ],[2,9280142,913718,354336,47118509,5818952,4539460,5734871,4321900,2880672,21440540,5708398,756576,9971998,5734871,493948]⟩,⟨[Yd,QM,Qdk,Qgu,Qo,Qj,Qb,Qg,Qs,QWG,QC,Qz,Qef,Yj,Qjo,Wkd],[12,Zrh,Zrb,Zl0,83759788,212410228,34913712,5839212,13666716,987896,83752588,43795080,119105748,(-24836957),Zm8,ZpS]⟩,⟨[Yd,QM,Qdk,Qgu,Qo,Qj,Qb,Qe,Qg,Qs,QWG,QC,Qz,Qef,.le QqU QPR,Wkd],[12,Zrh,Zrb,Zl0,83759788,212410228,34913712,Zm8,5839212,13666716,987896,83752588,43795080,119105748,24836957,ZpS]⟩,⟨[Yd,QM,Qdk,Qh,Qa,Qb,Qkt,Qe,Qc,Ye,Xm,Qg0,Qlu,Qr,QD,X7],[12,Zrh,Zrb,39880792,148589048,14969716,W6J,Zm8,2963688,(ZhF),Zl0,ZpS,Xnd,117368032,103068840,43215432]⟩,⟨[Yd,QM,Qdk,Qo,Qa,Qb,Qe,Qc,Qg,Ye,Xm,Qg0,Qlu,Qr,QD,QiK],[4,Q8l,Q8j,2400,62825680,Wzh,Wak,987896,WzB,(ZhF),708672,Q73,54300276,XAR,W9f,W6J]⟩,⟨[Yd,QM,Qdk,Qh,Qj,Qk,Qkt,Qe,Qc,Qg,QC,Ye,Xm,Qg0,QD,QM1],[2,9280142,913718,23655523,24936355,7756117,13575069,4539460,493948,7202572,3493415,4294535,354336,756576,Z1t,Wii]⟩,⟨[Yd,QM,Qdk,Qa,Qb,Qe,Qc,Qg,Ye,Xm,Qg0,QB,QY,Zu6,QD,VU],[2,9280142,913718,31412840,5818952,4539460,493948,7202572,4294535,354336,756576,Wii,32857336,13575069,Z1t,27148938]⟩,⟨[Yd,QM,Qdk,Qa,Qb,Qe,Qc,We,Qs,QHW,Ye,Xm,Qg0,Qlu,W1F,Qr],[4,Q8l,Q8j,62823280,Wzh,Wak,987896,5545992,WzB,2400,(-4985399),708672,Q73,54297876,W6J,XAR]⟩,⟨[Yd,QM,Qdk,Qa,Qb,Qe,Qc,Qg,WY,Ye,Xm,Qg0,ZeE,QY,QD,VU],[2,9280142,913718,21440842,5818952,4539460,493948,7202572,9971998,4294535,354336,756576,Z1t,(-4264800),Z1t,27148938]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qkt,Qc,Qs,WK,QC,QHW,Ye,Qjo,Wkd],[6,Xt8,ZHi,ZAw,11670814,82564106,10257854,7199002,Zj7,21607716,8318988,69776000,58733422,12883605,ZB2,ZFR]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qkt,Qe,Qc,Qs,WK,QC,QHW,.le QPR WQI,.le (.add Q0b (.mul 0 QPR)) QK],[6,Xt8,ZHi,ZAw,11670814,82564106,10257854,7199002,ZB2,Zj7,21607716,8318988,69776000,58733422,12883605,ZFR]⟩]
private theorem Jt:FQ.allOk 15 JP=true:=by decide +kernel
private abbrev JQ:List FQ.C:=[⟨[Yd,QM,Qdk,Qgu,Qj,Qw,Qb,Qe,Q2i,QV,QC,Qz,Qef,QCB,Yj,Qg0,ZdG],[36,167042556,16446924,6378048,229404048,96362740,104741136,81710280,1688492,37701352,118824320,62038372,270116840,361795348,(-120276695),13618368,7202572]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qe,ZR,Qg,Qs,Xe6,QC,Qz,Yi,Qg0,W1P],[6,Xt8,ZHi,ZAw,4772346,12900634,17456856,ZB2,59552874,2919606,6833358,493948,54776928,21897540,(-27306697),ZFR,59552874]⟩,⟨[Yd,QM,Qdk,Qgu,Qa,Qj,Qw,Qb,Qe,ZR,Q6,Qs,QhU,Yi,Qg0,Z2,Xe9],[4,Q8l,Q8j,708672,7317428,23568120,12351100,Wzh,Wak,Zqm,2247260,Z1t,49580876,(-9925479),Q73,2772996,493948]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qj,Qb,Qe,ZR,Qg,Qi,Qz,QhU,Yi,Qg0,ZvK],[4,Q8l,Q8j,708672,7406820,17196388,23127960,Wzh,Wak,14818440,WzB,W9f,W9f,10065036,(-9925479),Q73,493948]⟩,⟨[Yd,QM,Qdk,Qgu,Qj,QB,Qb,Qe,Qg,Q6,Qs,Wm,QhU,Yi,Qg0,Vba,Vb6],[4,Q8l,Q8j,708672,3819800,4800,Wzh,Wak,883318,9748272,13521826,7312628,34767236,(-9925479),Q73,7406820,493948]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qe,ZR,Qg,Qi,QC,Qz,Yi,Qg0,W1w,.le QH (.k 71)],[1,ZKR,456859,177168,2647696,4831014,2909476,2269730,9878960,3601286,3649590,4190008,6119330,(-3087175),378288,123487,2423221]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qb,Qe,Qs,QC,Yj,Qg0,Z2,QIh,WFE,Wj1,.le QQ (.k 974),Qr],[54,250563834,24670386,9567072,113295943,157111704,122565420,231904890,538129218,4294535,20427552,37435446,2576721,13742512,939191406,33044382,349018854]⟩,⟨[Yd,QM,Qdk,Qgu,Qa,Qj,Qb,Qe,Qg,Qi,Qz,Yj,Qg0,QIh,WFE,Wj1,Wbp],[545,2528838695,248988155,96556560,4958168510,5298745160,1585664420,1237002850,1962700870,9571326070,7126184610,(-584292015),206166960,28539767,25840432,2555409355,1895574880]⟩,⟨[Yd,QM,Qdk,Qgu,Qb,Qe,Qs,QC,Yj,Qg0,Z2,WFE,Wj1,QM2,.le QQ (.k 975),Qr,Qd4],[98,454726958,44772182,17362464,285128648,222433540,420864430,1183893517,146404445,37072224,67938402,29280889,2245481242,439213335,63639215,426115947,915124480]⟩,⟨[Yd,QM,Qdk,Qgu,Qh,Qa,Qb,Qe,ZR,Qg,Qi,QC,Qz,QhU,Yi,Qg0,Vb7],[4,Q8l,Q8j,708672,10776860,23705308,Wzh,Wak,34576360,WzB,14598360,16387880,24477320,186076,(-9925479),Q73,493948]⟩,⟨[Yd,QM,Qdk,Qh,Qa,Qb,Qkt,Qe,Qg,Q2i,Ye,Xm,Qg0,Qr,QD,QJs,QuL],[4,Q8l,Q8j,53309980,11660336,1367620,10270284,Wak,WzB,987896,19251763,708672,Q73,24633536,W9f,84313648,42650772]⟩,⟨[Yd,QM,Qdk,Qh,Qa,Qb,Qkt,Qe,Qg,Ye,Xm,Qg0,Qr,QD,QJs,QuL,QNn],[4,Q8l,Q8j,51828136,25490880,3343412,8294492,Wak,WzB,19251763,708672,Q73,32536704,W9f,100119984,42650772,493948]⟩,⟨[Yd,QM,Qdk,Qh,Qa,Qb,Qkt,Qe,Qg,Ye,Xm,Qg0,Qr,QD,QJs,QuL,QIh],[12,Zrh,Zrb,155484408,66593680,5090756,29822956,Zm8,43215432,66399379,Zl0,ZpS,77852192,103068840,325057352,103254916,Zj7]⟩,⟨[Yd,QM,Qdk,Qh,Qa,Qb,Qkt,Qe,Qg,Ye,Xm,Qg0,Qr,QD,QJs,QuL,QWH],[12,Zrh,Zrb,155484408,56714720,151276,34762436,Zm8,43215432,67634249,Zl0,ZpS,58094272,103068840,320117872,108194396,Zj7]⟩,⟨[Yd,QM,Qdk,Qh,Qb,Qe,Qc,WK,QC,Ye,Xm,Qg0,QB,Qr,Qaj,QhP,ZdG],[18,83521278,8223462,120646890,52370568,40855140,844246,388402682,105687122,38650815,3189024,6809184,82577540,190028902,269812282,18006430,3601286]⟩,⟨[Ya,Xm,XD,Qh,Qa,Z1,Qb,Qd,Qc,Qg,Qi,Qt,Yf,Qjo,.le (.add Q0b (.mul 0 QsY)) QT,QeE],[1,456859,177168,13574419,2131351,4985999,2909476,2269730,246974,3601286,7839598,16428668,ZKR,13784997,378288,8589070]⟩,⟨[Ya,Xm,XD,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qi,Qt,Yf,Qjo,W01,Qiq,QeE],[12,Zrb,Zl0,162893028,25576212,14969716,W6J,Zm8,2963688,43215432,14299192,117368032,Zrh,205307956,4985999,ZpS,Xnd]⟩,⟨[Ya,XD,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qi,Qt,Yf,QdW,QwA,.eq QsY QqU,Ql,Qiq],[12,Zl0,80597908,148589048,14969716,W6J,Zm8,2963688,43215432,14299192,117368032,Zrh,40717716,82295120,(ZhF),Zrb,ZpS]⟩,⟨[Ya,QM,Qa,Qb,Qd,Qc,Q6,Qs,Xq,Wm,Qh0,Qjk,Yp,Yq,Yr,Qr,QwM],[1,ZKR,14320572,2909476,2269730,246974,12189221,3601286,650,1385198,(ZhF),8033214,456859,177168,378288,16428668,4985999]⟩,⟨[Ya,QM,Qh,Qj,Qd1,Qd,Qc,Q6,Qs,WK,Qh0,QPt,Qjk,Yp,Yq,Yr,Qy0],[3,13920213,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,24099642,1370577,531504,1134864,40889691]⟩,⟨[Ya,QM,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qh0,Qjk,Yp,Yq,Yr,QY,QD,VZ],[3,13920213,9970048,37147262,3742429,4985999,6809190,740922,10803858,(ZhF),24099642,1370577,531504,1134864,29342008,25767210,Wii]⟩,⟨[Ya,QM,Xm,Qh,Qp,Qb,Qd,Qc,Qg,Qjk,Yg,Qv,XG,XM,ZuA,QD,.le Q0 (.k 333)],[4,Q8l,Q8j,54297676,XAR,Wzh,Wak,987896,WzB,32132856,(ZhF),708672,Q73,128540352,54300276,W9f,W6J]⟩,⟨[Ya,QM,Xm,Qh,Qa,Qb,Qd1,Qd,Qc,Qjk,Yg,Qv,XG,ZQS,Qr,QD,X7],[12,Zrh,Zrb,162893028,148589048,14969716,W6J,Zm8,2963688,96398568,(ZhF),Zl0,ZpS,Xnd,117368032,103068840,43215432]⟩]
private theorem Js:FQ.allOk 16 JQ=true:=by decide +kernel
private abbrev JG:List FQ.C:=[⟨[Yd,QM,Qdk,Qj,Qk,Qkt,Qe,Qc,Qg,QbJ,QC,Xm,Qg0,Qlu,QD,XGE,QqN,QM1],[3,13920213,1370577,60075373,14872867,23601295,6809190,740922,10803858,32244593,14956197,531504,1134864,25767210,25767210,32244593,32244593,88090481]⟩,⟨[Ya,Xm,XD,Qh,Qa,QR,Qk,QkM,Qd,Qc,Qg,Qs,QV,Yf,Qjo,W1j,.le (.add Q0b (.mul 0 QxG)) QT,QWl],[20,ZPQ,ZI6,XtY,XoZ,91416564,XpI,ZsA,ZKI,Zqm,33529428,38496292,Xvf,ZPY,178162812,12192141,ZOk,Xnd]⟩,⟨[Ya,Xm,XD,Qh,Qa,QR,Qk,QkM,Qd,Qc,Qg,Qs,QV,Yf,Qjo,.le QxG QbP,Qiq,QWl],[20,ZPQ,ZI6,XtY,XoZ,91416564,XpI,ZsA,ZKI,Zqm,33529428,38496292,Xvf,ZPY,178162812,12192141,ZOk,Xnd]⟩,⟨[Ya,Xm,XD,Qh,Qa,Qb,Qd,Qg,Qqe,Qi,Qt,QL,Yf,QdW,QwA,QiM,.le QoW QsY,Qiq],[4,Q8j,708672,36477656,32200904,Wzh,Wak,WzB,987896,33334184,64726776,987896,Q8l,13572572,16832124,31798748,6961791,Q73]⟩,⟨[Ya,QM,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qi,Qt,Qjo,Qh0,Ql,X5,WPO,XG,Qb1],[6,Xt8,81446514,12788106,7484858,9971998,ZB2,Zj7,21607716,7149596,58684016,74813552,(-9971998),ZHi,ZAw,Wii,ZFR,Wii]⟩,⟨[Ya,QM,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qi,Qt,Qjo,Qh0,WPP,Wa3,Qv,QH2,Qb1],[6,Xt8,81446514,12788106,7484858,9971998,ZB2,Zj7,21607716,7149596,58684016,74813552,(-9971998),Wii,ZHi,ZAw,ZFR,Wii]⟩,⟨[Ya,QM,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qi,Qt,Qjo,Qh0,Zey,Wa3,QfO,Yo,Qb1],[6,Xt8,81446514,12788106,7484858,9971998,ZB2,Zj7,21607716,7149596,58684016,74813552,(-9971998),Wii,ZHi,ZAw,ZFR,Wii]⟩,⟨[Ya,Qh,Qa,Qp,Qb,Qd1,Qd,Qc,Qs,Qt,Yf,Qh0,.le (.sub Wk QbP) QP,Yl,Wfs,Ym,Qb1,.le Wk (.sub Qft QbP)],[6,81446514,63153134,50365028,7484858,9971998,ZB2,Zj7,21607716,8318988,Xt8,(-9971998),ZHi,ZAw,13015614,ZFR,Wii,22409591]⟩,⟨[Ya,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qs,Wm,Qh0,Ww,Yl,Wfs,Ym,Qfs,QoT,QZc],[6,49282104,42130114,7484858,9971998,ZB2,Zj7,11922711,9685005,32164410,(-9971998),29342008,ZAw,13015614,ZFR,ZHi,5602464,(-27840426)]⟩,⟨[Ya,Qa,Qb,Qd,Qc,Q6,Qs,Xq,Wm,Qh0,Yl,Ym,Qfs,QoT,Zdg,QPq,Qr,QwM],[3,42961716,8728428,6809190,740922,36567663,10803858,1950,4155594,(-14957997),531504,1134864,1370577,2801232,(-1867736),ZKR,49286004,14957997]⟩,⟨[Ya,Qh,Qj,Qd1,Qd,Qc,Q6,Qs,WK,Qh0,QPt,Yl,Ym,Qfs,QoT,Zdg,QPq,Qy0],[3,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,531504,1134864,1370577,2801232,(-1867736),ZKR,40889691]⟩,⟨[Ya,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qh0,Yl,Ym,Qfs,QoT,Zdg,QPq,QY,QD,VZ],[3,9970048,37147262,3742429,4985999,6809190,740922,10803858,(ZhF),531504,1134864,1370577,2801232,(-1867736),ZKR,29342008,25767210,Wii]⟩,⟨[Ya,Qh,Qa,Qb,Qd1,Qd,Qc,Qg,Qs,Wm,Yf,Qh0,Ww,Yl,Ym,Qfs,QoT,Yu],[6,49282104,42130114,7484858,9971998,ZB2,Zj7,11922711,9685005,32164410,14824812,(-9971998),29342008,ZAw,ZFR,ZHi,5602464,13015614]⟩,⟨[Ya,QM,XD,Qh,Qj,Qk,Qd,Qc,Qg,Qs,QV,Qjo,QpH,XE7,QfV,.eq QxG QqU,Ql,Qiq],[4,Q8l,708672,35681780,16619104,25593888,Wak,987896,9032292,5372852,7870192,20839320,18615896,9417604,(-26486088),4321949,Q8j,Q73]⟩,⟨[Ya,QM,Xm,XD,Qh,Qa,Qj,Qk,Qd,Qc,Qg,Qs,QV,Qjo,QpH,QfV,.eq QxG QoW,QH2],[20,ZPY,ZPQ,ZI6,197244108,75340832,17172292,90299024,ZKI,Zqm,59287866,12737854,48768564,XCX,ZsA,(-123012836),12192141,ZOk]⟩,⟨[Ya,QM,Qh,Qa,Qj,Qk,Qd,Qc,Qg,Qs,QV,Qjo,QpH,QfV,.eq QxG Wf8,Ql,X5,QRQ],[20,ZPY,197244108,75340832,17172292,90299024,ZKI,Zqm,59287866,12737854,48768564,XCX,ZsA,(-123012836),12192141,ZPQ,ZI6,ZOk]⟩,⟨[Ya,QM,Xm,Qa,Qb,Qd,Qc,Qg,QeQ,Qjk,Yg,Qv,XG,ZQS,Qr,QD,Qdu,QNc],[4,Q8l,Q8j,62825680,Wzh,Wak,987896,WzB,W6J,72020848,(ZhF),708672,Q73,19946596,XAR,W9f,W6J,54297676]⟩,⟨[Ya,QM,Xm,Qh,Qa,Qk,Qd1,Qd,Qc,Qg,Qjo,QeQ,Yg,Qv,XG,Qr,QD,QmN],[20,ZPY,ZPQ,XtY,XoZ,XpI,ZsA,ZKI,Zqm,72025720,XCX,(-123012836),12192141,ZI6,ZOk,Xvf,171781400,Xnd]⟩,⟨[Ya,QM,Xm,Qh,Qa,Qj,Qk,Qd1,Qd,Qg,Qqe,Qjo,QeQ,Yg,Qv,XG,QD,Xe0],[4,Q8l,Q8j,309214412,13027956,188620324,83933924,95571828,Wak,WzB,987896,221795984,(-126964420),40824123,708672,Q73,W9f,127952316]⟩,⟨[Ya,QM,Xm,Qh,Qa,Qk,Qd1,Qd,Qc,We,Qjo,QeQ,Yg,Qv,XG,Qr,X7,Qfr],[20,ZPY,ZPQ,XtY,XoZ,XpI,ZsA,ZKI,Zqm,171781400,XCX,(-123012836),12192141,ZI6,ZOk,Xvf,72025720,Xnd]⟩,⟨[Ya,QM,Xm,Qh,Qa,Qb,Qd,Qc,Qg,QeQ,Qjk,Yg,Qv,XG,QY,VF,QD,WOH],[4,Q8l,Q8j,54297676,62825680,Wzh,Wak,987896,WzB,W6J,72020848,(ZhF),708672,Q73,XAR,W6J,W9f,ZsA]⟩,⟨[Ya,QM,XD,Qh,Qp,Qb,Qd,Qqe,Qt,QL,WpZ,QeQ,QNr,Qjk,Yh,Ql,Qiq,Va3],[324,1503383004,57402432,2315491544,1392193696,942670224,735392520,15196428,148366248,662086984,1743308044,4907149316,780060376,5443827792,(-1082490255),148022316,122565312,64823148]⟩,⟨[Ya,QM,XD,Qd,Qs,QZi,QfV,Qjk,Yk,Ql,Qiq,Z2,Xe2,ZSl,QUj,Qr,Wbs,WP],[7,32480497,1240176,15888110,30061745,25378148,93714359,142148624,(-25662546),3198013,2648016,4852743,8935825,864409,51771135,106064851,33171831,20366332]⟩,⟨[Ya,QM,XD,Qh,Qb,Qd,Qs,QeQ,Qjk,Yh,Ql,Qiq,Z2,Q6c,QR0,QUj,Qr,Qa3],[4,Q8l,708672,29820356,53717768,Wak,Z1t,22320698,76774252,(-9925479),Q8j,Q73,2772996,17381218,493948,41858538,XAR,42079864]⟩,⟨[Ya,QM,XD,Qh,QR,Qb,Qd,Qs,QfV,Qjk,Yk,Ql,Qiq,Z2,ZSl,Qr,Qtr,Ys],[84,389765964,14882112,1140251196,46612540,244395984,190657320,360740940,267515860,1209821696,(-66878965),38376156,31776192,58232916,31412840,1380008112,1407821656,42079864]⟩,⟨[Ya,QM,XD,Qh,Qa,QR,Qb,Qd,Qs,Qjo,QfV,Yk,Ql,Qiq,Z2,Qr,Qtr,.le (.add (.k 834) Q1) QQ],[4,Q8l,708672,54297676,62825680,Z1t,Wzh,Wak,Z1t,2223424,(-17178140),4294535,Q8j,Q73,2772996,XAR,37122136,987896]⟩,⟨[Ya,QM,XD,Qh,Qa,Qb,Qd,Qg,QeQ,QNr,Qjk,Yh,Ql,Qiq,QR0,QY,VF,QD],[4,Q8l,708672,54297676,10745800,Wzh,Wak,WzB,8367852,31334064,48868560,(-9925479),Q8j,Q73,493948,(-59621584),3428372,W9f]⟩,⟨[Ya,QM,XD,Qh,Qa,Qb,Qd,Qs,QeQ,Qjk,Yh,Ql,Qiq,Z2,.le (.sub (.sub (.sub (.sub (.add XLk QAg) QlH) QnK) Q65) QJV) Vc,Qr,Qtr,Ys],[8,37120568,1417344,177307912,122215732,23275808,18157840,W9f,(-17178140),29909432,12883605,3654872,3026304,5545992,1717814,165785624,160134972,1459836]⟩,⟨[Ya,QM,XD,Qh,Qj,Qb,Qd,Qs,Qq,QZi,QfV,Qjk,Yk,Ql,Qiq,Z2,WFD,WFG],[12,Zrh,Zl0,91139788,46315140,34913712,Zm8,51534420,243459156,123232916,311085228,225637360,(-44594877),Zrb,ZpS,8318988,73431960,2963688]⟩,⟨[Ya,QM,XD,Qj,Qp,Qb,Qd,Qs,Qq,QZi,QfV,Qjk,Yk,Ql,Qiq,Z2,WFD,WFG],[12,Zrh,Zl0,46315140,91139788,34913712,Zm8,51534420,152319368,123232916,311085228,225637360,(-44594877),Zrb,ZpS,8318988,73431960,2963688]⟩,⟨[Ya,QM,Xm,XD,Qh,Qj,Qp,Qb,Qd,Qqe,Qs,QL,WpZ,QeQ,QNr,Qjk,.le QXb QsY,Qiq],[4,Q8l,Q8j,708672,51984328,51325244,458612,Wzh,Wak,987896,WzB,1848664,1325452,3115588,28683160,33062224,6961791,Q73]⟩,⟨[Ya,QM,Xm,XD,Qh,Qj,Qp,Qb,Qd,Qqe,Qs,QL,WpZ,QeQ,QNr,Qjk,Qiq,.le (.mul 8 QbP) QsY],[4,Q8l,Q8j,708672,51984328,51325244,458612,Wzh,Wak,987896,WzB,1848664,1325452,3115588,28683160,33062224,Q73,6961791]⟩]
private theorem Jq:FQ.allOk 17 JG=true:=by decide +kernel
private abbrev JH:List FQ.C:=[⟨[Ya,Xm,XD,Qh,Qa,Qk,Qd,Qc,Qg,Qs,QV,QZi,QpH,QfV,Qvh,Zdf,QZc,Qtz],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,(-79196642),(-64960994),5296032]⟩,⟨[Ya,Xm,XD,Qh,Qa,Qk,Qd,Qc,Qg,Qs,QV,QZi,QpH,QfV,Qvh,Zdg,QPq,Qtz],[42,19188078,7441056,443198934,255478044,87213966,95328660,10372908,132232050,19021962,107565672,22220685,104705979,(-145609596),40903617,(-172628932),64960994,15888096]⟩,⟨[Ya,Xm,XD,Qh,Qa,Qk,Qd,Qc,Qg,Qs,QV,QZi,QpH,QfV,Qvh,Zvn,Yu,Qtz],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,14235648,64960994,5296032]⟩]
private theorem Jr:FQ.allOk 17 JH=true:=by decide +kernel
private abbrev JJ:List FQ.C:=[⟨[Ya,QM,Qh,Qa,QR,Qk,QkM,Qd,Qc,Qg,Qs,QV,Qjo,Qz0,Ql,X5,WPR,XG,Qug],[20,ZPY,XtY,XoZ,91416564,XpI,ZsA,ZKI,Zqm,33529428,38496292,Xvf,XCX,48768564,ZPQ,ZI6,Wii,ZOk,Wii]⟩,⟨[Ya,QM,Qh,Qa,QR,Qk,QkM,Qd,Qc,Qg,Qs,QV,Qjo,Qz0,WPS,Wa3,Qv,QH2,Qug],[20,ZPY,XtY,XoZ,91416564,XpI,ZsA,ZKI,Zqm,33529428,38496292,Xvf,XCX,48768564,Wii,ZPQ,ZI6,ZOk,Wii]⟩,⟨[Ya,QM,Qh,Qa,QR,Qk,QkM,Qd,Qc,Qg,Qs,QV,Qjo,Qz0,W1G,Wa3,QfO,Yo,Qug],[20,ZPY,XtY,XoZ,91416564,XpI,ZsA,ZKI,Zqm,33529428,38496292,Xvf,XCX,48768564,Wii,ZPQ,ZI6,ZOk,Wii]⟩,⟨[Ya,Qh,Qa,Qj,QR,Qb,QkM,Qd,Qc,Qg,QV,Wm,Yf,Wa9,.le (.sub WI QbP) QP,.le (.sub WI QqU) QK,Wfs,.le (.add WGn Qcd) QT,Qug],[2,25188072,13341251,344218,6052366,832953,4985999,4539460,493948,7202572,5072458,1960766,9280142,2046275,913718,354336,15463362,756576,2781206]⟩]
private theorem Jw:FQ.allOk 18 JJ=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWm:Rules53 .a 256 ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.bi
  have d5:=h.q.hL
  have d6:=h.cz
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  have d9:=h.q.hX
  have e0:=h.q.he.2
  have e1:=h.so
  have e2:=h.pay.pos
  have e3:=h.q.hv.1
  have e4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,N,l,b8⟩|⟨K,N,l,b8,c5⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩
  ·exact jnp15 Jt 0 d3 d7 d4 e1 d6 e2 d8 un ue ezr erz K N l b8
  ·exact jnp15 Jt 1 d3 d7 d4 e1 e2 d8 un ue ezr erz K N l b8 c5
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩
   ·exact jnp16 Js 0 d3 d5 d9 e3 h.q.hr d4 d6 h.pay.floor av ez ezr erz hz.hw K N W
   ·exact jnp16 Js 1 d3 d5 d9 e0 d7 d4 d6 h.limit d8 ut rb ez ezr K N W
   ·exact jnp16 Js 2 d3 d5 d9 d7 e3 h.q.hr d4 d6 h.limit re ut erz K N D B
   ·exact jnp16 Js 3 d3 d5 d9 e0 d7 e3 d4 d6 h.limit d8 un ezr erz K N B
   ·exact jnp16 Js 4 d3 d5 d9 e3 h.q.ha d4 d6 d8 re ut ue erz K N o B
   ·rcases h.noGPay with F|⟨F,j⟩|F
    ·exact jLb fun A=>FQ.f8 Jv 0 e4 e3 h.q.hv.2 h.b0 e1 az hz.hw K F
    ·exact jLb fun A=>FQ.f1 Jx 0 D F
    ·obtain J|J:=step53 k 71
     ·exact jnp16 Js 5 d3 d5 d9 e0 d7 d4 d6 h.limit d8 un ez ezr K N B J
     ·obtain S|S:=step53 p 974
      ·rcases h.vCases with V|⟨V,a4,a6,b1,c6,c8⟩
       ·exact jnp16 Js 6 d3 d5 d9 e0 d4 d6 ut ez K N D B F J S V
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
        exact jLb fun A=>FQ.f8 Jv 1 e4 h.q.hv.2 K B F S V a4 vr
      ·obtain V|V:=step53 a 2
       ·exact jnp16 Js 7 d3 d5 d9 d7 e3 d4 d6 d8 un ezr K N B F J V
       ·obtain a0|a0:=step53 p 975
        ·rcases h.vCases with a2|⟨a2,c7,c9,d0,d1,d2⟩
         ·obtain b4|b4:=step53 r 1;exact jnp16 Js 8 d3 d5 d9 d4 d6 ut ez K N D F J V a0 a2 b4;exact jnp14 JD 0 d3 d5 d9 e0 d7 d4 d6 ut N D J S a2 b4
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a2
          exact jLb fun A=>FQ.f1 Jx 1 V c7
        ·exact jnp15 Jt 2 d3 d5 d9 d7 d4 d6 h.limit d8 ut ez ezr N J V a0
   ·exact jnp16 Js 9 d3 d5 d9 e0 d7 d4 d6 h.limit d8 un ez ezr erz K N B
  ·exact jnp15 Jt 3 d3 d5 d9 e4 e3 d4 d8 ut rb ez ezr erz K N l
  ·exact jnp15 Jt 4 d3 d5 d9 e4 e3 d4 d6 d8 ut rb ez ezr erz K N
  ·obtain D|D:=h.byR74 31
   ·exact jLb fun A=>FQ.f6 Jy 0 e3 ez kwz K D
   ·rcases h.neg hz with F|⟨F,j⟩
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;rcases h.ucJ with ⟨V,a4⟩|⟨V,a4⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩|⟨V,a4,a6,b1⟩;exact jnp15 Jt 5 d3 d5 e0 d7 d4 e1 d6 e2 K N l D J S V;obtain a0|a0:=ubS (ubj a) (by decide) 0;obtain a2|a2:=step53 w 0;exact jnp15 Jt 6 d3 d5 e4 d7 d4 d6 e2 d8 K N l D J S a2;exact jnp17 Jq 0 d3 d5 e3 h.b0 e1 d6 e2 d8 ay ez N l D S a4 a0 a2;obtain a2|a2:=step53 w 0;exact jnp15 Jt 6 d3 d5 e4 d7 d4 d6 e2 d8 K N l D J S a2;exact jnp15 Jt 7 d3 d5 e0 e3 h.b0 e1 d6 e2 d8 ez K N l S a2;exact jnp16 Js 10 d3 d5 e0 d7 d4 e1 d6 d8 h.pay.floor K N l J S a4 a6;exact jnp16 Js 11 d3 d5 e0 d7 d4 e1 d6 d8 K N l J S a4 a6 b1;exact jnp16 Js 10 d3 d5 e0 d7 d4 e1 d6 d8 h.pay.floor K N l J S a4 a6;exact jnp16 Js 12 d3 d5 e0 d7 d4 e1 d6 d8 K N l J S a4 a6 b1;exact jnp16 Js 13 d3 d5 e0 d7 d4 e1 d6 d8 K N l J S a4 a6 b1;rcases h.fix with V|⟨V,a4,a6⟩;exact jLb fun A=>FQ.f1 Jx 2 a7 V;exact jnp16 Js 14 d3 d5 e0 d4 d6 e2 uk ez K N l F J S a5 a6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jnp15 Jt 8 d3 d5 d7 d4 d6 e2 d8 K N l F J b9 b6 ve
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·exact jnp15 Jt 9 d3 d5 d7 d4 d6 e2 um ut kwz K N l D F J
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      exact jnp15 Jt 10 d3 d5 d7 d4 d6 e2 d8 kz K N l j J b6 ve
  ·exact jnp15 Jt 11 d3 d5 d9 e0 d7 d4 e1 e2 ut uk ez kwz K N l
  ·exact jnp15 Jt 12 d3 d5 d9 e0 d7 d4 e1 d6 e2 ut uk ez kwz K N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d4:=h.q.he.2
  have d7:=h.pay.pole.1
  have d9:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩;rcases hf with D|D;exact jnp16 Js 15 h.q.hL h.q.hX d4 h.q.hi h.q.hK h.bi h.cz d9 d7 un uv cm hg N D;exact jnp17 Jq 1 h.q.hL h.q.hX d4 h.q.hi h.q.ha h.b0 h.so h.cz d9 d7 ut av cm hg K N D;rcases hf with D|D;exact jnp16 Js 16 h.q.hL h.q.hX d4 h.q.hi h.bi h.so h.cz d9 d7 un uv cm hg K l D;exact jnp17 Jq 2 h.q.hL h.q.hX d4 h.q.hi h.q.ha h.b0 h.so h.cz d9 d7 ut av cm hg N l D;exact jnp16 Js 17 h.q.hX d4 h.q.hi h.bi h.so h.cz d9 d7 un uv cm gr her K N l;exact jnp17 Jq 3 h.q.hL h.q.hX d4 h.q.hi h.bi h.cz d7 h.pay.floor un uv av cm gr her hw K N
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.pay.pos
  have d6:=h.q.hi
  have d7:=h.so
  have d8:=h.pay.pole.1
  have e0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩
   ·rcases nu with D|D;exact jnp18 Jw 0 e0 d3 d6 h.q.ha h.b0 d7 d4 d5 d8 ut av hg hk hL hX I O D;exact jnp17 Jq 4 e0 d3 d6 h.bi d7 d4 d5 d8 un uv hg hk hL hX I O D
   ·rcases nu with D|D;exact jnp18 Jw 1 e0 d3 d6 h.q.ha h.b0 d7 d4 d5 d8 ut av hg hk I O U a1 D;exact jnp17 Jq 5 e0 d3 d6 h.bi d7 d4 d5 d8 un uv hg hk I O U a1 D
   ·rcases nu with D|D;exact jnp18 Jw 2 e0 d3 d6 h.q.ha h.b0 d7 d4 d5 d8 ut av hg hk I O U a1 D;exact jnp17 Jq 6 e0 d3 d6 h.bi d7 d4 d5 d8 un uv hg hk I O U a1 D
   ·rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩
    ·obtain F|F:=step53 w 0;exact jnp16 Js 18 e0 d6 h.bi d4 d5 re ut ur ue hk Q I O U D F;exact jnp16 Js 19 e0 d3 h.q.hv.1 d7 d4 d5 re ut uk hk hs Q I O U F
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 JA 0 d3 vr F;exact jnp16 Js 20 e0 d3 d6 h.bi d7 d4 d5 d8 hk Q I O U D c2 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·exact jnp18 Jw 3 d3 d6 h.q.hv.1 h.q.ha h.bi d7 d4 d5 d8 av ue cm hs lmu xmu Q y D
   ·rcases uca nuq with F|⟨F,j⟩
    ·exact jnp17 Jq 7 d3 d6 h.q.hv.2 h.bi d7 d4 d5 ut uv cm hk lmu xmu Q y D F
    ·rcases h.bucket hg with J|⟨J,a9⟩|⟨J,a9⟩|⟨J,a9⟩
     ·exact jLb fun A=>FQ.f1 Jx 3 Q J
     ·exact jnp17 Jq 8 d3 d6 h.bi d7 d4 d5 d8 ut ue hk rv xmu Q y F j a9
     ·rcases h.vCases with S|⟨S,a7,a5,b2,c1,c4⟩
      ·obtain V|V:=step53 w 0;exact jnp17 Jq 9 d6 h.bi d4 d5 re ut ur ue hk xmu y F j J a9 S V;exact jnp17 Jq 10 d3 h.q.hv.1 d7 d4 d5 re ut uk hk hs xmu y F j J a9 V
      ·have vr:=hv S
       obtain V|V:=h.byR74 0;exact jLb fun A=>FQ.f2 JA 0 d3 vr V;exact jnp17 Jq 11 d3 d6 h.bi d7 d4 d5 d8 hk xmu y F j J a9 S c4 V
     ·exact jnp17 Jq 12 d3 d6 h.bi d7 d4 d5 d8 ut ue cm hk rv xmu y F j a9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.q.hc
  have d6:=h.q.hX
  have d7:=h.q.hi
  have d8:=h.q.hv.1
  have d9:=h.b0
  have e0:=h.bi
  have e1:=h.q.hL
  have e2:=h.pay.pos
  have e3:=h.pay.pole.1
  have e4:=h.q.hv.2
  have e6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U⟩|⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U,_⟩|⟨I,O⟩
   ·exact jLb fun A=>FQ.f8 Jv 2 d8 e4 e6 d9 h.so hg hw high.eq I
   ·exact jLb fun A=>FQ.f8 Jv 3 d8 e4 e6 d9 h.so hg hw high.eq I
   ·exact jnp17 Jq 13 d5 d6 d3 d8 d9 d4 e2 e3 ut av hg la hw high.eq I O U
   ·exact jnp17 Jq 14 d5 e1 d6 d3 d7 d8 d9 d4 e2 e3 ut av hg la high.eq I O
   ·exact jnp17 Jq 15 d5 d3 d7 d8 d9 d4 e2 e3 ut av hg la high.eq I O U a1
   ·obtain D|D:=step53 r 179;obtain F|F:=step53 i 0;exact jLb fun A=>FQ.f8 Jv 4 d8 e6 d9 h.so hg high.eq I D F;obtain J|J:=step53 r 178;exact jLb fun A=>FQ.f8 Jv 5 d8 e4 e6 d9 h.so hg high.eq I J;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 w 333;exact jnp16 Js 21 d5 e1 d3 e4 e0 d4 e2 e3 Q I O U F J S V;exact jLb fun A=>FQ.f6 Jy 1 d8 e4 d9 h.so I D V;exact jLb fun A=>FQ.f8 Jv 6 d8 e4 d9 h.so hg high.eq I D a5;rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;rcases h.uCases with J|⟨J,a9,c0,b9,c3⟩;rcases h.ueM high with ⟨S,a7⟩|S|⟨S,a7,a5,b2⟩|⟨S,a7,a5,b2⟩;exact jnp16 Js 22 d5 e1 d3 d7 e0 h.so d4 e2 Q I O U D F J S;obtain V|V:=h.byR74 89;exact jLb fun A=>FQ.f2 JA 1 d3 D V;exact jnp17 Jq 16 d5 e1 d7 e0 d4 e2 e3 high.eq Q I O U D F J S V;exact jnp17 Jq 17 d5 e1 d3 d7 d9 h.so d4 e2 e3 hg high.eq I O U F J a7;exact jnp17 Jq 18 d5 e1 d3 d7 d8 d9 h.so d4 e3 h.pay.floor hg high.eq I O U J a5;exact jnp17 Jq 19 d5 e1 d3 d7 d9 h.so d4 e2 um hg high.eq I O U F a9 c0;obtain J|J:=step53 r 180;exact jLb fun A=>FQ.f5 JB 0 hg high.eq I j s J;exact jnp17 Jq 20 d5 e1 d3 d7 e0 d4 e2 e3 high.eq Q I O U F j b5 J
   ·rcases h.ubv high with ⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B,b7⟩|⟨D,W,o,B,b7⟩;exact jnp17 Jq 21 d5 d6 d3 e4 e0 d4 h.pay.floor uv av lm high.eq high.w2 Q I O U W;obtain F|F:=h.byR74 84;exact jLb fun A=>FQ.f6 Jy 2 d3 d8 e4 e6 hg lm F;rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩;obtain S|S:=step53 k 213;obtain V|V:=step53 b 0;exact jnp17 Jq 22 d5 d6 d4 ut lm high.eq Q I O U D o B F J S V;exact jnp17 Jq 23 d5 d6 d3 e0 d4 ut high.eq Q I O U D W B F J V;obtain V|V:=step53 p 834;exact jnp17 Jq 24 d5 d6 d3 e6 e0 d4 ut high.eq Q I O U D B J S V;exact jnp17 Jq 25 d5 d6 d3 d7 e6 e0 d4 ut hg high.eq I O U D J S V;exact jnp17 Jq 26 d5 d6 d3 d7 e0 d4 e3 high.eq high.w2 Q I O U B J a9 b6;rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 k 213;exact jLb fun A=>FQ.f8 Jv 7 d3 lm high.eq Q I W F J;obtain S|S:=step53 p 834;exact jnp17 Jq 27 d5 d6 d3 d7 e0 d4 ut high.eq Q I O U D B F J S;exact jnp17 Jq 25 d5 d6 d3 d7 e6 e0 d4 ut hg high.eq I O U D F J S;exact jLb fun A=>FQ.f6 Jy 3 d3 d7 high.w2 o F j;exact jnp17 Jq 28 d5 d6 d3 d8 e0 d4 ut ie lm high.eq Q I O U D W B;exact jnp17 Jq 29 d5 d6 d8 e4 e0 d4 ut ie lm high.eq Q I O U D W B
   ·rcases se Q I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact jnp17 Jq 30 d5 e1 d6 d3 d8 e4 e0 d4 h.pay.floor ut av lm high.eq high.w2 Q I O
    ·exact jnp17 Jq 31 d5 e1 d6 d3 d8 e4 e0 d4 h.pay.floor ut av lm high.eq high.w2 Q O ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Jr 0 e1 d6 d3 d7 d9 d4 e2 e3 ut av lm la high.eq high.w2 Q a8 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Jr 1 e1 d6 d3 d7 d9 d4 e2 e3 ut av lm la high.eq high.w2 Q a8 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Jr 2 e1 d6 d3 d7 d9 d4 e2 e3 ut av lm la high.eq high.w2 Q a8 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLocalA64At256x65



section UnitLedger65_s6_5_01
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBb9:MixRules62 .skip 16 ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,N,l,b8⟩|⟨K,N⟩|⟨K,N⟩|⟨K,N⟩|⟨K,N⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ezr,K,N,l,b8]
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩|⟨D,W,o,B⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,av,yn,ezr,erz,K,N,W]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,uv,ay,ezr,K,N,W]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,K,N,D,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,K,N,D,B,F]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,K,N,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,K,N,B,F]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,yn,erz,K,N,D,o,B]
   ·obtain F|F:=step53 w 0
    ·rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,ut,yn,K,N,D,B,F,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,K,N,B,F,J,a9,b6,vr]
    ·obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ay,ezr,hz.hw,K,N,o,B,F,J];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,erz,K,N,D,F,J]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,K,N,B,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ezr,erz,K,N,F]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,yn,ezr,erz,K,N]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,yn,rb,ezr,erz,az,K,N]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,N⟩|⟨K,N⟩|⟨K,N,l⟩|⟨K,N,l⟩|⟨K,N⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,N,D];linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,K,N,D];rcases h.far1 hg more K with D|D;linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,K,N,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,K,N,D];rcases hp with D|⟨D,W⟩|D;linarith only[K,D];rcases hf with F|F;linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,K,l,W,F];rcases h.vCases with J|⟨J,a9,c0,b9,c3,b6⟩;linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,yn,cm,hg,ef,hw,K,l,W,F,J];obtain S|S:=step53 r 17;linarith only[hg,D,F,a9,b9,S];linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,ie,K,l,W,F,J,a9,b6,S];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,hw,l,D];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,K,l];linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,K,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩;rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,hL,hX,I,O,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,hL,hX,I,O,D];rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,I,O,U,a1,D];rcases nu with D|D;linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,I,O,U,a1,D];linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,yn,ie,hs,rv,Q,I,O,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,ie,hs,hL,hX,xmu,Q,y,D];linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ur,ay,cm,ie,hs,rv,lmu,xmu,Q,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a8⟩|⟨Q,a8⟩|⟨Q,a8⟩
  ·have extra:=mainY Q
   simp only[Main,ubq,skipSpec] at extra
   specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U⟩|⟨I,O⟩|⟨I,O,U,a1⟩|⟨I,O,U⟩|⟨I,O,U,_⟩|⟨I,O⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·obtain D|D:=step53 r 15;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ie,hw,high.eq,Q,I,O,U,D]
   ·obtain D|D:=h.byR74 6;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 k 8;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,Q,I,O,D,J,S];linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,I,J,a5];obtain S|S:=step53 r 14;linarith only[h.q.ha,hg,high.eq,I,J,S];rcases h.uCases with V|⟨V,a4,a6,b1,c6⟩;obtain a0|a0:=h.byR74 7;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,F,J,S,V,a0];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,Q,I,O,F,V,a0];linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,F,J,a4,a6];obtain J|J:=h.byR74 7;linarith only[h.q.he.2,hg,high.eq,I,j,s,J];linarith only[h.q.hi,ie,hw,high.eq,Q,F,j,J]
   ·obtain D|D:=h.byR74 5;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=step53 r 12;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,I,D,J];rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=h.byR74 6;obtain a0|a0:=step53 w 19;linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,a1,F,J,S,V,a0];obtain a2|a2:=step53 i 0;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,I,V,a0,a2];obtain b4|b4:=step53 k 8;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,I,J,b4];linarith only[h.q.hc,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,a1,F,J,S,V,a2,b4];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,Q,I,O,U,a1,F,S,V];linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,U,a1,F,a7,a5];obtain J|J:=h.byR74 6;linarith only[h.q.he.2,hg,high.eq,I,j,s,J];linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,Q,I,O,U,a1,F,j,b5,J]
   ·obtain D|D:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,I,D];rcases h.vCases with F|⟨F,j,a3,s,b3,b5⟩;obtain J|J:=h.byR74 5;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 w 21;obtain a0|a0:=step53 i 0;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,I,J,a0];linarith only[h.q.hc,h.q.hL,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,D,F,J,S,V,a0];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,I,J,V];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,I,J,a5];rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=step53 k 10;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,Q,I,O,U,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,Q,I,O,U,F,J,S,V];linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,I,O,U,F,J,a7,a5];obtain J|J:=step53 r 12;linarith only[hg,high.eq,I,j,s,J];linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,Q,I,O,U,F,j,b5,J]
   ·clear * - I extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se Q I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩;rcases h.ubv high with ⟨F,j⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s,b3⟩|⟨F,j,a3,s,b3⟩;obtain J|J:=h.byT74 3;rcases h.uCases with S|⟨S,a7,a5,b2,c1⟩;obtain V|V:=h.byR74 5;linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,yn,ie,lm,high.eq,high.w2,Q,I,y7,D,j,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ay,ie,lm,high.eq,Q,I,y7,D,j,J,S,V];obtain V|V:=step53 T 13;obtain a0|a0:=step53 p 27;obtain a2|a2:=step53 k 17;obtain b4|b4:=step53 e 0;linarith only[h.q.hv.1,ie,lm,high.eq,Q,I,a2,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,Q,I,y7,D,j,a5,b4];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ay,high.eq,Q,eq7,y7,D,j,V,a0,a2];obtain a2|a2:=step53 k 17;linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,um,ay,ie,lm,high.eq,Q,I,y7,D,j,a5,a0,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,Q,eq7,y7,D,j,a5,V,a2];obtain a0|a0:=step53 k 17;obtain a2|a2:=step53 e 0;linarith only[h.q.hv.1,ie,lm,high.eq,Q,I,a0,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,Q,I,y7,D,a5,V,a2];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,Q,eq7,y7,D,j,J,a5,a0];obtain S|S:=h.byR74 5;obtain V|V:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,av,ay,lm,high.eq,Q,I,y7,D,J,S,V];rcases h.uCases with V|⟨V,a4,a6,b1,c6⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ay,ie,lm,high.eq,Q,I,y7,D,J,S,V];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,um,ay,ie,lm,high.eq,Q,I,y7,D,J,a6];obtain J|J:=h.byR74 5;obtain S|S:=step53 r 10;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,j,S];linarith only[h.q.hL,h.q.hX,h.cz,ut,yn,cm,high.eq,Q,I,y7,D,F,j,a3,s,J,S];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,Q,I,y7,D,F,j,s,J];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,yn,lm,high.eq,Q,I,y7,D,F,j,s];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,Q,I,y7,D,F,j,s];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,Q,I,y7,D,F,j,s];rcases h.ubv high with ⟨F,j⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s⟩|⟨F,j,a3,s,b3⟩|⟨F,j,a3,s,b3⟩;linarith only[b7,F];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,Q,I,y7,D,W,c2,s];linarith only[h.q.he.2,h.q.hi,high.w2,D,W,a3];linarith only[ie,high.w2,D,W,j];linarith only[ie,high.w2,D,W,j]
    ·rcases h.vCases with D|⟨D,W,o,B,b7,c2⟩;linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,Q,O,ge8,D];linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,high.w2,Q,O,ge8,D,W,c2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,Q,a8,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 Q with D|⟨D,W,o⟩|D;linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ie,high.eq,Q,a8,y,D];linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ie,high.eq,high.w2,Q,a8,y,D,W,o];linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ay,ie,high.eq,high.w2,high.w5,Q,a8,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,a8,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitLedger65_s6_5_01
