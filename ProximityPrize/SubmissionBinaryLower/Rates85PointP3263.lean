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
namespace ProximityPrize.SubmissionBinaryLower
private def Yh:FQ.R:=.le (.mul 1 QbD) QK
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add ZS5 ZU5) ZU3) (.mul 701408 QT)) ZVp) ZUq) ZVs) Qn
private def Yd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add ZS5 ZU5) ZU3) (.mul 701408 Q0)) ZVp) ZUq) ZVs) Qn
private def Yk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add ZS5 ZU5) ZU3) (.mul 701408 Wk)) ZVp) ZUq) ZVs) Qn
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add ZS5 QgU) ZU5) ZU3) (.mul (-3624190) QT)) (.mul 701408 Q0)) ZVp) ZUq) ZVs) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add ZS5 QgU) ZU5) ZU3) (.mul (-3624190) Q0)) (.mul 701408 Wk)) ZVp) ZUq) ZVs) Qn
private def Yi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add ZS5 QgU) ZU5) ZU3) (.mul (-3624190) Q0)) (.mul 701408 WI)) ZVp) ZUq) ZVs) Qn
private def Yj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add ZS5 QgU) ZU5) ZU3) (.mul (-3624190) QT)) (.mul 701408 Wk)) ZVp) ZUq) ZVs) Qn
private def Yr:FQ.R:=.eq Qqq Qkb
private def Ys:FQ.R:=.le WQh Q5
private def Yl:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add ZS5 QgU) ZU5) ZU3) (.mul (-3624190) Wk)) (.mul 701408 WI)) ZVp) ZUq) ZVs) Qn
private abbrev Jb:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩]
private theorem Jt:FQ.allOk 1 Jb=true:=by decide +kernel
private abbrev Jc:List FQ.C:=[⟨[Zh,Qtw,QGC],[2,1,1]⟩,⟨[QJI,QLo,Qmn],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem Y7:FQ.allOk 2 Jc=true:=by decide +kernel
private abbrev Jk:List FQ.C:=[⟨[ZdU,QyT,ZRa,Qkr,QmO,.le QI QFd],[12,1,6,(-6),2,10]⟩,⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩]
private theorem Y9:FQ.allOk 5 Jk=true:=by decide +kernel
private abbrev Jl:List FQ.C:=[⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Qk,QvV,QLb,.le QpY QD1,Xfj],[4,4,4,1,4]⟩,⟨[Qc3,Qw,QwE,QRv,.eq QJW WRr,Ys,.le Qhe W2S],[8,4,8,(-4),1,4,8]⟩,⟨[Xfk,QwE,.eq QJ (.sub Zfc QI),.eq QiB WRr,Ys,XFw,.le QI QCE],[4,8,(-4),1,4,4,8]⟩,⟨[Xo,Qk,Xe,Qw,QlY,ZQy,Xff],[5,3,3,3,1,(-4),6]⟩]
private theorem Y6:FQ.allOk 6 Jl=true:=by decide +kernel
private abbrev Jm:List FQ.C:=[⟨[Xo,Xe,Qhj,Qdm,W0y,Qax,Vd,ZSw],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Ja:FQ.allOk 7 Jm=true:=by decide +kernel
private abbrev Jo:List FQ.C:=[⟨[Qk,QvV,Xd6,W0j,Wks,XdJ,Qdx,Xo,W1S],[273,153,60,(-10),1,15,218,60,3]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,QiQ,Yr,.le QW QnK],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,Qud,Qf9,QiQ,Yr,WO2],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[Qd4,QEL,Qtp,QHO,.le WRr QpY,QhH,WP,.le QJ QkI],[14,4,12,8,3,6,6,12]⟩,⟨[Qa,QWQ,Qsj,QHO,Qgt,Qll,WP,Wbn,XFz],[8,6,3,6,1,3,4,6,9]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Wbn,Qk9],[3,1,3,1,2,1,2]⟩]
private theorem Y3:FQ.allOk 8 Jo=true:=by decide +kernel
private abbrev Jp:List FQ.C:=[⟨[Qj,Qk,Qb8,Wbo,XEs,Vat,.eq Qqq Xic,ZdY,Zwb,Zh],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem Y8:FQ.allOk 9 Jp=true:=by decide +kernel
private abbrev Jq:List FQ.C:=[⟨[Qj,Qk,QcZ,WkM,QZb,Zup,.eq QtR Xic,VbI,.le WlF Qi4,QH0,Zwb],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem Ju:FQ.allOk 10 Jq=true:=by decide +kernel
private abbrev Jd:List FQ.C:=[⟨[Ye,Qc,Qa,Qj,Qb,Qf,QB,Qg,Qe,Qi,Wm,Qu,Wr,Qd,Ql,Qv],[1,625702,3875538,901559,1877408,300,701408,244304,2232034,300,4852337,8575290,(-4554253),44617,101233,523679]⟩,⟨[Ye,Qc,Qa,Qj,Qb,Qf,Qg,Qe,Qi,Wm,Qu,Wr,Qd,Ql,QhQ,Qdz],[1,625702,3875538,901559,1877408,300,244304,2232034,300,4852337,8575290,(-4554253),44617,101233,701408,523679]⟩,⟨[Ye,Qc,Zf,XW,Qa,Qj,Qb,QB,Q6,Qm,Qu,Wf,QaL,Qx,Z4,QT9],[4,QHf,178468,404932,34910300,3608636,Wes,QOw,WhA,WZ9,Z6v,(-4554853),QOj,775938,2400,977216]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qb,QB,Qm,Qu,Wf,QaL,Qx,Qnh,.le XgG Q8,Q50],[8,5005616,356936,809864,42420132,73429236,15021664,5611264,WhA,65000884,(-8207547),4189432,1551876,3608636,1954432,38816296]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qb,QB,Qe,Qi,Qz,Wf,QaL,Qnh,Qd4,QT9],[4,QHf,178468,404932,21210066,69215060,Wes,QOw,Wps,45592736,32500442,4021337,QOj,Z6v,13092294,977216]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qb,QB,Qm,Qu,Wf,QaL,Qx,Qnh,XdV,Q50],[8,5005616,356936,809864,42420132,73429236,15021664,5611264,WhA,65000884,(-8207547),4189432,1551876,3608636,1954432,38816296]⟩,⟨[Ye,Qc,Zf,Qh,Qa,Qk,Qf,QB,Qg,Qm,WK,QC,WQ,Qho,Wb,QaJ],[2,ZBw,89234,16190068,16712864,1703398,5458814,ZCg,488608,4464068,775938,10665186,15162888,4436687,202466,ZAm]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qk,Qf,Qg,Qm,WK,QC,WQ,Qho,QhQ,Qdz],[2,ZBw,89234,202466,16190068,16712864,1703398,5458814,488608,4464068,775938,10665186,15162888,4436687,ZCg,ZAm]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qb,Qf,QB,Qg,Qe,WK,QC,WQ,Qqf,VnR],[6,3754212,267702,607398,12857660,90961330,3817942,7448306,4208448,1465824,13392204,Z5k,67708102,36560528,3142074,10167987]⟩,⟨[Ye,Qc,Zf,XW,Qh,Qa,Qk,Qf,QB,Qg,QC,Qqf,QdV,Wxf,QD,Qki],[4,QHf,178468,404932,3606236,61682336,3924088,11434920,QOw,977216,19261204,QOj,30843068,932109,1551876,Wps]⟩,⟨[Ye,Qc,Zf,XW,Qa,Qk,Qf,QB,Qg,Qe,Qqf,QdV,Wxf,QD,Qr,WfJ],[4,QHf,178468,404932,42421132,3924088,11434920,QOw,977216,Wps,QOj,53710508,932109,WhA,19261204,22867440]⟩,⟨[Ye,Qc,Zf,XW,Qa,Qb,QB,Qg,Qe,WY,QrU,Qqf,QdV,QD,QY,VU],[4,QHf,178468,404932,34910300,Wes,QOw,977216,Wps,Z6v,1926621,QOj,WhA,WhA,(-3608636),34302360]⟩,⟨[Ye,Qc,Zf,XW,Qa,Qb,QB,Qg,Qe,WQ,Qqf,QdV,Wxf,QD,XN,Qr],[4,QHf,178468,404932,69212660,Wes,QOw,977216,Wps,2400,QOj,53710508,6648969,WhA,Z6v,65000884]⟩,⟨[Ye,Qc,Zf,XW,Qj,Qk,Qf,QB,Qg,Qe,QC,QrU,Qqf,QD,Qad,Qb2],[2,ZBw,89234,202466,81312412,17983984,21739400,ZCg,488608,4464068,26855254,3389329,ZAm,WZ9,31443474,16622346]⟩,⟨[Ye,Qc,Zf,XW,Qa,Qb,Qf,QB,Qg,Qe,QC,QrU,Qqf,QD,Qad,Qe0],[2,ZBw,89234,202466,58640190,2344119,1411297,ZCg,488608,4464068,26855254,3389329,ZAm,WZ9,11115371,24033860]⟩]
private theorem Y2:FQ.allOk 15 Jd=true:=by decide +kernel
private abbrev Jf:List FQ.C:=[⟨[Yd,Qc,Zf,XW,Qo,Qj,Qw,Qb,QR,Qg,Wy,Qz,Qu,Wf,QaL,QgX,QjU],[1548,968586696,69067116,156708684,6856094802,29122657448,2199943158,2906691984,1085779584,186227668,1006123240,1286517158,25349421000,(-3774974591),810655092,46348620,191954924]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qp,Qf,QR,ZR,Qg,Qm,QC,Wf,QaL,QgX,Qx,Qlc],[4,QHf,178468,404932,487919892,482626430,Wes,QOw,159826654,977216,WZ9,40251018,(-71039953),QOj,13459490,775938,173286144]⟩,⟨[Yd,Qc,Zf,XW,Qo,Qj,Qp,Qb,QR,ZR,Qg,Qm,Qu,Wf,QaL,Qx,QxB],[40,25028080,1784680,4049320,121324925,521533724,243664,75108320,28056320,48520370,68086,ZtX,634169820,(-94068900),20947160,7759380,4852037]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,ZR,Qe,Q6,Qm,QC,Qz,Qu,Wf,QaL,QgX,QkF],[212,132648824,9458804,21461396,398074096,148698496,760057316,77621706,876226616,395569502,203192716,118746420,1502180648,(-534028257),111019948,16829404,25896224]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qw,Qb,QR,Qe,Qm,QC,Qz,Qu,Wf,QaL,Qf7,QxA],[4,QHf,178468,404932,37264576,271876,Wes,QOw,1259054,7669082,269476,2034992,48963000,(-9440933),QOj,7329120,488608]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,ZR,Qe,Q6,Qm,QC,Qz,Qu,Wf,QaL,QgX,Qc2],[212,132648824,9458804,21461396,398074096,148698496,2030438116,177786346,209276696,295404862,1488231756,218911060,759496488,(-582889057),111019948,41259804,25896224]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,ZR,Qe,Q6,Qm,QC,Qz,Qu,Wf,QaL,QgX,QhI],[212,132648824,9458804,21461396,398074096,148698496,1786134116,14102666,402276856,459088542,1131547916,55227380,1101522088,(-553572577),111019948,26601564,25896224]⟩,⟨[Yd,Qc,Zf,XW,Qo,Qj,Qw,Qb,QR,Qg,QeB,Wy,Qz,Qu,Wf,QaL,QjU],[1548,968586696,69067116,156708684,6856094802,29122657448,2199943158,2906691984,1085779584,139879048,46348620,1006123240,1286517158,25349421000,(-3774974591),810655092,191954924]⟩,⟨[Yd,Qc,Zf,XW,Qo,Qj,Qp,Qw,Qb,QR,Wy,Qu,Qkw,Wf,QaL,Qe3,QjU],[108,67575816,4818636,10933164,624261988,2870247560,523578168,106372,202792464,75752064,130032652,1985830304,1891508,(-300211831),56557332,4330876,13392204]⟩,⟨[Yd,Qc,Zf,XW,Qa,Qb,QR,ZR,Qe,Qi,Qt,QC,Qz,Wf,QaL,Qe3,Qlc],[12,Zb5,535404,Wck,97212572,W7c,Wez,146889000,WVx,9440728,9849244,127337480,28907964,(-63823529),Wej,977216,161547240]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qj,Qb,QR,ZR,Qe,Qi,Qz,Qu,Wf,QaL,QkF],[4,QHf,178468,404932,7326720,9502684,22880612,Wes,QOw,Zj1,Wps,WhA,WhA,24532600,(-9440933),QOj,488608]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qw,Qb,QR,Q6,Qm,QC,Qu,Wf,QaL,Qx,Qf7,QxA],[4,QHf,178468,404932,33194592,271876,Wes,QOw,2034992,WZ9,269476,48963000,(-9440933),QOj,775938,7329120,488608]⟩,⟨[Yd,Qc,Zf,XW,Qw,Qb,QR,Q6,Qm,Wf,QaL,Qe3,Qx,Qc2,QR9,Qr,XN],[3228,2019766056,144023676,326780124,11595459350,6061241424,2264145024,40056664606,7831187718,(-10251197071),1690435812,553720480,626181966,103822590,1080193308,52455713388,54677814720]⟩,⟨[Yd,Qc,Zf,XW,Qp,Qb,QR,ZR,Qm,Wf,QaL,Qx,Qc2,QR9,Qr,Qad,Zv],[80,50056160,3569360,8098640,253942494,150216640,56112640,1074258160,194081480,(-225379330),41894320,15518760,13428227,7312134,1046075186,119598420,1007069025]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qb,QR,Qm,QC,Qu,Wf,QaL,Qe3,Qx,Qc2,QR9,Z4],[540,337879080,24093180,54665820,14959229658,1013962320,378760320,1310049990,6902886078,8415731460,(-1536792185),282786660,77632592,104751630,14556111,130085838,8528642473]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,ZR,Qm,Qu,Wf,QaL,Qe3,Qx,Qc2,W0K,QCe,Zv],[21000,13139742000,936957000,2125893000,39431868000,14729568000,90368816730,50946388500,170627320500,(-39677246740),10997259000,709274512,4073674500,867152337,1268255790,31635747450,103470712255]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qb,QR,Qm,QC,Qu,Wf,QaL,Qe3,Qx,Qc2,Z4,Q50],[108,67575816,4818636,10933164,1086811104,202792464,75752064,262009998,227149452,1307342760,(-215816551),56557332,7817728,20950326,1465824,130726256,260171676]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qb,QR,ZR,Q6,Qm,QC,Qu,Wf,QaL,Qx,QhI,WkK],[8,5005616,356936,809864,9383636,15021664,5611264,68405120,19271976,WhA,27140516,56122444,(-25532257),4189432,1551876,977216,26601564]⟩]
private theorem YW:FQ.allOk 16 Jf=true:=by decide +kernel
private abbrev Jg:List FQ.C:=[⟨[Yd,Qc,Zf,XW,Qb,QR,Qe,Q6,Qi,Qz,Wf,QaL,Qe3,QhI,Qnh,WxK,Q2W],[11148,6975325896,497390316,1128545484,20932688784,7819296384,24882715032,44904322782,127066955232,90578731854,(-9569141521),5837973492,1442236676,1399389556,126165984440,4401988148,76323718780]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qb,QR,Qm,QC,Qu,Wf,QaL,Qe3,Qx,QhI,Qnh,.le Q8 Wk7],[480,300336960,21416160,48591840,1291799883,901299840,336675840,1164488880,1681969784,3059068148,(-233686227),251365920,67928518,93112560,14556111,4550969692,115631856]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,Qe,Qi,QC,Qz,Wf,QaL,Qe3,Qnh,WxK,QCe,Qd4],[412,257789224,18382204,41707996,773615696,288980096,919598008,1443130132,3252921676,1721084688,972373671,215755748,111635192,10231501800,234252328,1674527880,6420156964]⟩,⟨[Yd,Qc,Zf,XW,Qa,Qb,QR,Qe,Qi,Wm,Qz,Wf,QaL,Qe3,QhI,Qnh,Q2W],[388,242772376,17311396,39278404,2554812986,728550704,272146304,866029192,6269670554,1847175162,3152542874,(-182998871),203187452,10709456,31330792,2716897400,2032513600]⟩,⟨[Yd,Qc,Zf,XW,Qb,QR,Qe,Qi,QC,Qz,Wf,QaL,Qe3,Qnh,QCe,Qd4,WF5],[412,257789224,18382204,41707996,773615696,288980096,919598008,1443130132,3252921676,1721084688,972373671,215755748,111635192,10231501800,1674527880,6420156964,234252328]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qw,QB,Qb,Qg,Qe,QeB,Qz,Qu,Qkw,Wf,QgE,Qdz],[172,107620744,7674124,17412076,1754245076,314295900,16579341,322965776,7109988,383909848,34910300,417275182,1857366362,18330959,(-265679279),120642176,90072788]⟩,⟨[Yd,Qc,Zf,XW,Qo,Qj,Qb,QR,Qg,We,Qm,QC,Qu,Qkw,QpM,Qce,QgX],[4,QHf,178468,404932,469703948,580054998,Wes,QOw,977216,1551876,Wps,382364882,131345500,WZ9,23963001,QOj,WZ9]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qw,Qb,QR,QeB,QC,Qz,Qu,Qkw,WJ,QpM,Qce,QjU],[36,22525272,1606212,3644388,188599708,56354574,67597488,25250688,4330876,139879048,65016326,251847982,26651216,323407018,94296109,18852444,4464068]⟩,⟨[Yd,Qc,Zf,XW,Qj,Qw,Qb,QR,Qm,QC,Qz,Qu,Qkw,WJ,QpM,Qce,Qe3],[12,Zb5,535404,Wck,72705088,26580150,W7c,Wez,WVx,44783148,2327814,109134482,Zj1,23096278,23436719,Wej,977216]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qk,Qf,QR,Qg,Qe,QC,QrU,Qqf,QD,QnF,Qf7],[4,QHf,178468,404932,34449304,61682336,3924088,11434920,QOw,977216,Wps,19261204,14489425,QOj,WhA,61686136,30843068]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qk,Qf,QR,Qe,QC,QrU,Qqf,QD,QnF,Qf7,QkF],[12,Zb5,535404,Wck,115563112,89279840,16658344,39190840,Wez,WVx,38239292,44689795,Wej,WYw,238805288,97415284,1465824]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qk,Qf,QR,Qe,QC,QrU,Qqf,QD,QnF,Qf7,Qc2],[12,Zb5,535404,Wck,135107432,55077280,21544424,44076920,Wez,WVx,18694972,53240435,Wej,WYw,263235688,72984884,1465824]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qj,Qk,Qf,QR,Qe,QrU,Qqf,QD,QnF,Qf7,QhI],[4,QHf,178468,404932,51267468,7241356,283116,8810168,16321000,QOw,Wps,18153985,QOj,WhA,86116536,25956988,488608]⟩,⟨[Yd,Qc,Zf,XW,Qh,Qa,Qb,QR,Qg,WK,QrU,Qqf,QdV,Qaj,QLj,Qr,QjU],[36,22525272,1606212,3644388,375682260,46348620,67597488,25250688,4330876,576586920,39659929,18852444,85391972,446554268,22320340,585007956,4464068]⟩,⟨[Yf,Zf,XW,Qh,Qa,Z1,Qk,Qf,QR,Qg,Qe,Qi,Qt,QrY,QhQ,Qqf,Qph],[1,44617,101233,13427577,3826625,2796327,48913,1926621,701408,244304,2232034,3691700,8543737,625702,10558828,523679,6778658]⟩,⟨[Yf,Zf,XW,Qh,Qa,Qk,Qf,QR,Qg,Qe,Qm,Qt,QrY,QhQ,WPi,Qce,Qph],[4,178468,404932,53710308,11578064,3924088,11434920,QOw,977216,8854664,73472,19261204,QHf,49692184,1162607,QOj,30843068]⟩,⟨[Yf,XW,Qh,Qa,Qk,Qf,QR,Qg,Qe,Qm,Qt,QrY,QhQ,QcY,Qd,Qce,Qph],[4,404932,53710308,11578064,3924088,11434920,QOw,977216,8854664,73472,19261204,QHf,49692184,1162607,178468,QOj,30843068]⟩,⟨[Yf,Qc,Qa,Qb,QR,Qg,Q6,Qm,Xq,Wm,Qy,Zg,Qbk,Quf,QnW,Qr,XN],[1,625702,16916446,1877708,701408,244304,13040908,2232034,650,386669,(-4554853),3624190,44617,101233,523679,16250221,8576190]⟩,⟨[Yf,Qc,Qh,Qa,Qb,QR,Qg,Qe,Qy,Zg,Qbk,Quf,QnW,Qr,Qad,QD,Qe0],[1,625702,13427577,17303765,1877708,701408,244304,2232034,8873374,3624190,44617,101233,523679,16250221,4852037,4852037,13428227]⟩,⟨[Yf,Qc,Qh,Qk,Qf,QR,Qg,Qe,Q6,QU,Zg,Qbk,Quf,QnW,Qr,QD,XM],[2,ZBw,11433620,799437,4554853,ZCg,488608,4464068,15421534,1162607,7248380,89234,202466,ZAm,9630602,WZ9,21210566]⟩,⟨[Yf,Qc,Qh,Qa,Qb,QR,Qg,WK,Xq,Qy,Zg,Qbk,Quf,QnW,Qr,Qaj,W8],[1,625702,13427577,3875538,1877708,701408,244304,8576190,4852037,4021337,3624190,44617,101233,523679,16250221,13428227,2232034]⟩,⟨[Yf,Qc,Qh,Qa,Qk,Qf,QR,Qg,Qe,QU,Zg,Qbk,Quf,QnW,QY,QD,VZ],[2,ZBw,11433620,21210566,799437,4554853,ZCg,488608,4464068,1162607,7248380,89234,202466,ZAm,9630602,WZ9,15421534]⟩,⟨[Yf,Qc,XW,Qh,Qj,Qk,Qf,QR,Qg,Qe,XS,Zg,QcY,Qd,Qce,QD,.le Xgv QW],[12,Zb5,Wck,161130924,111900916,54193396,76725892,Wez,WBo,WVx,127263396,43490280,24698387,535404,Wej,WYw,134950336]⟩,⟨[Yf,Qa,Qj,Qb,QR,Qg,Qe,QA,QA4,Qj9,QaJ,Qww,Qd,Wb,Qlu,QD,XGI],[12,104730900,216654468,W7c,Wez,WBo,WVx,Xlu,38484664,QHf,Wej,(-13664559),535404,Wck,161130924,WYw,205820760]⟩,⟨[Yf,Qh,Qa,Qb,QR,Qg,Qe,QA4,Qj9,QaJ,Qww,Qd,Wb,Qlu,Qr,QD,WOM],[12,102906480,207645180,W7c,Wez,WBo,WVx,38484664,QHf,Wej,12064011,535404,Wck,WYw,195002652,WYw,Xlu]⟩,⟨[Yf,Qh,Qk,Qf,QR,Qg,Qe,QA4,Qj9,QaJ,Qww,Qd,Wb,Qlu,Qr,QD,XM],[12,68601720,11772264,Z6v,Wez,WBo,WVx,38484664,QHf,Wej,3487821,535404,Wck,92529204,57783612,WYw,127263396]⟩]
private theorem Y0:FQ.allOk 16 Jg=true:=by decide +kernel
private abbrev Jh:List FQ.C:=[⟨[Yk,Qc,Zf,XW,Qa,Qw,Qb,QO,Qe,Qi,Wm,Qj1,Qz,Qu,Wf,QaL,Qc2,QqM],[4,QHf,178468,404932,24938218,41534080,Wes,QOw,Wps,54383202,18767026,39088640,27512162,4988280,(-9440933),QOj,488608,39088640]⟩,⟨[Yk,Qc,Zf,XW,Qa,Qb,QO,Qe,Qdb,Qm,QC,Qz,Qu,Wf,QaL,Qc2,Q2W,Qvd],[4,QHf,178468,404932,2171164,Wes,QOw,7969198,39534066,958938,37534052,8745136,4988280,(-9440933),QOj,488608,39088640,39534066]⟩,⟨[Yk,Qc,Zf,XW,Qh,Qa,Qb,QO,Qg,Qe,Qj1,Qqf,Wxf,QD,Qlc,QqM,Qr,We1],[4,QHf,178468,404932,53710508,69215060,Wes,QOw,977216,Wps,Z6v,QOj,15225759,WhA,Z6v,Z6v,65000884,XDe]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qj,QB,Qk,Qf,QO,Qg,Qe,Wy,Qyt,QgE,V9,Qqf,Qmp],[60,2677020,6073980,XCt,Xwg,XUH,XUQ,151390524,XYt,Z7T,Zj1,Xn5,ZtX,37542120,375265944,32282967,Z5X,277587612]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qj,QB,Qk,Qf,QO,Qg,Qe,Wy,Qyt,QgE,WPi,Qce,Qmp],[60,2677020,6073980,XCt,Xwg,XUH,XUQ,151390524,XYt,Z7T,Zj1,Xn5,ZtX,37542120,375265944,63703707,Z5X,277587612]⟩,⟨[Yc,XW,Qh,Qj,QB,Qk,QO,Qg,Qm,Wy,Qyt,XY,Qip,QcY,Qd,Qce,Qmp,.le QH QaX],[8,809864,15866332,24484600,10959368,23341282,5611264,1954432,17856272,1034584,5005616,38362946,53191338,(-8140311),356936,4189432,11993952,72848312]⟩,⟨[Yc,XW,Qh,Qa,QB,Qb,QO,Qg,Qm,Wy,Qyt,Qip,QcY,Qd,Qce,Qmp,Qr,Vmy],[4,404932,46296112,69215060,5479684,Wes,QOw,977216,Wps,517292,QHf,7414196,5520581,178468,QOj,5996976,64483592,40301736]⟩,⟨[Yc,XW,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qyt,QcY,Qd,Qce,Qmp,QY,QbL,QD,VmB],[4,404932,53710308,36424156,5923080,13433912,QOw,977216,Wps,QHf,2162103,178468,QOj,5996976,11265236,(-5996976),WhA,20848108]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qp,Qb,QO,Qe,QeB,Qt,Wy,Qyt,QiM,Qip,ZJ,QkP,Qce],[4,178468,404932,49227760,86468532,47547168,Wes,QOw,Wps,977216,16476500,977216,QHf,11993952,3505332,46031352,6509285,QOj]⟩,⟨[Yj,Qc,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qm,Qt,QhQ,QU,Qd,Wb,Qnu,WM,Qeh],[2,ZBw,26855154,5789032,799437,4554853,ZCg,488608,4427332,36736,9630602,23594688,1162607,89234,202466,7710767,ZAm,7710767]⟩,⟨[Yj,Qc,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qm,Qt,QhQ,QU,Qof,QcB,Ql,Yh,Qeh],[2,ZBw,26855154,5789032,799437,4554853,ZCg,488608,4427332,36736,9630602,23594688,1162607,7710767,89234,202466,ZAm,7710767]⟩,⟨[Yj,Qc,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qm,Qt,QhQ,QU,Qog,QcB,X3,QnW,Qeh],[2,ZBw,26855154,5789032,799437,4554853,ZCg,488608,4427332,36736,9630602,23594688,1162607,7710767,89234,202466,ZAm,7710767]⟩,⟨[Yj,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qm,Wm,QrY,QU,Ww,QsU,QCx,QhB,.le (.add QD1 VC) QK,Qeh],[4,42043506,21208666,1598874,9109706,QOw,977216,5057463,3870673,11666802,QHf,2325214,9630602,178468,404932,7097376,QOj,4772832]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qa,Qj,Qk,QO,Qg,Qe,Qm,Wy,QgE,XV,Zm,Qg6,QaL],[20,12514040,892340,2024660,180533872,31558788,31577788,138481176,ZZQ,4886080,2887614,41753066,4511536,112574608,XDe,(ZW2),21234569,ZXp]⟩,⟨[Yc,Qc,Qh,Qj,Qk,Qf,QO,Qg,Qe,Qi,Wy,QgE,Zm,QlV,Qd,Wb,QaJ,Qyw],[12,Zb5,280707380,239164312,54193396,76725892,Wez,WBo,WVx,323565744,127263396,211036512,(-127263396),24698387,535404,Wck,Wej,119576456]⟩,⟨[Yc,Qc,Qh,Qa,Qk,Qf,QO,Qg,Qe,Qi,Wy,QgE,Zm,QlV,Qd,Wb,QaJ,Qyl],[28,17519656,256376700,239164312,46729820,99305644,19639424,6840512,62496952,37493800,57783612,14089904,(-57783612),17768851,1249276,2834524,14663012,119595456]⟩,⟨[Yc,Qc,Zf,Qh,Qj,Qk,QO,Qg,Qe,Qm,Wy,QgE,XV,Zm,Qbg,Ql,Qdz,WxG],[8,5005616,356936,69057670,31566388,61704228,5611264,1954432,10622682,7233590,8116372,63965116,38362946,(-46479318),10071767,809864,4189432,15779394]⟩,⟨[Yc,Qc,Zf,Qh,Qa,Qk,Qf,QO,Qg,Qe,QgE,XV,Zm,Qbg,Ql,Qdz,Qo8,QD],[8,5005616,356936,78528810,27058652,46370584,3608636,5611264,1954432,17856272,28790092,28891806,(-28891806),7140515,809864,4189432,13533126,38816296]⟩,⟨[Yc,Qc,Zf,Qh,Qa,Qj,Qk,Qf,QO,Qg,We,QgE,Zm,Qbg,Ql,Qdz,W8,QLj],[20,12514040,892340,268551540,119576456,27066252,50463508,XDe,ZZQ,4886080,ZtX,112574608,(ZW2),21234569,2024660,ZXp,44640680,92529204]⟩,⟨[Yc,Qc,XW,Qh,Qb,QO,Qg,Qe,QeB,Qm,Wy,VG,Zm,QA,Qb9,Va,Qd,Qdz],[132,82592664,13362756,1436977652,247857456,92585856,5508852,17879508,26739276,276748980,28990308,308723236,923918676,529009716,1091337488,(-203788701),5889444,69125628]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qp,Qb,QO,QeB,Qt,Wy,VG,Zm,QA,Qb9,QbC,Qce,QjU],[324,202727448,14455908,32799492,2525331928,1162786616,608377392,227256192,38977884,739085484,143736128,1585342076,4852151044,804865844,4537171344,848664981,169671996,40176612]⟩,⟨[Yc,Qc,Zf,XW,Qj,Qp,Qb,QO,Qm,Zm,Qb9,QbC,Qce,Qx,Qm0,Qmu,Qul,VuY],[20,12514040,892340,2024660,1767183816,1791281116,37554160,ZZQ,48520370,999775100,2072034000,388379545,ZXp,3879690,333262700,300907120,36560528,68234976]⟩,⟨[Yc,Qc,Zf,XW,QB,QO,Qm,VG,Zm,Qb9,QbC,Qce,Qx,Qmu,Qul,VaI,Qr,WP],[1076,673255352,48007892,108926708,5027352956,754715008,2610395906,1233616012,6167380660,11299925712,2111912617,563478604,208727322,6607228420,88665716,85539672,10878009376,2020413808]⟩,⟨[Yc,Qc,Zf,XW,Qh,QB,Qb,QO,Qm,VG,Zm,Qb9,QbC,Qce,Qx,VaI,Qr,Qa3],[12,Zb5,535404,Wck,117122090,Z5k,98151174,Wez,Z5k,44008834,Xlu,73283504,13664559,Wej,2327814,WBo,195002652,75618678]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qa,Qb,QO,Qe,Zm,QA,Qb9,QbC,Qce,Qul,QY,QbL,QD],[4,QHf,178468,404932,53710308,12839528,Wes,QOw,Wps,17995084,35853996,50486928,9440933,QOj,488608,(-78415100),13109004,WhA]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qb,QO,Qm,Zm,Qb9,Qce,W0o,Qx,QZS,Qr,QJr,.le Q8 (.k 209),VoK],[8,5005616,356936,809864,2876023016,15021664,5611264,WhA,672742452,1374478424,4189432,185932361,1551876,69215060,1514302968,3548770668,136475688,1364893052]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qb,QO,Qm,Zm,QcI,Qb9,QbC,Qce,Qx,QZS,Qr,QJr,VaJ],[20,12514040,892340,2024660,229797452,37554160,ZZQ,48520370,(-58208892),68237844,229017392,38423197,ZXp,3879690,2443040,373865220,35125872,33778492]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qa,Qb,QO,Qm,Zm,Qb9,QbC,Qce,Qx,QZS,Qr,Q2W,Qo8],[4,QHf,178468,404932,73254628,68237844,Wes,QOw,WZ9,63621240,141739240,9440933,QOj,775938,488608,74773044,68507320,136878468]⟩]
private theorem YZ:FQ.allOk 17 Jh=true:=by decide +kernel
private abbrev Ji:List FQ.C:=[⟨[Yc,Qc,Zf,XW,Qh,Qa,Qb,QO,Qm,VG,Qb9,Qce,W0o,Qx,Qr,QJr,.le (.add (.k 209) Q1) Q8,QCe],[12,Zb5,535404,Wck,151426850,178532958,W7c,Wez,Z5k,WZ9,4673984,Wej,12064011,2327814,195002652,Xlu,WBo,Z5k]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qb,QO,Qm,Qq,VG,Zm,Qb9,QbC,Qce,Qx,Qmt,Qbm,QUq],[12,Zb5,535404,Wck,77152908,W7c,Wez,Z5k,188631860,107323616,307721124,229638064,42981039,Wej,2327814,28907964,6370792,WBo]⟩,⟨[Yc,Qc,Zf,XW,Qp,Qb,QO,Qm,Qq,VG,Zm,Qb9,QbC,Qce,Qx,Qmt,Qbm,QUq],[12,Zb5,535404,Wck,77152908,W7c,Wez,Z5k,111478952,107323616,307721124,229638064,42981039,Wej,2327814,28907964,6370792,WBo]⟩,⟨[Yc,Qc,Zf,XW,Qh,Qp,Qb,QO,Qe,QeB,Qm,Wy,VG,Zm,QA,Qb9,Qce,Qgn],[12,Zb5,535404,Wck,125125480,23871692,W7c,Wez,5882250,WBo,20902158,5473376,33073796,96679660,41414396,104554416,Wej,19527855]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qj,Qk,QO,Qg,Qe,Qm,Wy,XV,Zm,WeM,Qa6,QaJ,QLr],[20,892340,2024660,180533872,31558788,31577788,138481176,ZZQ,4886080,2887614,41753066,4511536,XDe,(ZW2),(-125088648),(-12514040),ZXp,21234569]⟩,⟨[Yc,XW,Qh,Qa,Qj,Qk,QO,Qg,Qe,Qm,Wy,XV,Zm,WeM,Qa6,QaJ,QJj,Qd],[20,2024660,180533872,31558788,31577788,138481176,ZZQ,4886080,2887614,41753066,4511536,XDe,(ZW2),(-125088648),(-12514040),ZXp,21234569,892340]⟩,⟨[Yc,Zf,XW,Qh,Qa,QB,Qb,QO,Qg,Wy,VG,Zm,WeM,Qa6,QaJ,Qr,Qg1,QjU],[108,4818636,10933164,763934390,10957902,65016326,202792464,75752064,12992628,130032652,619282906,1729760760,1306226600,(-67575816),56557332,1624991216,256903071,13392204]⟩,⟨[Yc,Zf,XW,Qh,Qj,Qp,Qb,QO,Qm,Zm,QA,WeM,Qa6,QaJ,Qg1,Qx,Qmu,Qul],[4,178468,404932,27492300,39357564,269476,Wes,QOw,WZ9,17995084,22744992,47984120,(-2502808),QOj,9440933,775938,13109004,488608]⟩,⟨[Yc,Zf,XW,Qh,Qb,QO,Qg,Qm,VG,Zm,WeM,Qa6,QaJ,Qr,Qg1,Qx,Zt,QZS],[120,5354040,12147960,1511959978,225324960,84168960,204258,291122220,682690190,1902509460,1434076720,(-75084240),62841480,2241514236,282206700,23278140,365496,14556111]⟩,⟨[Yc,Zf,XW,Qp,Qb,QO,Qm,Qq,VG,Zm,WeM,Qa6,QaJ,Qr,Qg1,Qx,Qmt,QUq],[12,535404,Wck,83523700,W7c,Wez,Z5k,92366576,107323616,307721124,222129640,(-7508424),Wej,19112376,42981039,2327814,28907964,WBo]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qk,Qf,QO,Qg,Qe,Zm,WeM,Qa6,QaJ,QY,QbL,QD,QLr],[20,892340,2024660,268551540,119576456,50463508,XDe,ZZQ,4886080,44640680,(ZW2),(-125088648),(-12514040),ZXp,(-27066252),(ZW2),ZtX,21234569]⟩,⟨[Yc,XW,Qh,Qa,Qk,Qf,QO,Qg,Qe,Zm,WeM,Qa6,QaJ,QY,QbL,QD,QJj,Qd],[20,2024660,268551540,119576456,50463508,XDe,ZZQ,4886080,44640680,(ZW2),(-125088648),(-12514040),ZXp,(-27066252),(ZW2),ZtX,21234569,892340]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qb,QO,Qe,QeB,Zm,QA,WeM,Qa6,QaJ,QY,QbL,QD,Qg1],[4,178468,404932,52733092,3067368,Wes,QOw,Wps,977216,10177356,35853996,32348664,(-2502808),QOj,(-78415100),9200140,WhA,6509285]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qj,Qk,QO,Qg,Qe,Qm,Wy,XV,Zm,QEJ,QdF,QaJ,QNh],[60,2677020,6073980,541601616,94676364,94733364,415443528,Z7T,Zj1,8662842,125259198,13534608,XYt,(-277587612),(-362751904),12514040,Z5X,63703707]⟩,⟨[Yc,Qh,Qa,Qj,Qk,Qf,QO,Qg,We,Zm,QEJ,QdF,QaJ,Qww,Qd,Wb,W8,QLj],[60,XCt,Xwg,81198756,151390524,XYt,Z7T,Zj1,291122220,(-277587612),(-362751904),12514040,Z5X,63703707,2677020,6073980,Xn5,277587612]⟩,⟨[Yc,Qa,Qb,QO,Qe,QeB,Qq,Zm,QEJ,QdF,QaJ,Qww,Qd,Wb,QY,QbL,QD,QPl],[12,281250780,W7c,Wez,WVx,WBo,164486688,138094056,314672776,QHf,Wej,(-19527855),535404,Wck,30515964,135162408,WYw,322685964]⟩,⟨[Yc,Zf,XW,Qh,Qb,QO,Qg,Qe,QeB,Qm,Wy,VG,Zm,QA,QEJ,QdF,QaJ,QRP],[132,5889444,13362756,1436977652,247857456,92585856,5508852,17879508,26739276,276748980,28990308,308723236,923918676,529009716,1036275712,27530888,69125628,203788701]⟩,⟨[Yc,Zf,XW,Qh,Qa,Qk,QO,Qg,Qe,Qm,Wy,Qyt,VG,XV,Zm,QA,Qg2,QaJ],[42,1873914,4251786,429104588,235170498,112440090,29459136,10260768,20273994,73471434,18947562,1420496,39201733,95651913,3005724,70238517,24858988,21994518]⟩]
private theorem Y1:FQ.allOk 17 Ji=true:=by decide +kernel
private abbrev Jj:List FQ.C:=[⟨[Yi,Qc,Qh,Qa,Qj,QB,Qk,Qf,Zw,Qg,Qe,Wy,QgE,QU,Qd,Wb,QjC,WM,QjB],[60,37542120,XCt,Xwg,XUH,XUQ,23983110,136645590,Z7T,Zj1,Xn5,ZtX,337723824,127407414,2677020,6073980,XBt,Z5X,XBt]⟩,⟨[Yi,Qc,Qh,Qa,Qj,QB,Qk,Qf,Zw,Qg,Qe,Wy,QgE,QU,Qkk,QcB,Ql,Yh,QjB],[60,37542120,XCt,Xwg,XUH,XUQ,23983110,136645590,Z7T,Zj1,Xn5,ZtX,337723824,127407414,XBt,2677020,6073980,Z5X,XBt]⟩,⟨[Yi,Qc,Qh,Qa,Qj,QB,Qk,Qf,Zw,Qg,Qe,Wy,QgE,QU,Qoz,QcB,X3,QnW,QjB],[60,37542120,XCt,Xwg,XUH,XUQ,23983110,136645590,Z7T,Zj1,Xn5,ZtX,337723824,127407414,XBt,2677020,6073980,Z5X,XBt]⟩,⟨[Yi,Qh,Qa,Qj,QB,Qk,Qf,Zw,Qg,Qe,Wy,Qyt,QU,Wb,QR2,Q6D,QPp,.le (.add QD1 Qao) QK,QjB],[60,XCt,Xwg,XUH,XUQ,23983110,136645590,Z7T,Zj1,Xn5,ZtX,37542120,127407414,2195577,2677020,3878403,375265944,Z5X,XBt]⟩,⟨[Yl,Qa,Qb,Qf,Zw,Qg,Qj1,QdN,WEQ,Qi1,QaJ,Qww,Qd,Wb,Qlu,Qr,QD,QqM,W8],[12,166476348,1948080,20584416,Wez,WBo,41161032,41161032,120806728,QHf,Wej,(-3372351),535404,Wck,161130924,112664988,WYw,41161032,WVx]⟩,⟨[Yl,Qh,Qa,Qb,Zw,Qg,Qe,Qj1,QdN,WEQ,Qi1,QaJ,Qww,Qd,Wb,Qr,QD,QqM,ZQ1],[12,161130924,207645180,W7c,Wez,WBo,WVx,Xlu,Xlu,244313224,QHf,Wej,(-13664559),535404,Wck,195002652,WYw,Xlu,XYt]⟩,⟨[Yl,Qh,Qa,Qb,Zw,Qg,Qe,Qa4,QdN,WEQ,Qi1,QaJ,Qww,Qd,Wb,Qr,QD,Qvd,WOM],[24,322261848,415290360,45064992,16833792,5863296,53568816,WYw,(-58224444),(-39479560),5005616,12568296,38684133,1070808,2429592,390005304,116448888,WYw,XYt]⟩]
private theorem Y5:FQ.allOk 18 Jj=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC7W:Rules53 .p 32 ⟨19181473,17303765,-16250221,4554853,8873374,-13427627,-4021337,0,625702,50,244304,2232034,-3624190,701408,44617,101233,523679⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.q.hL
  have d5:=h.cz
  have d6:=h.q.hX
  have d7:=h.bi
  have d8:=h.pay.pole.1
  have d9:=h.q.hi
  have e0:=h.q.hv.1
  have e1:=h.pay.pos
  have e2:=h.q.he.2
  have e3:=h.so
  have e4:=h.q.hr
  have e6:=h.q.he.1
  have e7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨K,J,a1,b5⟩|⟨K,J,a1,b5,c2⟩|⟨K,J⟩|⟨K,J,a1⟩|⟨K,J⟩|⟨K,J,a1⟩|⟨K,J,a1⟩|⟨K,J⟩
  ·exact jnp15 Y2 0 d3 d9 e0 d7 e3 d5 e1 d8 un ue erz K J a1 b5
  ·exact jnp15 Y2 1 d3 d9 e0 d7 e3 e1 d8 un ue erz K J a1 b5 c2
  ·rcases h.noGPay with D|⟨D,B⟩|D
   ·rcases h.ucJ with ⟨F,o⟩|⟨F,o⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩;exact jnp16 YW 0 d3 d4 d6 e6 e0 e4 d7 d5 e1 av ezr erz K J D o;exact jnp16 YW 1 d3 d4 d6 e0 e7 e3 d5 h.limit e1 ut ez K J D F o;exact jnp16 YW 2 d3 d4 d6 e6 e0 e7 d7 d5 h.limit e1 ut erz K J F W;exact jnp16 YW 3 d3 d4 d6 d7 d5 h.limit d8 re ut ez ezr erz K J D W;exact jnp16 YW 4 d3 d4 d6 e0 e4 d7 d5 d8 ut ez ezr erz K J s W;exact jnp16 YW 5 d3 d4 d6 d7 d5 h.limit d8 re ut ez ezr erz K J D W;exact jnp16 YW 6 d3 d4 d6 d7 d5 h.limit d8 re ut ez ezr erz K J D W
   ·exact jnp16 YW 7 d3 d4 d6 e6 e0 e4 d7 d5 e1 h.pay.floor av ezr erz K J B
   ·rcases h.ucJ with ⟨F,o⟩|⟨F,o⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩|⟨F,o,s,W⟩
    ·exact jnp16 YW 8 d3 d4 d6 e6 e0 e7 e4 d7 d5 av erz az K J D o
    ·exact jnp16 YW 9 d3 d4 d6 d9 d7 d5 h.limit d8 un uv ez ezr K J D o
    ·exact jnp16 YW 2 d3 d4 d6 e6 e0 e7 d7 d5 h.limit e1 ut erz K J F W
    ·exact jnp16 YW 10 d3 d4 d6 e2 d9 e0 d7 d5 h.limit d8 un ezr erz K J W
    ·exact jnp16 YW 11 d3 d4 d6 e0 e4 d7 d5 re ut ez erz K J F s W
    ·obtain I|I:=step53 p 62
     ·rcases h.vCases with S|⟨S,a6,a7,b1,c5,c8⟩
      ·obtain U|U:=step53 w 0;exact jnp16 YW 12 d3 d4 d6 e4 d7 d5 re ut K J D F W I S U;obtain V|V:=step53 e 0;exact jnp16 YW 13 d3 d4 d6 e7 d7 d5 h.limit ut K J F W I S U V;exact jnp16 YW 14 d3 d4 d6 e0 d7 d5 ut ez erz K J D F W I V
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
       exact jLb fun A=>FQ.f8 Y3 3 e6 e7 K D W I S a6 vr
     ·obtain S|S:=step53 a 2;obtain U|U:=ubS (ubj a) (by decide) 0;exact jnp17 YZ 0 d3 d4 d6 d9 e4 d7 d5 d8 un ue ay ezr erz K J W U;exact jnp17 YZ 1 d3 d4 d6 d9 d7 d5 d8 h.oddLimit ut ez ezr erz K J W S U;obtain U|U:=step53 e 0;exact jnp16 YW 15 d3 d4 d6 d7 d5 h.limit ut erz K J D F W I S U;obtain V|V:=step53 r 1;obtain j|j:=step53 p 88;exact jLb fun A=>FQ.f8 Y3 0 e0 ez erz K D S U V j;exact jnp15 Y2 2 d3 d4 d6 d9 e0 d7 d5 re ut erz K J F U j;exact jnp16 YW 16 d3 d4 d6 e0 d7 d5 ut ez erz K J D F W U V
    ·obtain I|I:=step53 k 8;exact jnp16 YW 17 d3 d4 d6 e0 d7 d5 h.limit re ut ez erz K J F W I;obtain S|S:=step53 p 87;obtain U|U:=step53 a 2;exact jnp16 Y0 0 d3 d4 d6 d7 d5 d8 re un ezr K J D W I S U;obtain V|V:=step53 p 86;exact jnp16 Y0 1 d3 d4 d6 e2 d7 d5 ut ez erz K J D F W I V;obtain j|j:=step53 r 1;exact jnp16 Y0 2 d3 d4 d6 d7 d5 d8 un ez ezr K J D I S U j;exact jnp15 Y2 3 d3 d4 d6 e2 d9 d7 d5 ut erz K J F I V j;obtain U|U:=step53 a 2;exact jnp16 Y0 3 d3 d4 d6 d9 d7 d5 d8 un ue ezr K J D W I U;obtain V|V:=step53 r 1;obtain j|j:=step53 p 88;exact jnp16 Y0 4 d3 d4 d6 d7 d5 d8 un ez ezr K J D I U V j;exact jnp15 Y2 4 d3 d4 d6 e2 d9 d7 d5 d8 un ezr K J I V j;exact jnp15 Y2 5 d3 d4 d6 e2 d9 d7 d5 ut erz K J F I S V
  ·exact jnp16 Y0 5 d3 d4 d6 e0 e4 h.q.ha d7 e1 d8 h.pay.floor ezr erz az K J a1
  ·rcases h.noGPay with D|⟨D,B⟩|D;exact jnp16 Y0 6 d3 d4 d6 e6 e0 d7 d5 e1 um ut ez erz az K J D;exact jnp16 Y0 7 d3 d4 d6 e0 e4 d7 d5 h.pay.floor ez ezr erz az hz.hw K J B;exact jnp16 Y0 8 d3 d4 d6 e0 e4 d7 d5 ut ez ezr erz az hz.hw K J D
  ·exact jnp15 Y2 6 d3 d4 e2 d9 h.b0 e3 d5 e1 ut uk ez kwz K J a1
  ·exact jnp15 Y2 7 d3 d4 d6 e2 d9 h.b0 e3 e1 ut uk ez kwz K J a1
  ·obtain D|D:=h.byR74 7
   ·exact jLb fun A=>FQ.f6 Y6 1 e0 ez kwz K D
   ·obtain F|F:=ubV hb0 (by decide) (-3)
    ·exact jnp15 Y2 8 d3 d4 d6 e2 d9 d7 e3 d5 e1 d8 uk ez kwz J F
    ·rcases h.uCases with I|⟨I,a5,a9,a8,b4⟩
     ·rcases h.ucJ with ⟨S,a6⟩|⟨S,a6⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩|⟨S,a6,a7,b1⟩
      ·obtain U|U:=h.byT74 0;exact jLb fun A=>FQ.f2 Y7 0 I S U;exact jnp15 Y2 9 d3 d4 d6 e2 d9 h.b0 e3 d5 e1 ez J D F I U
      ·obtain U|U:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with V|⟨V,b2,b7,b8,c1,c6⟩
        ·obtain j|j:=step53 r 16;exact jnp15 Y2 10 d3 d4 d6 d9 h.b0 e3 d5 e1 d8 J D F I V j;exact jnp17 YZ 2 d3 d4 d6 e2 d9 d7 d5 e1 d8 ay J F I a6 U V j
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
         exact jnp15 Y2 11 d3 d4 d6 d9 d7 d5 e1 d8 kz K J D I V ve
       ·obtain V|V:=step53 w 0
        ·rcases h.vCases with j|⟨j,c7,c9,d0,d1,d2⟩
         ·exact jnp15 Y2 12 d3 d4 d6 d9 d7 d5 e1 d8 kwz J D F I V j
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
          exact jLb fun A=>FQ.f2 Y7 1 ya U c7
        ·obtain j|j:=step53 k 0;exact jnp15 Y2 13 d3 d4 d6 e0 h.b0 e3 d5 e1 d8 ez K J I V j;exact jnp15 Y2 14 d3 d4 d6 d9 d7 e3 d5 e1 d8 ez K J I V j
      ·exact jnp16 Y0 9 d3 d4 d6 e2 d9 h.b0 e3 d5 e1 d8 ez K J I a6 a7
      ·exact jnp16 Y0 10 d3 d4 d6 e2 d9 h.b0 e3 d5 d8 ez K J I a6 a7 b1
      ·exact jnp16 Y0 9 d3 d4 d6 e2 d9 h.b0 e3 d5 e1 d8 ez K J I a6 a7
      ·exact jnp16 Y0 11 d3 d4 d6 e2 d9 h.b0 e3 d5 d8 ez K J I a6 a7 b1
      ·exact jnp16 Y0 12 d3 d4 d6 e2 d9 e0 h.b0 e3 d5 d8 K J I a6 a7 b1
     ·rcases h.fix with S|⟨S,a6,a7⟩;exact jLb fun A=>FQ.f1 Jt 0 a5 S;exact jnp16 Y0 13 d3 d4 d6 e2 d9 d7 d5 e1 uk K J D I a9 a6 a7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hX
  have d4:=h.q.he.2
  have d6:=h.q.hi
  have d7:=h.pay.pos
  have d9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨K,J⟩|⟨K,J,a1⟩|⟨K,J,a1⟩|⟨K,J⟩;rcases hf with D|D;exact jnp16 Y0 14 h.q.hL d3 d4 d6 h.q.hK h.b0 h.so h.cz d7 d9 un uv cm hg J D;exact jnp17 YZ 3 h.q.hL d3 d4 d6 h.q.hv.1 h.q.ha h.b0 h.so h.cz d7 d9 av cm hg K J D;rcases hf with D|D;exact jnp16 Y0 15 h.q.hL d3 d4 d6 h.b0 h.so h.cz d7 d9 ut uv cm hg J a1 D;exact jnp17 YZ 4 h.q.hL d3 d4 d6 h.q.hv.1 h.q.ha h.b0 h.so h.cz d7 d9 av cm hg J a1 D;rcases hf with D|D;exact jnp16 Y0 16 d3 d4 d6 h.b0 h.so h.cz d7 d9 ut uv cm hg K J a1 D;rcases h.vCases with F|⟨F,o,s,W,b6,c4⟩;obtain I|I:=step53 k 16;exact jnp17 YZ 5 d3 d4 h.q.hv.1 h.q.ha h.b0 h.cz d7 ut av cm ef her K J a1 D I;exact jnp17 YZ 6 d3 d4 d6 h.q.ha h.bi h.cz d7 ut av cm her K J a1 D F I;obtain I|I:=step53 r 33;exact jLb fun A=>FQ.f5 Y9 0 hg K D o W I;exact jnp17 YZ 7 d3 d4 d6 h.b0 h.so h.cz d7 d9 cm K J a1 D F o c4 I;exact jnp17 YZ 8 h.q.hL d3 d4 d6 h.q.hv.2 h.bi h.cz d9 h.pay.floor uv av cm gr her hw K J
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.2
  have d4:=h.cz
  have d5:=h.pay.pos
  have d6:=h.q.hi
  have d7:=h.q.hc
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,Q⟩|⟨O,Q,l,a4⟩|⟨O,Q,l,a4⟩|⟨O,Q,l⟩
   ·rcases nu with D|D;exact jnp18 Y5 0 d7 d3 d6 e1 h.q.ha h.b0 h.so d4 d5 e0 av hg hs hL hX O Q D;exact jnp17 YZ 9 d7 d3 d6 h.b0 h.so d4 d5 e0 ut uv hg hs hL hX O Q D
   ·rcases nu with D|D;exact jnp18 Y5 1 d7 d3 d6 e1 h.q.ha h.b0 h.so d4 d5 e0 av hg hs O Q l a4 D;exact jnp17 YZ 10 d7 d3 d6 h.b0 h.so d4 d5 e0 ut uv hg hs O Q l a4 D
   ·rcases nu with D|D;exact jnp18 Y5 2 d7 d3 d6 e1 h.q.ha h.b0 h.so d4 d5 e0 av hg hs O Q l a4 D;exact jnp17 YZ 11 d7 d3 d6 h.b0 h.so d4 d5 e0 ut uv hg hs O Q l a4 D
   ·rcases h.vCases with D|⟨D,B,a0,a2,b3,c0⟩
    ·obtain F|F:=step53 w 0;exact jnp16 Y0 17 d7 d6 h.bi d4 d5 re ut ur ue hk N O Q l D F;rcases h.uCases with I|⟨I,a5,a9,a8,b4⟩;obtain S|S:=step53 i 0;obtain U|U:=step53 k 0;exact jLb fun A=>FQ.f5 Y9 1 e1 h.b0 h.so F S U;exact jnp16 Y0 18 d7 d3 d6 h.bi d4 d5 e0 hk N O Q l D F I U;exact jnp16 Y0 19 d7 d3 h.b0 h.so d4 d5 e0 re hs N O Q l D I S;exact jnp16 Y0 20 d7 d3 d6 h.bi d4 d5 uk ur hk N O Q l D I a5
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;exact jLb fun A=>FQ.f2 Y7 2 d3 vr F;exact jnp16 Y0 21 d7 d3 d6 h.b0 h.so d4 d5 e0 hs N O Q l D c0 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;exact jnp18 Y5 3 d3 d6 e1 h.q.ha h.b0 h.so d4 d5 e0 av cm hs hX lmu xmu N y D;exact jnp17 YZ 12 d3 d6 h.b0 h.so d4 d5 e0 ut ue cm hs rv lmu xmu N y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.cz
  have d4:=h.q.he.2
  have d5:=h.q.hX
  have d6:=h.q.hL
  have d7:=h.bi
  have d8:=h.pay.pos
  have d9:=h.q.hi
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  have e2:=h.b0
  have e3:=h.q.hc
  have e4:=h.so
  have e5:=h.q.hv.2
  have e6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,Q,l,a4⟩|⟨O,Q,l⟩|⟨O,Q,l⟩|⟨O,Q⟩|⟨O,Q,l,a4⟩|⟨O,Q,l⟩|⟨O,Q,l,_⟩|⟨O,Q⟩
   ·exact jLb fun A=>FQ.f8 Y3 1 e1 e5 e6 e2 e4 hg hw high.eq O
   ·exact jLb fun A=>FQ.f8 Y3 2 e1 e5 e6 e2 e4 hg hw high.eq O
   ·rcases h.uCases with D|⟨D,B,a0,a2,b3⟩;obtain F|F:=step53 r 31;exact jLb fun A=>FQ.f8 Y3 4 e1 e5 e6 e2 e4 hg high.eq O F;exact jnp16 Y0 22 e3 d5 d4 e1 e2 e4 d3 d8 e0 hw N O Q l D F;exact jLb fun A=>FQ.f8 Y3 5 e1 e5 e2 e4 hg hw high.eq O a0
   ·exact jnp17 YZ 13 e3 d6 d5 d4 d9 e1 e2 d3 d8 e0 ut av hg la high.eq O Q
   ·obtain D|D:=h.byR74 12;exact jnp17 YZ 14 e3 d4 e1 e2 e4 d3 d8 e0 un av hg high.eq O Q l a4 D;exact jnp17 YZ 15 e3 d4 d9 e2 e4 d3 d8 e0 un av hg high.eq O Q l a4 D
   ·obtain D|D:=step53 r 22;exact jnp17 YZ 16 e3 d6 d4 e1 e2 d3 d8 e0 ut av hg la high.eq O Q l D;rcases h.uCases with F|⟨F,o,s,W,b6⟩;exact jnp17 YZ 17 e3 d6 d4 d9 e2 e4 d3 d8 e0 hg la high.eq O Q l D F;exact jnp17 YZ 18 e3 d6 d4 d9 e1 e2 e4 d3 d8 um hg high.eq O Q l o s
   ·exact jnp17 YZ 19 e3 d5 d4 d7 d3 d8 e0 h.pay.floor ut av lm high.eq high.w2 N O Q l
   ·rcases se N O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,B⟩|⟨D,B,a0,a2⟩|⟨D,B,a0,a2⟩|⟨D,B,a0,a2,b3⟩|⟨D,B,a0,a2,b3⟩;exact jnp17 YZ 20 e3 d6 d5 d4 e5 d7 d3 h.pay.floor uv av lm high.eq high.w2 N O Q B;obtain F|F:=step53 p 213;exact jnp17 YZ 21 e3 d6 d5 e1 e5 d7 d3 ut high.eq N O Q D B a0 a2 F;rcases h.vCases with I|⟨I,a5,a9,a8,b4,b9⟩;obtain S|S:=step53 b 0;exact jnp17 YZ 22 e3 d6 d5 e6 d3 ut lm high.eq N O Q D a0 a2 F I S;exact jnp17 YZ 23 e3 d6 d5 d4 e6 d7 d3 ut lm high.eq N O Q D F I S;exact jnp17 YZ 24 e3 d6 d5 d4 d9 d7 d3 e0 high.eq high.w2 N O Q a2 I a5 b9;rcases h.vCases with F|⟨F,o,s,W,b6,c4⟩;obtain I|I:=step53 k 34;exact jLb fun A=>FQ.f8 Y3 6 d4 lm high.eq N O B F I;obtain S|S:=step53 p 209;obtain U|U:=step53 a 3;exact jnp17 YZ 25 e3 d6 d5 d4 d7 d3 ut high.eq N Q eq7 D a2 F I S U;exact jnp17 YZ 26 e3 d6 d5 d4 d7 d3 ut high.eq high.w5 N O Q D a2 F I U;obtain U|U:=step53 a 2;obtain V|V:=ubS (ubj a) (by decide) 0;obtain j|j:=h.byR74 10;exact jLb fun A=>FQ.f6 Y6 2 d4 e6 hg high.eq eq7 I j;exact jLb fun A=>FQ.f8 Y3 7 d9 ay high.eq N B a0 F V j;obtain j|j:=step53 r 22;exact jLb fun A=>FQ.f6 Y6 3 ya hg high.eq eq7 I V j;exact jnp17 YZ 27 e3 d6 d5 d4 d9 d7 d3 ut high.eq N O Q D a2 F U j;exact jnp17 Y1 0 e3 d6 d5 d4 d9 d7 d3 ut lm N Q eq7 D F I S U;exact jLb fun A=>FQ.f6 Y6 0 d4 d9 high.w2 a0 F o;exact jnp17 Y1 1 e3 d6 d5 d4 d7 d3 ut ie lm high.eq N O Q D B a0 a2;exact jnp17 Y1 2 e3 d6 d5 e5 d7 d3 ut ie lm high.eq N O Q D B a0 a2
    ·exact jnp17 Y1 3 e3 d6 d5 d4 e5 d7 d3 e0 h.pay.floor ut av lm high.eq high.w2 N Q ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with D|⟨D,B,a0,a2,b3,c0⟩;rcases hb2 N with F|⟨F,o⟩|F;exact jnp17 Y1 4 d6 d5 d4 d9 e1 e2 d3 d8 e0 ut av la high.eq N a3 y F;exact jnp17 Y1 5 d5 d4 d9 e1 e2 d3 d8 e0 ut av la high.eq N a3 y F o;rcases h.ubv high with ⟨I,a5⟩|⟨I,a5,a9,a8⟩|⟨I,a5,a9,a8⟩|⟨I,a5,a9,a8,b4⟩|⟨I,a5,a9,a8,b4⟩;exact jnp17 Y1 6 d6 d5 d4 d9 e6 d7 d3 d8 av lm high.eq N a3 y D F a5;exact jnp17 Y1 7 d6 d5 d4 e1 e5 d7 d3 ut high.eq high.w2 N a3 y F I a9 a8;exact jnp17 Y1 8 d6 d5 d4 d7 d3 d8 ut lm high.eq N a3 y D F I a5 a8;exact jnp17 Y1 9 d6 d5 e5 d7 d3 ut ie lm high.eq N a3 y D F I a5 a8;exact jnp17 Y1 9 d6 d5 e5 d7 d3 ut ie lm high.eq N a3 y D F I a5 a8;rcases hb2 N with F|⟨F,o⟩|F;exact jnp17 Y1 10 d6 d5 d4 d9 e2 e4 d3 d8 e0 high.eq N a3 y D B c0 F;exact jnp17 Y1 11 d5 d4 d9 e2 e4 d3 d8 e0 high.eq N a3 y D B c0 F o;exact jnp17 Y1 12 d6 d5 d4 d9 d7 d3 e0 h.pay.floor high.eq high.w2 N a3 y D B c0 F
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 N with D|⟨D,B,a0⟩|D;exact jnp17 Y1 13 d6 d5 d4 d9 e1 e2 d3 d8 e0 ut av la high.eq N a3 y D;obtain F|F:=h.byR74 31;exact jLb fun A=>FQ.f6 Y6 4 d4 e1 e5 e6 lm N F;rcases h.vCases with I|⟨I,a5,a9,a8,b4,b9⟩;rcases h.uCases with S|⟨S,a6,a7,b1,c5⟩;obtain U|U:=ubS (ubj a) (by decide) 0;rcases h.ubv high with ⟨V,b2⟩|⟨V,b2,b7,b8⟩|⟨V,b2,b7,b8⟩|⟨V,b2,b7,b8,c1⟩|⟨V,b2,b7,b8,c1⟩;exact jnp18 Y5 4 d9 d7 e4 d3 d8 ay high.eq N a3 y D B a0 F I S U V;obtain j|j:=step53 r 64;exact jnp16 Y0 23 d9 e1 d7 d3 d8 e0 high.w2 N a3 y D B a0 F S j;exact jnp18 Y5 5 d4 d9 d7 d3 d8 e0 ay high.eq N a3 y D B a0 I S U j;obtain j|j:=step53 k 64;exact jLb fun A=>FQ.f10 Ju 0 e1 e2 e4 ay high.eq N D F U b2 j;exact jnp16 Y0 24 d4 d9 d7 d3 d8 e0 N a3 y D B a0 F I S j;exact jLb fun A=>FQ.f8 Y3 8 e1 ay ie lm high.eq U b2;exact jLb fun A=>FQ.f8 Y3 8 e1 ay ie lm high.eq U b2;obtain V|V:=step53 k 64;obtain j|j:=step53 i 0;exact jLb fun A=>FQ.f9 Y8 0 e1 e2 e4 ya high.eq N D U V j;exact jnp16 Y0 25 d4 e2 e4 d3 d8 e0 N a3 y D B a0 F I S j;exact jnp18 Y5 6 d4 d9 d7 d3 d8 e0 ya high.eq N a3 y D B a0 I S U V;exact jnp17 Y1 14 d4 d9 e1 e2 e4 d3 d8 um high.eq N a3 y D B a0 a6 a7;obtain S|S:=h.byR74 32;exact jLb fun A=>FQ.f7 Ja 0 d4 e5 high.eq high.w2 N I a5 S;exact jnp17 Y1 15 d9 d7 d3 e0 h.pay.floor ie high.eq N a3 y D B a0 I a5 b9 S;exact jnp17 Y1 16 d6 d5 d4 d7 d3 d8 e0 h.pay.floor ut av lm high.eq high.w2 N a3 y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact jnp17 Y1 17 d6 d5 d4 d9 e2 d3 d8 e0 ut av cm lm la high.eq high.w2 a3 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
