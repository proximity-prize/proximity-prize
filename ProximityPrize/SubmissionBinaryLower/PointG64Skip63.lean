import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63

import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x70
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
open ProximityPrize.SubmissionBinaryLower.JCells73
set_option linter.all false
set_option Elab.async false
section ProofsCompactGate64b71
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private def Yl:FQ.R:=.eq Zgp QAj
private def Ym:FQ.R:=.le XgB QF
private def Yo:FQ.R:=.le QW (.k 37)
private def Yf:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTf (.mul 13077904 QH)) (.mul 36938096 WD)) XJx) (.mul (-16088039) WO)) (.mul 5399506 QQ)) ZVH) (.mul 60427028 Q4)) QUE) (.mul 1513831 QP)) (.mul 1043618 QK)) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add ZTf (.mul 13077904 QH)) (.mul 36938096 WD)) XJx) (.mul (-16088039) WO)) (.mul 5399506 QQ)) (.mul 66301602 QF)) ZVH) (.mul 60427028 Q4)) (.mul (-13928056) QS)) QSl) (.mul 1513831 QK)) (.mul 1043618 QT)) Qn
private abbrev YY:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Yz:FQ.allOk 1 YY=true:=by decide +kernel
private abbrev YZ:List FQ.C:=[⟨[QoM,QoV],[1,1]⟩]
private theorem YA:FQ.allOk 3 YZ=true:=by decide +kernel
private abbrev Y0:List FQ.C:=[⟨[W9,Qk,Qlb,Qla,ZH,Vd],[2,1,1,1,-3,1]⟩]
private theorem Y8:FQ.allOk 6 Y0=true:=by decide +kernel
private abbrev Y1:List FQ.C:=[⟨[Qa,Qk,Qub,WOR,Yl,Ym,QrD,QD],[28,4,4,12,-1,4,12,12]⟩,⟨[Qa,Xn,Qj,Qli,Q5U,Q5R,Q6d,QZ2],[3,3,5,6,1,-1,1,9]⟩,⟨[W9,QsL,Qli,WeR,WfK,QLC,QY,Vd],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem YF:FQ.allOk 7 Y1=true:=by decide +kernel
private abbrev Y2:List FQ.C:=[⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHI],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHJ],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,QbG,VrE,Yo],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,QbG,WjP,WkN],[14,6,6,2,2,12,-6,1,10]⟩,⟨[W9,Qxi,QyY,Qxf,XeW,QHZ,XN,Zwd],[14,4,12,8,3,6,6,12]⟩]
private theorem YB:FQ.allOk 8 Y2=true:=by decide +kernel
private abbrev Y3:List FQ.C:=[⟨[Yf,Qc,Qa,Qb,Qd,Qg,Qe,Qi,Wm,Qz,Qu,WQ,Wr,Ql,Qv],[2,QAq,30400477,Qjs,200,QoE,120854056,2849023,38787091,2881023,58331886,32000,-26123808,QC9,QCZ]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qw,Qb,Qd,Qe,Qm,QaR,QC,Qu,QeD,Qdq],[2,QAq,QC9,55870668,128160376,5316474,Qjs,200,81812179,24488421,606394,61155142,94715526,12602892,QCZ]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,Qg,Qe,Qm,QC,WY,WQ,QeM,Qaw],[2,QAq,QC9,94237954,33281500,Qjs,200,QoE,QxO,QQq,5762046,58331886,Zpo,12207340,QCZ]⟩]
private theorem YG:FQ.allOk 14 Y3=true:=by decide +kernel
private abbrev Y4:List FQ.C:=[⟨[Yf,Qc,ZE,Qo,Qj,Qb,Qd,Qg,Qe,Qm,QC,Qu,Qkw,QZ,WF,QgX],[2,QAq,QC9,1015015396,1238571977,Qjs,200,QoE,QxO,QQq,827332883,266832456,QQq,-48239066,QCZ,QQq]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qp,QB,Qb,Qd,Wy,Qz,Qu,QZ,WF,W8,QjU],[1,5399506,1513831,40947595,133697938,19965676,2402064,QGZ,100,2145891,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qj,QB,Qb,Qd,Wy,QC,Qz,Qu,QZ,WF,W8,QjU],[1,5399506,1513831,60913271,133697938,2402064,QGZ,100,2145891,19965676,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qa,Qb,Qd,ZR,Qe,Qi,Qt,QC,Qz,QZ,WF,Qe3,Qlc],[4,Xr8,6055324,117993864,QvH,400,171239232,241708112,14531936,3898988,146919472,47016588,-72563547,4174472,1212788,189431052]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QxB],[2,QAq,QC9,17455301,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qw,Qb,Qd,ZR,Qe,Qm,Qu,WJ,QZ,WF,QGl],[2,QAq,QC9,15788369,3729016,5316474,Qjs,200,QvN,QxO,QQq,70308819,42598527,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QJu],[2,QAq,QC9,3811436,3729016,30621594,23508294,Qjs,200,QvN,QxO,QQq,76523706,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QkF,Qxo],[4,Xr8,6055324,3074917,25649852,61243188,65208408,QvH,400,ZlI,Zpo,153047412,-31269724,4174472,909591,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QHY],[4,Xr8,6055324,13686812,7458032,61243188,47016588,QvH,400,QNO,ZlI,Zpo,153047412,-31269724,4174472,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QHX],[8,43196048,12110648,51629384,14916064,170997896,94033176,Wl1,800,QNO,X2E,83400228,330350584,-62539448,8348944,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QGl],[2,QAq,QC9,58386896,12824926,85197054,5316474,Qjs,200,QxO,QQq,112907346,WR1,QCZ,QvN,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QJu],[2,QAq,QC9,3811436,12824926,30621594,23508294,Qjs,200,QxO,QQq,76523706,WR1,QCZ,QvN,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QHY],[4,Xr8,6055324,13686812,19585912,61243188,47016588,QvH,400,ZlI,Zpo,153047412,-31269724,4174472,QNO,303197]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QPE,QHX],[8,43196048,12110648,51629384,27043944,170997896,94033176,Wl1,800,X2E,83400228,330350584,-62539448,8348944,QNO,303197]⟩,⟨[Yf,Qc,ZE,Qj,QB,Qb,Qd,Qe,Q6,Qm,Wm,Qu,QZ,WF,Qf7,QxA],[2,QAq,QC9,48941414,64000,Qjs,200,101836507,6103413,19017549,3665016,85683616,WR1,QCZ,Xoc,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,QZ,WF,QGl],[2,QAq,QC9,58386896,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,Qc2,Qxo],[22,118789132,33304282,192008311,68306906,482372094,258591234,30000014,2200,1100043989,229350627,914528046,-171983482,22959596,Q8S,ZNW]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WF,QhI,Qxo],[20,107990120,30276620,188196875,37290160,488134140,235082940,27272740,2000,1000039990,208500570,856196160,-156348620,20872360,Q8S,6367137]⟩,⟨[Yf,Qc,ZE,Qo,Qj,Qp,QB,Qb,Qd,Wy,Qz,Qu,Vh,Qe1,W8,QjU],[1,5399506,1513831,40947595,133697938,19965676,2402064,QGZ,100,2145891,2658237,83741403,-12365386,1043618,44054390,909591]⟩,⟨[Yf,Qc,ZE,Qa,Qb,Qd,ZR,Qe,Qm,Qt,QaR,QC,Qz,Vh,Qe1,Qlc],[4,Xr8,6055324,67056768,QvH,400,189431052,191366650,21234550,34218688,1212788,189367052,10632948,-72563547,4174472,189431052]⟩,⟨[Yf,Qc,ZE,Qo,Qa,Qj,Qw,Qb,Qd,ZR,Qe,Qm,Qu,Vh,Qe1,QxB],[2,QAq,QC9,17455301,3729016,85197054,5316474,Qjs,200,QvN,QxO,QQq,112907346,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qj,Qb,Qd,ZR,Qe,Qi,Qz,Qu,Vh,Qe1,QkF],[2,QAq,QC9,Xoc,21920836,41254542,Qjs,200,WKB,120854056,Zpo,Zpo,40140066,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qj,QB,Qb,Qd,Qe,Q6,Qm,Wm,Qu,Vh,Qe1,Qf7,QxA],[2,QAq,QC9,48941414,64000,Qjs,200,101836507,6103413,19017549,3665016,85683616,WR1,QCZ,Xoc,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,ZR,Qe,Qi,QC,Qz,Qu,Vh,Qe1,Qc2],[2,QAq,QC9,290947,80721304,Qjs,200,72767280,120854056,5316474,67896378,23508294,3756426,WR1,QCZ,909591]⟩,⟨[Yf,Qc,ZE,Qh,Qa,Qb,Qd,ZR,Qe,Qi,QC,Qz,Qu,Vh,Qe1,QhI],[2,QAq,QC9,18482767,35241754,Qjs,200,63671370,120854056,5316474,31512738,23508294,21948246,WR1,QCZ,909591]⟩,⟨[Yc,Wc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,WK,Zq,Wu,Qq,Qhk,Xi],[2,QC9,117026316,61305630,4401972,7129246,200,QoE,118476073,2377983,36944148,QAq,80601620,32603204,QCZ,48829360]⟩,⟨[Yc,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Wu,Qq,VW,Qbs,QZ,QaU,Qv],[2,116596812,16716688,19443962,200,QoE,QxO,QQq,QAq,32040210,44649970,49097310,12046766,3183029,QCZ,QC9]⟩,⟨[Yc,Wc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Qq,VW,QZ,QaU,QaM],[2,QC9,116596812,12046766,16716688,19443962,200,QoE,QxO,QQq,QAq,32603204,61144076,3183029,QCZ,44086976]⟩,⟨[Yc,Wc,Qa,Qk,Ql,Qg,Qe,Qm,Zq,Wu,Qq,XY,VW,Qbs,QeP,QIe],[8,12110648,544163096,47422790,800,ZNW,X2E,83400228,43196048,89272916,256375728,58331886,157501316,67631026,22036697,8348944]⟩,⟨[Yc,Qc,Qo,Qa,Qw,XQ,Qb,Ql,Qg,Qe,Qm,QU,Ww,Wn,QCs,QjY],[2,QAq,32603204,69219568,6124331,6538952,Qjs,200,QoE,QxO,QQq,6366058,48480793,27856112,QC9,QCZ]⟩,⟨[Yc,Qc,Wc,Qj,Qk,Qf,Ql,Qg,Qi,Qm,Wn,Qeb,W1,QM3,QrD,Z4],[12,64794072,18165972,307674916,244193812,260557456,1200,W4e,1200047988,725124336,167136672,-16875247,12523416,510758140,431681052,195619224]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qg,Qe,Qm,Wn,Qeb,W1,QM3,Qr,QDG],[4,Xr8,6055324,65206408,255102908,QvH,400,W9r,ZlI,Zpo,55712224,16088039,4174472,83400228,ZmE,116663772]⟩]
private theorem Yp:FQ.allOk 15 Y4=true:=by decide +kernel
private abbrev Y5:List FQ.C:=[⟨[Yc,Qc,Qo,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Qq,Wn,Qcv,Qv,QbM,QfG],[2,QAq,49097310,116596812,16716688,19443962,200,QoE,QxO,QQq,44649970,27856112,3183029,QC9,QCZ,61144076]⟩]
private theorem Y9:FQ.allOk 15 Y5=true:=by decide +kernel
private abbrev Y6:List FQ.C:=[⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Wu,V9,Qhk,Qxn],[10,Xpf,Z02,XUB,21326454,183432228,144727516,158363886,1000,QvN,500019995,104250285,ZLY,281578956,15178643,ZXl,183432228]⟩,⟨[Yc,Wc,Qa,Qp,Qb,Ql,Qe,Zy,Qm,QV,Zq,Qq,VW,Qbs,ZJ,QGz,WA],[1,1513831,95881724,34408982,QGZ,100,51366386,909591,9060642,909591,5399506,25894336,8528550,8683143,40081035,5088658,1043618]⟩,⟨[Yc,Wc,Qa,Qp,Qb,Ql,Qe,Zy,Qm,QV,Zq,Qq,VW,Qbs,ZJ,XU,QaU],[1,1513831,95881724,34408982,QGZ,100,51366386,909591,9060642,909591,5399506,25894336,8528550,8683143,40081035,5088658,1043618]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,Q7,QPG,Qy7,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,QC9,Xu4,QCZ,Xu4]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,QPH,Qv,QkD,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,Xu4,QC9,QCZ,Xu4]⟩,⟨[Yc,Qc,Qa,Qp,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,QU,QPI,X2,QjY,Ql3],[2,QAq,55452736,12046766,10350630,13077904,200,QoE,QxO,QQq,94432040,32603204,6366058,Xu4,QC9,QCZ,Xu4]⟩,⟨[Yc,Qo,Qa,XQ,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QU,Ww,Q6B,QaM,VmX,Ql3],[10,Z02,266840510,20240351,11272448,24908818,1000,QvN,500019995,104250285,ZLY,31830290,192586329,Xpf,100501900,ZXl,46446850]⟩,⟨[Yc,Qc,Wc,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,Qq,XS,Zs,Vh,Wqa],[6,32397036,9082986,423760000,102291023,154700110,162881932,600,Qu3,362562168,Zpo,204413938,97809612,169659001,-143991137,61824110,6261708]⟩,⟨[Yc,Qc,Wc,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Qq,Zs,Qeb,W1,WxH],[6,32397036,9082986,382059886,313650138,154700110,162881932,600,Qu3,QMs,62550171,543731940,97809612,-313650138,61824110,6261708,339318002]⟩,⟨[Yc,Qc,Wc,Qa,Qk,Qf,Ql,Qg,Qe,Wu,Qq,Zs,Qeb,W1,QY,X4,QD],[10,ZLY,Xpf,339318002,144727516,158363886,1000,QvN,604270280,227583896,Z02,-183432228,46487183,ZXl,-184342474,-183432228,208500570]⟩,⟨[Yc,Qc,Qj,Qk,Ql,Qg,Qe,Qi,QV,Wu,ZB,Zs,Qf6,Q7,WH,QCz,ZQW],[8,43196048,180018276,249648360,800,ZNW,483416224,279019452,148606636,446346280,130278728,-278885364,69327737,12110648,8348944,260691544,121376724]⟩,⟨[Yc,Qc,Qo,Qa,Qk,Qf,Ql,Qg,QV,Qq,Zs,Wn,Qf6,Q7,WH,QnV,W8],[1,5399506,29182001,35131676,10675017,12038654,100,909591,6950019,6108274,-6950019,28018,2749851,1513831,1043618,18988673,60427028]⟩,⟨[Yc,Qc,Qo,Qa,Qb,Ql,Qg,Qe,Qm,Qq,Zs,Wn,Qf6,Q7,WH,QnV,Zo],[2,QAq,68541272,249977272,Qjs,200,QoE,QxO,QQq,W4D,58331886,144519884,-6538952,QC9,QCZ,158363886,58331886]⟩,⟨[Yc,Qc,Qo,Qa,Qj,Qk,Qf,Ql,Qg,Qe,Qm,Wu,Zs,Qf6,Q7,WH,QkO],[10,ZLY,Z02,XUB,21326454,144727516,158363886,1000,QvN,500019995,104250285,227583896,-183432228,46487183,Xpf,ZXl,183432228]⟩,⟨[Yc,Qc,Qh,Qj,Qp,Qk,Qf,Ql,Qe,Zy,Qm,Wu,Zs,Qf6,Q7,WH,QNl],[2,QAq,350633890,307370398,4458802,151739114,154466388,200,QxO,QoE,QQq,353561800,-190708956,67055878,QC9,QCZ,192528138]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,QV,Qq,QeJ,Zs,QA,Wn,XU,QdL,W8,Qbr],[1,5399506,1513831,5624709,22286894,QGZ,100,3918049,41622664,26397816,79823354,3918049,67983500,12365386,1043618,44054390,909591]⟩,⟨[Yc,Qc,Wc,Qb,Ql,Qe,Qm,QV,Zs,Wn,XU,QdL,QdA,Qd2,QaK,QaV,Qr],[2,QAq,QC9,Qjs,200,105597523,15256533,3729016,50041210,127938532,15634862,QCZ,44674316,909591,121951836,182676414,74022486]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qd2,Vg,Qr,Zo],[2,QAq,QC9,227350730,89348632,Qjs,200,QxO,QQq,94715526,217287164,15634862,QCZ,909591,194747526,W4D,85619616]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qf0,Vg,Qr,QkO,Vb4],[4,Xr8,6055324,178697264,QvH,400,ZlI,Zpo,75755687,207223598,31269724,4174472,113675365,48468957,ZmE,56111498,QoE]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Zs,Wn,XU,QdL,Qf0,Vg,Qr,QNl,Vb5],[6,32397036,9082986,380268892,ZOO,600,QMs,62550171,155717154,395002644,46904586,6261708,184540922,198954306,423388952,1536038,Q8S]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qq,Zs,Wn,XU,QdL,Qd2,Vg,QY,X4,QD],[2,QAq,QC9,316699362,Qjs,200,120854056,227350730,94715526,217287164,15634862,QCZ,909591,194747526,-104924912,85619616,Zpo]⟩,⟨[Yc,Qc,Wc,Qh,Qa,QR,Qb,Ql,Qe,Qm,Zs,Wn,Qin,QdL,QkE,Qr,Qj5],[8,43196048,12110648,15121744,502929088,10632948,Wl1,800,X2E,83400228,-47016588,17391272,62122045,8348944,W9r,562470552,498645972]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Qq,QeJ,Zs,Wn,XU,QdL,QeS,QjJ],[2,QAq,QC9,74920788,6370966,Qjs,200,QxO,QQq,W4D,68467828,190991100,135967000,24730772,QCZ,23508294,QoE]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,QV,Qq,QeJ,Zs,QA,Wn,QaU,Qcw,W8,Qbr],[1,5399506,1513831,5624709,22286894,QGZ,100,3918049,41622664,26397816,79823354,3918049,67983500,1043618,12365386,44054390,909591]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qj,Qb,Ql,Qe,Qm,Zs,QA,Wn,QaU,Qcw,Qf0,Qd2],[2,QAq,QC9,11899430,45136564,54422454,Qjs,200,QxO,QQq,29799684,44212068,87455480,QCZ,15634862,20703774,909591]⟩,⟨[Yc,Qc,Wc,Qa,Qb,Ql,Qe,Qm,Qt,Qq,Zs,QA,VI,Wn,QaU,Qcw,QkE],[2,QAq,QC9,38844174,Qjs,200,103226697,17627359,6445396,35115158,-9095910,24764271,19447797,87455480,QCZ,15634862,909591]⟩,⟨[Yc,Qc,Wc,Qo,Qa,Qb,Ql,Qe,Qm,Qq,QeJ,Zs,Wn,QaU,Qcw,QeS,QjJ],[2,QAq,QC9,74920788,6370966,Qjs,200,QxO,QQq,W4D,68467828,190991100,135967000,QCZ,24730772,23508294,QoE]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,QeJ,QA,QbB,Zj,WH],[3,4541493,57824767,81160380,30267798,5909826,15525945,19616856,300,Q8S,181281084,QQq,8919961,28647261,-10094194,-16198518,3130854]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zs,QcK,Xl,WH,Qxw],[30,45414930,489048060,528905946,63979362,550296684,434182548,475091658,3000,WKB,1500059985,312750855,-550296684,-790741808,ZLY,31308540,139461549]⟩,⟨[Yc,Qo,Qa,Qk,Qf,Ql,Qg,Qe,Qi,QV,Qq,QeJ,QcK,Xl,WH,Qju,Q7],[6,86147854,166358208,50150064,58331886,600,Qu3,362562168,150048000,91716114,42233796,Xu4,-60317840,QAq,6261708,9549087,9082986]⟩,⟨[Yc,Wc,Qo,Qj,Qb,Ql,Qe,Zy,Qm,Qq,QeJ,Zs,QA,QcK,Xl,WH,Qxt],[6,9082986,121990068,111021774,ZOO,600,QMs,Qu3,62550171,21558228,40281138,126300960,114185250,153447680,QAq,6261708,30531948]⟩,⟨[Yc,Wc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QeJ,QA,Qdj,WH],[6,9082986,115649534,162320760,18835482,53519766,31051890,39233712,600,Qu3,QMs,62550171,12208648,17839922,57294522,20188388,6261708]⟩]
private theorem Yr:FQ.allOk 16 Y6=true:=by decide +kernel
private abbrev Y7:List FQ.C:=[⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Wu,QU,Q7,Qlv,Qy7,Qm9],[10,ZLY,Z02,XUB,21326454,183432228,51753150,65389520,1000,QvN,500019995,104250285,227583896,92974366,Xpf,Xx8,ZXl,Xx8]⟩,⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,QU,Qlw,Qv,QkD,Qm9],[10,ZLY,Z02,XUB,90826644,113932038,51753150,65389520,1000,QvN,604270280,69500190,227583896,92974366,Xx8,Xpf,ZXl,Xx8]⟩,⟨[Yc,Qc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,QV,Wu,QU,QsV,X2,QjY,Qm9],[10,ZLY,Z02,XUB,90826644,113932038,51753150,65389520,1000,QvN,604270280,69500190,227583896,92974366,Xx8,Xpf,ZXl,Xx8]⟩,⟨[Yc,Qo,Qa,Qj,QR,Qk,Qf,Ql,Qg,Qe,Qm,Zq,QU,Q7,Q6E,QaM,VmY,Qm9],[10,Z02,XUB,21326454,183432228,51753150,65389520,1000,QvN,500019995,104250285,ZLY,92974366,588793,14549517,281578956,ZXl,Xx8]⟩,⟨[Yc,Qc,Qa,Qk,Ql,Qg,Qi,Qm,XO,Qaa,Wu,ZB,Zs,Qcv,Qv,QbM,Qj0,QfZ],[8,43196048,31411640,233942540,800,ZNW,800031992,483416224,11524092,11524092,156475372,W4D,-133949910,35057101,12110648,8348944,252838634,274165088]⟩]
private theorem YC:FQ.allOk 17 Y7=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x746q0:MixRules62 .skip 64 ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hc
  have c0:=h.bi
  have c1:=h.cz
  have c2:=h.q.hX
  have c3:=h.pay.pole.1
  have c4:=h.q.hi
  have c5:=h.q.hv.1
  have c6:=h.q.he.1
  have c7:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,K,a5,b2⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩;exact jnp14 YG 0 b9 c4 c0 c1 h.pay.pos c3 un ue ezr erz kwz J a5 b2;rcases h.noGPay with D|⟨D,S⟩|D;exact jnp15 Yp 0 b9 c2 c6 c5 c0 c1 h.pay.pos c3 ut ez erz az J K D;exact jnp15 Yp 1 b9 c2 c6 c5 h.q.hv.2 h.q.ha c0 c1 av ezr erz J K D S;rcases h.zeros60 with ⟨N,j⟩|⟨N,j⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;exact jnp15 Yp 2 b9 c2 c6 c5 h.q.ha c0 c1 av ez ezr erz J K N j;exact jnp15 Yp 3 b9 c2 c4 c0 c1 h.limit c3 un uv ez ezr J K D j;exact jnp15 Yp 4 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K o;rcases h.zero66 with F|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yz 0 N I;exact jnt3 YA 0 j I;exact jnp15 Yp 5 b9 c2 c6 c4 c7 c0 c1 h.limit c3 ut erz hz.hw J K I;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K a2;exact jnp15 Yp 7 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o I;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K I;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K I;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yz 0 N I;exact jnt3 YA 0 j I;exact jnp15 Yp 10 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 11 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F a2;exact jnp15 Yp 7 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o I;exact jnp15 Yp 12 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 13 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K F I;exact jnp15 Yp 14 b9 c2 c5 h.q.ha c0 c1 c3 re ut ue erz J K a1 o;rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;exact jnp15 Yp 15 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K l;exact jnp15 Yp 16 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o F;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;exact jnt1 Yz 0 N F;exact jnt3 YA 0 j F;exact jnp15 Yp 15 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 6 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K l;exact jnp15 Yp 17 b9 c2 c6 c4 c5 c7 c0 c1 c3 ut erz J K o F;exact jnp15 Yp 8 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;exact jnp15 Yp 9 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K F;rcases h.zeros60 with ⟨D,S⟩|⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩;exact jnp15 Yp 18 b9 c2 c6 c5 h.q.hv.2 h.q.ha c0 c1 av ezr erz J K D S;exact jnp15 Yp 19 b9 c2 c4 c0 c1 h.limit c3 ut uv rb ez ezr J K S;exact jnp15 Yp 20 b9 c2 c6 c4 c5 c7 c0 c1 h.limit c3 ut erz J K U;exact jnp15 Yp 21 b9 c2 h.q.he.2 c4 c5 c0 c1 h.limit c3 un ezr erz J K U;exact jnp15 Yp 22 b9 c2 c5 h.q.ha c0 c1 c3 re ut ue erz J K B U;exact jnp15 Yp 23 b9 c2 h.q.he.2 c4 c0 c1 h.limit c3 un ez ezr erz J K U;exact jnp15 Yp 24 b9 c2 h.q.he.2 c4 c0 c1 h.limit c3 un ez ezr erz J K U;exact jnp14 YG 1 b9 c2 c6 c5 c7 c0 c1 c3 ut rb ez erz J K;exact jnp14 YG 2 b9 c2 h.q.he.2 c4 c0 c1 h.pay.pos c3 ut ez kz kwz J K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pole.1
  have c4:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,K⟩|⟨J,K⟩|⟨J,K,a5⟩|⟨J,K,a5⟩|⟨J,K⟩;rcases hf with D|D;exact jnp15 Yp 25 h.q.hX b9 h.q.hv.2 h.b0 h.so h.cz c4 c1 ut uk cm hg ie K D;exact jnp16 Yr 0 h.q.hX h.q.he.1 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c4 c1 ut cm hg J K D;rcases h.far1 hg more J with D|D;exact jnp15 Yp 26 b9 h.b0 h.so h.cz c4 c1 ut cm hg ie gr her J K D;exact jnp15 Yp 27 h.q.hX b9 h.q.hv.2 h.b0 h.so h.cz c4 c1 ut cm ie gr J K D;exact jnp15 Yp 28 h.q.hX b9 h.b0 h.cz c4 c1 ut cm hg ie ef gr her J a5;exact jnp16 Yr 1 h.q.hX b9 h.q.hv.2 h.bi h.cz c1 h.pay.floor ut av cm ie gr her hw J a5;exact jnp16 Yr 2 h.q.hX b9 h.q.hv.2 h.bi h.cz c1 h.pay.floor ut av cm ie gr her hw J K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pos
  have c2:=h.pay.pole.1
  have c5:=h.q.hc
  have c6:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩;rcases nu with D|D;exact jnp17 YC 0 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 ut hg hs hX Q V D;exact jnp16 Yr 3 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs hX Q V D;rcases nu with D|D;exact jnp17 YC 1 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 av hg hs Q W a0 D;exact jnp16 Yr 4 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs Q W a0 D;rcases nu with D|D;exact jnp17 YC 2 c5 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 av hg hs Q W a0 D;exact jnp16 Yr 5 c5 b9 h.q.hv.2 h.b0 h.so h.cz c1 c2 ut hg ie hs Q W a0 D;exact jnp15 Yp 29 c5 c6 b9 h.q.hr h.q.hs h.bi h.cz c1 c2 ut hs rv O V W
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp17 YC 3 c6 b9 h.q.hv.1 h.q.ha h.b0 h.so h.cz c1 c2 ut cm hs hX xmu O y D;exact jnp16 Yr 6 c6 b9 h.q.hs h.b0 h.so h.cz c1 c2 ut cm hs rv xmu O y D
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.cz
  have c0:=h.q.hc
  have c1:=h.pay.pole.1
  have c2:=h.q.hi
  have c3:=h.q.hX
  have c4:=h.b0
  have c5:=h.q.he.1
  have c6:=h.q.hv.1
  have c7:=h.so
  have c8:=h.bi
  have c9:=h.pay.pos
  have d0:=h.q.ha
  have d1:=h.q.hv.2
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩
  ·have extra:=mainY O
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W⟩|⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W,_⟩|⟨Q,V⟩
   ·exact jnt8 YB 0 c6 d1 d0 c4 c7 hg hw high.eq Q
   ·exact jnt8 YB 1 c6 d1 d0 c4 c7 hg hw high.eq Q
   ·exact jnp16 Yr 7 c0 c3 c6 d0 c4 c7 b9 c9 c1 av hg ie hw high.eq Q W
   ·rcases step53 r (57) with D|D;exact jnp16 Yr 8 c0 c3 c6 d0 c4 c7 b9 c9 c1 ut hg ie high.eq Q V D;rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;rcases step53 k (35) with F|F;rcases step53 e (0) with I|I;exact jnt7 YF 0 c6 c4 c7 ie Q D F I;exact jnp15 Yp 30 c0 c3 c6 c4 c7 b9 c9 un ut O Q V D F I;exact jnp15 Yp 31 c0 c3 c5 c2 c8 b9 c9 c1 ut O Q V D N F;exact jnp16 Yr 9 c0 c3 c2 c4 c7 b9 c9 c1 hg ie high.eq Q V N j b3
   ·rcases splitGap53 h.q.hp (by decide) (25) with D|D;rcases step53 k (37) with N|N;exact jnt8 YB 2 c6 d1 d0 c4 c7 hg high.eq Q N;exact jnp16 Yr 10 c0 c6 c4 b9 c9 c1 un av hg la high.eq Q W a0 D N;rcases h.highCash64 high with ⟨N,j⟩|N|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;exact jnp16 Yr 11 c0 c5 c2 c4 c7 b9 c9 av ie high.eq O Q W a0 D N;exact jnp16 Yr 12 c0 c5 c2 c8 b9 c9 c1 ut ie high.eq O Q W a0 D N;exact jnp16 Yr 13 c0 c5 c2 c6 c4 c7 b9 c9 c1 ut hg high.eq Q W a0 j;exact jnp16 Yr 14 c0 d2 c6 d1 c4 c7 b9 c1 h.pay.floor ut hg high.eq Q W a0 a1
   ·rcases splitGap53 h.q.hp (by decide) (22) with D|D;rcases step53 r (44) with N|N;exact jnt8 YB 3 c6 d1 d0 c4 c7 hg high.eq Q N;exact jnp17 YC 4 c0 c2 c4 b9 c9 un ut yn ya hg la high.eq Q V W D N;exact jnp15 Y9 0 c0 c5 c2 c4 c7 b9 c9 c1 ut ie O Q V W D
   ·clear * - Q extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se O Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp16 Yr 15 c0 c3 c5 c2 c8 b9 av ie lm high.eq high.w2 O Q y7 D S;rcases splitGap53 h.q.hp (by decide) (21) with N|N;rcases step53 r (42) with F|F;exact jnt7 YF 1 c6 d1 d0 hg lm high.eq S F;rcases h.vCases with I|⟨I,a2,b4,b1,b7,b8⟩;exact jnp16 Yr 16 c0 c3 c8 b9 c1 ut av high.eq O Q y7 B U N F I;exact jnt7 YF 2 d2 d1 hg high.eq high.w2 N I a2;rcases h.vCases with F|⟨F,l,a7,a3,a8,b5⟩;rcases h.highCash64 high with ⟨I,a2⟩|I|⟨I,a2,b4,b1⟩|⟨I,a2,b4,b1⟩;exact jnt1 Yz 0 D I;exact jnp16 Yr 17 c0 c3 c5 c2 c8 b9 c1 ut high.eq O Q y7 U N F I;exact jnp16 Yr 18 c0 c3 c2 c8 b9 c1 ut high.eq O Q y7 S N F a2 b1;exact jnp16 Yr 19 c0 c3 c2 c8 b9 c1 ut high.eq O Q y7 S N F b4 b1;exact jnp16 Yr 20 c0 c3 c2 c8 b9 c1 ie high.eq O Q y7 U N F l b5;rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;rcases step53 k (69) with F|F;exact jnt8 YB 4 d2 lm high.eq O Q S N F;exact jnp16 Yr 21 c0 c3 d2 c2 d0 c8 b9 c1 ut high.eq O eq7 y7 U N F;exact jnt6 Y8 0 d2 c2 high.w2 B N j;exact jnp16 Yr 22 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O Q y7 S U;exact jnp16 Yr 22 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O Q y7 S U
    ·rcases h.mains60 high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp16 Yr 23 c0 c3 c5 c2 c8 b9 av ie lm high.eq high.w2 O V ge8 D S;exact jnp16 Yr 24 c0 c3 c5 c2 c6 c8 b9 c1 ut high.eq high.w2 O V ge8 S U;exact jnp16 Yr 25 c0 c3 c2 c8 b9 c1 ut uv ie high.eq high.w2 high.w5 O V ge8 U;exact jnp16 Yr 26 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O V ge8 S U;exact jnp16 Yr 26 c0 c3 c5 c2 c8 b9 c1 ut ie lm high.eq O V ge8 S U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp16 Yr 27 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 av lm high.w2 O s y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 O with D|⟨D,S,B⟩|D;exact jnp16 Yr 28 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 ut high.eq O s y D;exact jnp16 Yr 29 c5 c2 c4 c7 b9 c9 c1 un av ie lm O s y D B;exact jnp16 Yr 30 c3 c5 c6 c8 b9 c1 h.pay.floor ut ie lm high.eq high.w2 O s y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp16 Yr 31 c3 c5 c2 c6 d0 c4 c7 b9 c9 c1 ut cm lm high.w2 s y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsCompactGate64b71

section ProofsCaseGPay64x72p5
set_option linter.all false
set_option Elab.async false
section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private def Yg:FQ.R:=.eq QH Qkx
private def Yh:FQ.R:=.eq XiU QAl
private def Yi:FQ.R:=.le Xjv XLP
private def Yj:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub QxL Qfn) QH) Q5)) Wf2) (.mul 42 Q9)) QnK) ZUx) (.mul 20 XLP)) Vc
private def Yk:FQ.R:=.le QQ (.k 194)
private def Ye:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHu (.mul 2087148154 QH)) (.mul 5589056015 WD)) ZUi) (.mul (-1548316927) WO)) (.mul 190522820 QQ)) Zf1) (.mul 9696573412 Q4)) Wrf) (.mul 266155151 QP)) (.mul 62341263 QK)) (.mul 183753552 QT)) Qn
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add XHu (.mul 2087148154 QH)) (.mul 5589056015 WD)) ZUi) (.mul (-1548316927) WO)) (.mul 190522820 QQ)) XhW) Zf1) (.mul 9696573412 Q4)) (.mul (-2905426165) QS)) WQO) (.mul 266155151 QK)) (.mul 62341263 QT)) (.mul 183753552 Q0)) Qn
private abbrev YH:List FQ.C:=[⟨[Zh,Vi],[1,1]⟩]
private theorem Yv:FQ.allOk 1 YH=true:=by decide +kernel
private abbrev YI:List FQ.C:=[⟨[W9,Qtw,Wkw],[1,1,1]⟩]
private theorem YW:FQ.allOk 2 YI=true:=by decide +kernel
private abbrev YO:List FQ.C:=[⟨[QoM,QoV],[1,1]⟩,⟨[QJz,QrA],[1,1]⟩]
private theorem Yw:FQ.allOk 3 YO=true:=by decide +kernel
private abbrev YP:List FQ.C:=[⟨[W9,Qk,VP,Wz,QmE,QMX,QZW],[5,3,3,3,4,1,6]⟩,⟨[W9,Qk,Qlb,Qla,ZH,Vd],[2,1,1,1,-3,1]⟩,⟨[W9,Qk,VrM,Yg,QD,Q6g,WFY],[7,6,2,-8,3,3,12]⟩,⟨[W9,Qk,Qlb,ZH,Vd,Qla],[2,1,1,-3,1,1]⟩,⟨[Qq8,WkL,Qax,Vd,Wkr],[1,1,-5,1,1]⟩]
private theorem Yy:FQ.allOk 6 YP=true:=by decide +kernel


private abbrev YR:List FQ.C:=[⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHI],[14,6,1,2,2,2,5,-1,1]⟩,⟨[Qa,Xn,Qj,Wz,QaN,QdO,Qec,QbG,QHJ],[14,6,1,2,2,2,5,-1,1]⟩,⟨[W9,Qxi,QyY,Qxf,WEM,QHZ,XN,QIn],[14,4,12,8,-3,6,6,12]⟩]
private theorem YD:FQ.allOk 8 YR=true:=by decide +kernel
private abbrev YS:List FQ.C:=[⟨[W9,Qnf,Qxf,Yh,Yi,Yj,Zv,Vsl,Yk,Qb2],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem YX:FQ.allOk 9 YS=true:=by decide +kernel
private abbrev YT:List FQ.C:=[⟨[Ye,Qc,Qa,XQ,Qb,Qd,Qg,Qe,Qi,Wm,Qz,Qu,Wr,Ql,Qv,QB],[10,1905228200,31780395595,802,2093510120,100,QBG,96965734120,10635919009,29771473475,10635918207,36354645998,-20871478332,2661551510,623412630,1837535520]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,Qw,Qb,Qd,Qe,Qm,QaR,QC,Qu,QeD,QaU],[6,Wl7,QXJ,QYj,15586486736,43815904304,7496353008,QL8,60,37683182448,13797025416,QhD,23082837338,38560872006,5922069151,QXk]⟩,⟨[Ye,Qc,QG,Wc,Qh,Qa,Qb,Qd,Qg,Qe,Qm,QC,WY,WQ,QeM,Qde],[4,XbC,XlP,Z4o,22196084356,16966521992,QF3,40,QnM,30704815472,Zs0,8508730716,14541860324,16162956352,3384013391,Xbl]⟩]
private theorem YE:FQ.allOk 15 YT=true:=by decide +kernel


private abbrev YV:List FQ.C:=[⟨[Ye,Qc,QG,Wc,Qo,Qj,Qb,Qd,Qg,Qe,Qm,QC,Qu,Qck,QZ,WA,QcS],[2,Qx7,QvG,Qvq,197808059564,238001823372,Qrl,20,QhD,WmD,WdK,161441406970,47678321042,WdK,-9125052253,QvB,WdK]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,Qp,QR,Qb,Qd,QV,Qz,Qu,QZ,WA,W8,Qbr],[6,Wl7,QXJ,QYj,37683185826,116323784764,13313123118,3894457796,QL8,60,292562584,7496353008,72057035046,VdT,QXk,43106167104,Qmk]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,QR,Qb,Qd,QV,QC,Qz,Qu,QZ,WA,W8,Qbr],[6,Wl7,QXJ,QYj,50996308944,116323784764,3894457796,QL8,60,292562584,13313123118,7496353008,72057035046,VdT,QXk,43106167104,Qmk]⟩,⟨[Ye,Qc,QG,Wc,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QC,Qz,QZ,WA,Vw,Qcy],[12,XsE,Xvl,XBV,8286531740,46116846912,QFB,120,68747703252,116358880944,14992706016,49295779020,31740787536,-31124574305,Xsj,QnM,77121744012]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,QZ,WA,QeG],[2,Qx7,QvG,Qvq,990400116,Zmo,9702369242,Xtt,Qrl,20,QBG,WmD,WdK,Xpt,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qw,Qb,Qd,Wh,Qe,Qm,Qu,WJ,QZ,WA,Qdp],[2,Qx7,QvG,Qvq,2419746065,Zmo,Xtt,Qrl,20,QBG,WmD,WdK,10793786301,4851184621,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,QZ,WA,Zv,QdS],[2,Qx7,QvG,Qvq,Zmo,1328328482,5290131256,Qrl,20,QBG,WmD,WdK,VeL,Wb4,QvB,1103110074,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WA,VJ,Zv,Qci],[2,Qx7,QvG,Qvq,3657198362,1328328482,6685804716,Qrl,20,WmD,WdK,VeL,Wb4,QvB,QKR,1452028439,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,QZ,WA,Zv,Qda],[6,Wl7,QXJ,QYj,6784574706,3984985446,XTC,QL8,60,Qsz,ZKO,W4B,30186831246,Vew,QXk,1913656762,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,QZ,WA,QdE],[12,XsE,Xvl,XBV,1755380316,13569149412,19135358572,31740787536,QFB,120,Qsz,92114446416,24244434528,65956356332,-14635485222,Xsj,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WA,QgM,Qdp],[2,Qx7,QvG,Qvq,7270930686,3657198362,9702369242,Xtt,Qrl,20,WmD,WdK,Xpt,Wb4,QvB,QBG,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Wm,Qu,QZ,WA,QgM,QdS],[2,Qx7,QvG,Qvq,2554088288,1328328482,4187021182,Qrl,20,15903962773,3489184051,1103110074,VeL,Wb4,QvB,QBG,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,QR,Qb,Qd,Qe,Qm,Qu,QZ,WA,VJ,Qci],[250,47630705000,66538787750,15585315750,340987520130,398365610490,632441608040,87121706340,52337753000,2500,1919050967000,505092386000,1373946910370,-304905942125,45938388000,7270930686,10174987564]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Wm,Qu,QZ,WA,QgM,Qda],[6,Wl7,QXJ,QYj,7662264864,3984985446,13956737006,QL8,60,47014051589,11165388883,1913656762,30186831246,Vew,QXk,Qsz,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WA,QgM,QdE],[12,XsE,Xvl,XBV,1755380316,16360496332,19135358572,31740787536,QFB,120,92114446416,24244434528,65956356332,-14635485222,Xsj,Qsz,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qj,QR,Qb,Qd,Qe,Qm,Wm,Qz,Qu,QZ,WA,X0,QeF],[2,Qx7,QvG,Qvq,5989869334,1604,Qrl,20,17418264747,1974882077,2261523298,935095362,11457952146,Wb4,QvB,2093509388,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Wm,Qu,QZ,WA,Qdp],[2,Qx7,QvG,Qvq,9532455588,9702369242,237259434,Qrl,20,QBG,16483170187,2909976637,Zmo,Xpt,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Wm,Qu,QZ,WA,QdS],[2,Qx7,QvG,Qvq,1158414828,1328328482,4187021182,Qrl,20,QBG,15903962773,3489184051,1103110074,VeL,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WA,ZW,QM,Qci],[22,4191502040,5855413322,1371507786,39958195578,95069977266,29127649514,4605722264,220,168876485096,44448129968,150914229884,-26831722907,4042578144,Q40,29063794302,ZiA]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,QZ,WA,QM,Qda],[6,Wl7,QXJ,QYj,4870917944,7812298970,13956737006,QL8,60,Qsz,ZKO,W4B,32100488008,Vew,QXk,1913656762,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qw,Qb,Qd,Wh,Qe,Qi,Qz,QZ,WA,V6,Qdp],[2,Qx7,QvG,Qvq,2419746065,17906495824,7349968957,Qrl,20,QBG,Zlu,13506094426,10793786301,Wb4,QvB,Xpt,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qw,Qb,Qd,Wh,Qe,Qi,Wm,Qz,QZ,WA,V6,QdS],[2,Qx7,QvG,Qvq,10556527669,4187021182,Qrl,20,QBG,Zlu,12482021821,1767274315,9398112841,Wb4,QvB,VeL,QiP]⟩]
private theorem Ys:FQ.allOk 16 YV=true:=by decide +kernel
private abbrev YJ:List FQ.C:=[⟨[Ye,Qc,QG,Wc,Qo,Qa,Qw,QR,Qb,Qd,Qe,Qi,Qz,QZ,WA,V6,Qci],[2,Qx7,QvG,Qvq,1024072605,13719475444,3162948577,QYn,Qrl,20,Zlu,10714747506,9398112841,Wb4,QvB,Xpt,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qw,Qb,Qd,Wh,Qe,Qi,Wm,Qz,QZ,WA,V6,Qda],[6,Wl7,QXJ,QYj,33065256467,13956737006,QL8,60,Qsz,58179440472,36050392003,3906149485,28194338523,Vew,QXk,30186831246,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qw,Qb,Qd,Wh,Qe,Qi,Wm,Qz,QZ,WA,V6,QdE],[12,XsE,Xvl,XBV,71713206774,33496167852,QFB,120,Qsz,116358880944,72100784006,7812298970,Z9O,-14635485222,Xsj,65956356332,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Qe,Qm,Qu,QZ,WA,XR,Qci],[10,1905228200,2661551510,623412630,5998755675,11307624510,20598377010,26450656280,2093510120,100,76762038680,20203695440,57289752710,-12196237685,1837535520,209351019,XyA]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Wm,Qu,QZ,WA,Qda],[6,Wl7,QXJ,QYj,4870917944,3984985446,13956737006,QL8,60,Qsz,47014051589,11165388883,1913656762,30186831246,Vew,QXk,QKR]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qj,Qp,QR,Qb,Qd,QV,Qz,Qu,Vh,QdL,W8,Qbr],[6,Wl7,QXJ,QYj,37683185826,116323784764,13313123118,3894457796,QL8,60,292562584,7496353008,72057035046,VdT,QXk,43106167104,Qmk]⟩,⟨[Ye,Qc,QG,Wc,Qa,Qb,Qd,Wh,Qe,Qm,Qt,QaR,QC,Qz,Vh,QdL,Qcy],[12,XsE,Xvl,XBV,30956064524,QFB,120,77121744012,93194172342,9766243386,5670202860,QnM,77121739200,14992706016,-31124574305,Xsj,77121744012]⟩,⟨[Ye,Qc,QG,Wc,Qo,Qa,Qj,Qw,Qb,Qd,Wh,Qe,Qm,Qu,Vh,QdL,QeG],[2,Qx7,QvG,Qvq,990400116,Zmo,9702369242,Xtt,Qrl,20,QBG,WmD,WdK,Xpt,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qh,Qa,Qj,Qb,Qd,Wh,Qe,Qi,Qz,Qu,Vh,QdL,VJ],[2,Qx7,QvG,Qvq,2093509388,5052871822,6325897154,Qrl,20,QYn,Zlu,Zs0,Zs0,4479583242,Wb4,QvB,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qj,QR,Qb,Qd,Qe,Q6,Qm,Wm,Qu,Vh,QdL,X0,QeF],[2,Qx7,QvG,Qvq,4119678610,1604,Qrl,20,16483169385,935095362,2909977439,2261523298,11457952146,Wb4,QvB,2093509388,QiP]⟩,⟨[Ye,Qc,QG,Wc,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QaR,QC,Qz,Vh,QdL,ZW],[300,57156846000,79846545300,18702378900,147451468545,1712581372724,62805303600,3000,1542434880240,2882497369248,295393687344,1103110598,1298581111380,760426370460,-360371577560,55126065600,19280436003]⟩,⟨[Ye,Qc,QG,Wc,Qh,Qa,Qb,Qd,Wh,Qe,Qi,QC,Qz,Qu,Vh,QdL,XR],[2,Qx7,QvG,Qvq,2836712702,7101015428,Qrl,20,9769714220,Zlu,Xtt,4839490526,5290131256,1688236322,Wb4,QvB,QiP]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qa,Qp,Z1,Qb,Ql,Qe,Qm,Qiw,Qn9,Qm7,Wn,Wfx],[12,XsE,Xvl,XBV,77121737760,66611679416,112777354092,77121744012,QFB,120,75366364896,27594050832,QnM,Xsj,14992706016,34865113980,821169829]⟩,⟨[Ya,Q7,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Wu,Qq,QZ,Qgb,QB,Xi],[3,X8w,36681089143,16988409611,3007412045,3635465081,30,Q40,Vij,6061108632,X5S,23370654655,Vf9,252371425,X5B,XU9,W5B]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Qq,VW,QZ,Qgb,QaM],[3,X8w,XU9,36681089143,32746091956,3007412045,3635465081,30,Q40,Vij,6061108632,X5S,Vf9,W5B,252371425,X5B,7612972310]⟩,⟨[Ya,Wv,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Zq,Qq,VW,Qbs,QeP,Q6v,Qv],[3,XU9,29068116833,32746091956,3007412045,3635465081,30,Q40,Vij,6061108632,X5S,Vf9,8144710035,7612972310,1401410543,X5B,X8w]⟩,⟨[Ya,Qc,Qh,Qj,Qk,Qf,Ql,Qg,Qe,Qm,QU,Wn,QnJ,Qm8,Qql,Qad,Zh],[2,Qx7,Z0A,11908590994,1668446130,2087148154,20,QhD,WmD,WdK,5589056015,5810852330,QvG,Qvq,QvB,W5B,3028606507]⟩,⟨[Ya,Qc,Qh,Qk,Qf,Ql,Qg,Qe,Q6,Qm,QU,Wn,QnJ,Qm8,Qql,Qr,XM],[3,X5S,7270928599,2502669195,3130722231,30,Q40,Vij,W5B,6061108632,504742850,8716278495,X8w,XU9,X5B,Vf9,19093613757]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QU,Wn,QnJ,Qm8,Qql,QY,QD,VZ],[3,X5S,7270928599,19093613757,2502669195,3130722231,30,Q40,29089720236,504742850,8716278495,X8w,XU9,X5B,Vf9,W4B,W5B]⟩]
private theorem Yt:FQ.allOk 16 YJ=true:=by decide +kernel


private abbrev YL:List FQ.C:=[⟨[Ya,Q7,Wv,Qh,QO,Qb,Ql,Qe,WS,Qi,WK,Zq,Wu,Qq,Qiw,Qn9,Xi,QLB],[8,2129241208,498730104,180587495517,821169829,1674808096,80,75209635784,821169829,11337748916,44845137376,1524182560,114176749324,75184902728,98456313,1470028416,67947988042,44814133434]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qa,Qp,Qb,Ql,Qe,WS,Qi,QL,WK,Qn9,Qm7,Wn,QLw],[4,XbC,XlP,Z4o,16216666392,37649346096,37034181980,QF3,40,38786293648,QnM,6752944732,QnM,21241092932,Xbl,13929878816,11621704660,98456313]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qp,Z1,Qb,Ql,Qe,WS,Qm,QL,Qiw,Qn9,Xi,QbB,Zj],[16,4258482416,997460208,121176918710,87985927210,148727465798,89690274752,3349616192,160,119375392595,1642339658,31043878973,1642339658,196912626,2940056832,46267709216,-49096964912,-3048365120]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qp,Z1,Qb,Ql,Qe,WS,Qm,QL,Qiw,Qn9,Xi,QcK,Xl],[48,12775447248,2992380624,363530756130,263957781630,446182397394,269070824256,10048848576,480,358126177785,4927018974,93131636919,4927018974,590737878,8820170496,138803127648,-144242529616,3048365120]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qp,Qb,Ql,Qe,WS,Qi,QL,WK,Qiw,Qn9,Xi,Qey,Qdj],[8,2129241208,498730104,60588459355,43992963605,74363732899,1674808096,80,75209635784,821169829,13801258403,821169829,44845137376,98456313,1470028416,23133854608,23024299896,1524182560]⟩,⟨[Ya,Q7,Wv,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Zq,Wu,V9,Qn9,QaI],[2,QvG,Qvq,Z0A,6426002900,5605518056,4105965676,Z8x,20,QhD,16398740059,2994406765,XBw,Qx7,7176339186,116238461,QvB,6303072938]⟩,⟨[Ya,Q7,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Zq,Wu,QZ,Qgb,QB,QaI],[2,QvG,Z0A,6426002900,5605518056,4105965676,Z8x,20,QhD,16398740059,2994406765,XBw,Qx7,7176339186,Xm6,QvB,Qvq,6303072938]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qe,WS,Qm,QL,Zq,Qq,VW,Qbs,ZJ,Q6v,QeD],[2,QvG,Qvq,32055230876,29445219514,Qrl,20,15771109774,QhD,3622037050,QhD,Qx7,18517090990,5429806690,1535132718,10620546466,QvB,2704364773]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qp,Qb,Ql,Qe,WS,Qm,QL,Zq,VW,Qbs,ZJ,QGz,Xh],[2,QvG,Qvq,13538139886,29445219514,18517090990,Qrl,20,15771109774,QhD,3622037050,QhD,Qx7,5429806690,1535132718,10620546466,1601843461,QvB]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qe,WS,Qm,QL,Zq,Qq,VW,Qbs,ZJ,XU,Qgb],[2,QvG,Qvq,32055230876,29445219514,Qrl,20,15771109774,QhD,3622037050,QhD,Qx7,18517090990,5429806690,1535132718,10620546466,1601843461,QvB]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Wu,QU,Qv,Qba,Qlv,Q6m,Vr],[6,Wl7,46057221888,6671862824,5005338390,6261444462,60,Qmk,58179440472,3060521870,27304956398,45598172390,1009485700,QXJ,QYj,W5B,QXk,W5B]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Wu,QU,Qlw,Qbf,QB,QBg,Vr],[6,Wl7,46057221888,6671862824,5005338390,6261444462,60,Qmk,58179440472,3060521870,27304956398,45598172390,1009485700,W5B,QXJ,QYj,QXk,W5B]⟩,⟨[Ya,Qc,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qi,Qt,Wu,QU,QsV,Qbf,XH,Qql,Vr],[6,Wl7,46057221888,6671862824,5005338390,6261444462,60,Qmk,58179440472,3060521870,27304956398,45598172390,1009485700,W5B,QXJ,QYj,QXk,W5B]⟩,⟨[Ya,Qh,Qa,Qk,Qf,Ql,Qg,Qe,Qm,Wm,Zq,QU,Ww,QJJ,QNo,QaM,VaV,Vr],[12,77502840474,40648682046,10010676780,12522888924,120,QN6,99420248067,16938632877,14611603302,XsE,2018971400,27304956398,Xvl,XBV,9649499220,Xsj,10557084840]⟩,⟨[Ya,Qc,Wv,Qh,Qj,QO,Qk,Ql,Qg,Qe,Qm,Wu,Zr,XS,QN,Vh,Qv,W09],[2,Qx7,Qvq,10352405796,1203780318,1540738338,9581300976,20,QhD,WmD,WdK,7270627346,5000001500,1188334500,-6540739838,1456426673,QvG,QvB]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qj,QO,Qk,Ql,Qg,Qe,Qm,Wu,Zr,QN,Qeb,W4,W1E],[2,Qx7,QvG,Qvq,12729074796,1203780318,2729072838,9581300976,20,QhD,WmD,WdK,9647296346,5000001500,-7729074338,1456426673,QvB,2376669000]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qa,Qk,Ql,Qg,Qe,Qm,QL,Wu,Zr,QN,Qeb,W4,WFr],[2,Qx7,QvG,Qvq,10107172692,2621902104,8270349924,20,QhD,17479590415,1913556409,1418121786,5714443190,4344525974,-5762647760,1128688910,QvB,900708630]⟩,⟨[Ya,Qc,Qh,Qa,QO,Qk,Ql,Qg,Qe,Qm,QL,Wu,Zr,QN,Qf6,Qv,Qba,Vs],[2,Qx7,10827739596,1901335200,1080850356,8630633376,20,QhD,16398740059,2994406765,XBw,6795293546,Z8x,ZWW,Xm6,QvG,Qvq,QvB]⟩,⟨[Ya,Qc,Q7,Qh,Qa,Qj,Qk,Ql,Qg,Qe,Qm,QL,Wu,Zr,QN,Qcv,QB,Qdr],[2,Qx7,QvG,10827739596,1901335200,1080850356,8630633376,20,QhD,18020015593,1373131231,1778405238,6795293546,Z8x,ZWW,Xm6,Qvq,QvB]⟩]
private theorem Yu:FQ.allOk 17 YL=true:=by decide +kernel
private abbrev YM:List FQ.C:=[⟨[Ya,Qc,Wv,Qh,Qb,Ql,Qt,QL,Qq,WU,QN,QA,Wn,Ze,Qv,Xh,W8,Qdo],[18,3429410760,1122142734,100989291840,X1Z,180,15521786772,10696464844,38074773058,62696085742,189952853522,26218251616,181419035046,-34514288973,4790792718,3307563936,129318501312,2512212228]⟩,⟨[Ya,Qc,Wv,Qb,Ql,Qe,Qm,WU,QN,Wn,Ze,Qv,Xh,VN,QiA,Qr,Qk4,QwN],[3,X5S,XU9,628053036,30,Vij,6061108632,6859737722,26789561525,34856450657,-5536152686,X8w,X5B,209351019,16168873222,28194338523,7509125522,4116838169]⟩,⟨[Ya,Qc,Wv,Qh,Qb,Ql,Qe,Qm,QN,Wn,Ze,Qv,Xh,Qbo,QcD,VN,Qr,Qxk],[2,Qx7,Qvq,4175204910,Qrl,20,WmD,WdK,3451613222,XRg,Wb4,QvG,QvB,2542273058,6859737722,QiP,11936487960,7346071018]⟩,⟨[Ya,Qc,Wv,Qh,Qb,Ql,Qe,Qm,QN,Wn,Ze,Qv,Xh,QcD,VN,Qr,QaA,WP1],[164,31245742480,10223967132,1154489406016,34333565968,1640,1258897434352,331340605216,409646599408,1295783089876,-51981654877,43649444764,30135582528,52203996128,35744260328,1489086509796,1564136090868,48599475912]⟩,⟨[Ya,Qc,Wv,Qh,Qa,QO,Qb,Ql,Qe,Qm,QN,Wn,Qv,Xh,QcD,Qr,QaA,QRz],[1,190522820,62341263,2917955020,5032403360,3209931701,XWf,10,7676203868,2020369544,-830807387,1243811391,266155151,183753552,2379124314,7018988527,2087148154,QiP]⟩,⟨[Ya,Qc,Wv,Qh,Qa,Qb,Ql,Qe,QN,QA,Wn,Ze,Qv,Xh,VN,QY,VF,QD],[2,Qx7,Qvq,Z0A,4317464664,Qrl,20,Zlu,3451613222,9402010780,XRg,Wb4,QvG,QvB,QiP,-18811817438,2055939762,Zs0]⟩,⟨[Ya,Qc,Wv,Qh,Qa,Qb,Ql,Qe,Qm,QN,Wn,Ze,Qv,Xh,Qcf,Qr,QaA,Qxk],[4,XbC,Z4o,41870202272,38604338568,QF3,40,30704815472,Zs0,-5290131256,1041442148,4266523201,XlP,Xbl,QhD,43175145204,36580073100,Xtt]⟩,⟨[Ya,Qc,Wv,Qh,Qa,QO,Qb,Ql,Qe,Qm,Wu,QN,Ze,Qv,Xh,Qr,QaA,QRz],[4,XbC,Z4o,Vjp,39162607952,Zs0,QF3,40,30704815472,Zs0,4541251692,-8081478176,3568686471,XlP,Xbl,X1W,22623338500,QnM]⟩,⟨[Ya,Qc,Wv,Qj,Qp,Qb,Ql,Qe,Qm,Qq,WU,QN,Wn,Ze,Qv,Xh,Qbt,Qb7],[6,Wl7,QYj,2063698824,Vh7,QL8,60,ZKO,W4B,36512935654,VjB,VlC,60473011682,VdT,QXJ,QXk,XTC,Qmk]⟩,⟨[Ya,Qc,Wv,Qh,Qj,Qb,Ql,Qe,Qm,Qq,WU,QN,Wn,Ze,Qv,Xh,Qbt,Qb7],[6,Wl7,QYj,Vh7,2063698824,QL8,60,ZKO,W4B,58452375870,VjB,VlC,60473011682,VdT,QXJ,QXk,XTC,Qmk]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qb,Ql,Qt,QL,Qq,WU,QN,QA,Wn,XU,QtB,W8,Qdo],[18,3429410760,4790792718,1122142734,100989291840,X1Z,180,15521786772,10696464844,38074773058,62696085742,189952853522,26218251616,181419035046,34514288973,3307563936,129318501312,2512212228]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qj,QO,Qb,Ql,Qe,Qm,QN,QA,Wn,XU,QtB,QcD,VN],[2,Qx7,QvG,Qvq,6717477968,5859423446,Zmo,Qrl,20,WmD,WdK,3451613222,5084546116,XRg,XXF,QvB,4317464664,QiP]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qa,Qb,Ql,Qe,Qm,Qt,QN,QA,VI,Wn,XU,QtB,Qcf],[2,Qx7,QvG,Qvq,16087814454,Zmo,Qrl,20,16301338683,3091808141,1897861894,-1395673460,4922427677,2423643341,XRg,XXF,QvB,QiP]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qj,Qb,Ql,Qe,Qm,Qq,WU,QN,Wn,XU,QtB,Qbt,Qb7],[6,Wl7,QXJ,QYj,Vh7,2063698824,QL8,60,ZKO,W4B,58452375870,VjB,VlC,60473011682,11504762991,QXk,XTC,Qmk]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qb,Ql,Qt,QL,Qq,WU,QN,QA,Wn,Qgb,Qcw,W8,Qdo],[18,3429410760,4790792718,1122142734,100989291840,X1Z,180,15521786772,10696464844,38074773058,62696085742,189952853522,26218251616,181419035046,3307563936,34514288973,129318501312,2512212228]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qj,QO,Qb,Ql,Qe,Qm,QN,QA,Wn,Qgb,Qcw,QcD,VN],[2,Qx7,QvG,Qvq,6717477968,5859423446,Zmo,Qrl,20,WmD,WdK,3451613222,5084546116,XRg,QvB,XXF,4317464664,QiP]⟩,⟨[Ya,Qc,Q7,Wv,Qh,Qa,Qb,Ql,Qe,Qm,Qt,QN,QA,VI,Wn,Qgb,Qcw,Qcf],[2,Qx7,QvG,Qvq,16087814454,Zmo,Qrl,20,16301338683,3091808141,1897861894,-1395673460,4922427677,2423643341,XRg,QvB,XXF,QiP]⟩,⟨[Ya,Qc,Q7,Wv,Qj,Qp,Qb,Ql,Qe,Qm,Qq,WU,QN,Wn,Qgb,Qcw,Qbt,Qb7],[6,Wl7,QXJ,QYj,2063698824,Vh7,QL8,60,ZKO,W4B,36512935654,VjB,VlC,60473011682,QXk,11504762991,XTC,Qmk]⟩,⟨[Ya,Q7,Wv,Qh,Qa,QO,Qk,Ql,Qg,Qe,Qm,Zr,QN,QbB,Zj,Vs,Qr,QrB],[2,QvG,Qvq,10827739596,1901335200,1778405238,8630633376,20,QhD,WmD,WdK,Z8x,ZWW,-7176339186,XNX,QvB,XBw,Xm6]⟩,⟨[Ya,Wv,Qh,Qa,QO,Qk,Ql,Qg,Qe,Qm,Zr,QN,QbB,Zj,Vs,Qr,Qrs,Qv],[2,Qvq,10827739596,1901335200,1778405238,8630633376,20,QhD,WmD,WdK,Z8x,ZWW,-7176339186,XNX,QvB,XBw,Xm6,QvG]⟩,⟨[Ya,Q7,Wv,Qh,Qp,Qb,Ql,QL,WU,QN,QA,QbB,Zj,Vs,Qr,QfP,W8,Qdo],[6,QXJ,QYj,19246863286,14416233994,QL8,60,5290131256,22623338222,66766903790,5290131256,59329874762,-1143136920,QXk,15521786772,11504762991,43106167104,Qmk]⟩,⟨[Ya,Q7,Wv,Qj,Qp,Qb,Ql,Qe,Qm,QN,QbB,Zj,Vs,QfP,Qbo,QcD,VN,WP2],[30,7984654530,1870237890,1712752437732,1724002312222,6280530360,300,230286116040,60611086320,933302720490,1948052541330,-5715684600,5512606560,367161908865,311100912040,270693510740,35150829771,66114639162]⟩,⟨[Ya,Q7,Wv,QO,Ql,Qe,Qm,WU,QN,QbB,Zj,Vs,Qr,QfP,QcD,VN,QPi,WP],[538,143191471238,33539599494,1859940188390,5380,4129797680984,1086958814672,168882505512,844412247262,2473912472086,-102501277160,98859410976,3075727179902,497968817273,1980457528556,21724739056,31637754036,112630844456]⟩,⟨[Ya,Q7,Wv,Qh,QO,Qb,Ql,Qe,Qm,WU,QN,QbB,Zj,Vs,Qr,QfP,QPi,Qa3],[6,QXJ,QYj,34745552638,W4B,26065010250,60,ZKO,W4B,11311669250,21812790486,14668324042,-1143136920,QXk,Z9O,3130722231,Qmk,24808904178]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qe,Qm,WU,QN,QbB,Zj,Vs,Qr,QfP,Qcf,XdU],[2,QvG,Qvq,15254886342,Zmo,Qrl,20,WmD,WdK,5680214794,Xpt,13998889358,XNX,QvB,21587572602,XXF,QiP,Xtt]⟩,⟨[Ya,Q7,Wv,Qj,Qp,Qb,Ql,Qe,Qm,Qq,WU,QN,QbB,Zj,Vs,QfP,Qbt,Qb7],[6,QXJ,QYj,2063698824,Vh7,QL8,60,ZKO,W4B,36512935654,VjB,VlC,59329874762,-1143136920,QXk,11504762991,XTC,Qmk]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QN,QbB,Zj,Vs,QY,VF,QD,QrB],[2,QvG,Qvq,Z0A,6426002900,4105965676,Z8x,20,QhD,Zlu,ZWW,-7176339186,XNX,QvB,XBw,ZWW,Zs0,Xm6]⟩,⟨[Ya,Wv,Qh,Qa,Qk,Qf,Ql,Qg,Qe,QN,QbB,Zj,Vs,QY,VF,QD,Qrs,Qv],[2,Qvq,Z0A,6426002900,4105965676,Z8x,20,QhD,Zlu,ZWW,-7176339186,XNX,QvB,XBw,ZWW,Zs0,Xm6,QvG]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qb,Ql,Qe,QN,QA,QbB,Zj,Vs,QY,VF,QD,QfP,VN],[2,QvG,Qvq,Z0A,4317464664,Qrl,20,Zlu,3451613222,9402010780,12333033134,XNX,QvB,-18811817438,2055939762,Zs0,XXF,QiP]⟩,⟨[Ya,Qh,Qa,QO,Qk,Ql,Qg,Qe,Qm,QL,Zr,QN,QcK,Xl,Vs,Qju,Qv,Qba],[6,32483218788,5704005600,3242551068,25891900128,60,Qmk,49196220177,8983220295,2092664646,13574003100,-18909218814,-21147971918,Qx7,QXk,3656279319,QXJ,QYj]⟩,⟨[Ya,Q7,Wv,Qh,Qj,QO,Qb,Ql,Qe,WS,Qm,WU,QN,QA,QcK,Xl,Vs,Qxt],[6,QXJ,QYj,40641464580,19808626458,1760150250,QL8,60,ZKO,Qmk,W4B,4578353232,12812313522,19049325876,23981679826,Qx7,QXk,4805530383]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qk,Ql,Qg,Qe,Qm,QL,WU,Zr,QN,QA,Qey,Qdj,Vs],[42,11178516342,2618333046,258265254092,139061309064,78867479964,420,5861828532,383284154055,23971929249,40589061066,20305187890,43830111234,-23503608630,44702808330,6200069890,8001958440,7717649184]⟩]
private theorem Yq:FQ.allOk 17 YM=true:=by decide +kernel
private abbrev YN:List FQ.C:=[⟨[Ya,Qc,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Wu,QU,Qv,Qba,Qvi,Q6m,XX],[4,XbC,Vjp,12852005800,11211036112,3336892260,4174296308,40,QnM,32797480118,5988813530,1395109764,13590587092,4875039092,XlP,Z4o,Xve,Xbl,Xve]⟩,⟨[Ya,Qc,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Wu,QU,Qvj,Qbf,QB,QBg,XX],[4,XbC,Vjp,12852005800,11211036112,3336892260,4174296308,40,QnM,32797480118,5988813530,1395109764,13590587092,4875039092,Xve,XlP,Z4o,Xbl,Xve]⟩,⟨[Ya,Qc,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Wu,QU,Qsu,Qbf,XH,Qql,XX],[4,XbC,Vjp,12852005800,11211036112,3336892260,4174296308,40,QnM,32797480118,5988813530,1395109764,13590587092,4875039092,Xve,XlP,Z4o,Xbl,Xve]⟩,⟨[Ya,Qc,Qa,Qb,Ql,Qg,Qe,QkG,Qi,Wm,Qrw,Qy,Wn,QnJ,Qm8,Qql,Qr,XN],[2,Qx7,4228895638,Qrl,20,QhD,Zlu,521,7270929120,Z0A,521,-4174296308,5810852330,QvG,Qvq,QvB,Ws8,7270930162]⟩,⟨[Ya,Qh,Qa,QO,Qk,Qf,Ql,Qg,Qe,Qm,QL,Zq,QU,Qv,Qba,Qkj,QaM,ZuF,XX],[4,Vjp,12852005800,11211036112,3336892260,4174296308,40,QnM,32797480118,5988813530,1395109764,XbC,4875039092,118126759,Z4o,946493845,14352678372,Xbl,Xve]⟩,⟨[Ya,Q7,Wv,Qh,Qa,Qk,Ql,Qg,Qe,Qm,QL,Qrw,QdH,Zr,QN,QcK,Xl,Vs,Qxw],[6,QXJ,QYj,32483218788,5704005600,25891900128,60,Qmk,49196220177,8983220295,2092664646,3242551068,3242551068,13574003100,-18909218814,-21147971918,Qx7,QXk,3656279319]⟩]
private theorem Yx:FQ.allOk 18 YN=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x69b3r0:Rules53 .g 64 ⟨10000003000,9790651988,-9398112841,2087148154,5589056015,-7676203768,-1548316927,0,190522820,120,139567346,9696573412,-2905426165,10,266155151,62341263,183753552⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hc
  have c0:=h.bi
  have c1:=h.cz
  have c2:=h.q.hL
  have c3:=h.q.hX
  have c4:=h.pay.pole.1
  have c5:=h.q.hi
  have c6:=h.q.hv.1
  have c7:=h.q.hr
  have c8:=h.q.he.1
  have c9:=h.q.ha
  have d0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,K,a5,b2⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩;exact jnp15 YE 0 b9 c5 h.q.hs c0 c1 h.pay.pos c4 un ue ezr erz J K a5 b2;rcases h.noGPay with D|⟨D,S⟩|D;exact jnp16 Ys 0 b9 c2 c3 c8 c6 c0 c1 h.pay.pos c4 ut ez erz az J K D;exact jnp16 Ys 1 b9 c2 c3 c8 c6 h.q.hv.2 c9 c0 c1 av ezr erz J K D S;rcases h.zeros60 with ⟨N,j⟩|⟨N,j⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;exact jnp16 Ys 2 b9 c2 c3 c8 c6 c9 c0 c1 av ez ezr erz J K N j;exact jnp16 Ys 3 b9 c2 c3 d0 c5 c0 c1 h.limit c4 un ez ezr J K D j;exact jnp16 Ys 4 b9 c2 c3 c8 c5 c6 c7 c0 c1 h.limit c4 ut erz J K o;rcases h.zero66 with F|F|F|F;exact jnt1 Yv 0 N F;exact jnt3 Yw 0 j F;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yv 0 N I;exact jnt3 Yw 0 j I;exact jnp16 Ys 5 b9 c2 c3 c8 c5 c7 c0 c1 h.limit c4 ut erz hz.hw J K I;exact jnp16 Ys 6 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut erz J K F a2;exact jnp16 Ys 7 b9 c2 c3 c5 c6 c7 c0 c1 c4 ut erz J K o F I;exact jnp16 Ys 8 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut erz J K F I;exact jnp16 Ys 9 b9 c2 c3 c8 c5 c6 c7 c0 c1 h.limit c4 ut erz J K I;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yv 0 N I;exact jnt3 Yw 0 j I;exact jnp16 Ys 10 b9 c2 c3 c8 c5 c6 c7 c0 c1 c4 ut erz J K F I;exact jnp16 Ys 11 b9 c2 c3 c5 c6 c7 c0 c1 c4 ut ue erz J K F a2;exact jnp16 Ys 12 b9 c2 c3 c5 c6 c7 c9 c0 c1 c4 ut erz J K o I;exact jnp16 Ys 13 b9 c2 c3 c5 c6 c7 c0 c1 c4 ut ue erz J K F I;exact jnp16 Ys 14 b9 c2 c3 c8 c5 c6 c7 c0 c1 c4 ut erz J K F I;exact jnp16 Ys 15 b9 c2 c3 c6 c9 c0 c1 c4 ut ue ezr erz J K a1 o;rcases h.neg hz with F|⟨F,l⟩;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yv 0 N I;exact jnt3 Yw 0 j I;exact jnp16 Ys 16 b9 c2 c3 c8 c6 c7 c0 c1 h.limit c4 ut ue erz J K I;exact jnp16 Ys 17 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut ue erz J K a2;exact jnp16 Ys 18 b9 c2 c3 c8 c6 c7 c0 c1 c4 ut erz J K o F I;exact jnp16 Ys 19 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut erz J K F I;exact jnp16 Ys 9 b9 c2 c3 c8 c5 c6 c7 c0 c1 h.limit c4 ut erz J K I;rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;exact jnt1 Yv 0 N I;exact jnt3 Yw 0 j I;exact jnp16 Ys 20 b9 c2 c3 c8 c5 c7 c0 c1 h.limit c4 un ezr J K F I;exact jnp16 Ys 21 b9 c2 c3 c5 c7 c0 c1 h.limit c4 un ue ezr J K F a2;exact jnp16 Yt 0 b9 c2 c3 c8 c5 c7 c9 c0 c1 c4 un ezr J K F I;exact jnp16 Yt 1 b9 c2 c3 c5 c7 c0 c1 h.limit c4 un ue ezr J K F I;exact jnp16 Yt 2 b9 c2 c3 c5 c7 c0 c1 h.limit c4 un ue ezr J K F I;rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;exact jnt1 Yv 0 N F;exact jnt3 Yw 0 j F;exact jnp16 Ys 16 b9 c2 c3 c8 c6 c7 c0 c1 h.limit c4 ut ue erz J K F;exact jnp16 Ys 17 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut ue erz J K l;exact jnp16 Yt 3 b9 c2 c3 c8 c5 c6 c7 c0 c1 c4 ut erz J K o F;exact jnp16 Yt 4 b9 c2 c3 c5 c6 c7 c0 c1 h.limit c4 ut ue erz J K F;exact jnp16 Ys 9 b9 c2 c3 c8 c5 c6 c7 c0 c1 h.limit c4 ut erz J K F;rcases h.zeros60 with ⟨D,S⟩|⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩;exact jnp16 Yt 5 b9 c2 c3 c8 c6 h.q.hv.2 c9 c0 c1 av ezr erz J K D S;exact jnp16 Yt 6 b9 c2 c3 c5 c0 c1 h.limit c4 ut uv rb ez ezr J K S;exact jnp16 Yt 7 b9 c2 c3 c8 c5 c6 c7 c0 c1 h.limit c4 ut erz J K U;exact jnp16 Yt 8 b9 c2 c3 d0 c5 c6 c0 c1 h.limit c4 un ezr erz J K U;exact jnp16 Yt 9 b9 c2 c3 c6 c9 c0 c1 c4 re ut ue erz J K B U;exact jnp16 Yt 10 b9 c2 c3 d0 c5 c0 c1 h.limit c4 un rb ez ezr J K U;exact jnp16 Yt 11 b9 c2 c3 d0 c5 c0 c1 h.limit c4 un ez ezr erz J K U;exact jnp15 YE 1 b9 c2 c3 c8 c6 c7 c0 c1 c4 ut rb ez erz J K;exact jnp15 YE 2 b9 c2 c3 d0 c5 c0 c1 h.pay.pos c4 ut ez kz kwz J K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.he.2
  have c0:=h.cz
  have c1:=h.pay.pole.1
  have c2:=h.q.hL
  have c3:=h.q.hi
  have c4:=h.q.hX
  have c6:=h.q.hv.2
  have c9:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,K⟩|⟨J,K⟩|⟨J,K,a5⟩|⟨J,K,a5⟩|⟨J,K⟩;rcases hf with D|D;rcases splitGap53 h.q.hp (by decide) (63) with N|N;exact jnp17 Yu 0 c2 c4 b9 h.q.ha h.bi c0 c1 h.pay.floor un uk cm hg ie lf K D N;rcases h.bucket hg with F|⟨F,l⟩|⟨F,l⟩|⟨F,l⟩;rcases splitMultiple53 hb0 (by decide) (-49) with I|I;exact jnp16 Yt 12 h.q.hc c2 c4 b9 c3 c6 h.q.hK h.bi c0 c1 ut lf K N F I;exact jnp17 Yu 1 h.q.hc c2 c4 b9 c3 c6 h.bi c0 c1 h.pay.floor un av uk K N F I;exact jnp17 Yu 2 c2 c4 b9 c3 c6 h.q.hK h.bi c0 c1 h.pay.floor ut av lf K D F l;exact jnp17 Yu 3 c2 c4 b9 c3 c6 h.q.hK h.bi c0 c1 h.pay.floor ut av lf K D F l;exact jnp17 Yu 4 c2 c4 b9 c3 c6 h.bi c0 c1 h.pay.floor un av uk lf K D F l;exact jnp17 Yu 5 c2 c4 b9 c3 h.q.ha h.b0 h.so c0 c9 c1 ut av cm hg J K D;rcases h.far1 hg more J with D|D;rcases hf with N|N;exact jnp16 Yt 13 c2 b9 c3 h.b0 h.so c0 c9 c1 ut cm hg ie J K D N;exact jnp17 Yu 6 c2 b9 c3 h.q.ha h.b0 h.so c0 c9 c1 ut av cm hg J K D N;exact jnp16 Yt 14 c2 c4 b9 c3 h.b0 h.so c0 c9 c1 ut cm ie gr J K D;rcases id hp with D|⟨D,S⟩|D;exact jnt3 Yw 1 J D;exact jnp16 Yt 15 c4 b9 c3 h.b0 h.so c0 c9 c1 ut cm ie gr her J a5 S;exact jnp17 Yu 7 c2 c4 b9 c3 h.bi c0 c1 h.pay.floor ut av cm ie gr her hw a5 D;exact jnp17 Yu 8 c2 c4 b9 c3 c6 h.bi c0 c1 h.pay.floor ut av cm gr her hw J a5;exact jnp17 Yu 9 c2 c4 b9 c3 h.bi c0 c1 h.pay.floor ut av cm ie gr her hw J K
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.he.2
  have c0:=h.cz
  have c1:=h.pay.pos
  have c2:=h.pay.pole.1
  have c5:=h.q.hc
  have c6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with O|O
  ·specialize eqn O
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩
   ·rcases nu with D|D;exact jnp18 Yx 0 c5 b9 c6 h.q.ha h.b0 h.so c0 c1 c2 ut av hg hs hL hX Q V D;exact jnp17 Yu 10 c5 b9 c6 h.b0 h.so c0 c1 c2 un uv hg hs hL hX Q V D
   ·rcases nu with D|D;exact jnp18 Yx 1 c5 b9 c6 h.q.ha h.b0 h.so c0 c1 c2 ut av hg hs Q V W a0 D;exact jnp17 Yu 11 c5 b9 c6 h.b0 h.so c0 c1 c2 un uv hg hs Q V W a0 D
   ·rcases nu with D|D;exact jnp18 Yx 2 c5 b9 c6 h.q.ha h.b0 h.so c0 c1 c2 ut av hg hs Q V W a0 D;exact jnp17 Yu 12 c5 b9 c6 h.b0 h.so c0 c1 c2 un uv hg hs Q V W a0 D
   ·rcases h.vCases with D|⟨D,S,B,U,a6,a9⟩
    ·rcases step53 w (0) with N|N;exact jnp18 Yx 3 c5 c6 h.bi c0 c1 c2 h.oddLimit un ue yn hk O Q V W D N;rcases step53 i (0) with F|F;exact jnp16 Yt 16 c5 b9 h.q.hv.1 h.b0 h.so c0 c1 c2 ut hs O Q V W N F;exact jnp16 Yt 17 c5 b9 h.b0 h.so c0 c1 c2 re ut hs O Q V W D F
    ·have vr:=hv D
     rcases splitGap53 h.q.hp (by decide) (0) with N|N;exact jnt2 YW 0 b9 vr N;exact jnp16 Yt 18 c5 b9 c6 h.b0 h.so c0 c1 c2 hs O Q V W D a9 N
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with D|D;exact jnp18 Yx 4 b9 c6 h.q.ha h.b0 h.so c0 c1 c2 ut av cm hs hL hX lmu O y D;exact jnp17 Yu 13 b9 c6 h.b0 h.so c0 c1 c2 ut ue cm hs rv lmu xmu O y D
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.cz
  have c0:=h.q.he.2
  have c1:=h.q.hX
  have c2:=h.pay.pole.1
  have c3:=h.bi
  have c4:=h.q.hL
  have c5:=h.q.hc
  have c6:=h.q.hi
  have c7:=h.q.hv.1
  have c8:=h.q.ha
  have c9:=h.b0
  have d0:=h.pay.pos
  have d1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩
  ·specialize one O
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W⟩|⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W,_⟩|⟨Q,V⟩
   ·exact jnt8 YD 0 c7 d1 c8 c9 h.so hg hw high.eq Q
   ·exact jnt8 YD 1 c7 d1 c8 c9 h.so hg hw high.eq Q
   ·exact jnp17 Yu 14 c5 c1 c0 c7 c8 c9 b9 d0 c2 ut hg la hw high.eq Q V W
   ·rcases splitGap53 h.q.hp (by decide) (28) with D|D;exact jnp17 Yu 15 c5 c4 c1 c0 c7 c8 c9 b9 d0 c2 ut hg la high.eq Q V D;exact jnp17 Yu 16 c5 c4 c1 c0 c6 c9 b9 d0 c2 ut av hg la high.eq Q V D
   ·exact jnp17 Yu 17 c5 c0 c6 c8 c9 b9 d0 c2 ut av hg la high.eq Q V W a0
   ·exact jnp17 Yu 18 c5 c4 c0 c6 c7 c9 b9 d0 c2 ut av hg la high.eq Q V W
   ·rcases h.mains60 high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp17 Yq 0 c5 c1 c0 c3 b9 uv av ie lm high.eq high.w2 O Q V W D S;rcases splitGap53 h.q.hp (by decide) (20) with N|N;exact jnt6 Yy 0 c0 c7 d1 c8 hg lm N;rcases h.vCases with F|⟨F,l,a7,a3,a8,b5⟩;rcases step53 k (53) with I|I;rcases step53 a (0) with a4|a4;exact jnp17 Yq 1 c5 c1 c3 b9 c2 ut lm high.eq O Q V W U N F I a4;exact jnp17 Yq 2 c5 c1 c0 c3 b9 c2 ut high.eq O Q V W S B U F a4;rcases step53 p (194) with a4|a4;exact jnp17 Yq 3 c5 c1 c0 c3 b9 c2 ut high.eq O Q V W B U F I a4;exact jnp17 Yq 4 c5 c1 c0 c6 c8 c3 b9 c2 ut high.eq O V W B F I a4;exact jnp17 Yq 5 c5 c1 c0 c6 c3 b9 c2 high.eq high.w2 O Q V W U F l b5;rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;rcases step53 k (53) with F|F;exact jnt8 YD 2 c0 lm high.eq O Q S N F;rcases step53 p (194) with I|I;rcases step53 a (0) with a4|a4;exact jnt9 YX 0 c0 high.eq O Q B U N F I a4;exact jnp17 Yq 6 c5 c1 c0 c6 c3 b9 c2 ut high.eq O Q V W U N F a4;exact jnp17 Yq 7 c5 c1 c0 c6 c8 c3 b9 c2 ut hg high.eq Q V W N F I;exact jnt6 Yy 1 c0 c6 high.w2 B N j;exact jnp17 Yq 8 c5 c1 c7 d1 c3 b9 c2 ut ie lm high.eq O Q V W S U;exact jnp17 Yq 9 c5 c1 c0 c7 c3 b9 c2 ut ie lm high.eq O Q V W S U
   ·rcases se O Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp17 Yq 10 c5 c4 c1 c0 c3 b9 uv av ie lm high.eq high.w2 O Q y7 D S;exact jnp17 Yq 11 c5 c4 c1 c0 c7 c8 c3 b9 c2 ut high.eq high.w2 O Q y7 B U;exact jnp17 Yq 12 c5 c4 c1 c0 c6 c3 b9 c2 ut uv high.eq high.w2 high.w5 O Q y7 U;exact jnp17 Yq 13 c5 c4 c1 c0 c7 c3 b9 c2 ut ie lm high.eq O Q y7 S U;exact jnp17 Yq 13 c5 c4 c1 c0 c7 c3 b9 c2 ut ie lm high.eq O Q y7 S U
    ·rcases h.mains60 high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;exact jnp17 Yq 14 c5 c4 c1 c0 c3 b9 uv av ie lm high.eq high.w2 O V ge8 D S;exact jnp17 Yq 15 c5 c4 c1 c0 c7 c8 c3 b9 c2 ut high.eq high.w2 O V ge8 B U;exact jnp17 Yq 16 c5 c4 c1 c0 c6 c3 b9 c2 ut uv high.eq high.w2 high.w5 O V ge8 U;exact jnp17 Yq 17 c5 c4 c1 c7 d1 c3 b9 c2 ut ie lm high.eq O V ge8 S U;exact jnp17 Yq 17 c5 c4 c1 c7 d1 c3 b9 c2 ut ie lm high.eq O V ge8 S U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with D|⟨D,S,B,U,a6,a9⟩;rcases hb2 O with N|⟨N,j⟩|N;exact jnp17 Yq 18 c4 c1 c0 c6 c8 c9 b9 d0 c2 ut la high.eq O s y D N;exact jnp17 Yq 19 c1 c0 c6 c8 c9 b9 d0 c2 ut la high.eq O s y D N j;rcases h.mains60 high with ⟨F,l⟩|⟨F,l,a7,a3⟩|⟨F,l,a7,a3⟩|⟨F,l,a7,a3,a8⟩|⟨F,l,a7,a3,a8⟩;exact jnp17 Yq 20 c4 c1 c0 d1 c3 b9 av lm high.eq high.w2 O s y D N F l;rcases step53 p (53) with I|I;exact jnp17 Yq 21 c4 c1 c7 d1 c3 b9 c2 ut high.eq O s y N l a7 a3 I;rcases step53 b (0) with a4|a4;exact jnp17 Yq 22 c4 c1 c8 b9 c2 ut lm high.eq O s y D N a7 a3 I a4;exact jnp17 Yq 23 c4 c1 c0 c8 c3 b9 c2 ut lm high.eq O s y D N I a4;rcases step53 r (85) with I|I;exact jnt6 Yy 2 c0 c8 lm O D l I;exact jnp17 Yq 24 c4 c1 c0 c6 c3 b9 c2 ut lm high.eq O s y D N a3 I;exact jnp17 Yq 25 c4 c1 c7 d1 c3 b9 c2 ut ie lm high.eq O s y N l a3;exact jnp17 Yq 25 c4 c1 c7 d1 c3 b9 c2 ut ie lm high.eq O s y N l a3;rcases hb2 O with N|⟨N,j⟩|N;exact jnp17 Yq 26 c4 c1 c0 c6 c9 h.so b9 d0 c2 high.eq O s y D S a9 N;exact jnp17 Yq 27 c1 c0 c6 c9 h.so b9 d0 c2 high.eq O s y D S a9 N j;rcases h.mains60 high with ⟨F,l⟩|⟨F,l,a7,a3⟩|⟨F,l,a7,a3⟩|⟨F,l,a7,a3,a8⟩|⟨F,l,a7,a3,a8⟩;exact jnt1 Yv 0 a6 F;exact jnp17 Yq 28 c4 c1 c0 c6 c3 b9 c2 high.eq high.w2 O s y D S a9 N a3;exact jnt6 Yy 3 c0 c6 high.w2 D S a7;exact jnt6 Yy 4 ie high.w2 D S l;exact jnt6 Yy 4 ie high.w2 D S l
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 O with D|⟨D,S,B⟩|D;exact jnp18 Yx 5 c4 c1 c0 c6 c9 b9 d0 c2 ut av yn ya la high.eq O s y D;exact jnp17 Yq 29 c0 c6 c8 c9 b9 d0 c2 ut av la high.eq O s y D S B;exact jnp17 Yq 30 c4 c1 c0 c7 c8 c3 b9 c2 h.pay.floor ut lm high.eq high.w2 O s y D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact jnp17 Yq 31 c4 c1 c0 c6 c9 b9 d0 c2 ut av lm la high.eq high.w2 O s y

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsCaseGPay64x72p5
