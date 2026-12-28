import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
private abbrev _c:=ProximityPrize.SubmissionBinaryLower.FQ.C.mk
open ProximityPrize.SubmissionBinaryLower.uiD
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private def Ja:FQ.R:=.eq XiS Qkb
private def YX:FQ.R:=.le QbD QH
private def YZ:FQ.R:=.eq WRh Qkb
private def Y1:FQ.R:=.le (.add (.sub QoX Qil) Q9) (.sub Vc QI)
private def Y2:FQ.R:=.eq (.mul 4 (.add Q0t QI)) Qrg
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2495732048 WN) (.mul 2495732048 QI)) (.mul (-6722017600) QJ)) (.mul 1800908220 QH)) (.mul 1560100580 WD)) (.mul (-3361008800) QF)) (.mul (-694823828) WO)) (.mul 157869042 QQ)) (.mul 134703474 Q8)) (.mul 105031525 Q4)) (.mul 68781715 QS)) (.mul 29457446 QP)) (.mul 22450579 QK)) Qn
private def Yd:FQ.R:=.le QUQ Q4
private def Yf:FQ.R:=.le QD1 QS
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2495732048 WN) (.mul 2495732048 QI)) (.mul (-6722017600) QJ)) (.mul 1800908220 QH)) (.mul 1560100580 WD)) (.mul (-3361008800) QF)) (.mul (-694823828) WO)) (.mul 157869042 QQ)) (.mul 2947171680 QF)) (.mul (-1228346944) Q8)) (.mul 134703474 Q4)) (.mul 105031525 QS)) (.mul 68781715 QP)) (.mul 29457446 QK)) (.mul 22450579 QT)) Qn
private def Ye:FQ.R:=.le (.sub Q8 QbD) QQ
private def Yq:FQ.R:=.le Qkb Q8
private def Yl:FQ.R:=.le WQU QT
private def YA:FQ.R:=.le (.add XL Q0) QIp
private def Y4:FQ.R:=.eq Q8 Qkb
private def Y5:FQ.R:=.le Wf9 Q8
private def Yh:FQ.R:=.le (.sub Qfu QGK) Q0
private def YK:FQ.R:=.le Q0 (.sub Qfu QbD)
private def Ym:FQ.R:=.eq Q9 (.sub (.add XL Q0) QW)
private def YD:FQ.R:=.ge Zya ZTy
private def Yj:FQ.R:=.le (.mul 4 (.sub (.sub (.add Q0 XL) Q9) QW)) Wk
private def YU:FQ.R:=.le (.mul 4 (.sub (.sub (.add Wk XL) Q9) QW)) Q0
private def Yu:FQ.R:=.le XH2 QK
private def Yv:FQ.R:=.le (.add QSi VC) QT
private def YB:FQ.R:=.le (.sub Qfu QGK) Wk
private def YE:FQ.R:=.le Qfu QS
private def YF:FQ.R:=.le Qfu Q0
private def Y6:FQ.R:=.le Wk (.sub Qfu QbD)
private def Y7:FQ.R:=.le Qfu Wk
private def YV:FQ.R:=.le (.add QSi Qao) QT
private def YL:FQ.R:=.le (.add Q0a Qzp) QK
private def YM:FQ.R:=.le XT Wk
private def Y8:FQ.R:=.le (.mul 4 (.sub (.sub (.add Wk XL) Q9) QW)) WI
private def Yw:FQ.R:=.le (.sub WI QbD) QS
private def YN:FQ.R:=.le (.sub WI Qkb) QP
private abbrev UV:List FQ.C:=[_c [QY6,Wa4] [1,1],_c [Vi,Zh] [1,1]]
private theorem UK:FQ.YKv 1 UV=true:=by decide +kernel
private abbrev UW:List FQ.C:=[_c [Wkv,WP,Vi] [1,2,1],_c [.le WN Qr1,QbV,.le WQg Q5] [1,1,1],_c [Vi,QbV,Qgx] [1,1,1],_c [VtJ,QbV,Vsa] [1,1,1]]
private theorem Uk:FQ.YKv 2 UW=true:=by decide +kernel
private abbrev U7:List FQ.C:=[_c [QMT,QyT] [1,-1],_c [QMT,Wqi] [1,1]]
private theorem UT:FQ.YKv 3 U7=true:=by decide +kernel
private abbrev Ri:List FQ.C:=[_c [Qfj,QyT] [1,-1],_c [Qfj,Wqi] [1,1],_c [QMT,Qfj] [-1,1],_c [Qfj,QZE] [1,1],_c [QUm,QZE] [1,1],_c [Qfj,Wbc] [1,1],_c [QUm,Wbc] [1,1],_c [QyT,Wbc] [1,1],_c [Qfj,QRY] [1,1],_c [QUm,QRY] [1,1],_c [QyT,QRY] [1,1]]
private theorem Uh:FQ.YKv 3 Ri=true:=by decide +kernel
private abbrev Rt:List FQ.C:=[_c [.eq QiB Qrg,QRY] [1,1],_c [.eq QiB Wf9,QRY] [1,1]]
private theorem UP:FQ.YKv 3 Rt=true:=by decide +kernel
private abbrev Rv:List FQ.C:=[_c [.eq QiB W2v,QRY] [1,1],_c [.eq QiB (.mul 1 QbD),QRY] [1,1],_c [.eq QiB Wlr,QRY] [1,1],_c [.eq QiB ZgA,QRY] [1,1]]
private theorem Um:FQ.YKv 3 Rv=true:=by decide +kernel
private abbrev Rx:List FQ.C:=[_c [Ww4,.le XgM Xg4,Qkr,Ja,Zu5,.le QW QFd] [2,6,-6,1,12,10],_c [Ww4,Qnf,Qkr,Zu5,VsD,Ja] [2,-1,-1,2,5,1],_c [XFm,QRr,Vr5,Qj,Vo5,Vaf] [8,-4,4,4,8,1]]
private theorem Ut:FQ.YKv 5 Rx=true:=by decide +kernel
private abbrev Ry:List FQ.C:=[_c [XF5,Qj,.le Qn (.add Xhd Q3),.le (.add QJP QJ) Q1,.le (.mul 4 (.add QNF QW)) QUQ] [4,4,4,4,1],_c [Qa,.le Qn (.add WxZ QH),.le (.add WbD Q5) Q1,.le WrV WQ4,.le (.mul 4 (.add ZWc QJ)) QUQ] [4,4,4,4,1],_c [Zh,Qk,XdZ,Zwa,.le W17 Q3,Qj,.eq QD5 Qrg] [12,16,4,12,4,4,-1],_c [Xe,.le QJ QaX,Qk,Wz,QRA,.le (.add WbW QH) XjJ,.eq (.mul 4 (.add WyI Q3)) Qrg] [12,12,28,4,4,4,-1],_c [QA3,QY,VsU,.le QL1 WQ2,WaZ,We,.eq XiT Qrg] [-6,-6,2,10,12,10,1],_c [XF4,WjS,QbV,WaY,YX,.le WQc Q3,.eq (.mul 4 (.add WrU QJ)) Wlr] [8,-4,8,4,8,4,1],_c [XF4,QY,.eq QH (.sub XgP Q5),.le Qbv (.sub XT QH),QbV,ZdU,.eq (.mul 4 (.add WrU QH)) Wlr] [10,-6,-6,2,10,12,1]]
private theorem Ug:FQ.YKv 6 Ry=true:=by decide +kernel
private abbrev Rz:List FQ.C:=[_c [Qa,Qq7,WOQ,Qj,.le XKn WRW,ZRe,Xn,.eq Zgp Qkb] [14,2,2,2,2,6,4,1]]
private theorem UQ:FQ.YKv 7 Rz=true:=by decide +kernel
private abbrev UX:List FQ.C:=[_c [WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,.eq XLd W2v,Zu5] [5,-1,2,6,14,2,1,1,2],_c [Qa,VsB,.le QUC Q1,Qw,.le (.add (.sub QoX Qhn) Q3) (.sub V5 QJ),Qi,.eq (.mul 4 (.add Xkn QJ)) (.mul 1 QbD),.eq QJ (.sub XIs QI),Qud] [14,5,6,1,2,2,1,-1,2],_c [Qq7,QWf,Qa,Qo,Qj,QwE,.le Q9 QnK,Xn,YZ] [2,-6,14,6,2,12,10,6,1],_c [Qq7,Qj,Xn,QDL,Vam,QjP,Qa,VsF,YZ] [2,2,6,1,-1,2,14,5,1]]
private theorem Uo:FQ.YKv 8 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[_c [.le WN (.mul 2 QqQ),WjS,Q2r,Qo,Qw,.le (.add (.sub Qea QhR) Q9) (.sub Vc QJ),QM,QbV,YX,.eq XLe Qrg] [10,-6,6,14,6,2,2,10,12,1],_c [Qa,Qnf,.le (.mul 2 W16) WD,Wz,.le Xhj Q3,Y1,Zu5,VuD,QM,Y2] [14,-6,6,6,6,2,12,16,2,1],_c [Qa,Qnf,We,QCl,WwY,QM,Y1,Zu5,.le WD WQ2,Y2] [14,-6,10,6,6,2,2,12,10,1],_c [Qa,Qnf,.le (.add (.sub QoX QhR) QF) XMa,Qcu,Qo,.le (.sub (.add XgU QQ) QH) (.sub (.add Qnw Q5) XT),Zu5,.le Zhf WQ2,.eq (.mul 4 (.add Wb0 QI)) Qrg] [5,-3,2,7,2,3,6,1,1],_c [.le WN WQ2,Vnb,.eq (.mul 4 Zft) Qrg,Va8,Qw,Qj,QpJ,Q6i,.eq QF (.sub Zfe Q5),QbV] [10,2,1,6,2,14,6,12,-6,10],_c [Xe,Qk,Xfe,Qw,.eq Q3 (.sub Zfd QJ),Xo,QM,QjP,.le (.add WbW Q9) XMb,.eq (.mul 4 (.add (.sub QQ QJ) Q3)) Wlr] [6,14,10,6,-6,10,2,12,2,1],_c [Qq7,QWf,.le WlF Zgb,WO2,Xn,Qj,QwE,Qcu,Qa,.eq WRh Wlr] [2,-6,10,6,6,2,12,10,14,1]]
private theorem Ui:FQ.YKv 9 UY=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[_c [Yg,Wr,Qu,Qz,Qc,Qi,Qg,Qe,Qd,Ql,Qv] [1,-1800908220,QeH,QzT,QzA,QzT,QCQ,QCN,QDu,QC8,QC0],_c [Yg,Wr,Qu,Qz,Qc,Qi,Qe,Qd,Ql,Qce,Qoa] [1,-1800908220,QeH,QzT,QzA,QzT,QCN,QDu,QC8,QC0,QCQ],_c [Yg,Qu,Qc,Qz,Qi,Qg,Yd,Yf,Qhs,WM,Wf] [1,QeH,QzA,QzT,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO],_c [Yg,Qoa,Qu,Qc,Qz,Qi,Yd,Yf,Qhs,Qce,Wf] [1,QCQ,QeH,QzA,QzT,QzT,QCN,QDu,QC8,QC0,ZWO],_c [Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,QtA,Qce,QcY] [1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO],_c [Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,Qpb,Qce,QkP] [1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,450227055],_c [Yg,QgS,WY,Qc,Qr,WK,Wbu,Qg,Yd,Zf,QpN,WM,Qfk] [1,XvI,1630455296,QzA,3461107008,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619],_c [Yg,QD,Qf,QC,Q53,Qc,Qk,Qj,Qb2,Qg,Yd,Zf,QpN,WM,Qho] [3,Qs8,Qon,Zh1,8452571104,Qrm,Qon,13343936992,Zh1,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355],_c [Yg,Qa,Qh,QgS,Qc,Qr,QD,Qe0,Qg,Yd,Zf,QpN,WM,Qfk] [1,QeH,QeH,QzT,QzA,X7a,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619],_c [Yg,QgS,Wbu,Qc,Qr,WK,Qg,Yd,Zf,QpN,WM,WY,Qfk] [1,XvI,QeH,QzA,3461107008,QzT,QCQ,QCN,QDu,QC8,QC0,1630455296,85333619],_c [Yg,Qj,Qf,QC,Q53,Qc,Qk,Qb2,QD,Qg,Yd,Zf,QpN,WM,Qho] [3,13343936992,Qon,Zh1,8452571104,Qrm,Qon,Zh1,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355],_c [Yg,Qa,QgS,Qc,Qe0,Qr,QD,Qg,Yd,Zf,QpN,WM,QC,Qfk] [1,XyO,QzT,QzA,QeH,4226285552,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,85333619],_c [Yg,Qh,QgS,Qc,Zu3,Qr,Qg,Yd,Zf,QpN,WM,We,Qfk] [1,QeH,QzT,QzA,QeH,X7a,QCQ,QCN,QDu,QC8,QC0,QzT,85333619],_c [Yg,QM,Qf,QC,Qa,Qc,Qk,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk] [1,QC3,1680504400,XvI,815227648,QzA,1680504400,QzT,-4226285552,QCQ,QCN,QDu,QC8,QC0,301652807],_c [Yg,WY,QC,QlF,Qa,Qc,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk] [1,QeH,XvI,QzT,XvI,QzA,QzT,-3361008800,QCQ,QCN,QDu,QC8,QC0,301652807],_c [Yg,Qoa,Qf,QgS,Qr,Qc,Qk,QD,Yd,Yf,QpN,Qce,Qh,Qho] [3,Qo5,QeH,Qlp,ZXf,Qrm,QeH,Qs8,Qo4,Qo3,Qn4,Qo6,XyO,-367932155]]
private theorem Uy:FQ.YKv 14 UZ=true:=by decide +kernel
private abbrev U0:List FQ.C:=[_c [Yg,Qoa,Qh,QgS,Qc,Zu3,Qr,Yd,Yf,QpN,Qce,We,Qfk] [1,QCQ,QeH,QzT,QzA,QeH,X7a,QCN,QDu,QC8,QC0,QzT,85333619],_c [Yg,Qoa,WY,QC,Qa,Qc,Qt,WQ,QY,Yd,Yf,QpN,Qce,Qfk] [1,QCQ,QeH,XvI,QeH,QzA,QzT,QzT,-2495732048,QCN,QDu,QC8,QC0,301652807],_c [Yg,QC,WQ,Qc,Qa,WY,WK,Qg,Yd,Yf,QpN,W0R,Qt,QrU] [3,Zh1,Qs8,Qrm,7487196144,XyO,QeH,Qo5,Qo4,Qo3,Qn4,Qo6,100098208,904958421]]
private theorem Uz:FQ.YKv 14 U0=true:=by decide +kernel
private abbrev U3:List FQ.C:=[_c [Yg,Qh,QnF,Qc,Qk,Qf7,Qf,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk] [3,Zh1,ZXf,Qrm,QeH,Qlp,QeH,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997],_c [Yg,QnF,Qh,Qf,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk] [3,ZXf,Zh1,QeH,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997],_c [Yg,Qh,Qf,QnF,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk] [3,Zh1,QeH,ZXf,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997],_c [Yb,Z1,QNm,Qh,Qa,Qf,Qc,Qk,Qp,Qe,Zf,XW,Q2m,WE2,Qt,Qoa] [1,1471728620,1206611228,X2S,3284791716,341334476,QzA,341334476,4491402944,QCQ,QCN,QDu,QC8,QC0,QzT,1184875512],_c [Yb,Qf,Qfe,Qh,Qa,Qp,Qc,Qk,QNm,Qt,Qe,Zf,XW,Q2m,Vo,Qoa] [3,QeH,367932155,QBD,QeH,QA0,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S],_c [Yb,Qf,Wf,Qp,Qa,Qc,Qk,Qh,QNm,Qt,Qe,Zf,Ql,Qjp,Vo,Qoa] [3,QeH,-102815141,QA0,QeH,Qrm,QeH,QBD,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S],_c [Yb,Qf,Wf,Qp,Qa,Qv6,Qh,Qk,Ye,Qt,Qe,Zf,XW,Qjp,Vo,Yq] [3,QeH,-102815141,QA0,QA0,Qlp,QBD,QeH,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1880128598],_c [Yb,Qf,QNm,Qh,Qa,Qc,Qk,Qoa,Qp,Qt,Qe,Qd,XW,QCw,Vo,QpM] [3,QeH,Qlp,QBD,QeH,Qrm,QeH,Q9S,QA0,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155],_c [Yb,Ye,Qf,Qr,QPe,Qk,XY,VmB,Qe,Qd,XW,QCw,Vo,We,QpM] [1,QzA,280127856,3946157696,ZAy,693964976,X2S,1559241728,QCQ,QCN,QDu,QC8,QC0,QzT,191616905],_c [Yb,Qh,Ye,Qq,Qa,Qf,QPe,Qk,Q2B,Qt,Qe,Qd,XW,QCw,Vo,QpM] [3,3737243408,Qrm,QA0,QA0,QeH,X0r,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155],_c [Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qa,Qt,Qe,Zf,XW,QCw,Vo,QkP] [1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,6710863696,QzT,QCQ,QCN,QDu,QC8,QC0,435998818],_c [Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qt,Qa,Qe,Zf,XW,WM,Vo,QNj] [1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,QzT,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480],_c [Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Qt,Ye,Qa,Qe,Zf,XW,Qjp,Vo,QbC] [1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzT,QzA,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480],_c [Yb,Qq,XQ,Q6,Qr,QPe,WK,Xq,Qe,Quf,Ye,Qbk,Qk3,Qw,Yl] [1,227008094,347411914,640845214,6495009506,ZAy,411260564,227008094,QCQ,QDu,QzA,QCN,QC8,344835358,QC0],_c [Yb,VZ,Qq,Qa,QPe,Qk,Qf,Qt,Qe,Quf,Ye,Qbk,Qk3,Qy,Qh,Yl] [3,Qlp,QA0,QA0,X0r,QeH,QeH,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QPY,3737243408,Qo6],_c [Yb,XM,Vmy,Ye,QPe,Qp,QRA,QD,QBf,Qe,Zf,XW,Qce,Qcb,Qg6] [1,9217749648,QeH,QzA,ZAy,X7a,451439632,QzT,X2S,QCQ,QCN,QDu,QC8,QC0,173705957]]
private theorem Uq:FQ.YKv 15 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[_c [Yb,Qq,Qj,WxD,Qk,QPe,Qf,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf,Qbg] [1,1925025472,1097351232,1925025472,1473585840,ZAy,1473585840,QzA,2338862592,QzT,QCQ,QCN,QDu,QC8,QC0,-194690503],_c [Yb,Qbg,Qf,Qo8,QPe,Qk,Qr,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf] [3,-102815141,QeH,3850050944,X0r,QeH,ZXf,Qrm,QBD,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6],_c [Yb,QcV,Qf,Qa,Qp,QPe,Qk,Qq,Ye,Qt,Qe,Zf,Ql,Qdz,Xf,Qbg] [3,Qlp,QeH,QA0,3737243408,X0r,QeH,3850050944,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-102815141],_c [Yb,Qa,Qh,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qov,Vo,QpO,QbC] [3,3925990928,3537046992,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648,1350681165],_c [Yb,Qgn,Qh,Qa,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qjp,Vo,QpO] [3,1350681165,3537046992,3925990928,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648]]
private theorem UB:FQ.YKv 15 U4=true:=by decide +kernel
private abbrev U8:List FQ.C:=[_c [Yg,Qf,Qj1,QgS,Qr,Qc,Qk,Qa,QD,Qlc,Qg,Yd,Zf,QpN,WM,QqM,Qho] [5,QeH,XyO,16805044000,23627159808,QTP,QeH,XyO,4326383760,XyO,QO0,QOU,QQL,QNV,QNK,XyO,-2692996965],_c [Yb,V9,YA,Qh,Qf,Qc,Qk,Qp,QV,Qi,Qe,Zf,XW,Q2m,WE2,Qoa] [5,235373459,Qlp,QQp,Qon,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm],_c [Yb,Qf,V9,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,XW,Q2m,Vo,Qoa] [5,Qon,235373459,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm],_c [Yb,Qf,Wf,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,Ql,Qjp,Vo,Qoa] [5,Qon,677235149,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm],_c [Yb,YA,Qq,Ye,QpM,Qf,Qk,Qr,Qip,XY,QV,Qe,Qd,XW,QCw,Vo,QR] [2,ZAy,ZAy,315738084,138851897,1444833114,1876693778,4289931018,1466291478,431860664,576851168,269406948,210063050,137563430,58914892,44901158,493626734],_c [Yb,Y4,Qf,QV,QpE,Qp,Qk,Qh,YA,Qi,Qe,Qd,XW,QCw,Vo,QcY] [5,-4830735098,Qon,Qlp,-789345210,Qlp,Qon,QQp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,235373459],_c [Yb,YA,QH7,Qp,QcY,Qf,Qk,QV,Qh,Qi,Qe,Qd,XW,QCw,Vo,Zup] [5,Qlp,263115070,Qlp,235373459,Qon,Qon,Qlp,QQp,QP3,QO0,QOU,QQL,QNV,QNK,-4567620028],_c [Yb,QV,QcY,Qh,Qg2,YA,Qk,Qf,Qp,Qi,Qe,Qd,XW,QCw,Vo,Y5] [5,Qlp,235373459,QQp,QTP,Qlp,Qon,Qon,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qnu,Wb,QGr,Xf,QsU,Qoa] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,2230686577,Qo3,Qn4,Qo6,Qo4,Q9S],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qoa,Qof,QGr,Qcb,QCx,QcB] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,2339436007,Qn4,Qo6,Qo3,Qo4],_c [Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,QGr,QcB,Qnu,Yh,QJA] [3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,Qn4,Qo4,QC3,QC3,Qo6],_c [Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,QGr,Qbk,Qnu,Yh,Yl] [3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qn4,Qo4,QC3,QC3,Qo6],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Ql,Qoa,Xf,Qnu,QcB] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Qo3,Q9S,Qo6,QC3,Qo4],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Qof,Qoa,Qcb,QCx,QcB] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,2339436007,Q9S,Qo6,Qo3,Qo4],_c [Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qe2,Qoa,QcB,Qof,Yh,QJA] [3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Q9S,Qo4,QC3,QC3,Qo6],_c [Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qe2,Qoa,Qbk,Qof,Yh,Yl] [3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qn4,Q9S,Qo4,QC3,QC3,Qo6]]
private theorem UC:FQ.YKv 16 U8=true:=by decide +kernel
private abbrev U9:List FQ.C:=[_c [Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Xf,Qnu,Qk3] [3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4],_c [Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Qcb,Qof,Qk3] [3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4],_c [Yb,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QJA,QCx,QsU,Qk3] [3,QeH,QPY,QA0,QeH,2024341432,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo6,Qo3,Qo4,Qn4],_c [Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qk3,Qog,Yh,Yl] [3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qn4,QC3,QC3,Qo6],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Xf,Qnu,Qk3] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qcb,Qof,Qk3] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,QJA,Qbk,Qoa,Qog,Qk3] [3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qo6,Qo4,Q9S,QC3,Qn4],_c [Yb,Qf,Qy,Qp,Yh,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yl] [3,QeH,QPY,QA0,QC3,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,Qo6],_c [Yb,Qf,Qp,Qy,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yh,Yl] [3,QeH,QA0,QPY,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,QC3,Qo6],_c [Yb,Qp,XM,QD,Ye,QRA,QPe,QBf,Ym,Qe,Zf,XW,Qce,Qcb,Zo,Qg6] [1,X7a,9217749648,QzT,QzA,5442903728,6061941998,X2S,QeH,QCQ,QCN,QDu,QC8,QC0,QeH,ZWO],_c [Yb,Qa,Qc,QV,QLA,ZB,Qk,Qr,We2,Qg6,Ym,Qe,Zf,XW,Qce,Qcb,Qh] [1,1192740496,QzA,XZj,37322304,325747888,651495776,5130600464,2132661856,245812353,-614173472,QCQ,QCN,QDu,QC8,QC0,125411536],_c [Yb,Qxv,Qo,Ym,Qq,Qg6,QPe,Qk,Qr,QV,Qe,Zf,XW,Qce,Qcb,Qf,Ye] [1,1216478128,514215424,-288425584,XZj,13799217,493626734,928052544,2432956256,XZj,QCQ,QCN,QDu,QC8,QC0,928052544,QzA],_c [Yb,QY,Qq,Ym,Qa,Qxv,QPe,Qg6,Qt,Qe,Zf,XW,Qce,Qcb,X4,Ye] [1,X2S,5442903728,QeH,7938635776,Qon,6061941998,ZWO,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,QzA],_c [Yb,QV,Ym,Qk,Qf,Qp,Qc,Qh,QJA,Qi,Qe,Qd,Wb,QaL,Qoa,QlV] [5,Qlp,-5091562304,Qon,Qon,Qlp,QTP,QQp,QNK,QP3,QO0,QOU,QQL,QNV,QYm,677235149],_c [Yb,Qc,QV,QA,Qj,Qp,YD,QR,Qhu,Qh,Qe,Qd,XW,WM,Vo,Va] [1,QzA,XZj,QeH,4470596384,921260208,307086736,632834624,3472975712,3579726096,QCQ,QCN,QDu,QC8,QC0,ZWO],_c [Yb,Qan,QV,Qr,Qq,Ym,QPe,YD,Qa,Ye,Qe,Qd,XW,WM,Vo,Va] [1,XZj,XZj,5630951008,802641008,QeH,2349731822,928052544,514215424,QzA,QCQ,QCN,QDu,QC8,QC0,ZWO]]
private theorem UD:FQ.YKv 16 U9=true:=by decide +kernel
private abbrev Ra:List FQ.C:=[_c [Yb,QV,Qp,Qf0,Qhu,YD,Qc,Qoa,Qh,Qi,Qe,Qd,XW,WM,Vo,Va] [3,17570222544,Qs8,7487196144,25057418688,XvI,Qrm,9758994368,30425117392,50114837376,Qo5,Qo4,Qo3,Qn4,Qo6,XNg],_c [Yb,QY,Qa,Ym,QPe,Qh,Ye,QA,Qt,Qe,Qd,XW,WM,Vo,X4,Va] [3,-5856740848,1630455296,1630455296,XAK,QBD,Qrm,Qon,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1630455296,XNg],_c [Yb,QV,Ym,Qp,QpE,QA,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y4] [3,XVA,-1971361144,XVA,-473607126,1354470298,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-731288582],_c [Yb,QV,QH7,Qp,QA,Ym,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Zup] [3,XVA,QzA,XVA,1354470298,-1971361144,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-573419540],_c [Yb,QV,Ym,Qp,QA,Qg2,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y5] [3,XVA,-1971361144,XVA,1354470298,Qrm,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,257681456]]
private theorem UE:FQ.YKv 16 Ra=true:=by decide +kernel
private abbrev Rk:List FQ.C:=[_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,QjC,Wb,QGr,Xf,QR2,Qoa] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,747732951,QQL,QNV,QNK,QOU,QYm],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Qkk,QGr,Qcb,Q6D,QcB] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,928982001,QNV,QNK,QQL,QOU],_c [Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QGr,QCx,QsU,QJA] [5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNV,QQL,QOU,QNK],_c [Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qoa,Yj,QGr,QcB,QjC,QJA] [5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QYm,QJ6,QNV,QOU,QJ6,QNK],_c [Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,QGr,Q6D,QR2,Yl] [3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qn4,Qo3,Qo4,Qo6],_c [Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,QGr,Qbk,QjC,Yl] [5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QNV,QOU,QJ6,QNK],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Ql,Qoa,Xf,QjC,QcB] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QQL,QYm,QNK,QJ6,QOU],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qkk,Qoa,Qcb,Q6D,QcB] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,928982001,QYm,QNK,QQL,QOU],_c [Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qe2,YU,Qoa,QCx,QsU,QJA] [5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QJ6,QYm,QQL,QOU,QNK],_c [Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qe2,Yj,Qoa,QcB,Qkk,QJA] [5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QNV,QJ6,QYm,QOU,QJ6,QNK],_c [Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qoa,Q6D,QR2,Yl] [3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,Qn4,486476928,Qo3,Qo4,Qo6],_c [Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qe2,Qoa,Qbk,Qkk,Yl] [5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QNV,QYm,QOU,QJ6,QNK],_c [Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Xf,QjC,Qk3] [5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV],_c [Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Qcb,Qkk,Qk3] [5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV],_c [Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QJA,QCx,QsU,Qk3] [5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNK,QQL,QOU,QNV],_c [Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Q6D,Qk3,QR2,Yl] [3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qo3,Qn4,Qo4,Qo6]]
private theorem Uv:FQ.YKv 17 Rk=true:=by decide +kernel
private abbrev Rl:List FQ.C:=[_c [Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,Qbk,Qk3,Qoz,Yl] [5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QOU,QNV,QJ6,QNK],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Xf,QjC,Qk3] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Qcb,Qkk,Qk3] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV],_c [Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,QJA,Qbk,Qoa,Qoz,Qk3] [5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QNK,QOU,QYm,QJ6,QNV],_c [Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Ww,Qoa,Q6D,Qk3,QR2,Yl] [3,Z56,979245356,Z29,521439720,Qrm,Z56,Z29,QBD,3661446384,Qo5,1615297504,486476928,Qo3,Qn4,Qo4,Qo6],_c [Yb,Qf,Qy,Qp,Qa,Yh,Qh,Qk,QpE,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Yq] [3,QeH,QPY,QA0,QeH,2280664138,QBD,QeH,-473607126,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,Qrm],_c [Yb,Xq,YE,Qr,Yv,XQ,Qk,Q6,WK,Qe,YF,QpE,Qf,QCx,Yu,YB,Qq,Yq] [1,227008094,QCN,6249032878,QC0,338757920,17307988,817589890,411260564,QCQ,113682873,-157869042,17307988,QDu,QC8,Qn4,403752770,QzA],_c [Yb,Qf,YE,Qp,Yv,Qy,Qk,Qa,Qh,Qt,Qe,YF,QpE,Y6,QCx,Yu,YB,Yq] [3,QeH,Qo4,QA0,Qo6,QPY,QeH,QeH,QBD,Qs8,Qo5,341048619,-473607126,2280664138,Qo3,Qn4,QC3,Qrm],_c [Yb,YE,VZ,Qq,Qa,YF,Qy,Qk,Qf,Qt,Qe,Y7,QpE,YV,Q6D,YL,Qh,Yq] [3,Qo4,Qlp,QA0,QA0,265117014,QPY,QeH,QeH,Qs8,Qo5,341048619,-473607126,Qo6,Qo3,Qn4,3737243408,Qrm],_c [Yb,Qf,QH7,Qp,Qa,Yh,Qy,Qk,Qh,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Zup] [3,QeH,QzA,QA0,QeH,2280664138,QPY,QeH,QBD,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,-315738084],_c [Yb,Xq,YE,Qr,QH7,Yv,Qk,Q6,WK,Qe,YF,XQ,Qf,QCx,Yu,YB,Qq,Zup] [1,227008094,QCN,6249032878,52623014,QC0,17307988,817589890,411260564,QCQ,113682873,338757920,17307988,QDu,QC8,Qn4,403752770,-105246028],_c [Yb,Qf,YE,Qp,QH7,Yv,Qk,Qa,Qh,Qt,Qe,YF,Qy,Y6,QCx,Yu,YB,Zup] [3,QeH,Qo4,QA0,QzA,Qo6,QeH,QeH,QBD,Qs8,Qo5,341048619,QPY,2280664138,Qo3,Qn4,QC3,-315738084],_c [Yb,YE,VZ,Qq,Qa,YF,YV,Qk,Qf,Qt,Qe,Y7,Qy,QH7,Q6D,YL,Qh,Zup] [3,Qo4,Qlp,QA0,QA0,265117014,Qo6,QeH,QeH,Qs8,Qo5,341048619,QPY,QzA,Qo3,Qn4,3737243408,-315738084],_c [Yb,Qf,Qy,Qp,Qg2,Yh,Qk,Qh,Qt,Qe,Yu,Yv,QCx,Ww,QsU,YB,Q6] [3,QeH,QPY,1842520416,Qrm,656143194,QeH,864856440,Qs8,Qo5,Qn4,Qo6,Qo3,2872386968,Qo4,265117014,376654920],_c [Yb,Ye,QkO,.eq Q9 (.sub (.add XL Wk) QW),QPe,Qq,Qo,QL,Qr,.le (.sub Q0 XT) QJX,Qe,Qd,XW,WM,Vo,.ge Zya ZwU,Va] [3,Qrm,648957564,7487196144,XAK,ZBL,388943936,ZBL,17570222544,648957564,Qo5,Qo4,Qo3,Qn4,Qo6,2928370424,XNg],_c [Yb,Ym,Qo,Qr,Qan,QPe,Ye,Qa,QwN,YM,Qe,Qd,XW,WM,Vo,Qf0,Va] [1,1247866024,451439632,X7a,2113142776,3566209950,QzA,QeH,432638376,432638376,QCQ,QCN,QDu,QC8,QC0,1247866024,ZWO]]
private theorem UJ:FQ.YKv 17 Rl=true:=by decide +kernel
private abbrev Rm:List FQ.C:=[_c [Yb,Ym,Ye,QR,QPe,Qh,Zt,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Qr,Va] [3,7487196144,Qrm,ZBL,XAK,260013628,648957564,2928370424,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,20815010364,XNg],_c [Yb,Qa,QeS,Ym,Qq,QPe,YD,Ye,Qr,QwN,YM,Qe,Qd,XW,WM,Vo,Va] [3,388943936,Qs8,Zh1,5580604448,XAK,4226285552,Qrm,14585448352,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg],_c [Yb,Qa,Ye,Qr,Ym,QPe,Qq,QeS,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Va] [3,388943936,Qrm,14585448352,Zh1,XAK,5580604448,Qs8,4226285552,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]]
private theorem Uw:FQ.YKv 17 Rm=true:=by decide +kernel
private abbrev Rs:List FQ.C:=[_c [Yb,Qy,Qp,Qf,Yj,QV,Qk,Qh,Ye,Qi,Qe,Q2p,Wb,Q6D,YV,QR2,.le (.mul 4 (.sub (.sub (.add Q0 XL) Q9) QW)) WI,Yq] [5,Wdl,Qlp,Qon,831028886,Qlp,Qon,QQp,QTP,QP3,QO0,QNV,262543104,81365471,QNK,QOU,441861690,4830735098],_c [Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,YL,Ww,Yw,YN,.le (.add QSi Qcd) QT,QL,Yq] [1,QzA,446151540,1228346944,Qn4,218714398,1123529880,1123529880,176744676,X2S,1759296024,QCQ,QC8,62346772,QCN,QDu,QC0,874857592,1032726634],_c [Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,QCx,Yv,Yw,Q2p,YN,QL,Yq] [7,1105083294,3372447868,8598428608,525086208,1624520944,7989402704,7989402704,1050172416,2896859840,13437314064,942924318,210778102,157154053,735220675,206202122,270693903,Q9S,7603167070]]
private theorem UO:FQ.YKv 18 Rs=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem KeM:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.hL
  have f0:=h.cz
  have g1:=h.q.he.2
  have g2:=h.q.hX
  have g3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (ujz.kNM mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;exact x5w Uy 0 V erz ezr e8 un f0 a1 a6 b9 l;exact x5w Uy 1 V erz ezr e8 un a1 a6 b9 c9 l
  ·rcases (ujz.kNO mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;exact x5w Uy 2 erz e8 ezr un f0 e9 g2 a1 O V;exact x5w Uy 3 O erz e8 ezr un e9 g2 a1 Q V
  ·rcases (ujz.kNz mix V (by decide)) with ⟨I,O⟩
   ·exact x5w Uy 4 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (ujz.kND mix V (by decide)) with ⟨I,O⟩
   ·exact x5w Uy 5 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (ujz.kNN mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;exact x5M Ug 0 F h.q.hv.1 kwz ez V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;rcases h.ucJ with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩;obtain a2|a2:=h.byT74 0;exact x5P Uk 0 a2 J j;obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;exact x5w Uy 6 F kz e8 D uk a8 f0 e9 O a1 Q V;exact x5w Uy 7 J h.so ez a8 e8 h.b0 h.q.hv.1 a3 f0 e9 O a1 Q I;exact x5w Uy 8 g3 g1 F e8 D J a3 f0 e9 O a1 Q V;obtain a2|a2:=ubS (ubj a) (by decide) 0;exact x5s UC 0 h.so ay F D e8 h.b0 g3 J b4 f0 e9 O a1 Q a2 I;obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;exact x5w Uy 9 F a8 e8 D uk f0 e9 O a1 Q kz V;exact x5w Uy 10 h.q.hv.1 h.so ez a8 e8 h.b0 a3 J f0 e9 O a1 Q I;exact x5w Uy 11 g3 F e8 a3 D J f0 e9 O a1 Q ez V;exact x5u Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact x5u Uq 1 b4 g1 h.so e8 h.b0 c2 J f0 e9 O a1 Q D V;exact x5u Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact x5u Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact x5u Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact x5w Uy 12 g1 F e8 b8 D f0 e9 O a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with F|⟨F,a4⟩;exact x5w Uy 13 F h.so ez g3 e8 h.b0 uv D f0 e9 O a1 Q V;exact x5w Uy 14 kz ez a4 g3 e8 uv D f0 e9 O a1 Q V
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;exact x5M Ug 1 h.q.hv.1 kwz ez F V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;exact x5w Uy 15 O h.so F D e8 h.b0 J e9 g2 a1 Q g1 I;exact x5w Uz 0 O g1 F e8 b8 D e9 g2 a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact x5w Uz 1 O kz ez g3 e8 uv kwz D e9 g2 a1 Q V
   ·exact x5w Uz 2 ez kwz e8 g3 kz uk f0 e9 g2 a1 O uv I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.q.he.2
  have f4:=h.q.hX
  have g0:=h.so
  have g1:=h.q.hv.2
  have g2:=h.q.hL
  have g3:=h.q.hi
  have g4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ao,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases hf with D|D;exact x5u Uq 3 h.q.hK D f0 g3 g0 g4 e8 g1 e9 g2 f4 a1 O uv hg;exact x5s UC 1 V D f0 g0 g4 e8 g1 av un e9 g2 f4 a1 O hg;rcases hf with D|D;exact x5u Uq 4 g0 I f0 g3 g1 g4 e8 D uv e9 g2 f4 a1 Q hg;exact x5s UC 2 g0 V f0 g1 g4 e8 av D un e9 g2 f4 a1 Q hg;exact x5H Uh 0 V I;exact x5H Uh 1 V I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact x5H Uh 2 V I;rcases h.far1 hg more V with D|D;rcases hf with F|F;exact x5u Uq 5 g0 V g1 g3 g4 e8 f0 F uv e9 g2 D a1 Q hg;exact x5s UC 3 g0 V f0 g1 g4 e8 av F un e9 g2 D a1 Q hg;exact x5u Uq 6 g0 V g1 g3 gr f0 e8 cm uv e9 g2 f4 a1 Q D;exact x5H UT 0 V I;exact x5H UT 1 V I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact x5H Uh 3 I V;exact x5H Uh 4 O V;rcases hf with D|D;exact x5u Uq 7 g0 D f0 g3 g4 e8 hg g1 uv e9 O f4 a6 Q V;obtain F|F:=step53 r 33;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact x5s UC 4 D ie cm V g0 e8 J ao ef av e9 O f4 a6 Q h.q.ha;exact xbc Ut 0 b1 D a5 I hg F;rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩;exact x5u Uq 8 cm g0 j J e8 ef F e9 O f4 a6 Q um V;obtain a2|a2:=h.byR74 16;exact x5P Uk 1 a2 f0 F;exact x5u Uq 9 f0 cm ie g3 g0 J e8 a2 uv e9 O f4 a6 Q V;exact x5s UC 5 J g0 av a5 g1 e8 f0 D un e9 O f4 a6 Q I;exact x5s UC 6 D a5 g1 I g0 e8 av f0 un e9 O f4 a6 Q J;exact x5s UC 7 av I f0 a5 D e8 g0 g1 un e9 O f4 a6 Q J;exact x5u Uq 10 hw ef ie f0 gr e8 cm g3 uv e9 g2 f4 a6 O I;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact x5H Uh 5 I V;exact x5H Uh 6 O V;exact x5H Uh 7 I V;exact x5u Uq 11 hw ef ie f0 gr e8 cm uv g3 e9 g2 f4 a6 O V;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact x5H Uh 8 I V;exact x5H Uh 9 O V;exact x5H Uh 10 I V;exact x5u Uq 12 hw ef ie f0 gr e8 uv cm g3 e9 g2 f4 a1 O V
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.b0
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨R,aj,ai,ab,al,am,ak⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain B|B:=h.step hg
  ·specialize ak B
   simp only[ubq,auxSpec] at ak
   specialize eqn B
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases ak with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=aj;exact x5r Uv 0 hk g0 f0 D g1 f4 e8 av un e9 I hX S O ai hg;exact x5s UC 8 f0 hk g0 g2 D g1 f4 e8 uv e9 I hX S O ai hg;obtain D|D:=aj;exact x5r Uv 1 hk g0 f0 D g1 f4 e8 av un e9 hg I S l ab O;exact x5s UC 9 f0 hk g0 g2 D g1 f4 e8 uv e9 hg I S l ab O;obtain D|D:=aj;exact x5r Uv 2 hk g0 f0 I g1 f4 e8 av un e9 hg D S ab ai l;rcases nu with F|F;exact x5r Uv 3 f0 hk g0 Q g1 f4 av e8 un e9 hg F S O K l;exact x5s UC 10 f0 hk g0 g2 Q g1 f4 e8 uv e9 hg S O K F l;obtain D|D:=aj;exact x5r Uv 4 hk g0 f0 rv D g1 f4 e8 av un e9 hg S ab ai Q;rcases nu with F|F;exact x5r Uv 5 f0 hk g0 F g1 f4 av e8 un e9 O hg S I K Q;exact x5s UC 11 f0 hk g0 g2 g1 f4 e8 uv e9 O hg S I K F Q
   ·rcases ak with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=aj;exact x5r Uv 6 hk g0 f0 D g1 f4 e8 av un e9 o a0 hg O I S;exact x5s UC 12 f0 hk g0 g2 D g1 f4 e8 uv e9 o a0 hg O I S;obtain D|D:=aj;exact x5r Uv 7 hk g0 f0 D g1 f4 e8 av un e9 o I hg l ab S;exact x5s UC 13 f0 hk g0 g2 D g1 f4 e8 uv e9 o I hg l ab S;obtain D|D:=aj;exact x5r Uv 8 hk g0 f0 I g1 f4 e8 av un e9 o D hg ab ai l;rcases nu with F|F;exact x5r Uv 9 f0 hk g0 Q g1 f4 av e8 un e9 o F hg S K l;exact x5s UC 14 f0 hk g0 g2 Q g1 f4 e8 uv e9 o hg S K F l;obtain D|D:=aj;exact x5r Uv 10 hk g0 f0 rv D g1 f4 e8 av un e9 o hg ab ai Q;rcases nu with F|F;exact x5r Uv 11 f0 hk g0 F g1 f4 av e8 un e9 O o hg I K Q;exact x5s UC 15 f0 hk g0 g2 g1 f4 e8 uv e9 O o hg I K F Q
   ·rcases ak with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=aj;exact x5r Uv 12 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S O I o;exact x5s UD 0 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S O I o;obtain D|D:=aj;exact x5r Uv 13 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S l I o;exact x5s UD 1 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S l I o;obtain D|D:=aj;exact x5r Uv 14 hk g0 f0 I g1 f4 e8 av un e9 hg D l ab ai o;exact x5s UD 2 f0 hk g0 g2 I g1 f4 e8 uv e9 hg D l ab ai o;obtain D|D:=aj;exact x5r Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg ab o ai Q;rcases nu with F|F;exact x5r UJ 0 f0 hk g0 F g1 f4 av e8 un e9 O hg I o K Q;exact x5s UD 3 f0 hk g0 g2 g1 f4 e8 uv e9 O hg I o K F Q
   ·rcases ak with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·obtain D|D:=aj;exact x5r UJ 1 hk g0 f0 D g1 f4 e8 av un e9 S hg K O I a0;exact x5s UD 4 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K O I a0
    ·obtain D|D:=aj;exact x5r UJ 2 hk g0 f0 D g1 f4 e8 av un e9 S hg K l I a0;exact x5s UD 5 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K l I a0
    ·obtain D|D:=aj;exact x5r UJ 3 hk g0 f0 D g1 f4 e8 av un e9 S l K hg I a0;exact x5s UD 6 f0 hk g0 g2 D g1 f4 e8 uv e9 S l K hg I a0
    ·obtain D|D:=aj
     ·exact x5r Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg ab a0 ai Q
     ·rcases nu with F|F
      ·exact x5r UJ 4 f0 hk g0 F g1 f4 av e8 un e9 rv hg xmu a0 lmu Q
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·exact x5u Uq 13 ie h.q.hs re J B uk ur e9 S cm K a0 h.q.hr Q
       ·have vr:=hv J
        rcases uca al with j|⟨j,b4⟩;exact x5s UD 7 f0 hk g0 D B f4 g2 e8 uv e9 S cm K a0 j Q;rcases uca nuq with a2|⟨a2,c0⟩;exact x5s UD 8 f0 g0 hk B f4 g2 e8 uv e9 S cm K a0 a2 F Q;obtain a3|a3:=h.byR74 0;exact x5P Uk 2 vr e8 a3;exact x5u Uq 14 a3 ie g2 B f4 f0 uv e9 S cm K a0 hk e8 Q
  ·have y2:=am (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=aj
   ·rcases nu with D|D;exact x5t UO 0 hk g0 f0 I av f4 e8 cm un e9 y hX ab y2 ai D B;exact x5t UO 1 cm hk g0 D I f0 f4 g2 e8 un e9 y rv ai ab y2 av B
   ·rcases nu with D|D
    ·exact x5t UO 2 cm hk g0 I D f0 f4 g2 e8 un e9 ab y2 lmu y xmu av B
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·exact x5F UK 0 F B
     ·rcases uca al with J|⟨J,a5⟩
      ·exact x5r UJ 5 f0 hk g0 g2 I e8 f4 a4 uv e9 y y2 ab J ai D B
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact x5r UJ 6 ur J j y2 h.q.hs f4 re uk e9 a5 a4 f0 ab y D ie B
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;exact x5r UJ 7 f0 J g0 y2 hk f4 g2 e8 uv e9 a5 a4 a2 ab y D B;obtain a3|a3:=h.byR74 0;exact x5P Uk 2 vr e8 a3;exact x5r UJ 8 J a3 ie g2 c0 hk f4 f0 uv e9 a5 a4 y2 ab y e8 B
     ·rcases uca al with J|⟨J,a5⟩
      ·exact x5r UJ 9 f0 a4 g0 g2 I hk f4 e8 uv e9 y y2 ab J ai D F
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact x5r UJ 10 ur J j a4 y2 f4 re uk e9 a5 h.q.hs f0 ab y D ie F
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;exact x5r UJ 11 f0 J g0 a4 y2 f4 g2 e8 uv e9 a5 hk a2 ab y D F;obtain a3|a3:=h.byR74 0;exact x5P Uk 2 vr e8 a3;exact x5r UJ 12 J a3 ie g2 c0 y2 f4 f0 uv e9 a5 hk a4 ab y e8 F
     ·exact x5r UJ 13 f0 hk g0 a4 I f4 e8 uv e9 y y2 ab rv ai D re
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.q.he.2
  have g0:=h.q.hv.2
  have g1:=h.q.hX
  have g2:=h.q.hv.1
  have g3:=h.q.hL
  have g4:=h.q.hi
  have g5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extra:=mainY B
   simp only[Main,ubq,auxSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact x5L Uo 0 hw high.eq e8 g0 g2 f0 g5 K hg
   ·exact x5L Uo 1 g2 hw g0 g5 f0 e8 K high.eq hg
   ·rcases (ujz.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;obtain F|F:=step53 r 31;exact x5L Uo 2 f0 high.eq g2 g5 e8 hg F g0 K;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;obtain j|j:=h.byR74 15;exact x5P Uk 3 j f4 F;exact x6d UQ 0 g2 f0 ie e8 j hw g0 K;exact x5L Uo 3 f0 e8 g0 b3 high.eq hg g2 hw K;exact xbc Ut 1 s high.eq U hg hw K
   ·rcases (ujz.main3 extra K (by decide)) with ⟨I,O⟩
    ·obtain D|D:=h.byR74 14;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 13;exact x6h Ui 0 J high.eq g0 g2 g5 f0 e8 f4 hg K;obtain j|j:=step53 r 28;exact x6h Ui 1 g2 high.eq J g5 ie f0 hg j e8 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 k 17;obtain a8|a8:=step53 i 0;exact x5M Ug 2 a8 g2 f0 a3 j e8 K;rcases h.ueM high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩;obtain c7|c7:=h.byT74 0;exact x5P Uk 0 c7 a2 b5;obtain e0|e0:=step53 k 16;exact x5M Ug 3 g0 e0 g2 e8 j f0 K;exact x5u Uq 15 a8 e0 cm B g0 j a2 J e9 g3 g1 S O K;exact x5s UD 9 g0 a8 a2 cm j B J high.eq e9 g3 g1 S O b5 K;exact x6h Ui 2 g2 high.eq f4 c4 g0 e8 f0 hg D K;exact x6h Ui 3 g2 high.eq f0 f4 e8 d0 hg D K;exact x5s UD 10 g4 h.q.hc av D la e8 F a3 K high.eq e9 g3 g1 S O f4;exact x6h Ui 4 D f0 K g0 e8 g2 d1 hg high.eq f4;exact x5M Ug 4 high.eq a4 a9 D hg f4 K;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact x5s UD 11 D h.q.he.1 high.eq ie K B e8 F av e9 g3 g1 S O f0 cm;exact x5s UD 12 F ie high.eq g4 D B K uv e9 g3 g1 S O a4 cm
   ·rcases (ujz.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·exact x5s UD 13 av high.eq e8 f0 g0 h.q.hc f4 l un e9 S a0 o hg K
   ·rcases (ujz.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·obtain D|D:=h.byR74 11;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 10;exact x6h Ui 5 g0 g2 J g5 high.eq f4 e8 hg f0 K;obtain j|j:=step53 k 20;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;exact x5u UB 0 ie g2 j e8 B f0 cm J a2 e9 g3 S a0 Q K;exact x6h Ui 6 f0 high.eq D d1 g0 e8 hg f4 g2 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 r 22;exact xbc Ut 2 hg high.eq j g5 a3 K;exact x5u UB 1 K f0 a3 B e8 F cm J a2 e9 g3 S a0 Q;exact x5M Ug 5 D high.eq f4 d1 hg j K;exact x5M Ug 6 D a4 high.eq a9 f4 hg K;exact x5u UB 2 D f0 g4 g0 B e8 ie cm uv e9 g3 S a0 Q K
   ·rcases (ujz.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.ubv high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;rcases h.cash67 with J|⟨J,a5⟩;exact x5F UK 1 F J;obtain j|j:=h.byT74 0;exact x5r UJ 14 cm F high.eq B ie h.q.he.1 av D j e9 S g1 a0 Q lm K;obtain a2|a2:=h.byR74 10;exact x5s UD 14 h.q.hc av high.w2 g2 g0 lm g5 a2 f4 e9 S g1 a0 Q K;exact x5s UD 15 a2 av D ie high.eq B lm g4 cm e9 S g1 a0 Q K;obtain J|J:=h.byR74 10;exact x5s UE 0 av g0 a4 J lm h.q.hc hg f4 un e9 S g1 a0 Q K;exact x5r UJ 15 high.eq h.q.he.1 D J B cm g4 F ut e9 S g1 a0 Q a4 K;exact x5r Uw 0 high.eq cm g5 B f4 a4 lm F ut e9 S g1 a0 Q D K;exact x5r Uw 1 g4 a4 high.eq ie B lm cm D F ut e9 S g1 a0 Q K;exact x5r Uw 2 g4 cm D high.eq B ie a4 lm F ut e9 S g1 a0 Q K;exact x5s UE 1 D g4 high.eq B f4 cm high.w2 uv e9 S g1 a0 Q U K
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩;exact x5H Um 0 I K;exact x5H Um 1 I K;exact x5H Uh 10 I K;exact x5H UP 0 I K;exact x5H UP 1 I K;exact x5H Um 2 I K;exact x5H Um 3 I K;exact x5u UB 3 g4 f4 ie B cm high.w2 uv e9 g3 g1 y7 O high.w5 K
    ·rcases (ujz.main7 extra K (by decide)) with ⟨I,O⟩
     ·exact x5u UB 4 ge8 f4 g4 ie B cm high.w2 uv e9 g3 g1 S O high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact x5s UE 2 av high.eq g0 a7 high.w2 e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact x5s UE 3 av a7 g0 high.w2 high.eq e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   exact x5s UE 4 av high.eq g0 high.w2 a7 e8 f4 f0 un e9 g3 g1 y y2 B
end ProximityPrize.SubmissionBinaryLower.ube.ubf
